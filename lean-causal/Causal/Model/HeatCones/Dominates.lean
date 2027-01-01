import Causal.Model.PdeNegative.Criterion
import Causal.Model.Ray
import Causal.Model.HeatCones.Analytic

/-!
# The cone fields which dominate the equation of heat on `ℝ × F`

Target `T-loc-heat-cones` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The claim is that of
`programme/pde/atlas.toml`, entry `heat`, for every Euclidean space `F`, and for cones which depend on the point.

> Heat in `ℝ × ℝⁿ`: a closed cone field with regular and non-empty fibres dominates the equation if and only if each of its cones contains a
> horizontal vector; no causality along which the time increases does.

A vector `w = (τ, y)` of `ℝ × F` is *horizontal* if `τ = 0`.

* **`dominates_of_horizontal`**: if each fibre of the closed cone field of `P` is regular and contains a horizontal vector, the causality
  of `P` dominates the equation of heat at every solution.
* **`exists_horizontal_of_dominates`**: if the causality of `P` dominates the equation at one solution, each fibre contains a horizontal
  vector. Nothing is asked of the fibres.
* **`dominates_iff_horizontal`, `dominatesEquation_iff_horizontal`**: the equivalence, at each solution, and for the equation. So to dominate at
  one solution is to dominate at all of them.
* `not_determinedByPast_of_pos`, `not_determinedByFuture_of_neg`: which half fails. If the time increases on the cone at one point `p`, no
  solution is determined by the past; if it decreases, none by the future.
* **`not_dominates_of_increasing`, `not_dominates_of_decreasing`**: no causality, given by cones or not, along which the time increases, or
  decreases, dominates the equation, at any solution.
* `dominates_of_horizontal_step`: any causality such that each `p` has, in each open set, a point before it and a point after it on its slice
  `{t(p)} × F`, and different from it, dominates the equation.
* **`constPair_dominates_heat_iff`**: a constant closed cone `K`, regular or full, dominates iff it contains a horizontal vector;
  `rayCausality_dominates_heatEq_iff` for a half-line.
* `dominates_heatEquation_iff`: the equivalence for the equation with one variable of space of `Causal.Model.Dominating`.

## The proof

*If.* By the bridge (`UniqueAcross.dominates`) it is enough that the solutions are unique across the hypersurfaces. Let `v = u` where
`φ < φ(p)`, with `dφ > 0` on the cone at `p`, and let `(0, e)` be in this cone. Then `φ(p + s (0, e)) < φ(p)` for a small `s < 0`, so `v = u`
near `p + s (0, e)`. For `z` near `p`, the segment from `z + s (0, e)` to `z` is horizontal, and `v = u` near its first point: so `v = u` at
`z`, by the analyticity along the lines (`eqOn_line`). The other half is the same one for the opposite cones.

*Only if.* If the cone at `p` has no horizontal vector, `dt` does not vanish on it, and it has one sign, since the cone is convex. If
`dt > 0`, the time increases strictly along `≤_N`, for an open `N ∋ p`; the solution `u + h`, where `h` is that of `exists_planeTychonoff`,
is `u` near each point before `p` in `N`, and not near `p`. If `dt < 0`, this refutes « determined by the future ».

## Hypothesis checklist

| the claim | « if » | « only if » | the equivalence |
|---|---|---|---|
| `F = ℝⁿ`, `n ≥ 1` | ⚠ weakened: not used (a regular cone with a horizontal vector gives `n ≥ 1`) | ✓ `Nontrivial F` | ✓ |
| a closed cone field, which depends on the point, with no continuity | ✓ | ✓ | ✓ |
| each fibre is regular (in an open half space) | ✓ carried, `hreg` | ⚠ weakened: not used | ✓ carried |
| no fibre is empty | implied by the horizontal vector | ⚠ weakened: not used: an empty fibre has no horizontal vector, and is a case of the theorem | ⚠ not used |
| `Ω ⊆ C` open | any `P : ConePair`, with `C = P.causal` | the same | the same |

## SCOPE (disclosed)

* « Horizontal » does not exclude the vector `0`, but a regular cone does not contain it. For a fibre which is not regular, that is the full one,
  there is always a horizontal vector.
* A cone field with a full fibre at some points, and not constant, is not covered by the « if »: the bridge needs regular fibres.
* If `F = 0` the equation is `u' = 0` on a line, and the equivalence is false there (not proved here): the time direction dominates.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatCones

open Set TopologicalSpace Topology Filter Metric Manifold Causality
open scoped ContDiff

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {C : Causality (ℝ × F)} {P : ConePair (ℝ × F) (ℝ × F)} {u : ℝ × F → ℝ} {p : ℝ × F}

/-! ### Two solutions on a ball, equal near a point of the slice of its centre -/

/-- **Two solutions on a ball of centre `p`, equal near the point `p + (0, a)` of the ball, are equal near `p`.** -/
theorem eventually_eq_of_near {f g : ℝ × F → ℝ} {r : ℝ} (hf : ∀ q ∈ ball p r, HeatSolAt f q) (hg : ∀ q ∈ ball p r, HeatSolAt g q)
    {a : F} (ha : (p.1, p.2 + a) ∈ ball p r) (h : ∀ᶠ z in 𝓝 (p.1, p.2 + a), f z = g z) : ∀ᶠ z in 𝓝 p, f z = g z := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 ha)
  have hc : ContinuousAt (fun z : ℝ × F => (z.1, z.2 + a)) p := by fun_prop
  filter_upwards [hc.eventually h.eventually_nhds, hc.eventually (isOpen_ball.mem_nhds ha), ball_mem_nhds p hr] with z h1 h2 h3
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (z.1, z.2 + s • a) ∈ ball p r := fun s hs => by
    have h4 := (convex_ball p r).add_smul_sub_mem h3 h2 hs
    have h5 : z + s • ((z.1, z.2 + a) - z) = (z.1, z.2 + s • a) := Prod.ext (by simp) (by simp)
    rwa [h5] at h4
  have hnear : ∀ {f : ℝ × F → ℝ}, (∀ q ∈ ball p r, HeatSolAt f q) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (z.1, z.2 + s • a), HeatSolAt f q :=
    fun hf s hs => eventually_of_mem (isOpen_ball.mem_nhds (hseg s hs)) hf
  have hc1 : Tendsto (fun s : ℝ => (z.1, z.2 + s • a)) (𝓝 1) (𝓝 (z.1, z.2 + a)) := by
    simpa using (by fun_prop : Continuous fun s : ℝ => (z.1, z.2 + s • a)).tendsto 1
  have := eqOn_line (e := a) (z₁ := 1) isPreconnected_Icc (hnear hf) (hnear hg) ⟨zero_le_one, le_rfl⟩ (hc1.eventually h1) 0 ⟨le_rfl, zero_le_one⟩
  simpa using this

/-! ### Any causality with a horizontal step -/

/-- **If each point has, in each open set, another point before it on its slice `{t} × F`, each solution is determined by the past.** -/
theorem determinedByPast_of_horizontal_step
    (hC : ∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p ∧ y.1 = p.1) (hu : (heatEq F).IsSolution u) :
    C.DeterminedByPast (heatEq F) u := by
  intro p N hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  set U : Opens (ℝ × F) := ⟨ball p r, isOpen_ball⟩ with hU
  have hpU : p ∈ U := mem_ball_self hr
  refine ⟨U, hpU, hrN, fun v hv h => ?_⟩
  obtain ⟨y, hy, hne, ht⟩ := hC U p hpU
  have hyU := C.le_mem_left hy
  have hyp : (p.1, p.2 + (y.2 - p.2)) = y := Prod.ext ht.symm (add_sub_cancel _ _)
  have h1 : ∀ᶠ z in 𝓝 y, zeroExt U v z = u z := by
    filter_upwards [h _ hy hne, U.isOpen.mem_nhds hyU] with z hz hzU
    rw [zeroExt_of_mem hzU, hz hzU]
  have h2 := eventually_eq_of_near (f := zeroExt U v) (g := u) (r := r) (a := y.2 - p.2) hv
    (fun q _ => localEquation_isSolution_iff.1 hu q) (by rw [hyp]; exact hyU) (by rw [hyp]; exact h1)
  filter_upwards [h2] with z hz hzU
  rw [← hz, zeroExt_of_mem hzU]

/-- **The same with a point after it, and the future.** -/
theorem determinedByFuture_of_horizontal_step
    (hC : ∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, C.le U p y ∧ y ≠ p ∧ y.1 = p.1) (hu : (heatEq F).IsSolution u) :
    C.DeterminedByFuture (heatEq F) u := determinedByPast_of_horizontal_step (C := C.dual) hC hu

theorem dominates_of_horizontal_step
    (hP : ∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p ∧ y.1 = p.1)
    (hF : ∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, C.le U p y ∧ y ≠ p ∧ y.1 = p.1) : C.DominatesEquation (heatEq F) := fun _ hu =>
  ⟨determinedByPast_of_horizontal_step hP hu, determinedByFuture_of_horizontal_step hF hu⟩

/-! ### If each fibre has a horizontal vector -/

/-- A function with a positive derivative at `0` is smaller just before. -/
theorem eventually_lt_of_deriv_pos {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0) (hc : 0 < c) : ∀ᶠ s in 𝓝[<] 0, g s < g 0 := by
  have h1 : Tendsto (slope g 0) (𝓝[<] 0) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  filter_upwards [h1.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, sub_zero] at hs
  have hs0 : s < 0 := hs0
  by_contra! h
  exact absurd hs (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) hs0.le))

/-- **The solutions are unique across the hypersurfaces of a cone field with a horizontal vector at each point**, upwards. Nothing else is asked of the
fibres. -/
theorem uniqueAcrossUp_of_horizontal {K : ClosedConeField (ℝ × F) (ℝ × F)} (hK : ∀ p, ∃ w : ℝ × F, w ∈ coneAt K.carrier p ∧ w.1 = 0)
    (hu : (heatEq F).IsSolution u) : UniqueAcrossUp K (heatEq F) u := by
  intro V p hp v hv φ hφ hinc hvu
  obtain ⟨⟨t, e⟩, hw, ht⟩ := hK p
  obtain rfl : t = 0 := ht
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 V.isOpen p hp
  have hφp : DifferentiableAt ℝ φ p :=
    mdifferentiableAt_iff_differentiableAt.1 ((hφ.contMDiffAt (V.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  have hpos : 0 < fderiv ℝ φ p (0, e) := by
    have h := hinc _ hw
    unfold dAt at h
    rw [mfderiv_eq_fderiv] at h
    exact h
  -- a point `p + s (0, e)`, `s < 0`, where `φ < φ(p)`
  have hd : HasDerivAt (fun s : ℝ => φ (p.1, p.2 + s • e)) (fderiv ℝ φ p (0, e)) 0 := by
    have h0 : (p.1, p.2 + (0 : ℝ) • e) = p := by simp
    have := hasDerivAt_line (f := φ) (t := p.1) (x := p.2) (e := e) (s := 0) (by rw [h0]; exact hφp)
    rwa [h0] at this
  have hc : Tendsto (fun s : ℝ => (p.1, p.2 + s • e)) (𝓝[<] 0) (𝓝 p) := by
    have h1 := (by fun_prop : Continuous fun s : ℝ => (p.1, p.2 + s • e)).tendsto 0
    simp only [zero_smul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs2⟩ := ((eventually_lt_of_deriv_pos hd hpos).and (hc.eventually (ball_mem_nhds p hr))).exists
  simp only [zero_smul, add_zero] at hs1
  have hsV := hb hs2
  have h1 : ∀ᶠ z in 𝓝 (p.1, p.2 + s • e), zeroExt V v z = u z := by
    filter_upwards [(hφ.continuousOn.continuousAt (V.isOpen.mem_nhds hsV)).eventually_lt continuousAt_const hs1, V.isOpen.mem_nhds hsV]
      with z hz hzV
    rw [zeroExt_of_mem hzV]
    exact hvu ⟨z, hzV⟩ hz
  have h2 := eventually_eq_of_near (f := zeroExt V v) (g := u) (fun q hq => hv q (hb hq)) (fun q _ => localEquation_isSolution_iff.1 hu q) hs2 h1
  filter_upwards [h2] with z hz hzV
  rw [← hz, zeroExt_of_mem hzV]

/-- **Downwards.** -/
theorem uniqueAcrossDown_of_horizontal {K : ClosedConeField (ℝ × F) (ℝ × F)} (hK : ∀ p, ∃ w : ℝ × F, w ∈ coneAt K.carrier p ∧ w.1 = 0)
    (hu : (heatEq F).IsSolution u) : UniqueAcrossDown K (heatEq F) u := by
  have h1 : UniqueAcrossDown K.reverse.reverse (heatEq F) u := by
    refine (uniqueAcrossUp_of_horizontal (K := K.reverse) (fun p => ?_) hu).reverse
    obtain ⟨w, hw, h0⟩ := hK p
    refine ⟨-w, ?_, by simp [h0]⟩
    change negVec (negVec (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F))) ∈ K.carrier
    rw [negVec_negVec]
    exact hw
  have h2 : K.reverse.reverse = K := by
    refine ClosedConeField.ext ?_
    ext q
    change negVec (negVec q) ∈ K.carrier ↔ _
    rw [negVec_negVec]
  rwa [h2] at h1

/-- **If each cone is regular and contains a horizontal vector, the causality of the cones dominates the equation of heat**, at every solution. -/
theorem dominates_of_horizontal (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p))
    (hP : ∀ p, ∃ w : ℝ × F, w ∈ coneAt P.causal.carrier p ∧ w.1 = 0) : P.causality.DominatesEquation (heatEq F) := fun _ hu =>
  UniqueAcross.dominates hreg ⟨uniqueAcrossUp_of_horizontal hP hu, uniqueAcrossDown_of_horizontal hP hu⟩

/-! ### If the time has one direction -/

section Nontrivial

variable [Nontrivial F]

/-- **If the time increases strictly towards `p`, in one open set `N ∋ p`, no solution is determined by the past.** -/
theorem not_determinedByPast_of_lt (N : Opens (ℝ × F)) (hpN : p ∈ N) (hC : ∀ y, C.le N y p → y ≠ p → y.1 < p.1)
    (hu : (heatEq F).IsSolution u) : ¬ C.DeterminedByPast (heatEq F) u := by
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  obtain ⟨h, h1, h2, h3⟩ := exists_planeTychonoff he p
  refine PdeNegative.not_determinedByPast_of_nhds (v := fun q => u q + h q)
    (localEquation_isSolution_iff.2 fun q => (localEquation_isSolution_iff.1 hu q).add (h1 q)) N hpN (fun y hy hne => ?_) fun hp => h3 ?_
  · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const (hC y hy hne)] with z hz
    rw [h2 z (le_of_lt hz), add_zero]
  · filter_upwards [hp] with q hq using by simpa using hq

/-- **No causality along which the time increases dominates the equation of heat on `ℝ × F`**, at any solution. -/
theorem not_dominates_of_increasing (hC : ∀ (U : Opens (ℝ × F)) (y p : ℝ × F), C.le U y p → y ≠ p → y.1 < p.1)
    (hu : (heatEq F).IsSolution u) : ¬ C.Dominates (heatEq F) u := fun h =>
  not_determinedByPast_of_lt (p := 0) ⊤ trivial (fun y => hC ⊤ y 0) hu h.1

/-- **No causality along which the time decreases dominates the equation of heat on `ℝ × F`**, at any solution. -/
theorem not_dominates_of_decreasing (hC : ∀ (U : Opens (ℝ × F)) (y p : ℝ × F), C.le U y p → y ≠ p → p.1 < y.1)
    (hu : (heatEq F).IsSolution u) : ¬ C.Dominates (heatEq F) u := fun h =>
  not_dominates_of_increasing (C := C.dual) (fun U y p hy hne => hC U p y hy hne.symm) hu (dual_dominates_iff.2 h)

/-! ### If one fibre has no horizontal vector -/

/-- **If the time increases on the cone at one point `p`, no solution is determined by the past.** -/
theorem not_determinedByPast_of_pos (hp : ∀ w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1) (hu : (heatEq F).IsSolution u) :
    ¬ P.causality.DeterminedByPast (heatEq F) u := by
  obtain ⟨N, hpN, hN⟩ := PdeNegative.exists_opens_lt P (ContinuousLinearMap.fst ℝ ℝ F) hp
  exact not_determinedByPast_of_lt N hpN (fun y hy hne => hN y p hy hne) hu

/-- **If the time decreases on the cone at one point `p`, no solution is determined by the future.** -/
theorem not_determinedByFuture_of_neg (hp : ∀ w : ℝ × F, w ∈ coneAt P.causal.carrier p → w.1 < 0) (hu : (heatEq F).IsSolution u) :
    ¬ P.causality.DeterminedByFuture (heatEq F) u := by
  obtain ⟨N, hpN, hN⟩ := PdeNegative.exists_opens_lt P (-ContinuousLinearMap.fst ℝ ℝ F) fun w hw => by simpa using hp w hw
  exact not_determinedByPast_of_lt (C := P.causality.dual) N hpN (fun y hy hne => by simpa using hN p y hy hne.symm) hu

omit [FiniteDimensional ℝ F] [Nontrivial F] in
/-- On a convex cone without horizontal vector, the time has one sign. -/
theorem one_sign {K : Set (ℝ × F)} (hK : IsCone K) (h : ¬ ∃ w ∈ K, w.1 = 0) : (∀ w ∈ K, 0 < w.1) ∨ ∀ w ∈ K, w.1 < 0 := by
  by_contra! hcon
  obtain ⟨⟨v, hv, hv1⟩, w, hw, hw1⟩ := hcon
  have hv2 : v.1 < 0 := lt_of_le_of_ne hv1 fun h0 => h ⟨v, hv, h0⟩
  have hw2 : 0 < w.1 := lt_of_le_of_ne hw1 fun h0 => h ⟨w, hw, h0.symm⟩
  exact h ⟨w.1 • v + (-v.1) • w, hK.add (hK.smul hw2 hv) (hK.smul (neg_pos.2 hv2) hw), by simp; ring⟩

/-- **If the causality of a cone field dominates the equation of heat at one solution, each fibre contains a horizontal vector.** The fibres may be
empty, or full. -/
theorem exists_horizontal_of_dominates (hu : (heatEq F).IsSolution u) (h : P.causality.Dominates (heatEq F) u) (p : ℝ × F) :
    ∃ w : ℝ × F, w ∈ coneAt P.causal.carrier p ∧ w.1 = 0 := by
  by_contra hno
  rcases one_sign (K := (coneAt P.causal.carrier p : Set (ℝ × F))) (P.causal.isCone p) hno with h1 | h1
  · exact not_determinedByPast_of_pos h1 hu h.1
  · exact not_determinedByFuture_of_neg h1 hu h.2

/-! ### The equivalence -/

/-- **The equivalence, at each solution**: a cone field with regular fibres dominates the equation of heat at `u` iff each of its cones contains a
horizontal vector. -/
theorem dominates_iff_horizontal (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p)) (hu : (heatEq F).IsSolution u) :
    P.causality.Dominates (heatEq F) u ↔ ∀ p, ∃ w : ℝ × F, w ∈ coneAt P.causal.carrier p ∧ w.1 = 0 :=
  ⟨exists_horizontal_of_dominates hu, fun h => dominates_of_horizontal hreg h _ hu⟩

/-- **The equivalence, for the equation.** -/
theorem dominatesEquation_iff_horizontal (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p)) :
    P.causality.DominatesEquation (heatEq F) ↔ ∀ p, ∃ w : ℝ × F, w ∈ coneAt P.causal.carrier p ∧ w.1 = 0 :=
  ⟨fun h => exists_horizontal_of_dominates heatEq_isSolution_zero (h _ heatEq_isSolution_zero), dominates_of_horizontal hreg⟩

/-! ### The constant cones -/

/-- **The constant cones**: a closed cone `K`, regular or full, dominates the equation of heat iff it contains a horizontal vector. -/
theorem constPair_dominates_heat_iff {Ω K : Set (ℝ × F)} {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K} {hr : K = univ ∨ IsRegularCone K}
    {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K} :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.DominatesEquation (heatEq F) ↔ ∃ w ∈ K, w.1 = 0 := by
  refine ⟨fun h => exists_horizontal_of_dominates heatEq_isSolution_zero (h _ heatEq_isSolution_zero) 0, fun h => ?_⟩
  rcases hr with rfl | hr'
  · -- the full cone is faster than a horizontal half-line
    obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
    have he0 : ((0, e) : ℝ × F) ≠ 0 := fun h0 => by
      have : e = 0 := congrArg Prod.snd h0
      rw [this, norm_zero] at he
      exact zero_ne_one he
    refine DominatesEquation.of_faster (C := (rayPair (0, e) he0).causality) ?_
      (dominates_of_horizontal rayPair_regular fun p => ⟨(0, e), show (0, e) ∈ rayCone _ from ⟨1, one_pos, (one_smul _ _).symm⟩, rfl⟩)
    exact ConePair.Le.leNested ⟨empty_subset _, fun _ _ => trivial⟩
  · exact dominates_of_horizontal (fun _ => hr') fun _ => h

/-- **The half-line of `a ≠ 0` dominates the equation of heat on `ℝ × F` iff `a` is horizontal.** -/
theorem rayCausality_dominates_heatEq_iff {a : ℝ × F} (ha : a ≠ 0) : (rayCausality a ha).DominatesEquation (heatEq F) ↔ a.1 = 0 := by
  refine constPair_dominates_heat_iff.trans ⟨?_, fun h => ⟨a, ⟨1, one_pos, (one_smul _ _).symm⟩, h⟩⟩
  rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
  exact (mul_eq_zero.1 (show k * a.1 = 0 from h)).resolve_left hk.ne'

end Nontrivial

/-- **The equivalence for `heatEquation`**, the equation of heat with one variable of space of `Causal.Model.Dominating`. -/
theorem dominates_heatEquation_iff {P : ConePair (ℝ × ℝ) (ℝ × ℝ)} (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p)) {u : ℝ × ℝ → ℝ}
    (hu : heatEquation.IsSolution u) :
    P.causality.Dominates heatEquation u ↔ ∀ p, ∃ w : ℝ × ℝ, w ∈ coneAt P.causal.carrier p ∧ w.1 = 0 := by
  rw [← heatEq_real] at hu ⊢
  exact dominates_iff_horizontal hreg hu

end Causal.HeatCones
