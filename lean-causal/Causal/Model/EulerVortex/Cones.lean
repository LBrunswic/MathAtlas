import Causal.Model.EulerVortex.Vortex
import Causal.Model.DominatingConverse
import Causal.Model.Ray

/-!
# No closed cone field with a regular fibre dominates the equation of Euler, in dimension `n ≥ 2` of space

Target `T-loc-euler-vortex` (`programme/roadmap.toml`), result R9 of `programme/pde/atlas.toml`; layer 3: a model. **No label is marked**: there is no label.

> Smooth incompressible Euler is dominated by no closed cone field with non-empty fibres. (R9)

* **`not_dominatesEquation_euler`**: for `n ≥ 2`, a closed cone field on `ℝ × ℝⁿ` with one regular fibre does not dominate the equation of Euler, for the velocity
  (`velocityEquation n 0`, `eulerEquation n`) and for the pair of the velocity and of the pressure (`fluidEquation n 0`).
* `exists_const_not_determined`: there is a constant solution `c` at which neither half of the domination holds.
* **`not_determined_of_notMem`**: which `c`: those such that neither `(1, c)` nor `-(1, c)` is in the cone of `p`. It holds for each map which is `c` near `p`.
* `exists_velocity_notMem`: there is such a `c` for each regular closed cone, `n ≥ 1`.
* `not_determined_of_form`: with a linear form `l > 0` on the cone, `l(1, c) = 0` and `l(0, ·) ≠ 0`. `exists_vortex`: the solution.
* **`dominatesEquation_euler_iff`**: a closed cone field dominates the equation of Euler iff all its fibres are full (the whole tangent space).
  `dominatesEquation_of_full`: these dominate every equation whose solutions are continuous.

## The proof

A cone which does not contain `±(1, c)` has two positive forms, one negative and one positive at `(1, c)`; a combination `l` is positive on the cone and `0` at
`(1, c)`. If `l(0, ·) = 0` then `l = 0`, and the cone is empty. The vortex moving at the velocity `c` is `c` where `l < l(p)`, and not near `p`. For the future, take `-l`.

## Hypothesis checklist

| R9 | here |
|---|---|
| `n ≥ 2` | ✓ carried; needed, see `sideways_dominatesEquation_one` |
| closed cone field | ✓ `ConePair`, with any open cone field inside |
| fibres regular and not empty | ⚠ weakened: one fibre is regular, perhaps empty. A fibre is regular or full (`ClosedConeField`) |
| `xi ≠ 0` by openness | not used: it follows from `l(1, c) = 0`, if the fibre is not empty |

## SCOPE (disclosed)

* **At a constant solution adapted to the cone, not at every solution.** « At every solution » is false: for `n = 2` some closed cone fields with regular fibres, not
  empty, dominate at some constant solutions (`dominates_const_iff`, `sideways_example`).
* If `dt > 0` on the cone of one point, neither half holds at any solution: `Causal.PdeNegative.not_determined_velocity_of_cone`.
* For the pair, the pressure of the constant solution is `0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.EulerVortex

open Set TopologicalSpace Topology Filter Causality PdeNegative
open scoped ContDiff

/-! ### A constant solution and one hyperplane -/

section Criterion

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {B : Type v} {E : Equation V B} {u v : V → B}
  {P : ConePair V V} {p : V} {l : V →L[ℝ] ℝ} {c : B}

/-- A solution `v` which is the constant `c` where `l < l(p)`, and not near `p`, against a `u` which is `c` near `p`. -/
theorem not_determinedByPast_of_form (hl : ∀ w : V, w ∈ coneAt P.causal.carrier p → 0 < l w) (hu : u =ᶠ[𝓝 p] fun _ => c)
    (hv : E.IsSolution v) (hlt : ∀ z, l z < l p → v z = c) (hne : ¬ v =ᶠ[𝓝 p] fun _ => c) : ¬ P.causality.DeterminedByPast E u := by
  obtain ⟨N, hpN, hN⟩ := exists_opens_lt P l hl
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 hu
  refine not_determinedByPast_of_nhds hv (N ⊓ ⟨O, hOo⟩) ⟨hpN, hpO⟩ (fun y hy hyp => ?_) fun h => hne (h.trans hu)
  have h1 := hN y p (P.causality.le_mono inf_le_left hy) hyp
  have h2 : y ∈ O := (P.causality.le_mem_left hy).2
  filter_upwards [l.continuous.continuousAt.eventually_lt continuousAt_const h1, hOo.mem_nhds h2] with z hz hz'
  rw [hlt z hz]; exact (hO hz').symm

/-- The same with `l > l(p)`, and the future. -/
theorem not_determinedByFuture_of_form (hl : ∀ w : V, w ∈ coneAt P.causal.carrier p → 0 < l w) (hu : u =ᶠ[𝓝 p] fun _ => c)
    (hv : E.IsSolution v) (hlt : ∀ z, l p < l z → v z = c) (hne : ¬ v =ᶠ[𝓝 p] fun _ => c) : ¬ P.causality.DeterminedByFuture E u := by
  obtain ⟨N, hpN, hN⟩ := exists_opens_lt P l hl
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 hu
  refine not_determinedByPast_of_nhds (C := P.causality.dual) hv (N ⊓ ⟨O, hOo⟩) ⟨hpN, hpO⟩ (fun y hy hyp => ?_) fun h => hne (h.trans hu)
  have hy : P.causality.le (N ⊓ ⟨O, hOo⟩) p y := hy
  have h1 := hN p y (P.causality.le_mono inf_le_left hy) hyp.symm
  have h2 : y ∈ O := (P.causality.le_mem_right hy).2
  filter_upwards [continuousAt_const.eventually_lt l.continuous.continuousAt h1, hOo.mem_nhds h2] with z hz hz'
  rw [hlt z hz]; exact (hO hz').symm

end Criterion

/-! ### The vortex against a cone -/

section Cones

variable {n : ℕ} {c : Fin n → ℝ} {p : ℝ × (Fin n → ℝ)}

/-- A linear form which is `0` at `(1, c)`. -/
theorem eq_movingForm (l : ℝ × (Fin n → ℝ) →L[ℝ] ℝ) (hc : l (1, c) = 0) : l = movingForm (fun j => l (0, Pi.single j 1)) c := by
  have h1 : ∀ w : Fin n → ℝ, l (0, w) = ∑ j, l (0, Pi.single j 1) * w j := fun w => by
    have : ((0 : ℝ), w) = ∑ j, w j • ((0 : ℝ), (Pi.single j 1 : Fin n → ℝ)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => ?_)
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  ext w
  · have h2 : ((1 : ℝ), (0 : Fin n → ℝ)) = (1, c) - (0, c) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [h2, map_sub, map_sub, hc, movingForm_one, h1, movingForm_space]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [h1, movingForm_space]

theorem movingForm_smul (k : ℝ) (a : Fin n → ℝ) (w : ℝ × (Fin n → ℝ)) : movingForm (k • a) c w = k * movingForm a c w := by
  simp only [movingForm_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- **The vortex on one side of a hyperplane.** Let `l` be a linear form with `l(1, c) = 0`, not `0` on the directions of space, `n ≥ 2`. There
are a velocity `v` and a pressure `q`, of class `C^∞` on `ℝ × ℝⁿ`, which satisfy the equations of Euler, with `v = c` and `q = 0` where
`l < l(p)`, and `v` is not `c` near `p`. -/
theorem exists_vortex (hn : 2 ≤ n) {l : ℝ × (Fin n → ℝ) →L[ℝ] ℝ} (hc : l (1, c) = 0) (hl : ∃ w, l (0, w) ≠ 0) (p : ℝ × (Fin n → ℝ)) :
    ∃ (v : ℝ × (Fin n → ℝ) → Fin n → ℝ) (q : ℝ × (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ q ∧ (∀ z, NavierStokesAt 0 v q z) ∧
      (∀ z, l z < l p → v z = c ∧ q z = 0) ∧ ¬ v =ᶠ[𝓝 p] fun _ => c := by
  set a₀ : Fin n → ℝ := fun j => l (0, Pi.single j 1) with ha₀
  have hla : l = movingForm a₀ c := eq_movingForm l hc
  have h0 : a₀ ≠ 0 := fun h => by
    obtain ⟨w, hw⟩ := hl
    rw [hla, movingForm_space, h] at hw
    simp at hw
  have hS : 0 < ∑ j, a₀ j * a₀ j := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  set k : ℝ := (√(∑ j, a₀ j * a₀ j))⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hS)
  have ha : ∑ j, (k • a₀) j * (k • a₀) j = 1 := by
    have : ∀ j, (k • a₀) j * (k • a₀) j = k ^ 2 * (a₀ j * a₀ j) := fun j => by simp; ring
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hk, inv_pow, Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']
  obtain ⟨b, hb, hab⟩ := exists_orthogonal hn (smul_ne_zero hk0.ne' h0)
  refine ⟨velocity (k • a₀) b c p, pressure (k • a₀) b c p, velocity_contDiff, pressure_contDiff, navierStokesAt_vortex ha hb hab,
    fun z hz => vortex_eq_of_lt ?_, velocity_not_eventuallyEq ha hb hab⟩
  rw [movingForm_smul, movingForm_smul, ← hla]
  exact mul_lt_mul_of_pos_left hz hk0

/-- **The moving vortex against one linear form**: `l > 0` on the cone of `p`, `l(1, c) = 0`, and `l` is not `0` on the directions of space. Then no map which
is `c` near `p` is determined by the past or by the future. -/
theorem not_determined_of_form (hn : 2 ≤ n) (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ))) {l : ℝ × (Fin n → ℝ) →L[ℝ] ℝ}
    (hpos : ∀ w : ℝ × (Fin n → ℝ), w ∈ coneAt P.causal.carrier p → 0 < l w) (hc : l (1, c) = 0) (hl : ∃ w, l (0, w) ≠ 0) :
    (∀ u : ℝ × (Fin n → ℝ) → Fin n → ℝ, u =ᶠ[𝓝 p] (fun _ => c) →
      ¬ P.causality.DeterminedByPast (velocityEquation n 0) u ∧ ¬ P.causality.DeterminedByFuture (velocityEquation n 0) u) ∧
    ∀ w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ, w =ᶠ[𝓝 p] (fun _ => (c, 0)) →
      ¬ P.causality.DeterminedByPast (fluidEquation n 0) w ∧ ¬ P.causality.DeterminedByFuture (fluidEquation n 0) w := by
  obtain ⟨v, q, -, -, hE, hlt, hne⟩ := exists_vortex hn hc hl p
  obtain ⟨v', q', -, -, hE', hlt', hne'⟩ := exists_vortex hn (l := -l) (c := c) (by simp [hc]) (by simpa using hl) p
  have hlt'' : ∀ z, l p < l z → v' z = c ∧ q' z = 0 := fun z hz => hlt' z (by simpa using hz)
  have hF : (fluidEquation n 0).IsSolution fun z => (v z, q z) := fluidEquation_isSolution_iff.2 hE
  have hF' : (fluidEquation n 0).IsSolution fun z => (v' z, q' z) := fluidEquation_isSolution_iff.2 hE'
  exact ⟨fun u hu => ⟨not_determinedByPast_of_form hpos hu (velocityEquation_of_fluid hF) (fun z hz => (hlt z hz).1) hne,
      not_determinedByFuture_of_form hpos hu (velocityEquation_of_fluid hF') (fun z hz => (hlt'' z hz).1) hne'⟩,
    fun w hw => ⟨not_determinedByPast_of_form hpos hw hF (fun z hz => Prod.ext (hlt z hz).1 (hlt z hz).2)
        fun h => hne (h.mono fun z hz => congrArg Prod.fst hz),
      not_determinedByFuture_of_form hpos hw hF' (fun z hz => Prod.ext (hlt'' z hz).1 (hlt'' z hz).2)
        fun h => hne' (h.mono fun z hz => congrArg Prod.fst hz)⟩⟩

/-- A closed cone which contains neither `(1, c)` nor `-(1, c)` has a positive linear form which is `0` at `(1, c)`. -/
theorem exists_form_of_notMem (hn : 0 < n) {K : Set (ℝ × (Fin n → ℝ))} (hK : IsCone K) (hcl : IsClosed (K ∪ {0})) (hreg : IsRegularCone K)
    (h1 : (1, c) ∉ K) (h2 : -((1 : ℝ), c) ∉ K) :
    ∃ l : ℝ × (Fin n → ℝ) →L[ℝ] ℝ, (∀ w ∈ K, 0 < l w) ∧ l (1, c) = 0 ∧ ∃ w, l (0, w) ≠ 0 := by
  have hne : ((1 : ℝ), c) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨movingForm (Pi.single ⟨0, hn⟩ 1) c, fun _ h => h.elim, movingForm_one, Pi.single ⟨0, hn⟩ 1, by
      simp [movingForm_space, Pi.single_apply]⟩
  obtain ⟨q, hq, hq1⟩ := exists_form_neg hK hcl (Or.inr hreg) (v := ((1 : ℝ), c)) fun h => h.elim h1 hne
  obtain ⟨r, hr, hr1⟩ := exists_form_neg hK hcl (Or.inr hreg) (v := -((1 : ℝ), c)) fun h => h.elim h2 fun h => hne (neg_eq_zero.1 h)
  rw [map_neg] at hr1
  have hpos : ∀ w ∈ K, 0 < (r (1, c) • q - q (1, c) • r) w := fun w hw => by
    have := mul_pos (show 0 < r (1, c) by linarith) (hq w hw)
    have := mul_pos (show 0 < -q (1, c) by linarith) (hr w hw)
    simp only [sub_apply, smul_apply, smul_eq_mul]
    linarith
  have h0 : (r (1, c) • q - q (1, c) • r) (1, c) = 0 := by
    simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  refine ⟨_, hpos, h0, ?_⟩
  by_contra hcon
  push Not at hcon
  have h3 := hpos w hw
  rw [show w = w.1 • ((1 : ℝ), c) + (0, w.2 - w.1 • c) by ext <;> simp, map_add, map_smul, h0, hcon] at h3
  simp at h3

/-- **The constant velocity `c` is not determined, by the past or by the future, if `(1, c)` and `-(1, c)` are not in the cone of one point `p`**,
which is regular; nor is any map which is `c` near `p`. -/
theorem not_determined_of_notMem (hn : 2 ≤ n) (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)))
    (hreg : IsRegularCone (coneAt P.causal.carrier p)) (h1 : ((1, c) : ℝ × (Fin n → ℝ)) ∉ coneAt P.causal.carrier p)
    (h2 : (-(1, c) : ℝ × (Fin n → ℝ)) ∉ coneAt P.causal.carrier p) :
    (∀ u : ℝ × (Fin n → ℝ) → Fin n → ℝ, u =ᶠ[𝓝 p] (fun _ => c) →
      ¬ P.causality.DeterminedByPast (velocityEquation n 0) u ∧ ¬ P.causality.DeterminedByFuture (velocityEquation n 0) u) ∧
    ∀ w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ, w =ᶠ[𝓝 p] (fun _ => (c, 0)) →
      ¬ P.causality.DeterminedByPast (fluidEquation n 0) w ∧ ¬ P.causality.DeterminedByFuture (fluidEquation n 0) w := by
  obtain ⟨l, hl, hl0, hl1⟩ := exists_form_of_notMem (by omega) (P.causal.isCone p) (isClosed_coneAt_union_zero P.causal p) hreg h1 h2
  exact not_determined_of_form hn P hl hl0 hl1

/-- **For a regular closed cone, there is a velocity `c` such that neither `(1, c)` nor `-(1, c)` is in the cone.** -/
theorem exists_velocity_notMem (hn : 0 < n) {K : Set (ℝ × (Fin n → ℝ))} (hK : IsCone K) (hcl : IsClosed (K ∪ {0})) (hreg : IsRegularCone K) :
    ∃ c : Fin n → ℝ, (1, c) ∉ K ∧ -((1 : ℝ), c) ∉ K := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hg⟩ := hreg
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- no form is `0` on a direction of space
  have h1 : g (0, 1) = 0 := by
    by_contra h0
    have h2 : g (1, (-(g (1, 0) / g (0, 1))) • (1 : Fin n → ℝ)) = 0 := by
      rw [show ((1 : ℝ), (-(g (1, 0) / g (0, 1))) • (1 : Fin n → ℝ)) = (1, 0) + (-(g (1, 0) / g (0, 1))) • ((0 : ℝ), (1 : Fin n → ℝ)) by simp,
        map_add, map_smul, smul_eq_mul]
      field_simp; ring
    by_cases h3 : ((1 : ℝ), (-(g (1, 0) / g (0, 1))) • (1 : Fin n → ℝ)) ∈ K
    · exact (hg _ h3).ne' h2
    · have := hg _ (hcon _ h3)
      rw [map_neg, h2, neg_zero] at this
      exact lt_irrefl _ this
  -- but `(0, 1)` is the limit of the `(1/s) (1, s 1)`
  have h3 : IsClosed ((K ∪ {0}) ∪ Neg.neg ⁻¹' (K ∪ {0})) := hcl.union (hcl.preimage continuous_neg)
  have h4 : Tendsto (fun s : ℝ => (s, (1 : Fin n → ℝ))) (𝓝[>] 0) (𝓝 (0, 1)) :=
    ((by fun_prop : Continuous fun s : ℝ => (s, (1 : Fin n → ℝ))).tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : ((0 : ℝ), (1 : Fin n → ℝ)) ∈ (K ∪ {0}) ∪ Neg.neg ⁻¹' (K ∪ {0}) := by
    refine h3.mem_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    have h6 : (s, (1 : Fin n → ℝ)) = s • ((1 : ℝ), s⁻¹ • (1 : Fin n → ℝ)) := by simp [hs.ne']
    by_cases h7 : ((1 : ℝ), s⁻¹ • (1 : Fin n → ℝ)) ∈ K
    · exact Or.inl (Or.inl (h6 ▸ hK.smul hs h7))
    · refine Or.inr (Or.inl ?_)
      rw [h6, ← smul_neg]
      exact hK.smul hs (hcon _ h7)
  have h8 : ((0 : ℝ), (1 : Fin n → ℝ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  rcases h5 with (h | h) | (h | h)
  · exact (hg _ h).ne' h1
  · exact h8 h
  · have := hg _ h
    rw [map_neg, h1, neg_zero] at this
    exact lt_irrefl _ this
  · exact h8 (neg_eq_zero.1 h)

/-- A constant velocity with a constant pressure is a solution. -/
theorem fluidEquation_const (c : Fin n → ℝ) (k : ℝ) : (fluidEquation n 0).IsSolution fun _ => (c, k) :=
  fluidEquation_isSolution_iff.2 fun z => ⟨contDiffAt_const, contDiffAt_const, by simp [dt, dx], by simp [dx]⟩

theorem velocityEquation_const (c : Fin n → ℝ) : (velocityEquation n 0).IsSolution fun _ => c :=
  velocityEquation_of_fluid (fluidEquation_const c 0)

/-- **One regular fibre, and there is a constant solution at which neither half of the domination holds.** -/
theorem exists_const_not_determined (hn : 2 ≤ n) (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)))
    (hreg : IsRegularCone (coneAt P.causal.carrier p)) : ∃ c : Fin n → ℝ,
    ((velocityEquation n 0).IsSolution (fun _ => c) ∧ ¬ P.causality.DeterminedByPast (velocityEquation n 0) (fun _ => c) ∧
      ¬ P.causality.DeterminedByFuture (velocityEquation n 0) fun _ => c) ∧
    (fluidEquation n 0).IsSolution (fun _ => (c, 0)) ∧ ¬ P.causality.DeterminedByPast (fluidEquation n 0) (fun _ => (c, 0)) ∧
      ¬ P.causality.DeterminedByFuture (fluidEquation n 0) fun _ => (c, 0) := by
  obtain ⟨c, h1, h2⟩ := exists_velocity_notMem (by omega) (P.causal.isCone p) (isClosed_coneAt_union_zero P.causal p) hreg
  obtain ⟨h3, h4⟩ := not_determined_of_notMem hn P hreg h1 h2
  exact ⟨c, ⟨velocityEquation_const c, h3 _ EventuallyEq.rfl⟩, fluidEquation_const c 0, h4 _ EventuallyEq.rfl⟩

/-- **No closed cone field with one regular fibre dominates the equation of Euler**, `n ≥ 2`; for the velocity, and for the pair. -/
theorem not_dominatesEquation_euler (hn : 2 ≤ n) (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)))
    (hreg : IsRegularCone (coneAt P.causal.carrier p)) : ¬ P.causality.DominatesEquation (eulerEquation n) ∧
      ¬ P.causality.DominatesEquation (velocityEquation n 0) ∧ ¬ P.causality.DominatesEquation (fluidEquation n 0) := by
  obtain ⟨c, ⟨h1, h2, -⟩, h3, h4, -⟩ := exists_const_not_determined hn P hreg
  rw [eulerEquation_eq]
  exact ⟨fun h => h2 (h _ h1).1, fun h => h2 (h _ h1).1, fun h => h4 (h _ h3).1⟩

end Cones

/-! ### The cone fields whose fibres are all full -/

section Full

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Type v} [Zero B] [TopologicalSpace B] [T2Space B] {E : Equation V B}
  {P : ConePair V V}

/-- **If all the fibres are full, the causality dominates each equation whose solutions are continuous**: near `p` each point is before `p` and
after `p`. -/
theorem dominatesEquation_of_full [Nontrivial V] (hP : ∀ x, coneAt P.causal.carrier x = univ)
    (hE : ∀ (U : Opens V) (v : U → B), v ∈ E.Sol U → ∀ x ∈ U, ContinuousAt (zeroExt U v) x) : P.causality.DominatesEquation E := by
  have hle : ∀ (x y p : V) (r : ℝ), x ∈ Metric.ball p r → y ∈ Metric.ball p r → P.causality.le ⟨Metric.ball p r, Metric.isOpen_ball⟩ x y :=
    fun x y p r hx hy => by
      have h1 := isTimeArc_segment (S := P.causal.withZero) (fun z => Or.inl (eq_univ_iff_forall.1 (hP z) (y - x))) (convex_ball p r) hx hy
      have h2 : IsLipCurve P.causal.withZero (Metric.ball p r) (fun t : ℝ ↦ x + t • (y - x)) 0 1 := h1.isLipCurve
      exact ⟨_, 0, 1, h2, by simp, by simp⟩
  have key : ∀ C : Causality V, (∀ (y p : V) (r : ℝ), y ∈ Metric.ball p r → C.le ⟨Metric.ball p r, Metric.isOpen_ball⟩ y p) →
      ∀ u, E.IsSolution u → C.DeterminedByPast E u := by
    intro C hC u hu p N hN
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
    set U : Opens V := ⟨Metric.ball p r, Metric.isOpen_ball⟩ with hU
    have hpU : p ∈ U := Metric.mem_ball_self hr
    refine ⟨U, hpU, hrN, fun v hv h => ?_⟩
    have h1 : ∀ y ∈ U, y ≠ p → zeroExt U v y = u y := fun y hy hne => by
      rw [zeroExt_of_mem hy]
      exact (h y (hC y p r hy) hne).self_of_nhds hy
    have h2 : zeroExt U v p = u p := by
      have h3 : ContinuousAt u p := by
        refine (hE ⊤ _ hu p trivial).congr (Eventually.of_forall fun z => ?_)
        rw [zeroExt_of_mem (U := ⊤) trivial]
      refine tendsto_nhds_unique ((hE U v hv p hpU).tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))) ((h3.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hpU), self_mem_nhdsWithin] with y hy hne
      exact (h1 y hy hne).symm
    filter_upwards [U.isOpen.mem_nhds hpU] with y hy hy'
    by_cases hyp : y = p
    · subst hyp; rw [← h2, zeroExt_of_mem hy']
    · rw [← h1 y hy hyp, zeroExt_of_mem hy']
  exact fun u hu => ⟨key _ (fun y p r hy => hle y p p r hy (Metric.mem_ball_self (Metric.nonempty_ball.1 ⟨y, hy⟩))) u hu,
    key P.causality.dual (fun y p r hy => hle p y p r (Metric.mem_ball_self (Metric.nonempty_ball.1 ⟨y, hy⟩)) hy) u hu⟩

end Full

/-- **A closed cone field dominates the equation of Euler iff all its fibres are full**, `n ≥ 2`. -/
theorem dominatesEquation_euler_iff {n : ℕ} (hn : 2 ≤ n) (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ))) :
    P.causality.DominatesEquation (velocityEquation n 0) ↔ ∀ x, coneAt P.causal.carrier x = univ := by
  refine ⟨fun h x => (P.causal.full_or_regular x).resolve_right fun hreg => (not_dominatesEquation_euler hn P hreg).2.1 h, fun h =>
    dominatesEquation_of_full h fun U v hv x hx => ?_⟩
  obtain ⟨q, hq⟩ := hv x hx
  exact hq.self_of_nhds.1.continuousAt

end Causal.EulerVortex
