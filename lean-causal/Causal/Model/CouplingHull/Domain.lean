import Causal.DominatingSlab.Normed
import Causal.PastInextensibleMeetsCauchy
import Causal.Model.CouplingHull.Influence

/-!
# The domain of the hull, and what two coupled transports determine

Target `T-loc-coupling-hull` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: no label of `ETT.tex`. Lecture notes: `def:dependence` and `thm:determination`
of `lectures/ett/15-determination.tex`, `thm:slab` of `lectures/ett/16-dominating.tex`.

> *Without coupling, the pair is determined on D₁ ∩ D₂. If S is convex this is the domain of the hull. For some S which are not convex it is larger.* (R12)

* `hull_isCauchySurface_slice`: each slice `{t = a}` is a Cauchy surface for the hull.
* **`hull_domain`**: for `S ⊆ ℝ` closed, `D⁺ ∪ D⁻` of `{0} × S`, for the hull, is the set of the events whose feet are all in `S`.
* **`determined_iff_mem_domain`**: with a coupling, this is exactly where the initial condition on `S` determines the solutions, for every closed `S`.
  **`determined_iff_mem_domain_of_ordConnected`**: for an interval `S` this is so with or without coupling.
* Instances: `two_points_example` (`S = {-1, 1}`, the event `(1, 0)`, speeds `∓1`: determined without coupling, not with `α = 1`, `β = -1`), `dominates_example`.

## The proof

`⊇`: an inextensible causal curve meets the slice `t = 0`, which is a Cauchy surface, and it meets it in the feet of its end point. `⊆`: the hull dominates a coupled system; if a foot of `p`
is not in `S`, some solution of it is `0` near `{0} × S` and is not `0` at `p`, so `p` is not in the domain (`Causality.Dominates.eventuallyEq_of_mem_union`).

## Hypothesis checklist

| the catalogue | here |
|---|---|
| `S` convex | ✓ `OrdConnected`, and closed |
| `S` any set of `{t = 0}` | ⚠ strengthened: `S` closed |

## SCOPE (disclosed)

* « The initial condition on `S` determines the solution at `p` » is: each solution on the whole plane which is `0` on `{0} × S` is `0` at `p`. The equation is linear
  (`equation_linear`), so this is the equality at `p` of two solutions which are equal on `{0} × S`, and not on a neighbourhood of it.
* `S` has to be closed: a continuous solution is determined by its values on `S` at the events `(0, x)`, `x ∈ closure S`, too.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Metric
open scoped ContDiff Manifold

noncomputable section

namespace Causal.CouplingHull

variable {n : ℕ∞} {c₁ c₂ α β : ℝ} {p q : ℝ × ℝ} {S : Set ℝ}

/-- On the whole plane, `≤` of the hull. -/
theorem hull_le_iff {x y : ℝ × ℝ} : (hullPair c₁ c₂).causality.le ⊤ x y ↔
    x.1 ≤ y.1 ∧ c₁ * (y.1 - x.1) ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ c₂ * (y.1 - x.1) := by
  refine (constPair_le_iff_of_convex (U := ⊤) convex_univ).trans ?_
  rw [mem_hullCone_union_zero]
  simp

/-- No time loop. -/
theorem hull_isCausal : ∀ ⦃x y : ℝ × ℝ⦄, (hullPair c₁ c₂).causality.le ⊤ x y → (hullPair c₁ c₂).causality.le ⊤ y x → x = y := fun x y h1 h2 ↦ by
  rw [hull_le_iff] at h1 h2
  have h3 : x.1 = y.1 := le_antisymm h1.1 h2.1
  have h4 := h1.2
  rw [h3, sub_self, mul_zero, mul_zero] at h4
  exact Prod.ext h3 (by linarith)

/-- **Each slice is a Cauchy surface for the hull.** -/
theorem hull_isCauchySurface_slice (hc : c₁ ≤ c₂) (a : ℝ) : (hullPair c₁ c₂).causality.IsCauchySurface {p : ℝ × ℝ | p.1 = a} := by
  set C := |c₁| + |c₂| + 1 with hC
  have hC0 : 0 < C := by positivity
  refine (normedSlabUniv ℝ).isCauchySurface_slice (lam := fun _ ↦ C) (.ofNormed ℝ) (slowGrowth_const one_pos) 0 (hullPair c₁ c₂) isOpen_univ ordConnected_univ
    continuousOn_const (fun _ _ ↦ hC0) ?_ (fun p ↦ ⟨((1, c₁) : ℝ × ℝ), show ((1, c₁) : ℝ × ℝ) ∈ hullCone c₁ c₂ from ⟨one_pos, by simp, by simpa using hc⟩⟩) (mem_univ a)
  rintro ⟨p, z⟩ hz
  refine (mem_speedCone_normedSlabUniv continuousOn_const (slowGrowth_const one_pos) 0 p z).2 ?_
  obtain ⟨h1, h2, h3⟩ : z ∈ hullCone c₁ c₂ := hz
  refine ⟨h1, ?_⟩
  rw [Real.norm_eq_abs, mul_one, abs_le]
  have e1 := mul_le_mul_of_nonneg_right (neg_abs_le c₁) h1.le
  have e2 := mul_le_mul_of_nonneg_right (le_abs_self c₂) h1.le
  have e3 := mul_nonneg (abs_nonneg c₁) h1.le
  have e4 := mul_nonneg (abs_nonneg c₂) h1.le
  constructor <;> nlinarith

/-- **The domain of the hull**: for `S ⊆ ℝ` closed, `D⁺ ∪ D⁻` of `{0} × S` is the set of the events whose feet are all in `S`. The inclusion `⊆` is obtained from a coupled
system: what the hull determines, this system does not determine elsewhere. -/
theorem hull_domain (hc : c₁ < c₂) (hS : IsClosed S) :
    (hullPair c₁ c₂).causality.futureDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ S} ∪ (hullPair c₁ c₂).causality.pastDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ S} =
      {p | feet c₁ c₂ p ⊆ S} := by
  have harc : (hullPair c₁ c₂).causality.CausallyArcConnected := ConePair.causality_causallyArcConnected _
  have hcau := hull_isCauchySurface_slice hc.le 0
  ext p
  constructor
  · intro hp
    by_contra hcon
    obtain ⟨x, hx, hxS⟩ := not_subset.1 hcon
    obtain ⟨w, hw, -, h1, h2⟩ := exists_solution_ne_zero (n := 1) (α := 1) (β := 1) hc.ne (Or.inl one_ne_zero) hS.isOpen_compl ⟨x, hx, hxS⟩
    have hcl : IsClosed {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ S} := (isClosed_eq continuous_fst continuous_const).inter (hS.preimage continuous_snd)
    have hdom := hull_dominates (n := 1) (α := 1) (β := 1) le_rfl hc.le (equation_linear le_rfl).isSolution_zero
    have h3 := hdom.eventuallyEq_of_mem_union harc hcl hw (fun y hy ↦ ?_) hp
    · exact h2 h3.self_of_nhds
    · obtain ⟨t, y⟩ := y
      obtain ⟨ht, hy⟩ := hy
      simp only at ht hy
      subst ht
      exact h1 (0, y) (by rw [feet_slice, disjoint_singleton_left]; exact fun h ↦ h hy)
  · intro hp
    change feet c₁ c₂ p ⊆ S at hp
    rcases le_total 0 p.1 with ht | ht
    · refine Or.inl ⟨trivial, fun I c b hI hb hcb ↦ ?_⟩
      have hJ : c b ∈ (hullPair c₁ c₂).causality.Jplus ⊤ {p : ℝ × ℝ | p.1 = 0} := by
        refine ⟨(0, p.2 - c₁ * p.1), rfl, ?_⟩
        rw [hcb, hull_le_iff]
        have := mul_le_mul_of_nonneg_right hc.le ht
        exact ⟨ht, by simp, by simp only [sub_zero]; linarith⟩
      obtain ⟨s, hs, hs0⟩ := hI.exists_mem_of_mem_Jplus hcau harc hull_isCausal ⟨b, hb.1, hJ⟩
      have hle := hI.1.le_of_le hs hb.1 (hb.2 hs)
      rw [hcb, hull_le_iff, show (c s).1 = 0 from hs0, sub_zero] at hle
      exact ⟨c s, ⟨s, hs, rfl⟩, hs0, hp (mem_uIcc.2 (Or.inr ⟨by linarith [hle.2.2], by linarith [hle.2.1]⟩))⟩
    · refine Or.inr (Causality.mem_pastDomain_iff.2 ⟨trivial, fun I c a hI ha hca ↦ ?_⟩)
      have hJ : c a ∈ (hullPair c₁ c₂).causality.Jminus ⊤ {p : ℝ × ℝ | p.1 = 0} := by
        refine ⟨(0, p.2 - c₁ * p.1), rfl, ?_⟩
        rw [hca, hull_le_iff]
        have := mul_le_mul_of_nonpos_right hc.le ht
        exact ⟨ht, by simp, by simp only [zero_sub]; linarith⟩
      obtain ⟨s, hs, hs0⟩ := hI.exists_mem_of_mem_Jminus hcau harc hull_isCausal ⟨a, ha.1, hJ⟩
      have hle := hI.1.le_of_le ha.1 hs (ha.2 hs)
      rw [hca, hull_le_iff, show (c s).1 = 0 from hs0, zero_sub] at hle
      exact ⟨c s, ⟨s, hs, rfl⟩, hs0, hp (mem_uIcc.2 (Or.inl ⟨by linarith [hle.2.1], by linarith [hle.2.2]⟩))⟩

/-- **With a coupling, what the initial condition on `S` determines is exactly the domain of the hull**, for every closed `S`. -/
theorem determined_iff_mem_domain (hn : 1 ≤ n) (hc : c₁ < c₂) (hab : α ≠ 0 ∨ β ≠ 0) (hS : IsClosed S) :
    (∀ w, (equation n c₁ c₂ α β).IsSolution w → (∀ x ∈ S, w (0, x) = 0) → w p = 0) ↔
      p ∈ (hullPair c₁ c₂).causality.futureDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ S} ∪ (hullPair c₁ c₂).causality.pastDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ S} := by
  rw [determined_iff_of_coupled hn hc hab hS, hull_domain hc hS]; rfl

/-- **Without coupling, this is so for an interval**: if `S` is closed and convex, the initial condition on `S` determines exactly the domain of the hull too. -/
theorem determined_iff_mem_domain_of_ordConnected (hn : 1 ≤ n) (hc : c₁ < c₂) (hS : IsClosed S) (hS' : S.OrdConnected) :
    (∀ w, (equation n c₁ c₂ α β).IsSolution w → (∀ x ∈ S, w (0, x) = 0) → w p = 0) ↔
      p ∈ (hullPair c₁ c₂).causality.futureDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ S} ∪ (hullPair c₁ c₂).causality.pastDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ S} := by
  by_cases hab : α ≠ 0 ∨ β ≠ 0
  · exact determined_iff_mem_domain hn hc hab hS
  push Not at hab
  obtain ⟨rfl, rfl⟩ := hab
  rw [determined_iff_of_uncoupled hn hS, hull_domain hc hS]
  exact ⟨fun h ↦ hS'.uIcc_subset h.1 h.2, fun h ↦ ⟨h left_mem_uIcc, h right_mem_uIcc⟩⟩

/-! ### Instances -/

/-- **An instance**: the speeds `-1` and `1`, `S = {-1, 1}` and the event `(1, 0)`. Without coupling the initial condition on `S` determines the solution there; with the coupling
`α = 1`, `β = -1`, for which `αβ < 0`, it does not; and `(1, 0)` is not in the domain of the hull. -/
theorem two_points_example :
    (∀ w, (equation 1 (-1) 1 0 0).IsSolution w → (∀ x ∈ ({-1, 1} : Set ℝ), w (0, x) = 0) → w (1, 0) = 0) ∧
    ¬ (∀ w, (equation 1 (-1) 1 1 (-1)).IsSolution w → (∀ x ∈ ({-1, 1} : Set ℝ), w (0, x) = 0) → w (1, 0) = 0) ∧
    ((1, 0) : ℝ × ℝ) ∉ (hullPair (-1) 1).causality.futureDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ ({-1, 1} : Set ℝ)} ∪
      (hullPair (-1) 1).causality.pastDomain ⊤ {p | p.1 = 0 ∧ p.2 ∈ ({-1, 1} : Set ℝ)} := by
  have hS : IsClosed ({-1, 1} : Set ℝ) := (toFinite _).isClosed
  have key : ¬ feet (-1) 1 ((1, 0) : ℝ × ℝ) ⊆ ({-1, 1} : Set ℝ) := by
    intro h
    have h0 : (0 : ℝ) ∈ feet (-1) 1 (1, 0) := (zero_mem_feet_iff (by norm_num) zero_le_one).2 ⟨by norm_num, by norm_num⟩
    have := h h0
    norm_num at this
  refine ⟨(determined_iff_of_uncoupled le_rfl hS).2 ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [determined_iff_of_coupled le_rfl (by norm_num) (Or.inl one_ne_zero) hS]; exact key
  · rw [hull_domain (by norm_num) hS]; exact key

/-- **An instance of the domination**: the speeds `-1` and `1`, for every `α` and `β`, `0` included. The cones of the hull satisfy the hypotheses of `dominates_iff`, and
dominate; the half-line of `(1, 0)` satisfies them and does not dominate. -/
theorem dominates_example (α β : ℝ) :
    ((∀ p z : ℝ × ℝ, z ∈ coneAt (hullPair (-1) 1).causal.carrier p → 0 < z.1) ∧
      (hullPair (-1) 1).causality.DominatesEquation (equation ⊤ (-1) 1 α β)) ∧
    (∀ p z : ℝ × ℝ, z ∈ coneAt (rayPair ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)).causal.carrier p → 0 < z.1) ∧
      ¬ (rayCausality ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)).Dominates (equation ⊤ (-1) 1 α β) fun _ ↦ 0 := by
  have ht : ∀ p z : ℝ × ℝ, z ∈ coneAt (rayPair ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)).causal.carrier p → 0 < z.1 :=
    fun _ _ hz ↦ (mem_rayCone_one_zero.1 hz).1
  refine ⟨⟨fun p z hz ↦ hz.1, fun w hw ↦ hull_dominates le_top (by norm_num) hw⟩, ht, fun h ↦ ?_⟩
  have h1 := ((dominates_iff_mem le_top (by norm_num) (equation_linear le_top).isSolution_zero ht).1 h 0).1
  have h2 := (mem_rayCone_one_zero.1 h1).2
  norm_num at h2

end Causal.CouplingHull
