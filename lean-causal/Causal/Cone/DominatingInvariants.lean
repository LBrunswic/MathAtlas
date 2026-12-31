import Causal.Cone.Count.Step
import Causal.Cone.Viability
import Causal.Dominating

/-!
# The maps which are constant along the causal curves of a closed cone field

Target `T-loc-transport-continuous` (`programme/roadmap.toml`), its part for any closed cone field. **No label is marked**: no label of `ETT.tex`.
Lecture notes: `lectures/ett/16-dominating.tex`, for the word « dominates » (`def:dominating`).

**A closed cone field with no full and no empty fibre dominates the equation « `u` is constant along the causal curves »**, on a manifold `M` of
class `C¹`. The curves need not be unique, and `u` need not be continuous.

* `Causality.invariants`, `Causality.continuousInvariants`: the equations « `u` is constant along `≤` » and « `u` is continuous and constant along
  `≤` »; `ConePair.mem_invariants_iff` is this with the causal curves.
* **`ConePair.dominatesEquation_invariants`**, `ConePair.dominatesEquation_continuousInvariants`: the domination.
* `ConePair.annihilated`: the equation « `u` is of class `C¹`, and `du` vanishes on the cones »; its solutions are constant along the causal curves
  (`ConePair.eq_of_le_of_mfderiv`, `ConePair.annihilated_subset`), and it is dominated (`ConePair.dominatesEquation_annihilated`).
* Tools: `IsLipCurve.exists_ne_near`, `StepChart.isClosed_coneLe_big`, `StepChart.exists_back`.

## The proof

Let `v` be a solution on a small `U ∋ p`, equal to `u` near each point which is before `p`. In a chart a linear form `l` increases along the causal
curves. From each `q` near `p` one goes back along a causal curve to the level `l = l(p) - s` (`StepChart.exists_back`: at a point where `l` is the
smallest one can still go back). The pairs `y ≤ q` in a compact ball of the chart form a closed set; so if `q` is near `p`, the point `y` of the level
is near the past of `p`, and `v = u` at `y`. As `v` and `u` are each constant along the curve, `v(q) = u(q)`. The future comes by time reversal.

## Hypothesis checklist

| | here |
|---|---|
| `M` Hausdorff, σ-compact, of finite dimension | ✓ asked for the domination: `ClosedConeField.exists_ne_coneLe` uses it |
| no full fibre, no empty fibre | ✓ asked at each point |
| the timelike cones | nothing is asked: any `P : ConePair E M` |
| `u` continuous | not used for the domination |

## SCOPE (disclosed)

* No fibre may be empty: where there is no curve, nothing is determined (`not_dominatesEquation_empty`, in the file of the examples).
* Nothing on the slowest dominating causality.
* The half-lines of a vector field `(1, f)` are in `Causal.TransportContinuous`, and the examples in `Causal.Model.TransportContinuous`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v w

/-! ### The equations « `u` is constant along the causal curves » -/

namespace Causality

variable {M : Type u} [TopologicalSpace M]

/-- **The maps which are constant along `≤`**: `u` on `U` with `u x = u y` when `x ≤_U y`. -/
def invariants (C : Causality M) (B : Type v) : Equation M B where
  Sol U := {u | ∀ x y : U, C.le U x y → u x = u y}
  restrict h _ hu x y hxy := hu _ _ (C.le_mono h hxy)
  glue := by
    intro U 𝒪 h𝒪 hcov u hu x y hxy
    have h1 := (C.glues U 𝒪 hcov U le_rfl x y).1 hxy
    have step : ∀ a b : M, (∃ O ∈ 𝒪, C.le (U ⊓ O) a b) → ∀ (ha : a ∈ U) (hb : b ∈ U), u ⟨a, ha⟩ = u ⟨b, hb⟩ := by
      rintro a b ⟨O, hO, hab⟩ ha hb
      exact hu O hO ⟨a, (C.le_mem_left hab).2⟩ ⟨b, (C.le_mem_right hab).2⟩ (C.le_mono inf_le_right hab)
    have key : ∀ y : M, Relation.TransGen (fun a b => ∃ O ∈ 𝒪, C.le (U ⊓ O) a b) x y → ∀ hy : y ∈ U, u x = u ⟨y, hy⟩ := by
      intro y h
      induction h with
      | single h => exact step _ _ h x.2
      | @tail b c _ h ih =>
        intro hc
        have hb : b ∈ U := by
          obtain ⟨O, -, h⟩ := h
          exact (C.le_mem_left h).1
        exact (ih hb).trans (step _ _ h hb hc)
    exact key y h1 y.2

/-- **The continuous maps which are constant along `≤`.** -/
def continuousInvariants (C : Causality M) (B : Type v) [TopologicalSpace B] : Equation M B where
  Sol U := {u | Continuous u ∧ u ∈ (C.invariants B).Sol U}
  restrict h _ hu := ⟨hu.1.comp (by fun_prop), (C.invariants B).restrict h hu.2⟩
  glue := by
    intro U 𝒪 h𝒪 hcov u hu
    refine ⟨continuous_iff_continuousAt.2 fun x => ?_, (C.invariants B).glue 𝒪 h𝒪 hcov u fun O hO => (hu O hO).2⟩
    obtain ⟨O, hO, hx⟩ := hcov x x.2
    have h1 : IsOpenEmbedding fun z : O => (⟨z, h𝒪 O hO z.2⟩ : U) := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (by fun_prop) (fun a b h => Subtype.ext (congrArg (fun z : U => z.1) h)) (O.isOpen.isOpenMap_inclusion (h𝒪 O hO))
    exact (h1.continuousAt_iff (f := fun z : O => (⟨z, h𝒪 O hO z.2⟩ : U)) (x := ⟨x, hx⟩)).1 (hu O hO).1.continuousAt

theorem mem_invariants {C : Causality M} {B : Type v} {U : Opens M} {u : U → B} :
    u ∈ (C.invariants B).Sol U ↔ ∀ x y : U, C.le U x y → u x = u y := Iff.rfl

theorem mem_continuousInvariants {C : Causality M} {B : Type v} [TopologicalSpace B] {U : Opens M} {u : U → B} :
    u ∈ (C.continuousInvariants B).Sol U ↔ Continuous u ∧ ∀ x y : U, C.le U x y → u x = u y := Iff.rfl

theorem DominatesEquation.of_sol_subset {C : Causality M} {B : Type v} {E E' : Equation M B} (h : ∀ U, E'.Sol U ⊆ E.Sol U)
    (hE : C.DominatesEquation E) : C.DominatesEquation E' := fun u hu => (hE u (h ⊤ hu)).of_sol_subset h

end Causality

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {B : Type w}

/-- For a cone pair, the solutions of `invariants` are the maps which are constant along each causal curve. -/
theorem ConePair.mem_invariants_iff {P : ConePair E M} {U : Opens M} {u : U → B} : u ∈ (P.causality.invariants B).Sol U ↔
    ∀ (γ : ℝ → M) (a b : ℝ) (h : IsLipCurve P.causal.withZero (U : Set M) γ a b), ∀ s (hs : s ∈ Icc a b), ∀ t (ht : t ∈ Icc a b),
      u ⟨γ s, h.mem s hs⟩ = u ⟨γ t, h.mem t ht⟩ := by
  constructor
  · intro hu γ a b h
    have key : ∀ s (hs : s ∈ Icc a b), ∀ t (ht : t ∈ Icc a b), s ≤ t → u ⟨γ s, h.mem s hs⟩ = u ⟨γ t, h.mem t ht⟩ := fun s hs t ht hst =>
      hu _ _ ⟨γ, s, t, h.subarc hs.1 hst ht.2 fun r hr => h.mem r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩, rfl, rfl⟩
    intro s hs t ht
    rcases le_total s t with hst | hst
    exacts [key s hs t ht hst, (key t ht s hs hst).symm]
  · rintro hu ⟨x, hx⟩ ⟨y, hy⟩ ⟨γ, a, b, h, rfl, rfl⟩
    exact hu γ a b h a ⟨le_rfl, h.le⟩ b ⟨h.le, le_rfl⟩

/-! ### Going back along a causal curve, to a given level -/

/-- A small chart ball centred at `p`, with a form which increases along the cones. -/
theorem ClosedConeField.exists_stepChart_nhds [FiniteDimensional ℝ E] (C : ClosedConeField E M) {p : M}
    (hreg : IsRegularCone (coneAt C.carrier p)) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ σ : StepChart E M, σ.y = p ∧ σ.Bounds C univ ∧ σ.big ⊆ N := by
  set e := chartAt E p with he
  have hp : p ∈ e.source := mem_chart_source E p
  have hq₀ : e p ∈ e.target := e.map_source hp
  obtain ⟨l, hl⟩ : IsRegularCone (C.inChart p (e p)) := by
    obtain ⟨l', hl'⟩ : IsRegularCone (coneAt C.carrier (e.symm (e p))) := by rwa [e.left_inv hp]
    exact ⟨l'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p)), fun v hv => hl' _ hv⟩
  obtain ⟨δ, hδ, hev⟩ := C.exists_norm_le_form hq₀ hl
  have hN' : e.symm ⁻¹' N ∈ 𝓝 (e p) := (e.continuousAt_symm hq₀).preimage_mem_nhds (by rwa [e.left_inv hp])
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hev (inter_mem (e.open_target.mem_nhds hq₀) hN'))
  have h2 : 2 * (ε / 2) = ε := by ring
  refine ⟨⟨p, l, δ, ε / 2, hδ, half_pos hε, fun q hq => (hball (by rwa [h2] at hq)).2.1⟩, rfl, fun x hx w hw => ?_, fun x hx => ?_⟩
  · have h3 : e x ∈ Metric.closedBall (e p) (2 * (ε / 2)) := hx.2.2
    rw [h2] at h3
    exact (hball h3).1 w hw
  · have h3 : e x ∈ Metric.closedBall (e p) (2 * (ε / 2)) := hx.2
    rw [h2] at h3
    have := (hball h3).2.2
    rwa [mem_preimage, e.left_inv hx.1] at this

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A curve whose first point is not the last one has a last piece, in any neighbourhood of the end, whose ends are not equal. -/
theorem IsLipCurve.exists_ne_near [T2Space M] {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U W : Set M} {γ : ℝ → M} {a b : ℝ}
    (h : IsLipCurve S U γ a b) (hne : γ a ≠ γ b) (hW : W ∈ 𝓝 (γ b)) : ∃ z, ConeLe S W z (γ b) ∧ z ≠ γ b := by
  set T : Set ℝ := {t | t ∈ Icc a b ∧ γ t ≠ γ b} with hT
  have haT : a ∈ T := ⟨⟨le_rfl, h.le⟩, hne⟩
  have hTb : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  set τ := sSup T with hτ
  have hτ1 : a ≤ τ := le_csSup hTb haT
  have hτ2 : τ ≤ b := csSup_le ⟨a, haT⟩ fun t ht => ht.1.2
  have hτI : τ ∈ Icc a b := ⟨hτ1, hτ2⟩
  have hafter : ∀ t ∈ Icc a b, τ < t → γ t = γ b := fun t ht hlt => by
    by_contra hc
    exact absurd (le_csSup hTb ⟨ht, hc⟩) (not_le.2 hlt)
  have hτb : γ τ = γ b := by
    rcases hτ2.eq_or_lt with h1 | h1
    · rw [h1]
    · have h2 : Tendsto γ (𝓝[Ioc τ b] τ) (𝓝 (γ τ)) := (h.continuousOn τ hτI).mono fun t ht => ⟨hτ1.trans ht.1.le, ht.2⟩
      haveI : (𝓝[Ioc τ b] τ).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT h1]; infer_instance
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hafter t ⟨hτ1.trans ht.1.le, ht.2⟩ ht.1).symm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h.continuousOn τ hτI (by rw [hτb]; exact hW))
  obtain ⟨t, ht, htτ⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (show τ - ε < sSup T by linarith)
  have htτ' : t ≤ τ := le_csSup hTb ht
  refine ⟨γ t, ⟨γ, t, b, h.subarc ht.1.1 ht.1.2 le_rfl fun s hs => ?_, rfl, rfl⟩, ht.2⟩
  have hsI : s ∈ Icc a b := ⟨ht.1.1.trans hs.1, hs.2⟩
  rcases le_or_gt s τ with h1 | h1
  · refine hball ⟨?_, hsI⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1]
  · rw [hafter s hsI h1]
    exact mem_of_mem_nhds hW

namespace StepChart

variable {σ : StepChart E M} {C : ClosedConeField E M}

/-- Along a causal curve in the ball, the form controls the displacement. -/
theorem norm_le_of_coneLe (hσ : σ.Bounds C univ) {x y : M} (h : ConeLe C.withZero σ.big x y) :
    σ.δ * ‖σ.coord y - σ.coord x‖ ≤ σ.p (σ.coord y) - σ.p (σ.coord x) := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  rw [← map_sub]
  exact hγ.norm_sub_le_form σ.δ_pos.le (fun t ht => (hγ.mem t ht).1) (fun t ht => hσ _ ⟨trivial, hγ.mem t ht⟩) ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le

/-- A causal curve of the closed ball which ends near the centre, and does not start much lower, stays in the open ball. -/
theorem coneLe_ball (hσ : σ.Bounds C univ) {x q : M} (h : ConeLe C.withZero σ.big x q) (hq : q ∈ σ.ball σ.r)
    (hx : σ.p (σ.coord q) - σ.p (σ.coord x) < σ.δ * σ.r) : ConeLe C.withZero (σ.ball (2 * σ.r)) x q := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  refine ⟨γ, a, b, hγ.subarc le_rfl hγ.le le_rfl fun t ht => ⟨(hγ.mem t ht).1, ?_⟩, rfl, rfl⟩
  have h1 := norm_le_of_coneLe hσ ⟨γ, a, t, hγ.subarc le_rfl ht.1 ht.2 fun s hs => hγ.mem s ⟨hs.1, hs.2.trans ht.2⟩, rfl, rfl⟩
  have h2 := norm_le_of_coneLe hσ ⟨γ, t, b, hγ.subarc ht.1 ht.2 le_rfl fun s hs => hγ.mem s ⟨ht.1.trans hs.1, hs.2⟩, rfl, rfl⟩
  have h3 := mul_nonneg σ.δ_pos.le (norm_nonneg (σ.coord (γ t) - σ.coord (γ a)))
  have h4 : ‖σ.coord (γ b) - σ.coord (γ t)‖ < σ.r := lt_of_mul_lt_mul_left (by linarith) σ.δ_pos.le
  have h5 : dist (σ.coord (γ b)) (σ.coord σ.y) < σ.r := hq.2
  rw [← dist_eq_norm, dist_comm] at h4
  rw [Metric.mem_ball]
  linarith [dist_triangle (σ.coord (γ t)) (σ.coord (γ b)) (σ.coord σ.y)]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The pairs joined by a causal curve in the closed ball form a closed set. -/
theorem isClosed_coneLe_big (hσ : σ.Bounds C univ) : IsClosed {z : M × M | ConeLe C.withZero σ.big z.1 z.2} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have h := StepChart.coneLe_of_mem_closure (σ := σ) (C := C) (D := fun _ => C) (fun _ _ _ => Subset.rfl) (iInter_subset _ 0) (K := σ.big)
    σ.isCompact_big (fun _ x hx => hσ x ⟨trivial, hx.2⟩) (a := z.1) (b := z.2) fun _ => by rwa [inter_self]
  rwa [inter_self] at h

omit [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ E] [T2Space M] in
theorem continuousOn_form (σ : StepChart E M) : ContinuousOn (fun x => σ.p (σ.coord x)) σ.big := fun _ hx =>
  (σ.p.continuous.continuousAt.comp (σ.continuousAt_coord hx)).continuousWithinAt

variable [SigmaCompactSpace M]

/-- **From a point near the centre one goes back, along a causal curve, to any level which is not much lower.** -/
theorem exists_back (hσ : σ.Bounds C univ) (hreg : ∀ x, IsRegularCone (coneAt C.carrier x)) (hne : ∀ x, (coneAt C.carrier x).Nonempty)
    {q : M} (hq : q ∈ σ.ball σ.r) {m : ℝ} (hm : m ≤ σ.p (σ.coord q)) (hm' : σ.p (σ.coord q) - m < σ.δ * σ.r) :
    ∃ y, ConeLe C.withZero σ.big y q ∧ σ.p (σ.coord y) = m := by
  have hqb : q ∈ σ.big := σ.ball_subset_big ⟨hq.1, Metric.ball_subset_ball (by linarith [σ.r_pos]) hq.2⟩
  have hbig := σ.isCompact_big
  set A : Set M := (σ.big ∩ (fun x => σ.p (σ.coord x)) ⁻¹' Ici m) ∩ (fun y => (y, q)) ⁻¹' {z : M × M | ConeLe C.withZero σ.big z.1 z.2} with hA
  have hAc : IsCompact A := (hbig.of_isClosed_subset (σ.continuousOn_form.preimage_isClosed_of_isClosed hbig.isClosed isClosed_Ici)
    inter_subset_left).inter_right ((isClosed_coneLe_big hσ).preimage (by fun_prop))
  obtain ⟨y, hy, hmin⟩ := hAc.exists_isMinOn ⟨q, ⟨hqb, hm⟩, .refl hqb⟩ (σ.continuousOn_form.mono fun x hx => hx.1.1)
  have hyq : ConeLe C.withZero σ.big y q := hy.2
  refine ⟨y, hyq, ?_⟩
  by_contra hcon
  have hlt : m < σ.p (σ.coord y) := lt_of_le_of_ne hy.1.2 (Ne.symm hcon)
  have hyb : y ∈ σ.ball (2 * σ.r) := (coneLe_ball hσ hyq hq (by linarith)).mem_left
  have hW : σ.ball (2 * σ.r) ∩ {x | m < σ.p (σ.coord x)} ∈ 𝓝 y := inter_mem ((σ.isOpen_ball _).mem_nhds hyb)
    ((σ.p.continuous.continuousAt.comp (σ.continuousAt_coord hy.1.1)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt))
  obtain ⟨z₀, ⟨γ, a, b, hγ, rfl, rfl⟩, hz₀⟩ := C.exists_ne_coneLe_left hreg hne y
  obtain ⟨z, hz, hzy⟩ := hγ.exists_ne_near hz₀ hW
  have hz' : ConeLe C.withZero σ.big z (γ b) := hz.mono Subset.rfl fun x hx => σ.ball_subset_big hx.1
  have h1 : σ.p (σ.coord (γ b)) ≤ σ.p (σ.coord z) := hmin ⟨⟨hz'.mem_left, le_of_lt (show m < σ.p (σ.coord z) from hz.mem_left.2)⟩, hz'.trans hyq⟩
  have h2 := norm_le_of_coneLe hσ hz'
  have h3 : ‖σ.coord (γ b) - σ.coord z‖ ≤ 0 := nonpos_of_mul_nonpos_right (h2.trans (by linarith)) σ.δ_pos
  exact hzy ((chartAt E σ.y).injOn hz'.mem_left.1 hz'.mem_right.1 (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm)

end StepChart

/-! ### The domination -/

namespace ConePair

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {P : ConePair E M}

/-- **The maps which are constant along the causal curves are determined by the past.** -/
theorem determinedByPast_invariants (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty)
    {u : M → B} (hu : (P.causality.invariants B).IsSolution u) : P.causality.DeterminedByPast (P.causality.invariants B) u := by
  intro p N hN
  obtain ⟨σ, rfl, hσ, hσN⟩ := P.causal.exists_stepChart_nhds (hreg p) hN
  have hr := σ.r_pos
  have hδr : 0 < σ.δ * σ.r := mul_pos σ.δ_pos hr
  have hc : σ.y ∈ (chartAt E σ.y).source := mem_chart_source E σ.y
  have hpr : σ.y ∈ σ.ball σ.r := ⟨hc, Metric.mem_ball_self hr⟩
  have hpU : σ.y ∈ σ.ball (2 * σ.r) := ⟨hc, Metric.mem_ball_self (by linarith)⟩
  set U : Opens M := ⟨σ.ball (2 * σ.r), σ.isOpen_ball _⟩ with hU
  refine ⟨U, hpU, σ.ball_subset_big.trans hσN, fun v hv h => ?_⟩
  set l : M → ℝ := fun x => σ.p (σ.coord x) with hl
  set m : ℝ := l σ.y - σ.δ * σ.r / 2 with hm
  -- the good points, and the bad points of the level `m`
  set G : Set M := {y | ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z} with hG
  have hGo : IsOpen G := isOpen_setOf_eventually_nhds
  have hbig := σ.isCompact_big
  set Y : Set M := (σ.big ∩ l ⁻¹' {m}) ∩ Gᶜ with hY
  have hYc : IsCompact Y := (hbig.of_isClosed_subset (σ.continuousOn_form.preimage_isClosed_of_isClosed hbig.isClosed isClosed_singleton)
    inter_subset_left).inter_right hGo.isClosed_compl
  set T : Set M := Prod.snd '' ((Y ×ˢ σ.big) ∩ {z : M × M | ConeLe P.causal.withZero σ.big z.1 z.2}) with hT
  have hTc : IsClosed T := (((hYc.prod hbig).inter_right (StepChart.isClosed_coneLe_big hσ)).image continuous_snd).isClosed
  have hpT : σ.y ∉ T := by
    rintro ⟨⟨y, q⟩, ⟨⟨hy, -⟩, hyq⟩, rfl⟩
    have h1 : l y = m := hy.1.2
    refine hy.2 (h y (StepChart.coneLe_ball hσ hyq hpr (show l σ.y - l y < _ by rw [h1, hm]; linarith)) fun h2 => ?_)
    rw [h2, hm] at h1
    linarith
  have hlc : ContinuousAt l σ.y := σ.p.continuous.continuousAt.comp ((chartAt E σ.y).continuousAt hc)
  filter_upwards [hTc.isOpen_compl.mem_nhds hpT, (σ.isOpen_ball _).mem_nhds hpr,
    hlc.preimage_mem_nhds (Ioo_mem_nhds (show m < l σ.y by linarith) (show l σ.y < m + σ.δ * σ.r by linarith))] with q hq1 hq2 hq3 hqU
  obtain ⟨y, hyq, hym⟩ := StepChart.exists_back hσ hreg hne hq2 (m := m) (le_of_lt hq3.1) (by linarith [hq3.2])
  have hyq' : P.causality.le U y q := StepChart.coneLe_ball hσ hyq hq2 (by rw [hym]; linarith [hq3.2])
  have hyU : y ∈ U := P.causality.le_mem_left hyq'
  have hyG : y ∈ G := by
    by_contra hc
    exact hq1 ⟨(y, q), ⟨⟨⟨⟨hyq.mem_left, hym⟩, hc⟩, hyq.mem_right⟩, hyq⟩, rfl⟩
  have h1 : v ⟨y, hyU⟩ = v ⟨q, hqU⟩ := hv ⟨y, hyU⟩ ⟨q, hqU⟩ hyq'
  have h2 : u y = u q := hu ⟨y, trivial⟩ ⟨q, trivial⟩ (P.causality.le_mono le_top hyq')
  rw [← h1, hyG.self_of_nhds hyU, h2]

/-- **Domination by a closed cone field**: if no fibre is full and none is empty, the maps which are constant along the causal curves are determined
by the past and by the future. The curves need not be unique, and the maps need not be continuous. -/
theorem dominatesEquation_invariants (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) :
    P.causality.DominatesEquation (P.causality.invariants B) := by
  intro u hu
  refine ⟨determinedByPast_invariants hreg hne hu, ?_⟩
  have hsub : ∀ U, (P.causality.invariants B).Sol U ⊆ (P.reverse.causality.invariants B).Sol U := fun U v hv x y hxy => by
    rw [ConePair.reverse_causality] at hxy
    exact (hv y x hxy).symm
  have h1 : P.reverse.causality.DeterminedByPast (P.causality.invariants B) u := by
    refine Causality.DeterminedByPast.of_sol_subset hsub (determinedByPast_invariants (P := P.reverse) (fun x => ?_) (fun x => ?_) (hsub ⊤ hu))
    · obtain ⟨l, hl⟩ := hreg x
      exact ⟨-l, fun v hv => by simpa using hl (-v) hv⟩
    · obtain ⟨v, hv⟩ := hne x
      refine ⟨-v, ?_⟩
      change - -v ∈ coneAt P.causal.carrier x
      rwa [neg_neg]
  rwa [ConePair.reverse_causality] at h1

/-- **The same for the continuous maps.** -/
theorem dominatesEquation_continuousInvariants [TopologicalSpace B] (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) : P.causality.DominatesEquation (P.causality.continuousInvariants B) :=
  (dominatesEquation_invariants hreg hne).of_sol_subset fun _ _ hu => hu.2

/-! ### The maps of class `C¹` whose differential vanishes on the cones -/

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- **A map of class `C¹` whose differential vanishes on the cones is constant along the causal curves**, on every open set. -/
theorem eq_of_le_of_mfderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Opens M} {u : M → G}
    (hu : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) 1 u p)
    (h0 : ∀ p ∈ U, ∀ v ∈ coneAt P.causal.carrier p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) u p v = 0) {x y : M} (hxy : P.causality.le U x y) :
    u x = u y := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hxy
  have hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt (fun t => u (γ t)) 0 t := by
    filter_upwards [hγ.vel_mem] with t h ht
    obtain ⟨h1, h2⟩ := h ht
    have hU := hγ.mem t (Ioo_subset_Icc_self ht)
    have h3 := (hu _ hU).mdifferentiableAt one_ne_zero
    have h4 := (mdifferentiableAt_iff_differentiableAt.1 (h3.comp t h1)).hasDerivAt
    have h5 : deriv (u ∘ γ) t = 0 := by
      have h6 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, G) (u ∘ γ) t (1 : ℝ) = 0 := by
        rw [mfderiv_comp t h3 h1]
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) u (γ t) (vel E γ t).2 = 0
        rcases h2 with h2 | h2
        · exact h0 _ hU _ h2
        · exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) u (γ t) : E →L[ℝ] G) h2).trans (map_zero _)
      rw [mfderiv_eq_fderiv] at h6
      exact h6
    rw [h5] at h4
    exact h4
  -- each linear form of `u ∘ γ` is monotone, and so is its opposite
  have key : ∀ g : G →L[ℝ] ℝ, g (u (γ a)) ≤ g (u (γ b)) := fun g => by
    refine monotoneOn_of_ae_deriv_nonneg (f := fun t => g (u (γ t))) (fun t ht => ?_) ?_ ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
    · exact (hγ.lip t ht).comp_vec (f := fun x => g (u x))
        ((contMDiffAt_iff_contDiffAt.2 g.contDiff.contDiffAt).comp _ (hu _ (hγ.mem t ht)))
    · filter_upwards [hd] with t h ht
      have h1 : HasDerivAt (fun t => g (u (γ t))) (g 0) t := g.hasFDerivAt.comp_hasDerivAt t (h ht)
      rw [h1.deriv, map_zero]
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (u (γ a) - u (γ b))
  have h1 := key g
  rw [map_sub] at hg
  have h2 : g (u (γ a)) - g (u (γ b)) = ‖u (γ a) - u (γ b)‖ := hg
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

variable (P) in
omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- **The equation « `u` is of class `C¹`, and its differential vanishes on the closed cones ».** -/
def annihilated (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : Equation M G :=
  localEquation (fun u p => ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) 1 u p ∧ ∀ v ∈ coneAt P.causal.carrier p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) u p v = 0)
    fun f g p h hf => ⟨hf.1.congr_of_eventuallyEq h.symm, fun v hv => by
      have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g p v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) f p v :=
        congrArg (fun L : E →L[ℝ] G => L v) h.symm.mfderiv_eq
      rw [h1]; exact hf.2 v hv⟩

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem mem_annihilated_iff {U : Opens M} {u : M → G} : (fun x : U => u x) ∈ (P.annihilated G).Sol U ↔
    ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) 1 u p ∧ ∀ v ∈ coneAt P.causal.carrier p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) u p v = 0 :=
  mem_localEquation_iff

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Its solutions are continuous, and constant along the causal curves. -/
theorem annihilated_subset (U : Opens M) : (P.annihilated G).Sol U ⊆ (P.causality.continuousInvariants G).Sol U := by
  intro u hu
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x y hxy => ?_⟩
  · have h1 : ContinuousAt (fun z : U => zeroExt U u z) x := (hu x x.2).1.continuousAt.comp (f := fun z : U => (z : M)) (by fun_prop)
    exact h1.congr (Eventually.of_forall fun z => zeroExt_of_mem z.2)
  · have h1 := eq_of_le_of_mfderiv (fun p hp => (hu p hp).1) (fun p hp => (hu p hp).2) hxy
    rwa [zeroExt_of_mem x.2, zeroExt_of_mem y.2] at h1

/-- **The equation « `du = 0` on the cones », for the maps of class `C¹`, is dominated by the cones.** -/
theorem dominatesEquation_annihilated (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) : P.causality.DominatesEquation (P.annihilated G) :=
  (dominatesEquation_continuousInvariants hreg hne).of_sol_subset annihilated_subset

end

end ConePair

end Causal
