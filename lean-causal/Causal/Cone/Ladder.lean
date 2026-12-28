import Causal.Cone.Hyperbolic
import Causal.Cone.Pullback
import Causal.Cone.Timelike
import Causal.StronglyCausalOpen
import Causal.Ladder.Rules

/-!
# Which properties of the causality ladder a cone pair has

Target `T-cone-ladder-table` (DEC-343; the layer of cone field causality). No label of ETT is certified. The 23 nodes of
the causality sort of `programme/ladder.toml`, for the causality of a cone pair `P` on a `C¹` manifold:

| condition on the cones | nodes that hold | theorem |
|---|---|---|
| none | absolutely minimal, causally arc-connected; T1 and second countable: curves extend | `ConePair.ladder_always` |
| an open cone at every point | chronal neighbours, a chronal neighbour at every point, tarentin, strongly tarentin in the future | `ConePair.ladder_of_nonempty` |
| no full cone (finite dimension) | locally strongly causal | `ConePair.locallyStronglyCausal` |

**The 15 others fail even for matching cones without full cone** (`Causal.Model.ConeFieldLadder`): push-up, push-up
locally, causally plain, the four forms of causal openness, no null cut (`bubblePair_separates`); causal, strongly causal in both
forms, globally hyperbolic, causally compact, time function (`turningPair_separates`); future one-connected
(`offOriginPair_not_futureOneConnected`).

**Matching cones** (`ConePair.IsMatched`): at each point the open cone is not empty and causal + timelike is timelike. Then
`P = ofOpen P.timelike`, the closed cones are the hull of the open ones (`IsMatched.eq_ofOpen`), and the open field is the interior
of the closed one in `T M` (`IsMatched.interior_causal`). Matching asks more than these two facts, because it is asked in each
fibre: an open field that is narrow for `x ≤ 0` and wide for `x > 0`, with its hull, has both (by hand), and does not match
at `x = 0`, where the hull is wide. So matching cones do not jump.

Two groups of the 15 come together, under a condition which is no longer pointwise:

* `ladder_of_isHyperbolic`: hyperbolic (Bernard–Suhr), with an open cone at every point, T2, second countable: causal, globally
  hyperbolic, causally compact, strongly causal in both forms, time function;
* `ladder_of_pushUp`: push-up and an open cone at every point: push-up locally, causally plain, causally open in every form.

## Hypothesis checklist

| | here |
|---|---|
| finite dimension | only in `locallyStronglyCausal`, and through hyperbolicity |
| no full cone | needed for local strong causality: `fullPair_not_locallyStronglyCausal` |
| open cones nowhere empty | needed for its four nodes: `horizontalPair_separates` |

## SCOPE (disclosed)

* No condition on the cones is given that implies push-up, no null cut or future one-connectedness. For the light cones of a locally
  Lipschitz metric push-up is a theorem of `lean-lorentz`; it is not stated for cone fields.
* `ofOpen Ω` with `Ω` nowhere empty need not match (the jump above); the counterexamples here match, so they serve for it too.
* Each failure is a counterexample, not a statement about every cone pair: Minkowski's cones have all 23 properties.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace ConePair

/-! ## 1. Matching cones -/

/-- **The cones match at `x`**: the open cone is not empty, and a causal vector plus a timelike one is timelike. So
the closed cone is in the closure of the open one, in the fibre at `x`. -/
def MatchAt (P : ConePair E M) (x : M) : Prop :=
  (coneAt P.timelike.carrier x).Nonempty ∧
    ∀ v ∈ coneAt P.causal.carrier x, ∀ w ∈ coneAt P.timelike.carrier x, v + w ∈ coneAt P.timelike.carrier x

/-- **Matching cones**, at every point. -/
def IsMatched (P : ConePair E M) : Prop := ∀ x, P.MatchAt x

variable {P : ConePair E M}

theorem IsMatched.nonempty (h : P.IsMatched) (x : M) : (coneAt P.timelike.carrier x).Nonempty := (h x).1

private theorem tendsto_add_smul (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    Tendsto (fun s : ℝ ↦ (⟨x, v + s • w⟩ : TangentBundle 𝓘(ℝ, E) M)) (𝓝 0) (𝓝 ⟨x, v⟩) := by
  have hc : Continuous fun s : ℝ ↦ (⟨x, v + s • w⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) x).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  simpa using hc.tendsto 0

/-- The causal vectors are limits of timelike ones. -/
theorem IsMatched.causal_subset_closure (h : P.IsMatched) : P.causal.carrier ⊆ closure P.timelike.carrier := by
  rintro ⟨x, v⟩ hv
  obtain ⟨w, hw⟩ := (h x).1
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) ((tendsto_add_smul x v w).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (h x).2 v hv _ ((P.timelike.isCone x).smul hs hw)

/-- **A pair of matching cones is the pair of its open field and of the hull of it.** -/
theorem IsMatched.eq_ofOpen (h : P.IsMatched) : P = ofOpen P.timelike := by
  refine ConePair.ext rfl (ClosedConeField.ext (Subset.antisymm (fun p hp D hD ↦ ?_)
    (ClosedConeField.hull_subset P.subset)))
  have h1 : p ∈ D.carrier ∪ zeroVec E M :=
    closure_minimal (hD.trans subset_union_left) D.isClosed (h.causal_subset_closure hp)
  rcases h1 with h1 | h1
  · exact h1
  · -- a zero vector of the closed cone: the cone is full, and so is the open one
    obtain ⟨x, v⟩ := p
    obtain rfl : v = 0 := h1
    have hfull : coneAt P.causal.carrier x = univ := (P.causal.full_or_regular x).resolve_right fun hr ↦
      hr.zero_notMem hp
    obtain ⟨w, hw⟩ := (h x).1
    have h2 := (h x).2 (-w) (hfull ▸ mem_univ _) w hw
    rw [neg_add_cancel] at h2
    exact hD h2

/-- **For matching cones the open field is the interior of the closed one**, in `T M`: the cones are continuous in
this sense. -/
theorem IsMatched.interior_causal (h : P.IsMatched) : interior P.causal.carrier = P.timelike.carrier := by
  refine Subset.antisymm ?_ (interior_maximal P.subset P.timelike.isOpen)
  rintro ⟨x, v⟩ hv
  obtain ⟨w, hw⟩ := (h x).1
  have h1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), (⟨x, v + s • w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ interior P.causal.carrier :=
    ((tendsto_add_smul x v w).mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds hv)
  obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h1' : v + s • w ∈ coneAt P.causal.carrier x := interior_subset (s := P.causal.carrier) hs
  have h2 := (h x).2 _ h1' _ ((P.timelike.isCone x).smul (neg_pos.2 hs0) hw)
  rwa [neg_smul, add_neg_cancel_right] at h2

section Pullback

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type w} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] {φ : N → M}

/-- Matching is pointwise, and passes to a pullback along a local diffeomorphism. -/
theorem MatchAt.pullbackLocal (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) {x : N} (h : P.MatchAt (φ x)) :
    (P.pullbackLocal hφ).MatchAt x := by
  constructor
  · obtain ⟨w, hw⟩ := h.1
    refine ⟨(hφ.mfderivToContinuousLinearEquiv one_ne_zero x).symm w, ?_⟩
    change (⟨φ x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ x ((hφ.mfderivToContinuousLinearEquiv one_ne_zero x).symm w)⟩ :
      TangentBundle 𝓘(ℝ, E) M) ∈ P.timelike.carrier
    rw [← hφ.mfderivToContinuousLinearEquiv_coe one_ne_zero x]
    have e1 : ((hφ.mfderivToContinuousLinearEquiv one_ne_zero x : _ ≃L[ℝ] _) : _ →L[ℝ] _)
        ((hφ.mfderivToContinuousLinearEquiv one_ne_zero x).symm w) = w :=
      (hφ.mfderivToContinuousLinearEquiv one_ne_zero x).apply_symm_apply w
    rw [e1]
    exact hw
  · intro v hv w hw
    have := h.2 _ hv _ hw
    rw [← map_add] at this
    exact this

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
/-- A regular cone pulls back to a regular one. -/
theorem isRegularCone_preimage {S : Set (TangentBundle 𝓘(ℝ, E) M)} {x : N} (h : IsRegularCone (coneAt S (φ x))) :
    IsRegularCone (coneAt (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ ⁻¹' S) x) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ x), fun v hv ↦ hp _ hv⟩

end Pullback

/-- Matching on an open submanifold. -/
theorem MatchAt.onOpen {W : Opens M} {x : W} (h : P.MatchAt (x : M)) : (P.onOpen W).MatchAt x :=
  MatchAt.pullbackLocal (isLocalDiffeomorph_subtype_val W) h

theorem onOpen_isRegularCone {W : Opens M} {x : W} (h : IsRegularCone (coneAt P.causal.carrier (x : M))) :
    IsRegularCone (coneAt (P.onOpen W).causal.carrier x) := isRegularCone_preimage h

/-! ## 2. What holds -/

variable (P) in
/-- **For every cone pair**: absolutely minimal, on every open set, and causally arc-connected; and on a T1, second
countable manifold every causal curve extends. -/
theorem ladder_always : P.causality.AbsolutelyMinimal ∧ (∀ W, P.causality.AbsolutelyMinimalOn W) ∧
    P.causality.CausallyArcConnected ∧ ([T1Space M] → [SecondCountableTopology M] → P.causality.CurvesExtend) :=
  ⟨P.causality.absolutelyMinimal, P.causality.absolutelyMinimalOn, P.causality_causallyArcConnected,
    Causality.curvesExtend_of_t1_secondCountable P.causality⟩

/-- Chronal neighbours in every open set, when the open cones are nowhere empty. -/
theorem chronalNeighbours (h : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : P.causality.ChronalNeighbours := by
  constructor
  · intro V v hv
    obtain ⟨a, -, -, -, h1, -⟩ := exists_lt_lt (h v) hv univ_mem
    exact ⟨a, P.causality.lt_mem_left h1, h1⟩
  · intro V v hv
    obtain ⟨-, -, b, -, -, h1⟩ := exists_lt_lt (h v) hv univ_mem
    exact ⟨b, P.causality.lt_mem_right h1, h1⟩

/-- **With an open cone at every point**: chronal neighbours, a chronal neighbour at every point, tarentin, strongly
tarentin in the future. Full cones are allowed. -/
theorem ladder_of_nonempty (h : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.ChronalNeighbours ∧ P.causality.HasChronalNeighbourEverywhere ∧ P.causality.Tarentin ∧
      P.causality.StronglyTarentinFuture := by
  have hN := chronalNeighbours h
  exact ⟨hN, by causal_ladder, by causal_ladder, by causal_ladder⟩

/-- **Without full cone the causality is locally strongly causal**, in finite dimension. Empty cones are allowed. In a
chart, `δ ‖w‖ ≤ p w` on the cones near `x₀`; so a causal curve between two near points stays near them. -/
theorem locallyStronglyCausal [FiniteDimensional ℝ E] (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) :
    P.causality.LocallyStronglyCausal := by
  intro x₀
  set e := chartAt E x₀ with he
  set q₀ := e x₀ with hq₀'
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  have hq₀ : q₀ ∈ e.target := e.map_source hx₀
  obtain ⟨p, hp⟩ : IsRegularCone (P.causal.inChart x₀ q₀) := by
    obtain ⟨p', hp'⟩ : IsRegularCone (coneAt P.causal.carrier (e.symm q₀)) := by
      rw [e.left_inv hx₀]; exact hreg x₀
    exact ⟨p'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q₀), fun v hv ↦ hp' _ hv⟩
  obtain ⟨δ, hδ, hev⟩ := P.causal.exists_norm_le_form hq₀ hp
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hev
  set V : Opens M := ⟨e.source ∩ e ⁻¹' Metric.ball q₀ R, e.isOpen_inter_preimage Metric.isOpen_ball⟩ with hV
  have hcurve : ∀ x y, P.causality.le V x y → δ * ‖e y - e x‖ ≤ p (e y - e x) := by
    rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
    exact hγ.norm_sub_le_form hδ.le (fun t ht ↦ (hγ.mem t ht).1) (fun t ht ↦ hball (hγ.mem t ht).2)
      ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
  refine ⟨V, ⟨hx₀, Metric.mem_ball_self hR⟩, fun q hq N hN ↦ ?_⟩
  -- a chart ball inside `N`
  have hN' : e.symm ⁻¹' N ∈ 𝓝 (e q) := (e.continuousAt_symm (e.map_source hq.1)).preimage_mem_nhds
    (by rwa [e.left_inv hq.1])
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN'
  set k : ℝ := 1 + 2 * ‖p‖ / δ with hk
  have hk0 : 0 < k := by positivity
  set A : Set M := {x | x ∈ V ∧ ‖e x - e q‖ < r / k} with hA
  have hAq : A ∈ 𝓝 q := by
    refine inter_mem (V.isOpen.mem_nhds hq) ?_
    have hc : ContinuousAt (fun x ↦ ‖e x - e q‖) q := ((e.continuousAt hq.1).sub continuousAt_const).norm
    exact hc.eventually_lt continuousAt_const (by rw [sub_self, norm_zero]; positivity)
  refine ⟨{z | ∃ a ∈ A, ∃ b ∈ A, P.causality.le V a z ∧ P.causality.le V z b},
    mem_of_superset hAq fun x hx ↦ ⟨x, hx, x, hx, P.causality.le_refl hx.1, P.causality.le_refl hx.1⟩, ?_, ?_, ?_⟩
  · rintro z ⟨a, ha, b, hb, haz, hzb⟩
    have hz : z ∈ V := P.causality.le_mem_right haz
    have h1 := hcurve a z haz
    have h2 := (mul_nonneg hδ.le (norm_nonneg _)).trans (hcurve z b hzb)
    have h3 : p (e z - e a) ≤ ‖p‖ * (2 * (r / k)) := by
      have h4 : p (e z - e a) ≤ p (e b - e a) := by
        rw [map_sub] at h2 ⊢; rw [map_sub]; linarith
      refine h4.trans ((le_abs_self _).trans ((p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg p))))
      have := norm_sub_le_norm_sub_add_norm_sub (e b) (e q) (e a)
      rw [norm_sub_rev (e q)] at this
      linarith [ha.2, hb.2]
    have h5 : ‖e z - e a‖ ≤ 2 * ‖p‖ / δ * (r / k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    have h6 : ‖e z - e q‖ < r := by
      have h7 := norm_sub_le_norm_sub_add_norm_sub (e z) (e a) (e q)
      have h8 : r / k * k = r := div_mul_cancel₀ r hk0.ne'
      rw [hk] at h8
      rw [← hk] at h8
      have h9 : r = r / k + 2 * ‖p‖ / δ * (r / k) := by
        conv_lhs => rw [← h8, hk]
        rw [← hk]; ring
      linarith [ha.2]
    have := hrN (show e z ∈ Metric.ball (e q) r by rwa [Metric.mem_ball, dist_eq_norm])
    rwa [mem_preimage, e.left_inv hz.1] at this
  · rintro z ⟨a, -, b, -, haz, -⟩
    exact P.causality.le_mem_right haz
  · rintro z ⟨a, ha, -, -, haz, -⟩ z' ⟨-, -, b, hb, -, hzb⟩ y hy
    obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hy
    exact ⟨a, ha, b, hb, P.causality.le_trans haz h1, P.causality.le_trans h2 hzb⟩

/-- **A hyperbolic pair with an open cone at every point** (Bernard–Suhr's hyperbolic: no full cone, causal, `J(K, K')`
compact), on a Hausdorff, second countable manifold: causal, globally hyperbolic, causally compact, strongly causal in
both forms, with a time function. The first three need no open cone. -/
theorem ladder_of_isHyperbolic [T2Space M] [SecondCountableTopology M] (h : P.causal.IsHyperbolic)
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.IsCausal ∧ P.causality.GloballyHyperbolic ∧ P.causality.CausallyCompact ∧
      P.causality.StronglyCausal ∧ P.causality.StronglyCausalOpen ∧ P.causality.HasTimeFunction := by
  have hG : P.causality.GloballyHyperbolic := h.globallyHyperbolic P.hasOrder
  have hT := tarentin hne
  exact ⟨by causal_ladder, hG, by causal_ladder, by causal_ladder, hG.stronglyCausalOpen_of_tarentin hT,
    by causal_ladder⟩

/-- **With push-up and an open cone at every point**: causally open in every form, causally plain, push-up locally. -/
theorem ladder_of_pushUp (hP : P.causality.PushUp) (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.LocallyPushUp ∧ P.causality.CausallyPlain ∧ P.causality.CausallyOpen ∧
      P.causality.CausallyOpenFuture ∧ P.causality.LocallyCausallyOpen ∧ P.causality.LocallyCausallyOpenFuture := by
  have hN := chronalNeighbours hne
  have hO : P.causality.CausallyOpen := by causal_ladder
  exact ⟨by causal_ladder, by causal_ladder, hO, by causal_ladder, by causal_ladder, by causal_ladder⟩

end ConePair

end Causal
