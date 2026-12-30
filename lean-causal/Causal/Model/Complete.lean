import Causal.ChainsOrderCompact
import Causal.Complete.Closed
import Causal.DiamondConfinement
import Causal.GHWithoutTarentin
import Causal.NestedCausalities

/-!
# Complete spacetimes: examples

Target `T-abs-complete` (DEC-376). Witnesses for `Causal.Complete.*`; layer 3: models are imported. **No label is
marked.** The comb is in `Causal.Model.Comb`.

| what it shows | witness | theorem |
|---|---|---|
| the hypotheses of `Causality.complete_tfae` hold | a static spacetime over a proper geodesic space | `staticCausality.complete_tfae_hypotheses` |
| complete ⇏ compact diamonds, if `M` is not locally compact | `ℝ × C([0, 1], ℝ)` | `not_complete_imp_causallyCompact` |
| globally hyperbolic, so complete, ⇏ `≤` closed | the fork, `forkCausality` | `fork_complete_not_isClosed_le` |
| complete ⇏ DEC-21, if the `J^±(x)` are not closed | the line cut at `0`, `cutLine 0` | `cutLine_complete_not_causallyCompleteOrder` |
| DEC-21 ⇏ complete, with a time loop | the two-way line, `twoWayLine` | `twoWayLine_causallyCompleteOrder_not_complete` |

`staticCausality.complete`: `ℝ × X` is complete if `X` is. Its converse is by hand (`campaign/T-abs-complete`, NOTES § 7).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal

/-! ## 1. `J^±` closed is needed: the cut line -/

/-- **Complete does not give DEC-21 without closed `J^±`**: the line cut at `0` (`cutLine`: nothing is
before `0` but itself) is complete, on `ℝ`, and `ℝ ∖ {0}` is a maximal chain with a gap at `0`. It is not
causally arc-connected. -/
theorem cutLine_complete_not_causallyCompleteOrder :
    (cutLine 0).Complete ∧ ¬ (cutLine 0).CausallyCompleteOrder := by
  have hle : ∀ {x y : ℝ}, (cutLine 0).le ⊤ x y → x ≤ y := fun {x y} h => (cutLine_leNested 0 h).1
  have hlt : ∀ {x y : ℝ}, x < y → y ≠ 0 → (cutLine 0).le ⊤ x y := fun h h' =>
    Or.inr ⟨h, h', fun _ _ => trivial⟩
  refine ⟨⟨fun x q hx hq => ?_, fun x q hx hq => ?_⟩, fun h => ?_⟩
  · exact ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => hle (hx n))
      ⟨q, by rintro _ ⟨n, rfl⟩; exact hle (hq n)⟩⟩
  · exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hle (hx n))
      ⟨q, by rintro _ ⟨n, rfl⟩; exact hle (hq n)⟩⟩
  have hS : IsMaxChain ((cutLine 0).le ⊤) ({0}ᶜ : Set ℝ) := by
    refine (Causality.isMaxChain_iff_comparableClosed _).2 ⟨fun x hx y hy hxy => ?_, fun p hp hp0 => ?_⟩
    · exact (lt_or_gt_of_ne hxy).imp (fun h => hlt h hy) fun h => hlt h hx
    · obtain rfl : p = 0 := hp0
      rcases hp (-1) (by simp) with h' | h'
      · rcases h' with ⟨h', -⟩ | ⟨-, h', -⟩
        · norm_num at h'
        · exact h' rfl
      · have := hle h'
        norm_num at this
  obtain ⟨s, hs0, hs1, hs2⟩ := Causality.dedekindComplete_iff_isLUBOn.1 (h _ hS) (Iio 0)
    (fun x hx => (ne_of_lt hx : x ≠ 0)) ⟨-1, by norm_num⟩ ⟨1, by simp, fun a ha =>
      hlt (lt_trans ha one_pos) one_ne_zero⟩
  rcases lt_or_gt_of_ne (hs0 : s ≠ 0) with h' | h'
  · have := hle (hs1 (s / 2) (by simp only [mem_Iio]; linarith))
    linarith
  · have := hle (hs2 (s / 2) (by simp only [mem_compl_iff, mem_singleton_iff]; linarith) fun a ha =>
      hlt (by have : a < 0 := ha; linarith) (by linarith))
    linarith

/-! ## 2. A time loop: the two-way line -/

/-- **DEC-21 does not exclude time loops**: on the two-way line, any two points are related both ways. Every
chain has suprema, `≤` is closed, `ℝ` is locally compact, and the line is not complete. -/
theorem twoWayLine_causallyCompleteOrder_not_complete :
    twoWayLine.CausallyCompleteOrder ∧ IsClosed {z : ℝ × ℝ | twoWayLine.le ⊤ z.1 z.2} ∧
      ¬ twoWayLine.Complete := by
  have hall : ∀ x y, twoWayLine.le ⊤ x y := fun x y _ _ => trivial
  refine ⟨Causality.HasChainSups.causallyCompleteOrder fun A _ ⟨a, _⟩ _ =>
    ⟨a, fun _ _ => hall _ _, fun _ _ => hall _ _⟩, ?_, fun h => ?_⟩
  · rw [show {z : ℝ × ℝ | twoWayLine.le ⊤ z.1 z.2} = univ from eq_univ_of_forall fun z => hall _ _]
    exact isClosed_univ
  · exact zero_ne_one (h.1.isCausal (hall 0 1) (hall 1 0))

/-! ## 3. Static spacetimes; local compactness is needed -/

namespace staticCausality

variable {X : Type u} [MetricSpace X] [GeodesicSpace X]

/-- A static spacetime over a complete geodesic space is complete, proper or not. -/
theorem complete [CompleteSpace X] : (staticCausality X).Complete := by
  -- a sequence whose times converge, with the space between two terms bounded by the time, converges
  have key : ∀ x : ℕ → ℝ × X, (∀ m n, dist (x m).2 (x n).2 ≤ |(x m).1 - (x n).1|) →
      (∃ T, Tendsto (fun n => (x n).1) atTop (𝓝 T)) → ∃ p, Tendsto x atTop (𝓝 p) := by
    rintro x hx ⟨T, hT⟩
    have hc : CauchySeq fun n => (x n).2 := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hT.cauchySeq ε hε
      exact ⟨N, fun m hm n hn => (hx m n).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨(T, z), hT.prodMk_nhds hz⟩
  have ht : ∀ {x y : ℝ × X}, (staticCausality X).le ⊤ x y → x.1 ≤ y.1 := fun {x y} h => by
    have := le_top_iff.1 h; linarith [dist_nonneg (x := x.2) (y := y.2)]
  constructor
  · intro x q hx hq
    refine key x (fun m n => ?_) ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ht (hx n))
      ⟨q.1, by rintro _ ⟨n, rfl⟩; exact ht (hq n)⟩⟩
    rcases le_total m n with h | h
    · have := le_top_iff.1 (Causality.le_of_antitone hx h)
      rw [dist_comm]; exact this.trans (le_abs_self _)
    · have := le_top_iff.1 (Causality.le_of_antitone hx h)
      rw [abs_sub_comm]; exact this.trans (le_abs_self _)
  · intro x q hx hq
    refine key x (fun m n => ?_) ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => ht (hx n))
      ⟨q.1, by rintro _ ⟨n, rfl⟩; exact ht (hq n)⟩⟩
    rcases le_total m n with h | h
    · have := le_top_iff.1 (Causality.le_of_antitone (C := (staticCausality X).dual) hx h)
      rw [abs_sub_comm]; exact this.trans (le_abs_self _)
    · have := le_top_iff.1 (Causality.le_of_antitone (C := (staticCausality X).dual) hx h)
      rw [dist_comm]; exact this.trans (le_abs_self _)

/-- `≤` is closed on a static spacetime. -/
theorem isClosed_setOf_le : IsClosed {z : (ℝ × X) × (ℝ × X) | (staticCausality X).le ⊤ z.1 z.2} := by
  have : {z : (ℝ × X) × (ℝ × X) | (staticCausality X).le ⊤ z.1 z.2} =
      {z | dist z.1.2 z.2.2 ≤ z.2.1 - z.1.1} := by
    ext z; exact le_top_iff
  rw [this]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **An instance of the hypotheses of `Causality.complete_tfae`**: a static spacetime over a proper geodesic
space, for example Minkowski space. -/
theorem complete_tfae_hypotheses [ProperSpace X] : LocallyCompactSpace (ℝ × X) ∧
    SecondCountableTopology (ℝ × X) ∧ (staticCausality X).CausallyArcConnected ∧
    (staticCausality X).Tarentin ∧ (staticCausality X).PushUp ∧ (∀ x, x ∈ (staticCausality X).Zplus) ∧
    (∀ p : ℝ × X, ∃ U : Opens (ℝ × X), p ∈ U ∧
      IsClosed {z : U × U | (staticCausality X).le U z.1 z.2}) ∧ (staticCausality X).Complete := by
  haveI : CompleteSpace X := inferInstance
  haveI : SecondCountableTopology X := inferInstance
  refine ⟨inferInstance, inferInstance, causallyArcConnected, tarentin, pushUp, mem_Zplus,
    fun p => ⟨⊤, trivial, ?_⟩, complete⟩
  exact (isClosed_setOf_le (X := X)).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

end staticCausality

/-- **Hopf-Rinow needs local compactness**: the static spacetime over `C([0, 1], ℝ)` is complete, and its
diamonds are not compact. -/
theorem not_complete_imp_causallyCompact :
    ¬ ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] (D : Causality N),
      D.Tarentin → D.CausallyArcConnected → IsClosed {z : N × N | D.le ⊤ z.1 z.2} → D.StronglyCausal →
      D.Complete → D.CausallyCompact :=
  fun h => tentStatic_not_causallyCompact (h (ℝ × C(Icc (0 : ℝ) 1, ℝ)) (staticCausality _)
    staticCausality.tarentin staticCausality.causallyArcConnected
    staticCausality.isClosed_setOf_le
    staticCausality.stronglyCausal staticCausality.complete)

/-! ## 4. Globally hyperbolic does not give `≤` closed -/

/-- **Completeness does not ask that `≤` be closed**: the fork (`forkCausality`) is globally hyperbolic,
hence complete, and `≤` is not closed. It is not tarentin. -/
theorem fork_complete_not_isClosed_le : forkCausality.Complete ∧
    ¬ IsClosed {z : forkSet × forkSet | forkCausality.le ⊤ z.1 z.2} :=
  ⟨(forkγ_coherent.globallyHyperbolic continuous_forkγ).complete, fork_not_isClosed_le⟩

end Causal
