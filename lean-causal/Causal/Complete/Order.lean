import Causal.ChainsOrder
import Causal.Complete.Compact

/-!
# Completeness by sequences, by suprema, and by maximal chains

Target `T-abs-complete` (DEC-376), part (D). **No label is marked**: `def:causally_complete`
(`ETT.tex:353`) is `Causality.CausallyCompleteOrder` (DEC-21, `Causal.ChainsOrder`), and is only compared.

> $M$ is causally complete if every maximal causal chain is Dedekind-complete (`ETT.tex:354`)

## What is proved

* `Causality.FutureComplete.hasChainSups`: second countable, `J^±(x)` closed: complete towards the future gives
  a supremum in `M` to each chain bounded above (`HasChainSups`), hence DEC-21
  (`HasChainSups.causallyCompleteOrder`). Not used: Hausdorff, locally compact, arcs, causal.
* `Causality.CausallyCompleteOrder.pastComplete`: locally compact, first countable, Hausdorff, causal, causally
  arc-connected, `J^±(x)` closed: DEC-21 gives completeness.
* **`Causality.complete_tfae_order`**: under all these hypotheses, `Complete`, `PastComplete`, `FutureComplete`,
  `HasChainSups` and `CausallyCompleteOrder` are the same.

## Counterexamples

| what is dropped | witness | theorem, in `Causal.Model.Complete` or `Causal.Model.Comb` |
|---|---|---|
| complete ⇒ DEC-21, `J^±(x)` closed (and arcs) | the line cut at `0`, `cutLine 0` | `cutLine_complete_not_causallyCompleteOrder` |
| DEC-21 ⇒ complete, locally compact | the comb, `Comb.comb` | `not_causallyCompleteOrder_imp_complete` |
| DEC-21 ⇒ complete, no time loop | the two-way line, `twoWayLine` | `twoWayLine_causallyCompleteOrder_not_complete` |

## Hypothesis checklist

| the target | here |
|---|---|
| « each direction, with the hypotheses it needs » | ✓ the two theorems; each named hypothesis which is dropped by a witness is in the table |

## SCOPE (disclosed)

* **Open**: whether complete gives DEC-21 without closed `J^±(x)` for a causally arc-connected causality. The
  cut line is not arc-connected.
* The comb has no chronology (`≪` is empty), so it is not tarentin. That DEC-21 does not give completeness on
  a tarentin spacetime which is not locally compact is not in Lean; an example by hand, with all the local
  properties and `≤` closed, is in `campaign/T-abs-geroch-complete` (REPORT, hand_proofs, 3).
* `Causal.ChainsOrder`, where DEC-21 is defined, imports a model (`Causal.ChainsCurves`), so this module does too,
  through it. Nothing here uses one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-! ## 1. Complete gives suprema -/

/-- **Complete towards the future gives suprema of chains**, on a second countable space where the `J^±`
of points are closed. -/
theorem FutureComplete.hasChainSups [SecondCountableTopology M] (h : C.FutureComplete)
    (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z})) (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) :
    C.HasChainSups := by
  intro A hA ⟨a₀, ha₀⟩ ⟨b, hb⟩
  by_cases hmax : ∃ a ∈ A, ∀ a' ∈ A, C.le ⊤ a' a
  · obtain ⟨a, ha, hle⟩ := hmax
    exact ⟨a, hle, fun v hv => hv a ha⟩
  push Not at hmax
  have htot : ∀ a ∈ A, ∀ a' ∈ A, C.le ⊤ a a' ∨ C.le ⊤ a' a := fun a ha a' ha' => by
    by_cases h' : a = a'
    · exact Or.inl (h' ▸ C.le_refl trivial)
    · exact hA ha ha' h'
  -- a sequence of `A` which is cofinal
  haveI : Nonempty A := ⟨⟨a₀, ha₀⟩⟩
  let d := denseSeq A
  have hd : ∀ a ∈ A, ∃ n, C.le ⊤ a (d n) := fun a ha => by
    obtain ⟨a', ha', haa'⟩ := hmax a ha
    obtain ⟨_, hn, n, rfl⟩ := (denseRange_denseSeq A).inter_open_nonempty
      (Subtype.val ⁻¹' (C.Jminus ⊤ {a})ᶜ) ((hJm a).isOpen_compl.preimage continuous_subtype_val)
      ⟨⟨a', ha'⟩, by simpa using haa'⟩
    exact ⟨n, (htot a ha _ (d n).2).resolve_right (by simpa using hn)⟩
  have step : ∀ (n : ℕ) (a : A), ∃ m : A, C.le ⊤ a m ∧ C.le ⊤ (d n) m := fun n a => by
    rcases htot a a.2 (d n) (d n).2 with h' | h'
    · exact ⟨d n, h', C.le_refl trivial⟩
    · exact ⟨a, C.le_refl trivial, h'⟩
  choose f hf1 hf2 using step
  let y : ℕ → A := fun n => Nat.rec ⟨a₀, ha₀⟩ (fun n a => f n a) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun _ => rfl
  have hyi : ∀ n, C.le ⊤ (y n).1 (y (n + 1)).1 := fun n => by rw [hy]; exact hf1 n _
  have hym : ∀ m n, m ≤ n → C.le ⊤ (y m).1 (y n).1 := fun m n hmn =>
    le_of_antitone (C := C.dual) (x := fun n => (y n).1) hyi hmn
  obtain ⟨p, hp⟩ := h (fun n => (y n).1) b hyi fun n => hb _ (y n).2
  refine ⟨p, fun a ha => ?_, fun v hv => ?_⟩
  · obtain ⟨n, hn⟩ := hd a ha
    refine Precausality.mem_Jplus_singleton.1 ((hJp a).mem_of_tendsto hp
      ((eventually_ge_atTop (n + 1)).mono fun m hm => Precausality.mem_Jplus_singleton.2 ?_))
    exact C.le_trans (C.le_trans hn (by rw [hy]; exact hf2 n _)) (hym _ _ hm)
  · exact Precausality.mem_Jminus_singleton.1 ((hJm v).mem_of_tendsto hp
      (Eventually.of_forall fun n => Precausality.mem_Jminus_singleton.2 (hv _ (y n).2)))

/-! ## 2. DEC-21 gives completeness, in the locally compact case -/

/-- **DEC-21 gives completeness**: on a locally compact Hausdorff space, for a causal, causally
arc-connected `C` with closed `J^±` of points, if every maximal chain of `(M, ≤)` is Dedekind-complete, a
decreasing sequence with a lower bound converges. -/
theorem CausallyCompleteOrder.pastComplete [T2Space M] [LocallyCompactSpace M]
    [FirstCountableTopology M] (h : C.CausallyCompleteOrder) (hc : C.IsCausal)
    (hC : C.CausallyArcConnected) (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z}))
    (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) : C.PastComplete := by
  intro x q hx hq
  have hch : IsChain (C.le ⊤) (insert q (range x)) := by
    refine IsChain.insert ?_ ?_
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ -
      exact (le_total m n).symm.imp (le_of_antitone hx) (le_of_antitone hx)
    · rintro _ ⟨n, rfl⟩ -
      exact Or.inl (hq n)
  obtain ⟨S, hS, hsub⟩ := hch.exists_maxChain
  have hxS : ∀ n, x n ∈ S := fun n => hsub (Or.inr (mem_range_self n))
  obtain ⟨s, hsS, hs1, hs2⟩ := dedekindComplete_iff_isLUBOn.1 (h S hS).dual (range x)
    (range_subset_iff.2 hxS) (range_nonempty x) ⟨q, hsub (Or.inl rfl), by rintro _ ⟨n, rfl⟩; exact hq n⟩
  have hsx : ∀ n, C.le ⊤ s (x n) := fun n => hs1 _ (mem_range_self n)
  refine ⟨s, tendsto_of_lowerBound hC hJm hJp hx hsx fun z hsz hz => hc ?_ hsz⟩
  -- `z` is comparable with every point of `S`, so it is in `S`
  have hzS : z ∈ S := ((isMaxChain_iff_comparableClosed S).1 hS).2 z fun u hu => by
    by_cases hu' : ∃ n, C.le ⊤ (x n) u
    · obtain ⟨n, hn⟩ := hu'
      exact Or.inr (C.le_trans (hz n) hn)
    · push Not at hu'
      refine Or.inl (C.le_trans (hs2 u hu ?_) hsz)
      rintro _ ⟨n, rfl⟩
      by_cases he : x n = u
      · exact absurd (he ▸ C.le_refl trivial) (hu' n)
      · exact (hS.1 (hxS n) hu he).resolve_left (hu' n)
  exact hs2 z hzS (by rintro _ ⟨n, rfl⟩; exact hz n)

/-- **The comparison (D).** On a locally compact, second countable Hausdorff space, for a causal, causally
arc-connected `C` with closed `J^±` of points, the forms of completeness agree: by sequences (DEC-376), on
one side of time or on both, by suprema of chains, and by maximal chains (DEC-21). -/
theorem complete_tfae_order [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hc : C.IsCausal) (hC : C.CausallyArcConnected) (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z}))
    (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.HasChainSups,
      C.CausallyCompleteOrder] := by
  have hd : C.CausallyCompleteOrder → C.FutureComplete := fun h =>
    CausallyCompleteOrder.pastComplete (C := C.dual) (dual_causallyCompleteOrder.2 h)
      (dual_isCausal.2 hc) (dual_causallyArcConnectedOn.2 hC) hJp hJm
  tfae_have 1 → 2 := fun h => h.1
  tfae_have 2 → 5 := fun h => dual_causallyCompleteOrder.1
    (FutureComplete.hasChainSups (C := C.dual) h hJp hJm).causallyCompleteOrder
  tfae_have 5 → 1 := fun h => ⟨h.pastComplete hc hC hJm hJp, hd h⟩
  tfae_have 1 → 3 := fun h => h.2
  tfae_have 3 → 4 := fun h => h.hasChainSups hJm hJp
  tfae_have 4 → 5 := fun h => h.causallyCompleteOrder
  tfae_finish

end Causality

end Causal
