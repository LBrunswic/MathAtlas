import Causal.Complete
import Causal.CompactJ
import Causal.CompactSlabsBase

/-!
# Completeness and compact diamonds

Target `T-abs-complete` (DEC-376), parts (A) and (B); layer 1: no model, no metric. **No label is
marked**: the forms of the paper are `def:globally_hyperbolic` and, by DEC-21, `def:causally_complete`.
`Causality.PastComplete`, `FutureComplete`, `Complete` are in `Causal.Complete`.

> every monotone sequence for ≤ that is bounded converges (DEC-376)

## What is proved

* **(A)** `Causality.GloballyHyperbolic.complete`: on a Hausdorff space, no time loop and compact diamonds
  give completeness. **« `≤` closed » and « tarentin » are not used**, against the notes, § 2: a limit point
  of the sequence is in every compact diamond from a lower bound to a term, so two limit points are related
  both ways. The limit is the infimum (`CausallyCompact.exists_tendsto`). It is a real gain:
  `fork_complete_not_isClosed_le` (`Causal.Model.Complete`).
* **(B), Hopf-Rinow** `Causality.PastComplete.causallyCompact`: locally compact, second countable, Hausdorff,
  causally arc-connected, `≤` closed (local hypotheses in its place:
  `Causal.Complete.Closed`); if the decreasing sequences with a lower bound converge, the diamonds
  are compact. One side of time is enough; `FutureComplete.causallyCompact` is the other one.
* `Causality.complete_tfae_of_isClosed_le`: under these hypotheses, complete, complete on one side,
  and globally hyperbolic are the same.
* `Causality.tendsto_of_lowerBound`: when an infimum is a limit. Used in `Complete.Order`, `Complete.Ideal`.

## The argument on sequences

`exists_minimal_of_seq`: if every decreasing sequence of a set `P` converges to a lower bound in `P`, there is
a minimal element of `P` below each of its points. No uncountable chain is considered. Let `B n` be a
countable basis. One goes down in `P`, and at the step `n` one takes, if there is one, a point which has
nothing of `P ∩ B n` below it. At the limit `w`, what is below `w` comes back as close as one wants to
every `z ≤ w` of `P`, from every point below. So one can approach `w` and `z` in turn along one decreasing
sequence (`eq_of_alternate`). As it converges, `w = z`.

For (B), `P` is the set of the points `y` such that `J⁻(V) ∩ J⁺(p)` is in no compact set, for every
neighbourhood `V` of `y` (`Causality.PastNoncompactAt`). It is closed and in `J⁺(p)`. A minimal `y ∈ P` is
impossible, by the strict lemma `exists_pastNoncompactAt_frontier`: there is another one before it on the
boundary of a compact neighbourhood.

## Hypothesis checklist

| the target | here |
|---|---|
| (A) no loop, compact diamonds, closed | ⚠ weakened: closed is not asked |
| (A) globally hyperbolic and tarentin | ⚠ weakened: globally hyperbolic |
| (B) locally compact, causally arc-connected, closed, `Complete` | ⚠ weakened: `PastComplete` only |
| Hausdorff, countable basis | ✓ carried; (A) uses Hausdorff only |

## SCOPE (disclosed)

* Local compactness is needed in (B): `not_complete_imp_causallyCompact` (`Causal.Model.Complete`). That `≤` closed
  is needed is not proved here; Minkowski space without the light is an example (scaffold, OQ-202).
* **Relation to the files which wait on OQ-202.** `CausalScaffold.CauchyClosedOrder` has a lemma on
  sequences (`exists_antitone_chain_of_hereditary`) which builds, with a metric, a decreasing sequence without
  limit. Nothing is imported or copied from there: here one finds a minimal element, with a countable basis
  and no metric. « A step on the boundary of a compact neighbourhood » is common to both, and comes from
  the strict `Causal.CompactSlabsBase`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal

variable {M : Type u} [TopologicalSpace M]

/-! ## 1. Two sequence arguments -/

/-- Along a sequence which goes down for a preorder, later terms are below earlier ones. -/
theorem rel_of_le_of_antitone {α : Type*} {r : α → α → Prop} (hr : ∀ a, r a a)
    (ht : ∀ {a b c}, r a b → r b c → r a c) {x : ℕ → α} (hx : ∀ n, r (x (n + 1)) (x n)) {m n : ℕ}
    (h : m ≤ n) : r (x n) (x m) := by
  induction n, h using Nat.le_induction with
  | base => exact hr _
  | succ n _ ih => exact ht (hx n) ih

/-- **Two points which can be approached in turn are equal.** Let `r` be a preorder, and `D` a set such
that below each point of `D` there are points of `D` as close as one wants to `w`, and to `z`. If the
decreasing sequences of `D` converge, then `w = z`. -/
theorem eq_of_alternate [T2Space M] [FirstCountableTopology M] {r : M → M → Prop} {D : Set M}
    {w z : M} (hDne : D.Nonempty) (hw : ∀ v ∈ D, ∀ O ∈ 𝓝 w, ∃ v' ∈ D, v' ∈ O ∧ r v' v)
    (hz : ∀ v ∈ D, ∀ O ∈ 𝓝 z, ∃ v' ∈ D, v' ∈ O ∧ r v' v)
    (hconv : ∀ y : ℕ → M, (∀ n, y n ∈ D) → (∀ n, r (y (n + 1)) (y n)) → ∃ l, Tendsto y atTop (𝓝 l)) :
    w = z := by
  obtain ⟨U, hU⟩ := (𝓝 w).exists_antitone_basis
  obtain ⟨V, hV⟩ := (𝓝 z).exists_antitone_basis
  let T : ℕ → Set M := fun n => if Even n then U n else V n
  have step : ∀ (n : ℕ) (v : D), ∃ v' : D, v'.1 ∈ T n ∧ r v' v := fun n v => by
    by_cases hn : Even n
    · obtain ⟨v', h1, h2, h3⟩ := hw v v.2 (U n) (hU.1.mem_of_mem trivial)
      exact ⟨⟨v', h1⟩, by simpa only [T, if_pos hn] using h2, h3⟩
    · obtain ⟨v', h1, h2, h3⟩ := hz v v.2 (V n) (hV.1.mem_of_mem trivial)
      exact ⟨⟨v', h1⟩, by simpa only [T, if_neg hn] using h2, h3⟩
  choose f hfT hfr using step
  let y : ℕ → D := fun n => Nat.rec ⟨_, hDne.some_mem⟩ (fun n v => f n v) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun _ => rfl
  obtain ⟨l, hl⟩ := hconv (fun n => (y n).1) (fun n => (y n).2) fun n => by
    simp only [hy]; exact hfr n _
  have hyT : ∀ n, (y (n + 1)).1 ∈ T n := fun n => by rw [hy]; exact hfT n _
  have e1 : Tendsto (fun n => (y (2 * n + 1)).1) atTop (𝓝 w) := by
    refine hU.1.tendsto_right_iff.2 fun i _ => ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    have := hyT (2 * n)
    simp only [T, if_pos (show Even (2 * n) from ⟨n, by omega⟩)] at this
    exact hU.2 (by omega) this
  have e2 : Tendsto (fun n => (y (2 * n + 2)).1) atTop (𝓝 z) := by
    refine hV.1.tendsto_right_iff.2 fun i _ => ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    have := hyT (2 * n + 1)
    simp only [T, if_neg (show ¬ Even (2 * n + 1) from fun ⟨m, hm⟩ => by omega)] at this
    exact hV.2 (by omega) this
  have h1 := hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)
  have h2 := hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 2)) tendsto_id)
  exact (tendsto_nhds_unique e1 h1).trans (tendsto_nhds_unique h2 e2)

/-- **Minimal elements without Zorn's lemma.** Let `r` be a preorder on a second countable Hausdorff
space, and `P` a set such that every decreasing sequence of `P` converges to a lower bound which is in
`P`. Then below every point of `P` there is a minimal one. -/
theorem exists_minimal_of_seq [T2Space M] [SecondCountableTopology M] {r : M → M → Prop}
    (hr : ∀ a, r a a) (ht : ∀ {a b c}, r a b → r b c → r a c) {P : Set M}
    (hP : ∀ y : ℕ → M, (∀ n, y n ∈ P) → (∀ n, r (y (n + 1)) (y n)) →
      ∃ l ∈ P, Tendsto y atTop (𝓝 l) ∧ ∀ n, r l (y n)) {w₀ : M} (hw₀ : w₀ ∈ P) :
    ∃ w ∈ P, r w w₀ ∧ ∀ z ∈ P, r z w → z = w := by
  classical
  obtain ⟨B, hB⟩ := exists_seq_basis (α := M)
  -- at the step `n`, one goes below everything that meets `B n`, if possible
  have step : ∀ (n : ℕ) (v : P), ∃ v' : P, r v' v ∧
      ((∀ z ∈ P, r z v' → z ∉ B n) ∨ ∀ v'' ∈ P, r v'' v → ∃ z ∈ P, r z v'' ∧ z ∈ B n) := fun n v => by
    by_cases h : ∃ v' ∈ P, r v' v ∧ ∀ z ∈ P, r z v' → z ∉ B n
    · obtain ⟨v', h1, h2, h3⟩ := h
      exact ⟨⟨v', h1⟩, h2, Or.inl h3⟩
    · push Not at h
      exact ⟨v, hr _, Or.inr h⟩
  choose f hfr hf using step
  let y : ℕ → P := fun n => Nat.rec ⟨w₀, hw₀⟩ (fun n v => f n v) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun _ => rfl
  obtain ⟨w, hwP, -, hwy⟩ := hP (fun n => (y n).1) (fun n => (y n).2) fun n => by
    simp only [hy]; exact hfr n _
  have key : ∀ x ∈ P, r x w → ∀ v ∈ P, r v w → ∀ O ∈ 𝓝 x, ∃ v' ∈ P, v' ∈ O ∧ r v' v := by
    intro x hxP hxw v hvP hvw O hO
    obtain ⟨_, ⟨n, rfl⟩, hxB, hBO⟩ := hB.mem_nhds_iff.1 hO
    rcases hf n (y n) with h | h
    · rw [← hy] at h
      exact absurd hxB (h x hxP (ht hxw (hwy (n + 1))))
    · obtain ⟨z, hz, hzv, hzB⟩ := h v hvP (ht hvw (hwy n))
      exact ⟨z, hz, hBO hzB, hzv⟩
  refine ⟨w, hwP, hwy 0, fun z hzP hzw => ?_⟩
  refine eq_of_alternate (r := r) (D := {v ∈ P | r v w}) ⟨w, hwP, hr w⟩ ?_ ?_ ?_
  · intro v hv O hO
    obtain ⟨v', h1, h2, h3⟩ := key z hzP hzw v hv.1 hv.2 O hO
    exact ⟨v', ⟨h1, ht h3 hv.2⟩, h2, h3⟩
  · intro v hv O hO
    obtain ⟨v', h1, h2, h3⟩ := key w hwP (hr w) v hv.1 hv.2 O hO
    exact ⟨v', ⟨h1, ht h3 hv.2⟩, h2, h3⟩
  · intro y hyD hyr
    obtain ⟨l, -, hl, -⟩ := hP y (fun n => (hyD n).1) hyr
    exact ⟨l, hl⟩

namespace Causality

variable {C : Causality M}

/-- Along a decreasing sequence, later terms are below earlier ones. -/
theorem le_of_antitone {x : ℕ → M} (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) {m n : ℕ} (h : m ≤ n) :
    C.le ⊤ (x n) (x m) :=
  rel_of_le_of_antitone (r := C.le ⊤) (fun _ => C.le_refl trivial) C.le_trans hx h

/-! ## 2. Compact diamonds give completeness -/

/-- Compact diamonds do not depend on the direction of time (`dual_causallyCompact`, in `Causal.LadderLocal`,
which is above this module). -/
private theorem causallyCompact_dual (h : C.CausallyCompact) : C.dual.CausallyCompact := fun p q => by
  have h1 := h q p
  rw [diamond, inter_comm] at h1
  exact h1

/-- **(A), towards the past.** On a Hausdorff space without time loop, if the diamonds are compact, a
decreasing sequence with a lower bound converges to its infimum. « `≤` closed » is not asked. -/
theorem CausallyCompact.exists_tendsto [T2Space M] (hK : C.CausallyCompact) (hc : C.IsCausal)
    {x : ℕ → M} {q : M} (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) (hq : ∀ n, C.le ⊤ q (x n)) :
    ∃ p, Tendsto x atTop (𝓝 p) ∧ (∀ n, C.le ⊤ p (x n)) ∧ ∀ v, (∀ n, C.le ⊤ v (x n)) → C.le ⊤ v p := by
  -- a limit point is in every diamond from a lower bound to a term
  have hcl : ∀ z, MapClusterPt z atTop x → ∀ v, (∀ n, C.le ⊤ v (x n)) → ∀ n,
      C.le ⊤ v z ∧ C.le ⊤ z (x n) := fun z hz v hv n =>
    mem_diamond.1 ((hK v (x n)).isClosed.mem_of_mapClusterPt hz
      ((eventually_ge_atTop n).mono fun m hm => mem_diamond.2 ⟨hv m, le_of_antitone hx hm⟩))
  have hxK : ∀ n, x n ∈ C.diamond ⊤ q (x 0) := fun n =>
    mem_diamond.2 ⟨hq n, le_of_antitone hx (Nat.zero_le n)⟩
  obtain ⟨p, -, hp⟩ := (hK q (x 0)).exists_mapClusterPt (u := x) (f := atTop)
    (tendsto_principal.2 (Eventually.of_forall hxK))
  refine ⟨p, (hK q (x 0)).tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hxK) fun z _ hz =>
    hc ?_ ?_, fun n => (hcl p hp q hq n).2, fun v hv => (hcl p hp v hv 0).1⟩
  · exact (hcl p hp z (fun n => (hcl z hz q hq n).2) 0).1
  · exact (hcl z hz p (fun n => (hcl p hp q hq n).2) 0).1

/-- **(A)** no time loop and compact diamonds give completeness, on a Hausdorff space. -/
theorem GloballyHyperbolic.complete [T2Space M] (h : C.GloballyHyperbolic) : C.Complete :=
  ⟨fun _ _ hx hq => (CausallyCompact.exists_tendsto h.2 h.1 hx hq).imp fun _ hp => hp.1,
    fun _ _ hx hq => ((causallyCompact_dual h.2).exists_tendsto (dual_isCausal.2 h.1) hx hq).imp
      fun _ hp => hp.1⟩

/-! ## 3. When an infimum is a limit -/

/-- **An infimum is a limit.** On a locally compact Hausdorff space, let `C` be causally arc-connected
with closed `J^±` of points. If `p` is below a decreasing sequence, and no other point is between `p` and
the whole sequence, the sequence converges to `p`. -/
theorem tendsto_of_lowerBound [T2Space M] [LocallyCompactSpace M] [FirstCountableTopology M]
    (hC : C.CausallyArcConnected)
    (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z})) (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) {x : ℕ → M} {p : M}
    (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) (hp : ∀ n, C.le ⊤ p (x n))
    (hmin : ∀ z, C.le ⊤ p z → (∀ n, C.le ⊤ z (x n)) → z = p) : Tendsto x atTop (𝓝 p) := by
  refine tendsto_def.2 fun O hO => ?_
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds hO
  by_contra hcon
  have hf : ∃ᶠ n in atTop, x n ∉ K := fun h => hcon (h.mono fun n hn => hKO (not_not.1 hn))
  obtain ⟨φ, hφ, hφK⟩ := extraction_of_frequently_atTop hf
  -- a point of the boundary of `K` between `p` and each `x (φ j)`
  have hex : ∀ j, ∃ z ∈ frontier K, C.le ⊤ p z ∧ C.le ⊤ z (x (φ j)) := fun j => by
    obtain ⟨z, hz, h1, h2⟩ := exists_frontier_of_le (C := C.dual) (dual_causallyArcConnectedOn.2 hC)
      (hφK j) (mem_interior_iff_mem_nhds.2 hK) (hp (φ j))
    exact ⟨z, hz, h2, h1⟩
  choose z hzf hz1 hz2 using hex
  obtain ⟨z₀, hz₀, ψ, hψ, hψl⟩ := (hKc.of_isClosed_subset isClosed_frontier
    hKc.isClosed.frontier_subset).tendsto_subseq hzf
  have h1 : C.le ⊤ p z₀ := Precausality.mem_Jplus_singleton.1 ((hJp p).mem_of_tendsto hψl
    (Eventually.of_forall fun j => Precausality.mem_Jplus_singleton.2 (hz1 _)))
  have h2 : ∀ n, C.le ⊤ z₀ (x n) := fun n =>
    Precausality.mem_Jminus_singleton.1 ((hJm _).mem_of_tendsto hψl
      ((eventually_ge_atTop n).mono fun j hj => Precausality.mem_Jminus_singleton.2
        (C.le_trans (hz2 _) (le_of_antitone hx (hj.trans ((hψ.id_le j).trans (hφ.id_le _)))))))
  obtain rfl := hmin z₀ h1 h2
  exact hz₀.2 (mem_interior_iff_mem_nhds.2 hK)

/-! ## 4. Hopf-Rinow -/

/-- **(B), Hopf-Rinow.** On a locally compact, second countable Hausdorff space, let `C` be causally
arc-connected with `≤` closed. If the decreasing sequences with a lower bound converge, the diamonds are
compact. One side of time is enough. -/
theorem PastComplete.causallyCompact [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.PastComplete) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : C.CausallyCompact := by
  intro p q
  have hJm : ∀ x, IsClosed (C.Jminus ⊤ {x}) := fun x => isClosed_Jminus_singleton_of_isClosed_le hle x
  have hJp : IsClosed (C.Jplus ⊤ {p}) := isClosed_Jplus_of_isCompact hle isCompact_singleton
  -- the bad points: `J⁻(V) ∩ J⁺(p)` is in no compact set, for every neighbourhood `V` of `y`
  have hge : ∀ y, C.PastNoncompactAt (C.Jplus ⊤ {p}) y → C.le ⊤ p y := by
    intro y hy
    by_contra hpy
    refine hy (C.Jplus ⊤ {p})ᶜ (hJp.isOpen_compl.mem_nhds (by simpa using hpy)) ⟨∅, isCompact_empty, ?_⟩
    rintro z ⟨⟨v, hv, hzv⟩, hz⟩
    exact absurd (by simpa using C.le_trans (Precausality.mem_Jplus_singleton.1 hz) hzv) hv
  suffices hq : ¬ C.PastNoncompactAt (C.Jplus ⊤ {p}) q by
    unfold PastNoncompactAt at hq
    push Not at hq
    obtain ⟨V, hV, L, hL, hVL⟩ := hq
    refine hL.of_isClosed_subset ((hJm q).inter hJp) fun z hz => hVL ⟨?_, hz.2⟩
    exact ⟨q, mem_of_mem_nhds hV, Precausality.mem_Jminus_singleton.1 hz.1⟩
  intro hq
  -- a minimal bad point, and a bad point before it on the boundary of a compact neighbourhood
  obtain ⟨y, hy, -, hmin⟩ := exists_minimal_of_seq (r := C.le ⊤)
    (P := {y | C.PastNoncompactAt (C.Jplus ⊤ {p}) y}) (fun _ => C.le_refl trivial) C.le_trans
    (fun x hxG hx => by
      obtain ⟨l, hl⟩ := h x p hx fun n => hge _ (hxG n)
      refine ⟨l, pastNoncompactAt_of_mem_closure
        (mem_closure_of_tendsto hl (Eventually.of_forall hxG)), hl, fun n => ?_⟩
      exact Precausality.mem_Jminus_singleton.1 ((hJm (x n)).mem_of_tendsto hl
        ((eventually_ge_atTop n).mono fun m hm => by simpa using le_of_antitone hx hm))) hq
  obtain ⟨N, hN, hyN⟩ := exists_compact_mem_nhds y
  obtain ⟨z, hzf, hzy, -, hz⟩ := exists_pastNoncompactAt_frontier hC hle hJp
    (by rw [Precausality.Jplus_Jplus]; exact hJp) hy hN (mem_interior_iff_mem_nhds.2 hyN)
  obtain rfl := hmin z hz hzy
  exact hzf.2 (mem_interior_iff_mem_nhds.2 hyN)

/-- **(B)** with the other side of time. -/
theorem FutureComplete.causallyCompact [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.FutureComplete) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : C.CausallyCompact :=
  causallyCompact_dual (C := C.dual) (PastComplete.causallyCompact (C := C.dual) h
    (dual_causallyArcConnectedOn.2 hC) (hle.preimage continuous_swap))

/-- **Complete is globally hyperbolic**, on a locally compact, second countable Hausdorff space, for a
causally arc-connected `C` with `≤` closed. The two sides of completeness are then equivalent. -/
theorem complete_tfae_of_isClosed_le [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic] := by
  tfae_have 1 → 2 := fun h => h.1
  tfae_have 1 → 3 := fun h => h.2
  tfae_have 2 → 4 := fun h => ⟨h.isCausal, h.causallyCompact hC hle⟩
  tfae_have 3 → 4 := fun h => ⟨h.isCausal, h.causallyCompact hC hle⟩
  tfae_have 4 → 1 := fun h => h.complete
  tfae_finish

end Causality

end Causal
