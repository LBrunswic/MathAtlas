import Causal.DeuxPushup
import Causal.Minimal
import Causal.StrongCausality

/-!
# Indecomposable futures

Target `T-abs-ideal-points` (layer 1: no model, no metric, no curve). The ideal points of Geroch,
Kronheimer and Penrose for a topological spacetime, with futures in place of pasts. The proofs on
paper, the counterexamples and the references are in
`lean-causal/campaign/T-abs-ideal-points/NOTES.md`. No statement of a paper is formalized here.

A **future set** is a set `F` with `F = I⁺(F)`; it is open. It is an **indecomposable future** if it is
not empty and not the union of two future sets other than itself.

## What is proved (no `sorry` in this file)

`M` is `T1`; push-up is asked only where it is written.

* `isIndecomposableFuture_iff`: a future set is indecomposable iff it is not empty and any two of its
  points have a common point of it in their past (**directed**).
* `isIndecomposableFuture_Iplus_iff`: `I⁺(x)` is an indecomposable future iff it is not empty. By the
  gluing axiom a point with a chronological future is a limit of it (`Causal.Minimal`), so nothing
  else is asked.
* `IsIndecomposableFuture.exists_seq`: in a separable space an indecomposable future is `I⁺` of a
  sequence `u` with `u (n + 1) ≪ u n`; `isIndecomposableFuture_of_seq`: the converse, in any space.
* `Iplus_subset_Iplus_iff`, `Iplus_injective`: with push-up, `J⁺(x)` closed and no empty `I⁺(x)`,
  `I⁺(y) ⊆ I⁺(x)` iff `x ≤ y`; so `x ↦ I⁺(x)` is injective when `M` is causal.
* `IsIndecomposableFuture.exists_eq_Iplus`: with compact diamonds, `J⁻(x)` closed and push-up, an
  indecomposable future contained in some `J⁺(x)` is `I⁺(y)` for a point `y`. So in a globally
  hyperbolic spacetime no ideal point has anything before it.
* `IdealLt`, the chronological relation of the completion, and **an obstruction**
  (`IdealFuture.exists_common_of_causality`): if the set of the indecomposable futures has a `T1` topology
  and a causality whose chronological relation is `IdealLt`, then the common past of each
  indecomposable future is directed, that is, is an indecomposable past or is empty.

## Hypothesis checklist

| Geroch, Kronheimer, Penrose 1972 | here |
|---|---|
| a smooth spacetime | ⚠ weakened: a causality on a `T1` space; no curve, no metric |
| strongly causal | ⚠ weakened: not used here; injectivity asks causal, push-up, `J⁺(x)` closed |
| past sets, with a countable basis | ⚠ time reversed; « directed » for « future of a sequence », the same if `M` is separable |

## SCOPE (disclosed)

* The completion has no topology here, and no relation on its open sets. That it is a topological
  spacetime when `M` is globally hyperbolic is on paper only (the notes, Theorem 2.5).
* « No `I⁺(x)` is empty » does not follow from « globally hyperbolic and tarentin »: the light-like
  line (`lightlikeLine_not_isIndecomposableFuture`, `Causal.Model.IdealPoints`).
* An `I⁺(y)` may have an empty `commonPast` though `y` has a causal past: a point of a BTZ line.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {F A B : Set M} {x y z : M}

/-- A **future set**: `F = I⁺(F)`. -/
def IsFutureSet (C : Causality M) (F : Set M) : Prop := C.Iplus ⊤ F = F

/-- An **indecomposable future**: a future set, not empty, not the union of two proper future
subsets. -/
structure IsIndecomposableFuture (C : Causality M) (F : Set M) : Prop where
  isFutureSet : C.IsFutureSet F
  nonempty : F.Nonempty
  eq_or_eq : ∀ A B, C.IsFutureSet A → C.IsFutureSet B → A ∪ B = F → A = F ∨ B = F

theorem IsFutureSet.isOpen (h : C.IsFutureSet F) : IsOpen F := h ▸ isOpen_Iplus

theorem IsFutureSet.mem_of_lt (h : C.IsFutureSet F) (hx : x ∈ F) (hxy : C.lt ⊤ x y) : y ∈ F := by
  rw [← h]; exact ⟨x, hx, hxy⟩

theorem IsFutureSet.exists_lt (h : C.IsFutureSet F) (hy : y ∈ F) : ∃ x ∈ F, C.lt ⊤ x y := by
  rw [← h] at hy; exact hy

theorem isFutureSet_iff :
    C.IsFutureSet F ↔ (∀ x ∈ F, ∀ y, C.lt ⊤ x y → y ∈ F) ∧ ∀ y ∈ F, ∃ x ∈ F, C.lt ⊤ x y :=
  ⟨fun h => ⟨fun _ hx _ => h.mem_of_lt hx, fun _ hy => h.exists_lt hy⟩, fun h =>
    Subset.antisymm (fun _ ⟨x, hx, hxy⟩ => h.1 x hx _ hxy) fun y hy => h.2 y hy⟩

/-- The chronological relation is dense. -/
theorem exists_lt_between [T1Space M] (h : C.lt ⊤ x z) : ∃ y, C.lt ⊤ x y ∧ C.lt ⊤ y z :=
  interpolatesOn_of_absolutelyMinimalOn (C.absolutelyMinimalOn ⊤) ⊤ le_rfl h

/-- `I⁺(A)` is a future set, for every `A`. -/
theorem isFutureSet_Iplus [T1Space M] (A : Set M) : C.IsFutureSet (C.Iplus ⊤ A) :=
  isFutureSet_iff.2 ⟨fun _ ⟨a, ha, hax⟩ _ hxy => ⟨a, ha, C.lt_trans hax hxy⟩, fun _ ⟨a, ha, hay⟩ => by
    obtain ⟨w, hw, hwy⟩ := exists_lt_between hay
    exact ⟨w, ⟨a, ha, hw⟩, hwy⟩⟩

/-- A directed future set is indecomposable. No separation axiom. -/
theorem isIndecomposableFuture_of_directed (h : C.IsFutureSet F) (hne : F.Nonempty)
    (hd : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, C.lt ⊤ z x ∧ C.lt ⊤ z y) : C.IsIndecomposableFuture F := by
  refine ⟨h, hne, fun A B hA hB hAB => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  have hAF : A ⊆ F := hAB ▸ subset_union_left
  have hBF : B ⊆ F := hAB ▸ subset_union_right
  obtain ⟨a, haF, haA⟩ := not_subset.1 fun hs => hcon.1 (hAF.antisymm hs)
  obtain ⟨b, hbF, hbB⟩ := not_subset.1 fun hs => hcon.2 (hBF.antisymm hs)
  obtain ⟨z, hz, hza, hzb⟩ := hd a haF b hbF
  rw [← hAB] at hz
  exact hz.elim (fun hz => haA (hA.mem_of_lt hz hza)) fun hz => hbB (hB.mem_of_lt hz hzb)

/-- An indecomposable future is directed. -/
theorem IsIndecomposableFuture.directed [T1Space M] (h : C.IsIndecomposableFuture F)
    (hx : x ∈ F) (hy : y ∈ F) : ∃ z ∈ F, C.lt ⊤ z x ∧ C.lt ⊤ z y := by
  have hu : C.Iplus ⊤ {z ∈ F | C.lt ⊤ z x} ∪ C.Iplus ⊤ {z ∈ F | ¬ C.lt ⊤ z x} = F := by
    refine Subset.antisymm (union_subset ?_ ?_) fun w hw => ?_
    · rintro w ⟨a, ha, haw⟩; exact h.isFutureSet.mem_of_lt ha.1 haw
    · rintro w ⟨a, ha, haw⟩; exact h.isFutureSet.mem_of_lt ha.1 haw
    · obtain ⟨a, ha, haw⟩ := h.isFutureSet.exists_lt hw
      by_cases hax : C.lt ⊤ a x
      · exact Or.inl ⟨a, ⟨ha, hax⟩, haw⟩
      · exact Or.inr ⟨a, ⟨ha, hax⟩, haw⟩
  rcases h.eq_or_eq _ _ (isFutureSet_Iplus _) (isFutureSet_Iplus _) hu with h1 | h1
  · rw [← h1] at hy
    obtain ⟨z, ⟨hz, hzx⟩, hzy⟩ := hy
    exact ⟨z, hz, hzx, hzy⟩
  · rw [← h1] at hx
    obtain ⟨z, ⟨-, hzx⟩, hzx'⟩ := hx
    exact absurd hzx' hzx

/-- **Indecomposable means directed.** Only the density of `≪` is used, which is a theorem on `T1`
spaces. -/
theorem isIndecomposableFuture_iff [T1Space M] : C.IsIndecomposableFuture F ↔
    C.IsFutureSet F ∧ F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, C.lt ⊤ z x ∧ C.lt ⊤ z y :=
  ⟨fun h => ⟨h.isFutureSet, h.nonempty, fun _ hx _ hy => h.directed hx hy⟩,
    fun h => isIndecomposableFuture_of_directed h.1 h.2.1 h.2.2⟩

/-- **`I⁺(x)` is an indecomposable future as soon as it is not empty**: by the gluing axiom, `x` is
then a limit of points of `I⁺(x)`. -/
theorem isIndecomposableFuture_Iplus_iff [T1Space M] :
    C.IsIndecomposableFuture (C.Iplus ⊤ {x}) ↔ (C.Iplus ⊤ {x}).Nonempty := by
  refine ⟨fun h => h.nonempty, fun h => isIndecomposableFuture_of_directed (isFutureSet_Iplus _) h
    fun a ha b hb => ?_⟩
  rw [Precausality.mem_Iplus_singleton] at ha hb
  obtain ⟨z, hz, hza, hzb⟩ := (AbsolutelyMinimal.mem_Zplus_iff C.absolutelyMinimal).2 h _
    (((C.isOpen_lt_left ⊤ a).inter (C.isOpen_lt_left ⊤ b)).mem_nhds ⟨ha, hb⟩)
  exact ⟨z, hz, hza, hzb⟩

/-- `I⁺` of a chain which goes to the past is an indecomposable future. -/
theorem isIndecomposableFuture_of_seq [T1Space M] {w : ℕ → M}
    (hw : ∀ n, C.lt ⊤ (w (n + 1)) (w n)) : C.IsIndecomposableFuture (C.Iplus ⊤ (range w)) := by
  have hmono : ∀ i j, i < j → C.lt ⊤ (w j) (w i) := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact hw i
    | succ n _ ih => exact C.lt_trans (hw n) ih
  refine isIndecomposableFuture_of_directed (isFutureSet_Iplus _)
    ⟨w 0, w 1, mem_range_self 1, hw 0⟩ ?_
  rintro a ⟨_, ⟨i, rfl⟩, hi⟩ b ⟨_, ⟨j, rfl⟩, hj⟩
  exact ⟨w (max i j + 1), ⟨_, mem_range_self (max i j + 2), hw _⟩,
    C.lt_trans (hmono _ _ (Nat.lt_succ_of_le (le_max_left i j))) hi,
    C.lt_trans (hmono _ _ (Nat.lt_succ_of_le (le_max_right i j))) hj⟩

/-- **In a separable space** an indecomposable future is `I⁺` of a sequence which goes to the
past. -/
theorem IsIndecomposableFuture.exists_seq [T1Space M] [SeparableSpace M]
    (h : C.IsIndecomposableFuture F) :
    ∃ w : ℕ → M, (∀ n, w n ∈ F) ∧ (∀ n, C.lt ⊤ (w (n + 1)) (w n)) ∧ F = C.Iplus ⊤ (range w) := by
  haveI : Nonempty M := ⟨h.nonempty.some⟩
  let d := denseSeq M
  -- the next point: before the last one, and before `d n` if it is in `F`
  have step : ∀ (n : ℕ) (p : F), ∃ q : F, C.lt ⊤ q p ∧ (d n ∈ F → C.lt ⊤ q (d n)) := fun n p => by
    by_cases hn : d n ∈ F
    · obtain ⟨z, hz, h1, h2⟩ := h.directed p.2 hn
      exact ⟨⟨z, hz⟩, h1, fun _ => h2⟩
    · obtain ⟨z, hz, h1⟩ := h.isFutureSet.exists_lt p.2
      exact ⟨⟨z, hz⟩, h1, fun h' => absurd h' hn⟩
  choose q hq hqd using step
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, ∀ n, w (n + 1) = q n (w n) :=
    ⟨fun n => Nat.rec (motive := fun _ => F) ⟨_, h.nonempty.some_mem⟩ (fun n p => q n p) n,
      fun _ => rfl⟩
  refine ⟨fun n => (w n).1, fun n => (w n).2, fun n => ?_, Subset.antisymm (fun y hy => ?_) ?_⟩
  · show C.lt ⊤ (w (n + 1) : M) (w n)
    rw [hw]; exact hq n (w n)
  · obtain ⟨x, hx, hxy⟩ := h.isFutureSet.exists_lt hy
    obtain ⟨_, ⟨hF, hly⟩, n, rfl⟩ := (denseRange_denseSeq M).inter_open_nonempty _
      (h.isFutureSet.isOpen.inter (C.isOpen_lt_left ⊤ y)) ⟨x, hx, hxy⟩
    refine ⟨w (n + 1), mem_range_self (f := fun n => (w n).1) (n + 1), C.lt_trans ?_ hly⟩
    rw [hw]; exact hqd n (w n) hF
  · rintro y ⟨_, ⟨n, rfl⟩, hny⟩
    exact h.isFutureSet.mem_of_lt (w n).2 hny

/-! ### The futures of the points -/

/-- With push-up, `J⁺(x)` closed and `I⁺(y)` not empty, the order is the inclusion of the futures. -/
theorem Iplus_subset_Iplus_iff [T1Space M] (hP : C.PushUp) (hcl : IsClosed (C.Jplus ⊤ {x}))
    (hne : (C.Iplus ⊤ {y}).Nonempty) : C.Iplus ⊤ {y} ⊆ C.Iplus ⊤ {x} ↔ C.le ⊤ x y := by
  refine ⟨fun h => ?_, fun h z hz => ?_⟩
  · have hy : y ∈ closure (C.Iplus ⊤ {y}) := mem_closure_iff_nhds.2 fun N hN => by
      rw [inter_comm]; exact (AbsolutelyMinimal.mem_Zplus_iff C.absolutelyMinimal).2 hne N hN
    have h1 : C.Iplus ⊤ {y} ⊆ C.Jplus ⊤ {x} := h.trans Iplus_subset_Jplus
    exact Precausality.mem_Jplus_singleton.1 (closure_minimal h1 hcl hy)
  · rw [Precausality.mem_Iplus_singleton] at hz ⊢
    exact (pushUp_iff.1 hP ⊤).2 h hz

/-- **`x ↦ I⁺(x)` is injective** on a causal spacetime with push-up, closed `J⁺(x)` and no empty
`I⁺(x)`. -/
theorem Iplus_injective [T1Space M] (hc : C.IsCausal) (hP : C.PushUp)
    (hcl : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hne : ∀ x, (C.Iplus ⊤ {x}).Nonempty) :
    Function.Injective fun x => C.Iplus ⊤ {x} := fun x y h =>
  hc ((Iplus_subset_Iplus_iff hP (hcl x) (hne y)).1 (h : C.Iplus ⊤ {x} = _).ge)
    ((Iplus_subset_Iplus_iff hP (hcl y) (hne x)).1 (h : C.Iplus ⊤ {x} = _).le)

/-- **An indecomposable future with a point before it is the future of a point**, if the diamonds are
compact, the `J⁻(w)` closed, and push-up holds. -/
theorem IsIndecomposableFuture.exists_eq_Iplus [T1Space M] (h : C.IsIndecomposableFuture F)
    (hP : C.PushUp) (hK : ∀ p q, IsCompact (C.diamond ⊤ p q))
    (hcl : ∀ w, IsClosed (C.Jminus ⊤ {w})) (hx : F ⊆ C.Jplus ⊤ {x}) :
    ∃ y, C.le ⊤ x y ∧ F = C.Iplus ⊤ {y} := by
  obtain ⟨w₀, hw₀⟩ := h.nonempty
  -- the sets `F ∩ I⁻(w)`, `w ∈ F`
  let T : F → Set M := fun w => {z ∈ F | C.lt ⊤ z w ∧ C.lt ⊤ z w₀}
  have hTne : ∀ w, (T w).Nonempty := fun w => by
    obtain ⟨z, hz, h1, h2⟩ := h.directed w.2 hw₀
    exact ⟨z, hz, h1, h2⟩
  have hTd : Directed (· ⊇ ·) fun w => closure (T w) := fun a b => by
    obtain ⟨z, hz, h1, h2⟩ := h.directed a.2 b.2
    exact ⟨⟨z, hz⟩, closure_mono fun t ht => ⟨ht.1, C.lt_trans ht.2.1 h1, ht.2.2⟩,
      closure_mono fun t ht => ⟨ht.1, C.lt_trans ht.2.1 h2, ht.2.2⟩⟩
  haveI : Nonempty F := ⟨⟨w₀, hw₀⟩⟩
  have hTK : ∀ w, T w ⊆ C.diamond ⊤ x w₀ := fun w z hz =>
    mem_diamond.2 ⟨Precausality.mem_Jplus_singleton.1 (hx hz.1), C.le_of_lt hz.2.2⟩
  obtain ⟨y, hyK, hy⟩ : (C.diamond ⊤ x w₀ ∩ ⋂ w, closure (T w)).Nonempty := by
    refine (hK x w₀).inter_iInter_nonempty _ (fun _ => isClosed_closure) fun s => ?_
    obtain ⟨w, hw⟩ := hTd.finset_le s
    obtain ⟨z, hz⟩ := hTne w
    exact ⟨z, hTK w hz, mem_iInter₂.2 fun i hi => hw i hi (subset_closure hz)⟩
  rw [mem_iInter] at hy
  have hle : ∀ w ∈ F, C.le ⊤ y w := fun w hw => by
    have h1 : T ⟨w, hw⟩ ⊆ C.Jminus ⊤ {w} := fun z hz =>
      Precausality.mem_Jminus_singleton.2 (C.le_of_lt hz.2.1)
    exact Precausality.mem_Jminus_singleton.1 (closure_minimal h1 (hcl w) (hy ⟨w, hw⟩))
  refine ⟨y, (mem_diamond.1 hyK).1, Subset.antisymm (fun w hw => ?_) fun z hz => ?_⟩
  · obtain ⟨w', hw', h1⟩ := h.isFutureSet.exists_lt hw
    exact Precausality.mem_Iplus_singleton.2 ((pushUp_iff.1 hP ⊤).2 (hle w' hw') h1)
  · obtain ⟨t, ht, htT⟩ := mem_closure_iff.1 (hy ⟨w₀, hw₀⟩) _ (C.isOpen_lt_left ⊤ z)
      (Precausality.mem_Iplus_singleton.1 hz)
    exact h.isFutureSet.mem_of_lt htT.1 ht

end Causality

/-! ### The chronological relation of the completion, and an obstruction -/

/-- The indecomposable futures of `C`: the points and the ideal points. -/
structure IdealFuture (C : Causality M) where
  /-- The future. -/
  carrier : Set M
  isIndecomposableFuture : C.IsIndecomposableFuture carrier

namespace IdealFuture

variable {C : Causality M}

/-- `F ≪ G`: some `x ∈ F` has `G ⊆ I⁺(x)`. -/
def IdealLt (F G : IdealFuture C) : Prop := ∃ x ∈ F.carrier, G.carrier ⊆ C.Iplus ⊤ {x}

/-- The points which are before `F` with room: `a ≪ a'` and `F ⊆ I⁺(a')`. In the completion it is
the past of `F` (`idealLt_point_iff`). -/
def commonPast (F : IdealFuture C) : Set M := {a | ∃ a', C.lt ⊤ a a' ∧ F.carrier ⊆ C.Iplus ⊤ {a'}}

/-- The point `x`, in the completion. -/
def point [T1Space M] (x : M) (hx : (C.Iplus ⊤ {x}).Nonempty) : IdealFuture C :=
  ⟨C.Iplus ⊤ {x}, Causality.isIndecomposableFuture_Iplus_iff.2 hx⟩

theorem idealLt_point_iff [T1Space M] {x : M} (hx : (C.Iplus ⊤ {x}).Nonempty)
    {F : IdealFuture C} : IdealLt (point x hx) F ↔ x ∈ F.commonPast :=
  exists_congr fun a => by rw [point, Precausality.mem_Iplus_singleton]

/-- **An obstruction to the completion by futures alone.** Suppose that the set of the indecomposable
futures has a `T1` topology and a causality, whose chronological relation is `IdealLt`. Then the
common past of each `F` is directed: it is an indecomposable past, or empty. Nothing is asked of the
topology, not even that it be that of `M` on the points of `M`. -/
theorem exists_common_of_causality [T1Space M] [TopologicalSpace (IdealFuture C)]
    [T1Space (IdealFuture C)] (D : Causality (IdealFuture C))
    (hD : ∀ F G, D.lt ⊤ F G ↔ IdealLt F G) {F : IdealFuture C} {a b : M}
    (ha : a ∈ F.commonPast) (hb : b ∈ F.commonPast) :
    ∃ c ∈ F.commonPast, C.lt ⊤ a c ∧ C.lt ⊤ b c := by
  have hne : ∀ {a}, a ∈ F.commonPast → (C.Iplus ⊤ {a}).Nonempty := fun ⟨a', h, _⟩ =>
    ⟨a', Precausality.mem_Iplus_singleton.2 h⟩
  have ha' := (hD _ _).2 ((idealLt_point_iff (hne ha)).2 ha)
  have hb' := (hD _ _).2 ((idealLt_point_iff (hne hb)).2 hb)
  -- `F` is a limit of its past, by the gluing axiom
  obtain ⟨R, hRF, hRa, hRb⟩ := (Causality.AbsolutelyMinimal.mem_Zminus_iff D.absolutelyMinimal).2
    ⟨_, Precausality.mem_Iminus_singleton.2 ha'⟩ _
    (((D.isOpen_lt_right ⊤ _).inter (D.isOpen_lt_right ⊤ _)).mem_nhds ⟨ha', hb'⟩)
  obtain ⟨c, hc, hFc⟩ := (hD _ _).1 (Precausality.mem_Iminus_singleton.1 hRF)
  obtain ⟨a₁, ha₁, hRa₁⟩ := (idealLt_point_iff (hne ha)).1 ((hD _ _).1 hRa)
  obtain ⟨b₁, hb₁, hRb₁⟩ := (idealLt_point_iff (hne hb)).1 ((hD _ _).1 hRb)
  obtain ⟨c', hc', hcc'⟩ := R.isIndecomposableFuture.isFutureSet.exists_lt hc
  exact ⟨c', ⟨c, hcc', hFc⟩, C.lt_trans ha₁ (Precausality.mem_Iplus_singleton.1 (hRa₁ hc')),
    C.lt_trans hb₁ (Precausality.mem_Iplus_singleton.1 (hRb₁ hc'))⟩

end IdealFuture

end Causal
