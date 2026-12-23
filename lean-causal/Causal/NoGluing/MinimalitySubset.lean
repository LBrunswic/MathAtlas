import Causal.NoGluing.Basic
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Which open subsets inherit the absolute minimality of every precausality

Programme target `T-abs-minimality-subset` (`programme/roadmap.toml`; DEC-172, OQ-15, DEC-308). The
objects are precausalities; the examples built here do not glue, so none is a causality. ETT-layer imports
only. Not marked: `rem:minimalite_non_hereditaire` — `ETT.tex:485`, whose last sentence needs a
hypothesis on `M` which the paper does not name.

> The obstruction is structural. For $\U$ open and $\mathcal O$ an open cover of $M$, restriction
> commutes with generation […] quantifying over arbitrarily fine covers of $\U$ this forces
> $\overline\U\cap(M\setminus \U)=\emptyset$, i.e. $\U$ clopen. Absolute minimality is hereditary
> only for clopen subsets.

The subset reading (DEC-172): every open `U ⊂ M` which is not clopen has a precausality, absolutely
minimal on `M` and not absolutely minimal on `U`.

* **The covers** — on a Hausdorff `M`, every open cover of `U` is refined by the trace of an open cover
  of `M` iff `U` is clopen (`forall_cover_refined_iff_isClopen`): the sentence « quantifying over
  arbitrarily fine covers […] `U` clopen ». It does not give the last sentence, which is about
  precausalities: on `{0} ∪ {1/(n+1)}` some covers of `U` are out of reach, and every
  absolutely minimal precausality is so on `U` all the same.
* **The line**, `U = ]0, +∞[` — `twoTrackLine`, its relation `twoTrackLine_le_iff`,
  `twoTrackLine_absolutelyMinimal`, `twoTrackLine_not_absolutelyMinimalOn`. One moves along the
  rationals, or along the irrationals, and jumps from `x` in the first to `y` in the second when `W`
  contains `]0, max(x, y)]`. A cover of `ℝ` has a member around `0`, where the jump is made;
  `]0, +∞[` is covered by open sets which contain no `]0, ε[`.
* **The reading is true** on a Hausdorff, locally path-connected `M`
  (`exists_absolutelyMinimal_not_on_of_locPathConnected`) and on a T1, completely regular, locally
  connected `M` (`exists_absolutelyMinimal_not_on_of_t35`), for every open `U` which is not closed.
  With the clopen half, `U` inherits the absolute minimality of every precausality iff it is clopen
  (`forall_absolutelyMinimalOn_iff_isClopen_of_locPathConnected`, `…_of_t35`).
* **It is false in general**, for second countable Hausdorff spaces too, the class of the paper
  (`ETT.tex:255`) — when the clopen sets are a basis of the topology, every open subset inherits
  (`Precausality.AbsolutelyMinimal.absolutelyMinimalOn_of_clopen_basis`); so it is on
  `{0} ∪ {1/(n+1)} ⊂ ℝ`, compact, Hausdorff and second countable, with the complement of `0`, not
  closed (`exists_not_isClosed_forall_absolutelyMinimalOn`). The Hausdorff hypothesis cannot be dropped
  either (`sierpinski_forall_absolutelyMinimalOn`).

The construction is `twoTrack`: two disjoint tracks `A`, `B` which meet every non-empty open subset of
a component `U₀` of `U`, and a family `𝒟` of connected open subsets of `U₀` which shrinks into every
cover of `M` and is avoided by some cover of `U`. The tracks come from `exists_disjoint_tracks` (Zorn)
and the rational and irrational values of a real function (`exists_disjoint_values`).

## Hypothesis checklist

| `rem:minimalite_non_hereditaire` | here |
|---|---|
| `M` a topological space | ⚠ strengthened: Hausdorff and locally path-connected, or T1, completely regular and locally connected; false for a second countable, compact, Hausdorff `M` |
| "the covers of `U` reachable from covers of `M`" | ✓ `M` Hausdorff, as every topological spacetime |
| `U` open, not clopen | ✓ carried: `¬ IsClosed U` for `U : Opens M` |
| the precausality is not prescribed | ✓ existential; it has besides an open chronology and axiom (c) |

## SCOPE (disclosed)

* The chronology of `twoTrack` is empty: absolute minimality fails on `U` by the relation `≤` only.
* Not decided: Hausdorff locally connected spaces in neither class; which open subsets of a space that
  is not locally connected inherit. Absence of a clopen basis is not claimed to be enough.
* The paper passes from the covers to the precausalities with no argument. That step fails
  on `{0} ∪ {1/(n+1)}`; on the spaces of the two theorems `twoTrack` supplies it.
* For one precausality the last sentence is false (`timelikeLine_rules_out_per_precausality_reading`),
  and a causality is absolutely minimal on every open subset (DEC-308): the sentence is about all the
  precausalities of `M` at once.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

/-! ### The covers -/

/-- **The covers of `U` reachable from covers of `M`** (`rem:minimalite_non_hereditaire`,
`ETT.tex:486`): on a Hausdorff space, every open cover of the open `U` is refined by the trace on `U`
of an open cover of `M` if and only if `U` is clopen. This is about covers only, and holds with no
connectedness. The empty members of the trace are left out: when `U` is empty, `S` may be empty. -/
theorem forall_cover_refined_iff_isClopen [T2Space M] (U : Opens M) :
    (∀ S : Set (Opens M), (∀ x ∈ U, ∃ O ∈ S, x ∈ O) →
      ∃ T : Set (Opens M), (∀ x : M, ∃ O ∈ T, x ∈ O) ∧
        ∀ O ∈ T, ((O ⊓ U : Opens M) : Set M).Nonempty → ∃ N ∈ S, O ⊓ U ≤ N) ↔
      IsClopen (U : Set M) := by
  constructor
  · refine fun h => ⟨isClosed_of_closure_subset fun p hp => ?_, U.isOpen⟩
    by_contra hpU
    obtain ⟨T, hT, hTS⟩ := h {N : Opens M | ∃ G : Set M, IsOpen G ∧ p ∈ G ∧ Disjoint (N : Set M) G}
      fun x hx => by
        obtain ⟨N, G, hN, hG, hxN, hpG, hd⟩ :=
          t2_separation (show x ≠ p from fun h => hpU (h ▸ hx))
        exact ⟨⟨N, hN⟩, ⟨G, hG, hpG, hd⟩, hxN⟩
    obtain ⟨O, hO, hpO⟩ := hT p
    obtain ⟨N, ⟨G, hG, hpG, hd⟩, hN⟩ := hTS O hO (mem_closure_iff.1 hp O O.isOpen hpO)
    obtain ⟨z, ⟨hzO, hzG⟩, hzU⟩ := mem_closure_iff.1 hp _ (O.isOpen.inter hG) ⟨hpO, hpG⟩
    exact disjoint_left.1 hd (hN ⟨hzO, hzU⟩) hzG
  · intro hU S hS
    refine ⟨insert ⟨(U : Set M)ᶜ, hU.compl.isOpen⟩ S, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ U
      · obtain ⟨O, hO, hxO⟩ := hS x hx
        exact ⟨O, mem_insert_of_mem _ hO, hxO⟩
      · exact ⟨_, mem_insert _ _, hx⟩
    · rintro O (rfl | hO) ⟨z, hzO, hzU⟩
      · exact (hzO hzU).elim
      · exact ⟨O, hO, inf_le_left⟩

/-! ### The two-track precausality -/

/-- `x` and `y` lie in a common preconnected subset of `W ∩ U₀`. -/
def TrackJoined (U₀ : Set M) (W : Opens M) (x y : M) : Prop :=
  ∃ C : Set M, IsPreconnected C ∧ C ⊆ W ∩ U₀ ∧ x ∈ C ∧ y ∈ C

/-- `x` and `y` lie in a common preconnected subset of `W ∩ U₀` which contains a member of `𝒟`. -/
def TrackJump (U₀ : Set M) (𝒟 : Set (Set M)) (W : Opens M) (x y : M) : Prop :=
  ∃ C : Set M, IsPreconnected C ∧ C ⊆ W ∩ U₀ ∧ x ∈ C ∧ y ∈ C ∧ ∃ D ∈ 𝒟, D ⊆ C

section Joined

variable {U₀ : Set M} {𝒟 : Set (Set M)} {V W : Opens M} {x y z : M}

theorem TrackJoined.symm (h : TrackJoined U₀ W x y) : TrackJoined U₀ W y x := by
  obtain ⟨C, hC, hCW, hx, hy⟩ := h
  exact ⟨C, hC, hCW, hy, hx⟩

theorem TrackJoined.trans (h : TrackJoined U₀ W x y) (h' : TrackJoined U₀ W y z) :
    TrackJoined U₀ W x z := by
  obtain ⟨C, hC, hCW, hx, hy⟩ := h
  obtain ⟨C', hC', hCW', hy', hz⟩ := h'
  exact ⟨C ∪ C', hC.union y hy hy' hC', union_subset hCW hCW', Or.inl hx, Or.inr hz⟩

theorem TrackJoined.jump (h : TrackJoined U₀ W x y) (h' : TrackJump U₀ 𝒟 W y z) :
    TrackJump U₀ 𝒟 W x z := by
  obtain ⟨C, hC, hCW, hx, hy⟩ := h
  obtain ⟨C', hC', hCW', hy', hz, D, hD, hDC⟩ := h'
  exact ⟨C ∪ C', hC.union y hy hy' hC', union_subset hCW hCW', Or.inl hx, Or.inr hz, D, hD,
    hDC.trans subset_union_right⟩

theorem TrackJump.symm (h : TrackJump U₀ 𝒟 W x y) : TrackJump U₀ 𝒟 W y x := by
  obtain ⟨C, hC, hCW, hx, hy, h⟩ := h
  exact ⟨C, hC, hCW, hy, hx, h⟩

theorem TrackJump.joined (h : TrackJump U₀ 𝒟 W x y) (h' : TrackJoined U₀ W y z) :
    TrackJump U₀ 𝒟 W x z := (h'.symm.jump h.symm).symm

theorem TrackJoined.mono (hVW : V ≤ W) (h : TrackJoined U₀ V x y) : TrackJoined U₀ W x y := by
  obtain ⟨C, hC, hCW, h⟩ := h
  exact ⟨C, hC, hCW.trans (inter_subset_inter_left _ hVW), h⟩

theorem TrackJump.mono (hVW : V ≤ W) (h : TrackJump U₀ 𝒟 V x y) : TrackJump U₀ 𝒟 W x y := by
  obtain ⟨C, hC, hCW, h⟩ := h
  exact ⟨C, hC, hCW.trans (inter_subset_inter_left _ hVW), h⟩

theorem TrackJoined.mem (h : TrackJoined U₀ W x y) : x ∈ W ∧ y ∈ W := by
  obtain ⟨C, -, hCW, hx, hy⟩ := h
  exact ⟨(hCW hx).1, (hCW hy).1⟩

theorem TrackJump.mem (h : TrackJump U₀ 𝒟 W x y) : x ∈ W ∧ y ∈ W := by
  obtain ⟨C, -, hCW, hx, hy, -⟩ := h
  exact ⟨(hCW hx).1, (hCW hy).1⟩

end Joined

/-- The **two-track precausality**. Two disjoint sets `A`, `B` are the tracks, `𝒟` is a family of
subsets of `U₀`. In an open `W`, one moves along `A`, or along `B`, inside a preconnected subset of
`W ∩ U₀`; one jumps from `A` to `B`, never back, inside a preconnected subset of `W ∩ U₀` which
contains a member of `𝒟`. The chronology is empty. -/
def twoTrack (A B U₀ : Set M) (𝒟 : Set (Set M)) (hAB : Disjoint A B) : Precausality M where
  le W x y := (x = y ∧ x ∈ W) ∨ (x ∈ A ∧ y ∈ A ∧ TrackJoined U₀ W x y) ∨
    (x ∈ B ∧ y ∈ B ∧ TrackJoined U₀ W x y) ∨ (x ∈ A ∧ y ∈ B ∧ TrackJump U₀ 𝒟 W x y)
  lt _ _ _ := False
  le_mem_left := by
    rintro W x y (⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩)
    exacts [h, h.mem.1, h.mem.1, h.mem.1]
  le_mem_right := by
    rintro W x y (⟨rfl, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩)
    exacts [h, h.mem.2, h.mem.2, h.mem.2]
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := Or.inl ⟨rfl, h⟩
  le_trans := by
    have hne : ∀ {y}, y ∈ B → y ∈ A → False := fun hB hA => disjoint_left.1 hAB hA hB
    rintro W x y z (⟨rfl, -⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩) h'
    · exact h'
    · rcases h' with ⟨rfl, -⟩ | ⟨-, hz, h'⟩ | ⟨hy', -, -⟩ | ⟨-, hz, h'⟩
      · exact Or.inr (Or.inl ⟨hx, hy, h⟩)
      · exact Or.inr (Or.inl ⟨hx, hz, h.trans h'⟩)
      · exact (hne hy' hy).elim
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hz, h.jump h'⟩))
    · rcases h' with ⟨rfl, -⟩ | ⟨hy', -, -⟩ | ⟨-, hz, h'⟩ | ⟨hy', -, -⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, h⟩))
      · exact (hne hy hy').elim
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hz, h.trans h'⟩))
      · exact (hne hy hy').elim
    · rcases h' with ⟨rfl, -⟩ | ⟨hy', -, -⟩ | ⟨-, hz, h'⟩ | ⟨hy', -, -⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, h⟩))
      · exact (hne hy hy').elim
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hz, h.joined h'⟩))
      · exact (hne hy hy').elim
  lt_trans h _ := h.elim
  le_mono := by
    rintro U V hVU x y (⟨rfl, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact Or.inl ⟨rfl, hVU h⟩
    · exact Or.inr (Or.inl ⟨hx, hy, h.mono hVU⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, h.mono hVU⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, h.mono hVU⟩))
  lt_mono _ _ _ h := h

section TwoTrack

variable {A B U₀ : Set M} {𝒟 : Set (Set M)} {hAB : Disjoint A B}

/-- The two-track precausality satisfies axiom (c) and has an open chronology: it is empty. -/
theorem twoTrack_openChronology : (twoTrack A B U₀ 𝒟 hAB).OpenChronology where
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp [twoTrack]
  isOpen_lt_left _ _ := by simp [twoTrack]

/-- Along one track `T`, which meets every non-empty open subset of `U₀`, two points of a
preconnected subset of `W ∩ U₀` are joined by a chain of steps localised in a cover. -/
theorem transGen_track [LocallyConnectedSpace M] {T : Set M} (hU₀ : IsOpen U₀)
    (hT : ∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ T).Nonempty)
    {S : Set (Opens M)} (hS : ∀ x : M, ∃ O ∈ S, x ∈ O) {W : Opens M} {R : Opens M → M → M → Prop}
    (hR : ∀ (V : Opens M) (a b : M), a ∈ T → b ∈ T → TrackJoined U₀ V a b → R V a b)
    {x y : M} (hx : x ∈ T) (hy : y ∈ T) (h : TrackJoined U₀ W x y) :
    TransGen (fun a b => ∃ O ∈ S, R (W ⊓ O) a b) x y := by
  have hN : ∀ z ∈ (W : Set M) ∩ U₀, ∃ N : Set M, IsOpen N ∧ IsPreconnected N ∧ z ∈ N ∧
      N ⊆ U₀ ∧ ∃ O ∈ S, N ⊆ (W ⊓ O : Opens M) := by
    intro z hz
    obtain ⟨O, hO, hzO⟩ := hS z
    have hop : IsOpen (((W ⊓ O : Opens M) : Set M) ∩ U₀) := (W ⊓ O).isOpen.inter hU₀
    have hzm : z ∈ ((W ⊓ O : Opens M) : Set M) ∩ U₀ := ⟨⟨hz.1, hzO⟩, hz.2⟩
    exact ⟨_, hop.connectedComponentIn, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hzm, (connectedComponentIn_subset _ _).trans inter_subset_right,
      O, hO, (connectedComponentIn_subset _ _).trans inter_subset_left⟩
  choose! N hNo hNc hzN hNU O hOS hNO using hN
  have step : ∀ z ∈ (W : Set M) ∩ U₀, ∀ a ∈ N z ∩ T, ∀ b ∈ N z ∩ T,
      TransGen (fun a b => ∃ O ∈ S, R (W ⊓ O) a b) a b := fun z hz a ha b hb =>
    TransGen.single ⟨O z, hOS z hz, hR _ a b ha.2 hb.2
      ⟨N z, hNc z hz, subset_inter (hNO z hz) (hNU z hz), ha.1, hb.1⟩⟩
  obtain ⟨C, hC, hCW, hxC, hyC⟩ := h
  refine hC.induction₂ (fun z w => (∀ a ∈ N z ∩ T, ∀ b ∈ N w ∩ T,
      TransGen (fun a b => ∃ O ∈ S, R (W ⊓ O) a b) a b) ∧ (∀ a ∈ N z ∩ T, ∀ b ∈ N w ∩ T,
      TransGen (fun a b => ∃ O ∈ S, R (W ⊓ O) a b) b a)) ?_ ?_ ?_ hxC hyC |>.1
    x ⟨hzN x (hCW hxC), hx⟩ y ⟨hzN y (hCW hyC), hy⟩
  · intro z hz
    have hzm := hCW hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hNo z hzm).mem_nhds (hzN z hzm)),
      self_mem_nhdsWithin] with w hw hwC
    have hwm := hCW hwC
    obtain ⟨c, hc, hcT⟩ := hT (N z ∩ N w) ((hNo z hzm).inter (hNo w hwm))
      ⟨w, hw, hzN w hwm⟩ (inter_subset_left.trans (hNU z hzm))
    exact ⟨fun a ha b hb => (step z hzm a ha c ⟨hc.1, hcT⟩).trans (step w hwm c ⟨hc.2, hcT⟩ b hb),
      fun a ha b hb => (step w hwm b hb c ⟨hc.2, hcT⟩).trans (step z hzm c ⟨hc.1, hcT⟩ a ha)⟩
  · intro z w t _ hw _ h₁ h₂
    have hwm := hCW hw
    obtain ⟨c, hc⟩ := hT (N w) (hNo w hwm) ⟨w, hzN w hwm⟩ (hNU w hwm)
    exact ⟨fun a ha b hb => (h₁.1 a ha c hc).trans (h₂.1 c hc b hb),
      fun a ha b hb => (h₂.2 c hc b hb).trans (h₁.2 a ha c hc)⟩
  · exact fun z w _ _ h => ⟨fun a ha b hb => h.2 b hb a ha, fun a ha b hb => h.1 b hb a ha⟩

/-- **The two-track precausality is absolutely minimal on `M`**, when `M` is locally connected, the
tracks meet every non-empty open subset of the open set `U₀`, and `𝒟` is a family of non-empty,
preconnected, open subsets of `U₀` which shrinks into every open cover of `M`. -/
theorem twoTrack_absolutelyMinimal [LocallyConnectedSpace M] (hU₀ : IsOpen U₀)
    (hA : ∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ A).Nonempty)
    (hB : ∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ B).Nonempty)
    (hD : ∀ D ∈ 𝒟, IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ U₀)
    (hshrink : ∀ D ∈ 𝒟, ∀ S : Set (Opens M), (∀ x : M, ∃ O ∈ S, x ∈ O) →
      ∃ O ∈ S, ∃ D' ∈ 𝒟, D' ⊆ D ∩ O) :
    (twoTrack A B U₀ 𝒟 hAB).AbsolutelyMinimal := by
  refine Precausality.absolutelyMinimal_iff.2 fun S hS W _ x y => ⟨?_, fun h => h.elim⟩
  have hS' : ∀ x : M, ∃ O ∈ S, x ∈ O := fun x => hS x trivial
  have trackA : ∀ {a b}, a ∈ A → b ∈ A → TrackJoined U₀ W a b →
      TransGen (fun a b => ∃ O ∈ S, (twoTrack A B U₀ 𝒟 hAB).le (W ⊓ O) a b) a b :=
    fun ha hb h => transGen_track (R := (twoTrack A B U₀ 𝒟 hAB).le) hU₀ hA hS'
      (fun V a b ha hb h => Or.inr (Or.inl ⟨ha, hb, h⟩)) ha hb h
  have trackB : ∀ {a b}, a ∈ B → b ∈ B → TrackJoined U₀ W a b →
      TransGen (fun a b => ∃ O ∈ S, (twoTrack A B U₀ 𝒟 hAB).le (W ⊓ O) a b) a b :=
    fun ha hb h => transGen_track (R := (twoTrack A B U₀ 𝒟 hAB).le) hU₀ hB hS'
      (fun V a b ha hb h => Or.inr (Or.inr (Or.inl ⟨ha, hb, h⟩))) ha hb h
  rintro (⟨rfl, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, C, hC, hCW, hxC, hyC, D, hDD, hDC⟩)
  · obtain ⟨O, hO, hxO⟩ := hS' x
    exact TransGen.single ⟨O, hO, Or.inl ⟨rfl, h, hxO⟩⟩
  · exact trackA hx hy h
  · exact trackB hx hy h
  · obtain ⟨O, hO, D', hD', hsub⟩ := hshrink D hDD S hS'
    obtain ⟨hD'o, hD'c, hD'n, hD'U⟩ := hD D' hD'
    obtain ⟨a, haD, haA⟩ := hA D' hD'o hD'n hD'U
    obtain ⟨b, hbD, hbB⟩ := hB D' hD'o hD'n hD'U
    refine (trackA hx haA ⟨C, hC, hCW, hxC, hDC (hsub haD).1⟩).trans (TransGen.head
      ⟨O, hO, Or.inr (Or.inr (Or.inr ⟨haA, hbB, D', hD'c, ?_, haD, hbD, D', hD', subset_rfl⟩))⟩
      (trackB hbB hy ⟨C, hC, hCW, hDC (hsub hbD).1, hyC⟩))
    exact fun z hz => ⟨⟨(hCW (hDC (hsub hz).1)).1, (hsub hz).2⟩, hD'U hz⟩

/-- **The two-track precausality is not absolutely minimal on `U ⊇ U₀`**, when `𝒟` is not empty and
every point of `U` has an open neighbourhood containing no member of `𝒟`. -/
theorem twoTrack_not_absolutelyMinimalOn {U : Opens M} (hU₀ : IsOpen U₀) (hU₀U : U₀ ⊆ U)
    (hA : ∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ A).Nonempty)
    (hB : ∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ B).Nonempty)
    (hD : ∀ D ∈ 𝒟, IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ U₀) (hne : 𝒟.Nonempty)
    (havoid : ∀ x ∈ U, ∃ O : Opens M, x ∈ O ∧ ∀ D ∈ 𝒟, ¬ D ⊆ O) :
    ¬ (twoTrack A B U₀ 𝒟 hAB).AbsolutelyMinimalOn U := by
  intro h
  obtain ⟨D, hDD⟩ := hne
  obtain ⟨hDo, hDc, hDn, hDU⟩ := hD D hDD
  obtain ⟨a, haD, haA⟩ := hA D hDo hDn hDU
  obtain ⟨b, hbD, hbB⟩ := hB D hDo hDn hDU
  have hcov : ∀ x ∈ U, ∃ O ∈ {O : Opens M | ∀ D ∈ 𝒟, ¬ D ⊆ (O : Set M)}, x ∈ O := fun x hx => by
    obtain ⟨O, hxO, hO⟩ := havoid x hx
    exact ⟨O, hO, hxO⟩
  have hch := (h _ hcov ⟨U₀, hU₀⟩ hU₀U a b).1 (Or.inr (Or.inr (Or.inr
    ⟨haA, hbB, D, hDc, subset_inter hDU hDU, haD, hbD, D, hDD, subset_rfl⟩)))
  have key : ∀ c, TransGen (fun a b => ∃ O ∈ {O : Opens M | ∀ D ∈ 𝒟, ¬ D ⊆ (O : Set M)},
      (twoTrack A B U₀ 𝒟 hAB).le (⟨U₀, hU₀⟩ ⊓ O) a b) a c → c ∈ A := by
    have one : ∀ p q, p ∈ A → (∃ O ∈ {O : Opens M | ∀ D ∈ 𝒟, ¬ D ⊆ (O : Set M)},
        (twoTrack A B U₀ 𝒟 hAB).le (⟨U₀, hU₀⟩ ⊓ O) p q) → q ∈ A := by
      rintro p q hp ⟨O, hO, ⟨rfl, -⟩ | ⟨-, hq, -⟩ | ⟨hp', -, -⟩ |
        ⟨-, -, C, -, hCW, -, -, D', hD', hDC⟩⟩
      · exact hp
      · exact hq
      · exact (disjoint_left.1 hAB hp hp').elim
      · exact (hO D' hD' fun z hz => (hCW (hDC hz)).1.2).elim
    intro c hc
    induction hc with
    | single h => exact one _ _ haA h
    | tail _ h ih => exact one _ _ ih h
  exact disjoint_left.1 hAB (key b hch) hbB

end TwoTrack

/-! ### The line and the half-line -/

/-- The two-track line: the tracks are the rationals and the irrationals of `]0, +∞[`, and the jump
is at `0⁺`. -/
def twoTrackLine : Precausality ℝ :=
  twoTrack (range ((↑) : ℚ → ℝ)) {x | Irrational x} (Ioi 0) {D | ∃ ε > (0 : ℝ), D = Ioo 0 ε}
    (disjoint_left.2 fun _ hx hx' => hx' hx)

/-- The causal relation of the two-track line, explicitly. -/
theorem twoTrackLine_le_iff {W : Opens ℝ} {x y : ℝ} :
    twoTrackLine.le W x y ↔ (x = y ∧ x ∈ W) ∨
      (x ∈ range ((↑) : ℚ → ℝ) ∧ y ∈ range ((↑) : ℚ → ℝ) ∧ 0 < x ∧ 0 < y ∧
        uIcc x y ⊆ (W : Set ℝ)) ∨
      (Irrational x ∧ Irrational y ∧ 0 < x ∧ 0 < y ∧ uIcc x y ⊆ (W : Set ℝ)) ∨
      (x ∈ range ((↑) : ℚ → ℝ) ∧ Irrational y ∧ 0 < x ∧ 0 < y ∧
        Ioc 0 (max x y) ⊆ (W : Set ℝ)) := by
  have hJ : TrackJoined (Ioi 0) W x y ↔ 0 < x ∧ 0 < y ∧ uIcc x y ⊆ (W : Set ℝ) := by
    constructor
    · rintro ⟨C, hC, hCW, hx, hy⟩
      exact ⟨(hCW hx).2, (hCW hy).2, fun z hz => (hCW (hC.ordConnected.uIcc_subset hx hy hz)).1⟩
    · rintro ⟨hx, hy, h⟩
      exact ⟨uIcc x y, isPreconnected_uIcc,
        fun z hz => ⟨h hz, (lt_min hx hy).trans_le hz.1⟩, left_mem_uIcc, right_mem_uIcc⟩
  have hK : TrackJump (Ioi 0) {D | ∃ ε > (0 : ℝ), D = Ioo 0 ε} W x y ↔
      0 < x ∧ 0 < y ∧ Ioc 0 (max x y) ⊆ (W : Set ℝ) := by
    constructor
    · rintro ⟨C, hC, hCW, hx, hy, _, ⟨ε, hε, rfl⟩, hDC⟩
      refine ⟨(hCW hx).2, (hCW hy).2, fun z hz => ?_⟩
      have hm : max x y ∈ C := by rcases max_choice x y with h | h <;> rw [h] <;> assumption
      have hz' : min z (ε / 2) ∈ C :=
        hDC ⟨lt_min hz.1 (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
      exact (hCW (hC.ordConnected.out hz' hm ⟨min_le_left _ _, hz.2⟩)).1
    · rintro ⟨hx, hy, h⟩
      exact ⟨Ioc 0 (max x y), isPreconnected_Ioc, fun z hz => ⟨h hz, hz.1⟩,
        ⟨hx, le_max_left _ _⟩, ⟨hy, le_max_right _ _⟩, _, ⟨_, lt_max_of_lt_left hx, rfl⟩,
        Ioo_subset_Ioc_self⟩
  change (_ ∨ (_ ∧ _ ∧ TrackJoined _ _ _ _) ∨ (_ ∧ _ ∧ TrackJoined _ _ _ _) ∨
    (_ ∧ _ ∧ TrackJump _ _ _ _ _)) ↔ _
  rw [hJ, hK]
  rfl

theorem twoTrackLine_lt {W : Opens ℝ} {x y : ℝ} : ¬ twoTrackLine.lt W x y := id

private theorem line_ends : ∀ D ∈ {D : Set ℝ | ∃ ε > (0 : ℝ), D = Ioo 0 ε},
    IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ Ioi 0 := by
  rintro _ ⟨ε, hε, rfl⟩
  exact ⟨isOpen_Ioo, isPreconnected_Ioo, nonempty_Ioo.2 hε, fun _ h => h.1⟩

private theorem line_rat (G : Set ℝ) (hG : IsOpen G) (hne : G.Nonempty) (_ : G ⊆ Ioi 0) :
    (G ∩ range ((↑) : ℚ → ℝ)).Nonempty :=
  (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty G hG hne

private theorem line_irr (G : Set ℝ) (hG : IsOpen G) (hne : G.Nonempty) (_ : G ⊆ Ioi 0) :
    (G ∩ {x | Irrational x}).Nonempty :=
  dense_irrational.inter_open_nonempty G hG hne

/-- The two-track line is absolutely minimal on `ℝ`. -/
theorem twoTrackLine_absolutelyMinimal : twoTrackLine.AbsolutelyMinimal := by
  refine twoTrack_absolutelyMinimal isOpen_Ioi line_rat line_irr line_ends ?_
  rintro _ ⟨ε, hε, rfl⟩ S hS
  obtain ⟨O, hO, h0⟩ := hS 0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 O.isOpen 0 h0
  refine ⟨O, hO, _, ⟨min ε δ, lt_min hε hδ, rfl⟩, fun z hz => ⟨⟨hz.1, hz.2.trans_le
    (min_le_left _ _)⟩, hsub ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
  exact hz.2.trans_le (min_le_right _ _)

/-- The two-track line is not absolutely minimal on `]0, +∞[`. -/
theorem twoTrackLine_not_absolutelyMinimalOn :
    ¬ twoTrackLine.AbsolutelyMinimalOn ⟨Ioi 0, isOpen_Ioi⟩ := by
  refine twoTrack_not_absolutelyMinimalOn isOpen_Ioi subset_rfl line_rat line_irr line_ends
    ⟨_, 1, one_pos, rfl⟩ fun x hx => ?_
  have hx : (0 : ℝ) < x := hx
  refine ⟨⟨Ioi (x / 2), isOpen_Ioi⟩, half_lt_self hx, ?_⟩
  rintro _ ⟨ε, hε, rfl⟩ hsub
  have h1 : min (ε / 2) (x / 2) ∈ Ioi (x / 2) :=
    hsub ⟨lt_min (half_pos hε) (half_pos hx), (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  exact (min_le_right (ε / 2) (x / 2)).not_gt h1

/-! ### Two disjoint tracks -/

/-- For a continuous non-constant real function `g` on a preconnected, locally connected space:
rational and irrational values, taken at points where `g` is not locally constant. -/
theorem exists_disjoint_values {X : Type v} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {g : X → ℝ} (hg : Continuous g) {p q : X} (hpq : g p ≠ g q) :
    ∃ A B : Set X, A.Nonempty ∧ A ⊆ closure B ∧ B ⊆ closure A ∧
      ∀ a ∈ A, ∀ b ∈ B, g a ≠ g b := by
  let E : Set X := {x | ¬ ∀ᶠ y in 𝓝 x, g y = g x}
  have key : ∀ N : Set X, IsPreconnected N → (∃ a ∈ N, ∃ b ∈ N, g a ≠ g b) →
      ∀ T : Set ℝ, Dense T → ∃ y ∈ N, y ∈ E ∧ g y ∈ T := by
    intro N hN ⟨a, ha, b, hb, hab⟩ T hT
    wlog hlt : g a < g b generalizing a b
    · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    obtain ⟨s, hsT, hs⟩ := hT.exists_between hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc, hcs⟩ := hN.intermediate_value ha hb hg.continuousOn ⟨hs.1.le, hs.2.le⟩
    have hint : ∀ y ∈ N, g y = s → y ∈ interior {z | g z = s} := by
      intro y hy hys
      have : ¬ y ∈ E := fun hE => hcon y hy hE (hys ▸ hsT)
      have h2 : ∀ᶠ z in 𝓝 y, g z = g y := not_not.1 this
      rw [hys] at h2
      exact mem_interior_iff_mem_nhds.2 h2
    have hsub : N ⊆ interior {z | g z = s} := by
      refine hN.subset_of_closure_inter_subset isOpen_interior ⟨c, hc, hint c hc hcs⟩ ?_
      rintro y ⟨hy, hyN⟩
      exact hint y hyN (closure_minimal interior_subset
        (isClosed_eq hg continuous_const) hy)
    have := interior_subset (hsub ha)
    exact hs.1.ne this
  have hcl : ∀ T T' : Set ℝ, Dense T' →
      {x | x ∈ E ∧ g x ∈ T} ⊆ closure {x | x ∈ E ∧ g x ∈ T'} := by
    rintro T T' hT' x ⟨hxE, -⟩
    refine mem_closure_iff.2 fun G hG hxG => ?_
    have hN := hG.connectedComponentIn (x := x)
    have hxN : x ∈ connectedComponentIn G x := mem_connectedComponentIn hxG
    have hex : ∃ y ∈ connectedComponentIn G x, g y ≠ g x := by
      by_contra hcon
      push Not at hcon
      exact hxE (mem_of_superset (hN.mem_nhds hxN) hcon)
    obtain ⟨y, hy, hyx⟩ := hex
    obtain ⟨z, hz, hz'⟩ := key _ isPreconnected_connectedComponentIn ⟨y, hy, x, hxN, hyx⟩ T' hT'
    exact ⟨z, connectedComponentIn_subset _ _ hz, hz'⟩
  have hQ : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  refine ⟨{x | x ∈ E ∧ g x ∈ range ((↑) : ℚ → ℝ)}, {x | x ∈ E ∧ g x ∈ {r | Irrational r}},
    ?_, hcl _ _ dense_irrational, hcl _ _ hQ, ?_⟩
  · obtain ⟨y, -, hy⟩ := key univ isPreconnected_univ ⟨p, trivial, q, trivial, hpq⟩ _ hQ
    exact ⟨y, hy⟩
  · rintro a ⟨-, ha⟩ b ⟨-, hb⟩ hab
    exact hb (hab ▸ ha)

/-- Two disjoint sets, each in the closure of the other, inside every non-empty open subset of `U₀`:
then two disjoint sets which both meet every non-empty open subset of `U₀` (Zorn). -/
theorem exists_disjoint_tracks {U₀ : Set M}
    (h : ∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → ∃ A B : Set M, A ⊆ G ∧ B ⊆ G ∧
      A.Nonempty ∧ Disjoint A B ∧ A ⊆ closure B ∧ B ⊆ closure A) :
    ∃ A B : Set M, Disjoint A B ∧
      (∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ A).Nonempty) ∧
      (∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ B).Nonempty) := by
  obtain ⟨⟨A, B⟩, hm⟩ := zorn_le₀ {p : Set M × Set M | Disjoint p.1 p.2 ∧ p.1 ⊆ closure p.2 ∧
      p.2 ⊆ closure p.1} (by
    intro c hc hchain
    refine ⟨(⋃ p ∈ c, p.1, ⋃ p ∈ c, p.2), ⟨?_, ?_, ?_⟩, fun p hp =>
      ⟨subset_biUnion_of_mem (u := fun p : Set M × Set M => p.1) hp,
        subset_biUnion_of_mem (u := fun p : Set M × Set M => p.2) hp⟩⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      simp only [mem_iUnion, exists_prop] at hx hx'
      obtain ⟨p, hp, hxp⟩ := hx
      obtain ⟨q, hq, hxq⟩ := hx'
      rcases hchain.total hp hq with hle | hle
      · exact disjoint_left.1 (hc hq).1 (hle.1 hxp) hxq
      · exact disjoint_left.1 (hc hp).1 hxp (hle.2 hxq)
    · exact iUnion₂_subset fun p hp => (hc hp).2.1.trans
        (closure_mono (subset_biUnion_of_mem (u := fun p : Set M × Set M => p.2) hp))
    · exact iUnion₂_subset fun p hp => (hc hp).2.2.trans
        (closure_mono (subset_biUnion_of_mem (u := fun p : Set M × Set M => p.1) hp)))
  obtain ⟨hdis, hAB, hBA⟩ := hm.prop
  have hcl : closure A = closure B :=
    (closure_minimal hAB isClosed_closure).antisymm (closure_minimal hBA isClosed_closure)
  have hU : U₀ ∩ (interior U₀) ⊆ closure A := by
    by_contra hcon
    obtain ⟨x, hx, hxA⟩ := not_subset.1 hcon
    obtain ⟨A', B', hA', hB', ⟨a, ha⟩, hd, h1, h2⟩ := h (interior U₀ ∩ (closure A)ᶜ)
      (isOpen_interior.inter isClosed_closure.isOpen_compl) ⟨x, hx.2, hxA⟩
      (inter_subset_left.trans interior_subset)
    have hle := hm.le_of_ge (y := (A ∪ A', B ∪ B')) ⟨by
      refine disjoint_left.2 ?_
      rintro z (hz | hz) (hz' | hz')
      · exact disjoint_left.1 hdis hz hz'
      · exact (hB' hz').2 (subset_closure hz)
      · exact (hA' hz).2 (hBA hz')
      · exact disjoint_left.1 hd hz hz', by
      rw [closure_union]; exact union_subset_union hAB h1, by
      rw [closure_union]; exact union_subset_union hBA h2⟩
      ⟨subset_union_left, subset_union_left⟩
    exact (hA' ha).2 (subset_closure (hle.1 (Or.inr ha)))
  have hsub : ∀ G : Set M, IsOpen G → G ⊆ U₀ → G ⊆ closure A := fun G hG hGU x hx =>
    hU ⟨hGU hx, interior_maximal hGU hG hx⟩
  refine ⟨A, B, hdis, fun G hG ⟨x, hx⟩ hGU => ?_, fun G hG ⟨x, hx⟩ hGU => ?_⟩
  · exact mem_closure_iff.1 (hsub G hG hGU hx) G hG hx
  · exact mem_closure_iff.1 (hcl ▸ hsub G hG hGU hx) G hG hx

/-- A continuous map `φ` from a preconnected, locally connected space into `G`, with a real function
which factors through it and is not constant, gives two disjoint sets in `G`, each in the closure of
the other. -/
theorem exists_pair_of_map {X : Type v} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {φ : X → M} (hφ : Continuous φ) {G : Set M} (hG : ∀ x, φ x ∈ G)
    {g : X → ℝ} (hg : Continuous g) (hfac : ∀ a b, φ a = φ b → g a = g b) {p q : X}
    (hpq : g p ≠ g q) : ∃ A B : Set M, A ⊆ G ∧ B ⊆ G ∧
      A.Nonempty ∧ Disjoint A B ∧ A ⊆ closure B ∧ B ⊆ closure A := by
  obtain ⟨A, B, hne, hAB, hBA, hd⟩ := exists_disjoint_values hg hpq
  refine ⟨φ '' A, φ '' B, ?_, ?_, hne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact hG x
  · rintro _ ⟨x, -, rfl⟩; exact hG x
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hd a ha b hb (hfac _ _ hab.symm)
  · exact (image_mono hAB).trans (image_closure_subset_closure_image hφ)
  · exact (image_mono hBA).trans (image_closure_subset_closure_image hφ)

/-- In a T1 space, a preconnected set `U₀` which is not closed has no open point. -/
theorem nontrivial_of_isOpen_of_not_isClosed [T1Space M] {U₀ G : Set M} (hc : IsPreconnected U₀)
    (hncl : ¬ IsClosed U₀) (hG : IsOpen G) (hne : G.Nonempty) (hGU : G ⊆ U₀) : G.Nontrivial := by
  obtain ⟨x, hx⟩ := hne
  by_contra hnt
  have hGx : G = {x} := (not_nontrivial_iff.1 hnt).eq_singleton_of_mem hx
  subst hGx
  have : U₀ ⊆ {x} := hc.subset_isClopen ⟨isClosed_singleton, hG⟩ ⟨x, hGU rfl, rfl⟩
  exact hncl ((this.antisymm hGU) ▸ isClosed_singleton)

/-- Tracks in a completely regular, T1, locally connected space. -/
theorem exists_tracks_of_t35 [LocallyConnectedSpace M] [T35Space M] {U₀ : Set M}
    (hc : IsPreconnected U₀) (hncl : ¬ IsClosed U₀) :
    ∃ A B : Set M, Disjoint A B ∧
      (∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ A).Nonempty) ∧
      (∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ B).Nonempty) := by
  refine exists_disjoint_tracks fun G hG ⟨x, hx⟩ hGU => ?_
  have hNo : IsOpen (connectedComponentIn G x) := hG.connectedComponentIn
  have hNG : connectedComponentIn G x ⊆ G := connectedComponentIn_subset _ _
  obtain ⟨p, hp, q, hq, hpq⟩ := nontrivial_of_isOpen_of_not_isClosed hc hncl hNo
    ⟨x, mem_connectedComponentIn hx⟩ (hNG.trans hGU)
  obtain ⟨f, hf, hfpq⟩ := separatesPoints_continuous_of_t35Space hpq
  have := hNo.locallyConnectedSpace
  have : PreconnectedSpace (connectedComponentIn G x) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  exact exists_pair_of_map (φ := ((↑) : connectedComponentIn G x → M)) continuous_subtype_val
    (fun y => hNG y.2) (hf.comp continuous_subtype_val) (fun a b h => congrArg f h)
    (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hfpq

/-- Tracks in a Hausdorff, locally path-connected space. -/
theorem exists_tracks_of_locPathConnected [LocPathConnectedSpace M] [T2Space M] {U₀ : Set M}
    (hc : IsPreconnected U₀) (hncl : ¬ IsClosed U₀) :
    ∃ A B : Set M, Disjoint A B ∧
      (∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ A).Nonempty) ∧
      (∀ G : Set M, IsOpen G → G.Nonempty → G ⊆ U₀ → (G ∩ B).Nonempty) := by
  refine exists_disjoint_tracks fun G hG ⟨x, hx⟩ hGU => ?_
  have hNo : IsOpen (pathComponentIn G x) := hG.pathComponentIn x
  have hNG : pathComponentIn G x ⊆ G := pathComponentIn_subset
  obtain ⟨p, hp, q, hq, hpq⟩ := nontrivial_of_isOpen_of_not_isClosed hc hncl hNo
    ⟨x, mem_pathComponentIn_self hx⟩ (hNG.trans hGU)
  obtain ⟨γ, hγ⟩ : JoinedIn G p q := JoinedIn.trans (JoinedIn.symm hp) hq
  have hK : CompactSpace (range γ) := isCompact_iff_compactSpace.1 (isCompact_range γ.continuous)
  have hne : (⟨p, 0, γ.source⟩ : range γ) ≠ ⟨q, 1, γ.target⟩ := fun h => hpq (congrArg (·.1) h)
  obtain ⟨f, hf, hfpq⟩ := separatesPoints_continuous_of_t35Space hne
  have hr : Continuous (rangeFactorization γ) := γ.continuous.subtype_mk _
  have hπ : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  refine exists_pair_of_map (γ.continuous.comp hπ) (fun t => hγ _) ((hf.comp hr).comp hπ)
    (fun a b h => congrArg f (Subtype.ext h)) (p := 0) (q := 1) ?_
  have h0 : rangeFactorization γ (projIcc (0 : ℝ) 1 zero_le_one 0) = ⟨p, 0, γ.source⟩ := by
    rw [projIcc_left]; exact Subtype.ext γ.source
  have h1 : rangeFactorization γ (projIcc (0 : ℝ) 1 zero_le_one 1) = ⟨q, 1, γ.target⟩ := by
    rw [projIcc_right]; exact Subtype.ext γ.target
  simp only [Function.comp_apply, h0, h1]
  exact hfpq

/-! ### The general theorem -/

/-- An open set which is not closed, in a locally connected space, has a connected component whose
closure is not contained in it. -/
theorem exists_component_not_closed [LocallyConnectedSpace M] {U : Set M} (hU : IsOpen U)
    (hncl : ¬ IsClosed U) : ∃ y ∈ U, ∃ q ∈ closure (connectedComponentIn U y), q ∉ U := by
  obtain ⟨p, hp, hpU⟩ : ∃ p ∈ closure U, p ∉ U := not_subset.1 fun h =>
    hncl (isClosed_of_closure_subset h)
  have hN : IsOpen (connectedComponentIn (univ : Set M) p) := isOpen_univ.connectedComponentIn
  have hpN : p ∈ connectedComponentIn (univ : Set M) p := mem_connectedComponentIn trivial
  obtain ⟨y, hyN, hyU⟩ := mem_closure_iff.1 hp _ hN hpN
  refine ⟨y, hyU, ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : closure (connectedComponentIn U y) ⊆ connectedComponentIn U y :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hyU)) hcon
  have := isPreconnected_connectedComponentIn.subset_isClopen
    ⟨isClosed_of_closure_subset hsub, hU.connectedComponentIn⟩
    ⟨y, hyN, mem_connectedComponentIn hyU⟩ hpN
  exact hpU (connectedComponentIn_subset _ _ this)

/-- **The subset reading of `rem:minimalite_non_hereditaire`, locally connected case.** On a locally
connected, completely regular, T1 space, every open subset which is not closed has a precausality,
absolutely minimal on `M` and not on `U`. -/
theorem exists_absolutelyMinimal_not_on_of_t35 [LocallyConnectedSpace M] [T35Space M] (U : Opens M)
    (hU : ¬ IsClosed (U : Set M)) :
    ∃ P : Precausality M, P.OpenChronology ∧ P.AbsolutelyMinimal ∧ ¬ P.AbsolutelyMinimalOn U := by
  obtain ⟨y, hyU, q, hq, hqU⟩ := exists_component_not_closed U.isOpen hU
  set U₀ := connectedComponentIn (U : Set M) y with hU₀
  have hU₀o : IsOpen U₀ := U.isOpen.connectedComponentIn
  have hU₀U : U₀ ⊆ U := connectedComponentIn_subset _ _
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_tracks_of_t35 (U₀ := U₀)
    isPreconnected_connectedComponentIn fun h => hqU (hU₀U (h.closure_subset hq))
  let 𝒟 : Set (Set M) := {D | (IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ U₀) ∧
    ∃ O : Set M, IsOpen O ∧ closure D ∩ O ∩ U ⊆ D ∧ ∃ q ∈ O ∩ closure D, q ∉ U}
  have hD : ∀ D ∈ 𝒟, IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ U₀ := fun D h => h.1
  have hmem : U₀ ∈ 𝒟 := by
    refine ⟨⟨hU₀o, isPreconnected_connectedComponentIn, ⟨y, mem_connectedComponentIn hyU⟩,
      subset_rfl⟩, univ, isOpen_univ, ?_, q, ⟨trivial, hq⟩, hqU⟩
    rintro z ⟨⟨hz, -⟩, hzU⟩
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (U.isOpen.connectedComponentIn (x := z))
      (mem_connectedComponentIn hzU)
    rw [hU₀, connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzU
  refine ⟨twoTrack A B U₀ 𝒟 hAB, twoTrack_openChronology,
    twoTrack_absolutelyMinimal hU₀o hA hB hD ?_,
    twoTrack_not_absolutelyMinimalOn hU₀o hU₀U hA hB hD ⟨U₀, hmem⟩ ?_⟩
  · rintro D ⟨⟨hDo, hDc, hDn, hDU⟩, O, hO, hcl, r, ⟨hrO, hrD⟩, hrU⟩ S hS
    obtain ⟨O', hO', hrO'⟩ := hS r
    have hNo : IsOpen (connectedComponentIn (O ∩ O') r) := (hO.inter O'.isOpen).connectedComponentIn
    have hrN : r ∈ connectedComponentIn (O ∩ O') r := mem_connectedComponentIn ⟨hrO, hrO'⟩
    have hNs : connectedComponentIn (O ∩ O') r ⊆ O ∩ O' := connectedComponentIn_subset _ _
    have hNc : IsPreconnected (connectedComponentIn (O ∩ (O' : Set M)) r) :=
      isPreconnected_connectedComponentIn
    generalize connectedComponentIn (O ∩ (O' : Set M)) r = N at hNo hrN hNs hNc
    obtain ⟨d, hdN, hdD⟩ := mem_closure_iff.1 hrD N hNo hrN
    have hDNo : IsOpen (D ∩ N) := hDo.inter hNo
    have hdm : d ∈ connectedComponentIn (D ∩ N) d := mem_connectedComponentIn ⟨hdD, hdN⟩
    have hsub : connectedComponentIn (D ∩ N) d ⊆ D ∩ N := connectedComponentIn_subset _ _
    have hcl' : closure (connectedComponentIn (D ∩ N) d) ∩ N ∩ U ⊆
        connectedComponentIn (D ∩ N) d := by
      rintro z ⟨⟨hz, hzN⟩, hzU⟩
      have hzD : z ∈ D := hcl ⟨⟨closure_mono (hsub.trans inter_subset_left) hz, (hNs hzN).1⟩, hzU⟩
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (hDNo.connectedComponentIn (x := z))
        (mem_connectedComponentIn ⟨hzD, hzN⟩)
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn ⟨hzD, hzN⟩
    refine ⟨O', hO', _, ⟨⟨hDNo.connectedComponentIn, isPreconnected_connectedComponentIn, ⟨d, hdm⟩,
      (hsub.trans inter_subset_left).trans hDU⟩, N, hNo, hcl', ?_⟩,
      fun z hz => ⟨(hsub hz).1, (hNs (hsub hz).2).2⟩⟩
    by_contra hcon
    push Not at hcon
    have : N ⊆ connectedComponentIn (D ∩ N) d := hNc.subset_of_closure_inter_subset
      hDNo.connectedComponentIn ⟨d, hdN, hdm⟩ fun z hz =>
        hcl' ⟨⟨hz.1, hz.2⟩, hcon z ⟨hz.2, hz.1⟩⟩
    exact hrU (hU₀U (hDU (hsub (this hrN)).1))
  · intro x hx
    obtain ⟨F, hF, hFcl, hFU⟩ := exists_mem_nhds_isClosed_subset (U.isOpen.mem_nhds hx)
    refine ⟨⟨interior F, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hF, ?_⟩
    rintro D ⟨-, -, -, -, r, ⟨-, hr⟩, hrU⟩ hDF
    exact hrU (hFU (closure_minimal (hDF.trans interior_subset) hFcl hr))

/-- **The subset reading of `rem:minimalite_non_hereditaire`, locally path-connected case.** On a
Hausdorff, locally path-connected space, every open subset which is not closed has a precausality,
absolutely minimal on `M` and not on `U`. -/
theorem exists_absolutelyMinimal_not_on_of_locPathConnected [LocPathConnectedSpace M] [T2Space M]
    (U : Opens M) (hU : ¬ IsClosed (U : Set M)) :
    ∃ P : Precausality M, P.OpenChronology ∧ P.AbsolutelyMinimal ∧ ¬ P.AbsolutelyMinimalOn U := by
  -- a path in `U` up to a point `γ t₀ ∉ U`
  obtain ⟨γ, t₀, hγ, ht₀, hγt₀, hγU⟩ : ∃ (γ : ℝ → M) (t₀ : ℝ), Continuous γ ∧ 0 < t₀ ∧
      γ t₀ ∉ U ∧ ∀ s ∈ Ico 0 t₀, γ s ∈ U := by
    obtain ⟨p, hp, hpU⟩ : ∃ p ∈ closure (U : Set M), p ∉ U := not_subset.1 fun h =>
      hU (isClosed_of_closure_subset h)
    obtain ⟨y, hyN, hyU⟩ := mem_closure_iff.1 hp (pathComponent p) (IsOpen.pathComponent p)
      (mem_pathComponent_self p)
    obtain ⟨γ⟩ : Joined y p := Joined.symm hyN
    have hcont : Continuous γ.extend := γ.continuous_extend
    have h0 : γ.extend 0 = y := γ.extend_zero
    have h1 : γ.extend 1 = p := γ.extend_one
    let F : Set ℝ := {t | 0 ≤ t ∧ γ.extend t ∉ U}
    have hFc : IsClosed F := (isClosed_le continuous_const continuous_id).inter
      (U.isOpen.isClosed_compl.preimage hcont)
    have hFn : F.Nonempty := ⟨1, zero_le_one, by rw [h1]; exact hpU⟩
    have hFb : BddBelow F := ⟨0, fun t ht => ht.1⟩
    have hm : sInf F ∈ F := hFc.csInf_mem hFn hFb
    refine ⟨γ.extend, sInf F, hcont, lt_of_le_of_ne hm.1 ?_, hm.2, ?_⟩
    · intro h
      apply hm.2
      rw [← h, h0]
      exact hyU
    · intro s hs
      by_contra hsU
      exact absurd (csInf_le hFb ⟨hs.1, hsU⟩) (not_le.2 hs.2)
  have h0U : γ 0 ∈ (U : Set M) := hγU 0 ⟨le_rfl, ht₀⟩
  set U₀ := connectedComponentIn (U : Set M) (γ 0) with hU₀
  have hU₀o : IsOpen U₀ := U.isOpen.connectedComponentIn
  have hU₀U : U₀ ⊆ U := connectedComponentIn_subset _ _
  have hγU₀ : ∀ s ∈ Ico 0 t₀, γ s ∈ U₀ := fun s hs =>
    (isPreconnected_Ico.image γ hγ.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ht₀⟩, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hγU s hs) ⟨s, hs, rfl⟩
  have hncl : ¬ IsClosed U₀ := by
    intro h
    have : γ t₀ ∈ U₀ := by
      refine h.mem_of_tendsto (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto γ (𝓝[<] t₀) (𝓝 (γ t₀))) ?_
      filter_upwards [Ico_mem_nhdsLT ht₀] with s hs using hγU₀ s hs
    exact hγt₀ (hU₀U this)
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_tracks_of_locPathConnected (U₀ := U₀)
    isPreconnected_connectedComponentIn hncl
  let 𝒟 : Set (Set M) := {D | (IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ U₀) ∧
    ∀ᶠ s in 𝓝[<] t₀, γ s ∈ D}
  have hD : ∀ D ∈ 𝒟, IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧ D ⊆ U₀ := fun D h => h.1
  have hmem : U₀ ∈ 𝒟 := by
    refine ⟨⟨hU₀o, isPreconnected_connectedComponentIn, ⟨_, mem_connectedComponentIn h0U⟩,
      subset_rfl⟩, ?_⟩
    filter_upwards [Ico_mem_nhdsLT ht₀] with s hs using hγU₀ s hs
  refine ⟨twoTrack A B U₀ 𝒟 hAB, twoTrack_openChronology,
    twoTrack_absolutelyMinimal hU₀o hA hB hD ?_,
    twoTrack_not_absolutelyMinimalOn hU₀o hU₀U hA hB hD ⟨U₀, hmem⟩ ?_⟩
  · rintro D ⟨⟨hDo, hDc, hDn, hDU⟩, hDγ⟩ S hS
    obtain ⟨O, hO, hγO⟩ := hS (γ t₀)
    have hev : ∀ᶠ s in 𝓝[<] t₀, γ s ∈ D ∩ O := hDγ.and
      (nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds (O.isOpen.mem_nhds hγO)))
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    have hl : l < t₀ := hl
    obtain ⟨s₁, hs₁⟩ := nonempty_Ioo.2 hl
    have hop : IsOpen (D ∩ O) := hDo.inter O.isOpen
    have hcs : connectedComponentIn (D ∩ O) (γ s₁) ⊆ D ∩ O := connectedComponentIn_subset _ _
    refine ⟨O, hO, _, ⟨⟨hop.connectedComponentIn, isPreconnected_connectedComponentIn,
      ⟨γ s₁, mem_connectedComponentIn (hsub hs₁)⟩, (hcs.trans inter_subset_left).trans hDU⟩,
      ?_⟩, hcs⟩
    filter_upwards [Ioo_mem_nhdsLT hl] with s hs
    exact (isPreconnected_Ioo.image γ hγ.continuousOn).subset_connectedComponentIn
      ⟨s₁, hs₁, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hsub hs) ⟨s, hs, rfl⟩
  · intro x hx
    obtain ⟨O, O', hO, hO', hxO, hγO', hdis⟩ := t2_separation
      (show x ≠ γ t₀ from fun h => hγt₀ (h ▸ hx))
    refine ⟨⟨O, hO⟩, hxO, ?_⟩
    rintro D ⟨-, hDγ⟩ hDO
    obtain ⟨s, hs, hs'⟩ := (hDγ.and (nhdsWithin_le_nhds
      (hγ.continuousAt.preimage_mem_nhds (hO'.mem_nhds hγO')))).exists
    exact disjoint_left.1 hdis (hDO hs) hs'

/-- "Absolute minimality is hereditary only for clopen subsets", for precausalities on a Hausdorff,
locally path-connected space: an open `U` inherits the absolute minimality of every precausality if
and only if it is clopen. -/
theorem forall_absolutelyMinimalOn_iff_isClopen_of_locPathConnected [LocPathConnectedSpace M]
    [T2Space M] (U : Opens M) :
    (∀ P : Precausality M, P.AbsolutelyMinimal → P.AbsolutelyMinimalOn U) ↔
      IsClopen (U : Set M) := by
  refine ⟨fun h => ⟨?_, U.isOpen⟩, fun h P hP => hP.absolutelyMinimalOn_of_isClopen h⟩
  by_contra hU
  obtain ⟨P, -, hP, hPU⟩ := exists_absolutelyMinimal_not_on_of_locPathConnected U hU
  exact hPU (h P hP)

/-- The same on a locally connected, completely regular, T1 space. -/
theorem forall_absolutelyMinimalOn_iff_isClopen_of_t35 [LocallyConnectedSpace M] [T35Space M]
    (U : Opens M) :
    (∀ P : Precausality M, P.AbsolutelyMinimal → P.AbsolutelyMinimalOn U) ↔
      IsClopen (U : Set M) := by
  refine ⟨fun h => ⟨?_, U.isOpen⟩, fun h P hP => hP.absolutelyMinimalOn_of_isClopen h⟩
  by_contra hU
  obtain ⟨P, -, hP, hPU⟩ := exists_absolutelyMinimal_not_on_of_t35 U hU
  exact hPU (h P hP)

/-! ### Where the subset reading is false -/

/-- A chain of steps localised in a clopen set `K` and its complement, which starts in `K`, is one
step localised in `K`. -/
theorem rel_of_transGen_clopen {R : Opens M → M → M → Prop}
    (hleft : ∀ {W a b}, R W a b → a ∈ W) (hright : ∀ {W a b}, R W a b → b ∈ W)
    (htrans : ∀ {W a b c}, R W a b → R W b c → R W a c) {V K K' : Opens M}
    (hKK' : ∀ z ∈ K, z ∉ K') {x y : M} (hx : x ∈ K)
    (h : TransGen (fun a b => ∃ O ∈ ({K, K'} : Set (Opens M)), R (V ⊓ O) a b) x y) :
    R (V ⊓ K) x y := by
  have one : ∀ {a b}, a ∈ K → (∃ O ∈ ({K, K'} : Set (Opens M)), R (V ⊓ O) a b) →
      R (V ⊓ K) a b := by
    rintro a b ha ⟨O, hO, hab⟩
    rcases hO with hO | hO
    · exact hO ▸ hab
    · exact (hKK' a ha (hO ▸ (hleft hab).2)).elim
  induction h with
  | single h => exact one hx h
  | tail _ h ih => exact htrans ih (one (hright ih).2 h)

/-- On a space whose topology has a basis of clopen sets, every absolutely minimal precausality is
absolutely minimal on every open subset, closed or not. -/
theorem Precausality.AbsolutelyMinimal.absolutelyMinimalOn_of_clopen_basis {P : Precausality M}
    (hP : P.AbsolutelyMinimal) (hM : IsTopologicalBasis {K : Set M | IsClopen K}) (U : Opens M) :
    P.AbsolutelyMinimalOn U := by
  intro S hS V hVU x y
  have hcov : ∀ x ∈ V, ∃ O ∈ S, ∃ K K' : Opens M, x ∈ K ∧ K ≤ O ∧ (∀ z ∈ K, z ∉ K') ∧
      ∀ z ∈ (⊤ : Opens M), ∃ N ∈ ({K, K'} : Set (Opens M)), z ∈ N := by
    intro x hx
    obtain ⟨O, hO, hxO⟩ := hS x (hVU hx)
    obtain ⟨K, hK, hxK, hKO⟩ := hM.exists_subset_of_mem_open hxO O.isOpen
    refine ⟨O, hO, ⟨K, hK.isOpen⟩, ⟨Kᶜ, hK.compl.isOpen⟩, hxK, hKO, fun z hz hz' => hz' hz, ?_⟩
    intro z _
    by_cases hz : z ∈ K
    · exact ⟨_, Or.inl rfl, hz⟩
    · exact ⟨_, Or.inr rfl, hz⟩
  have hP' := Precausality.absolutelyMinimal_iff.1 hP
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨O, hO, K, K', hxK, hKO, hd, hc⟩ := hcov x (P.le_mem_left h)
    exact TransGen.single ⟨O, hO, P.le_mono (inf_le_inf_left V hKO)
      (rel_of_transGen_clopen P.le_mem_left P.le_mem_right P.le_trans hd hxK
        ((hP' _ hc V le_top x y).1 h))⟩
  · obtain ⟨O, hO, K, K', hxK, hKO, hd, hc⟩ := hcov x (P.lt_mem_left h)
    exact TransGen.single ⟨O, hO, P.lt_mono (inf_le_inf_left V hKO)
      (rel_of_transGen_clopen P.lt_mem_left P.lt_mem_right P.lt_trans hd hxK
        ((hP' _ hc V le_top x y).2 h))⟩

/-- The subset `{0} ∪ {1/(n+1) : n ∈ ℕ}` of `ℝ`. -/
def convergentSeq : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

theorem isCompact_convergentSeq : IsCompact convergentSeq :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range

/-- The complement of `0` in `convergentSeq`. -/
def convergentSeqMinusZero : Opens convergentSeq :=
  ⟨{x | (x : ℝ) ≠ 0}, isOpen_ne.preimage continuous_subtype_val⟩

theorem convergentSeqMinusZero_not_isClosed :
    ¬ IsClosed (convergentSeqMinusZero : Set convergentSeq) := by
  intro h
  have ht : Tendsto (fun n : ℕ => (⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩ : convergentSeq)) atTop
      (𝓝 ⟨0, Or.inl rfl⟩) :=
    tendsto_subtype_rng.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact h.mem_of_tendsto ht (Eventually.of_forall fun n => by
    change (1 / ((n : ℝ) + 1)) ≠ 0
    positivity) rfl

/-- On `{0} ∪ {1/(n+1)}`, every absolutely minimal precausality is absolutely minimal on every open
subset. -/
theorem convergentSeq_absolutelyMinimalOn {P : Precausality convergentSeq}
    (hP : P.AbsolutelyMinimal) (U : Opens convergentSeq) : P.AbsolutelyMinimalOn U := by
  have : CompactSpace convergentSeq := isCompact_iff_compactSpace.1 isCompact_convergentSeq
  have : TotallyDisconnectedSpace convergentSeq := totallyDisconnectedSpace_subtype_iff.2
    (Set.Countable.isTotallyDisconnected ((countable_range _).insert 0))
  exact hP.absolutelyMinimalOn_of_clopen_basis isTopologicalBasis_isClopen U

/-- **The subset reading of `rem:minimalite_non_hereditaire` is false for topological spaces in
general**, second countable, Hausdorff and compact ones included: a non-closed open subset which
inherits the absolute minimality of every precausality. -/
theorem exists_not_isClosed_forall_absolutelyMinimalOn :
    ∃ (X : Type) (_ : TopologicalSpace X), SecondCountableTopology X ∧ T2Space X ∧ CompactSpace X ∧
      ∃ U : Opens X, ¬ IsClosed (U : Set X) ∧
        ∀ P : Precausality X, P.AbsolutelyMinimal → P.AbsolutelyMinimalOn U :=
  ⟨convergentSeq, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 isCompact_convergentSeq, convergentSeqMinusZero,
    convergentSeqMinusZero_not_isClosed, fun _ hP => convergentSeq_absolutelyMinimalOn hP _⟩

/-- Every precausality is absolutely minimal on an open subset with at most one point. On a space with
at most one point it is `Precausality.absolutelyMinimalOn_of_subsingleton`. -/
theorem Precausality.absolutelyMinimalOn_of_set_subsingleton (P : Precausality M) {U : Opens M}
    (hU : (U : Set M).Subsingleton) : P.AbsolutelyMinimalOn U := by
  intro S hS V hVU x y
  have hVO : ∀ {O : Opens M}, x ∈ O → x ∈ V → V ≤ V ⊓ O := fun hxO hxV z hz =>
    ⟨hz, by rw [hU (hVU hz) (hVU hxV)]; exact hxO⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨O, hO, hxO⟩ := hS x (hVU (P.le_mem_left h))
    exact TransGen.single ⟨O, hO, P.le_mono (hVO hxO (P.le_mem_left h)) h⟩
  · obtain ⟨O, hO, hxO⟩ := hS x (hVU (P.lt_mem_left h))
    exact TransGen.single ⟨O, hO, P.lt_mono (hVO hxO (P.lt_mem_left h)) h⟩

/-- The Hausdorff hypothesis cannot be dropped from
`exists_absolutelyMinimal_not_on_of_locPathConnected`: on the Sierpiński space `Prop`, the open set
`{True}` is not closed, and every precausality is absolutely minimal on it. -/
theorem sierpinski_forall_absolutelyMinimalOn : LocPathConnectedSpace Prop ∧
    ∃ U : Opens Prop, ¬ IsClosed (U : Set Prop) ∧
      ∀ P : Precausality Prop, P.AbsolutelyMinimalOn U := by
  have hj : Joined False True := ⟨{
    toFun := fun t => (0 : ℝ) < t
    continuous_toFun := continuous_Prop.2 (isOpen_lt continuous_const continuous_subtype_val)
    source' := by simp
    target' := by simp }⟩
  have hall : ∀ p : Prop, Joined False p := fun p => by
    by_cases hp : p
    · rw [eq_true hp]; exact hj
    · rw [eq_false hp]
  have huniv : IsPathConnected (univ : Set Prop) :=
    ⟨False, trivial, fun {p} _ => joinedIn_univ.2 (hall p)⟩
  refine ⟨⟨fun p => hasBasis_self.2 fun t ht => ?_⟩, ⟨{True}, isOpen_singleton_true⟩, ?_,
    fun P => P.absolutelyMinimalOn_of_set_subsingleton subsingleton_singleton⟩
  · by_cases hp : p
    · rw [eq_true hp] at ht ⊢
      exact ⟨{True}, isOpen_singleton_true.mem_nhds rfl, isPathConnected_singleton _,
        singleton_subset_iff.2 (mem_of_mem_nhds ht)⟩
    · rw [eq_false hp] at ht ⊢
      rw [nhds_false, mem_top] at ht
      exact ⟨univ, univ_mem, huniv, ht.ge⟩
  · intro h
    have : False ∈ (({True} : Set Prop)ᶜ) := fun h => (h : False = True) ▸ trivial
    have h2 := h.isOpen_compl.mem_nhds this
    rw [nhds_false, mem_top] at h2
    exact (h2 ▸ mem_univ True : True ∈ (({True} : Set Prop)ᶜ)) rfl

end Causal
