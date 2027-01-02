import GX.Branched.Galois

/-!
# The universal covering possibly branched over `S` has a countable basis

For lectures/particles, Chapter 2, `thm:lift` (3); no ledger label is marked.

* `GX.UniversalCover.countable_fiber`: the fibres of the universal covering of `Y` are countable, if `Y` has a countable basis,
  is locally path-connected and semi-locally simply connected. (For the fibre over the base point this is also a step of the
  proof of `GX.countable_deck_maxBranched`.)
* `GX.maxBranched_secondCountableTopology`: let `Y` be connected, Hausdorff, locally path-connected, with a countable basis, and
  `S` a skeletal set of `Y` whose complement is semi-locally simply connected. Then `GX.MaxBranchedCover S y₀` has a countable basis. So the universal covering of a
  singular manifold possibly branched over a skeletal set is a singular manifold in the sense of the lecture notes, which ask
  for a countable basis.

Proof: the part over `Sᶜ` has countable fibres, so the covering is separable; the components over the sets of a countable basis
of `Y` are open and pairwise disjoint over each of them, so they are countably many, and they form a basis.
-/

open Set Filter Topology Function

namespace GX

universe u
variable {Y : Type u} [TopologicalSpace Y]

/-- The fibres of the universal covering of `Y` are countable, if `Y` has a countable basis, is locally path-connected and
semi-locally simply connected. `Y` need not be connected: a fibre may be empty. -/
theorem UniversalCover.countable_fiber [SecondCountableTopology Y] [LocPathConnectedSpace Y]
    (hY : SemilocallySimplyConnected Y) (y₀ y : Y) :
    {c : UniversalCover Y y₀ | c.pt = y}.Countable := by
  haveI := UniversalCover.countable_fundamentalGroup hY y₀
  rcases isEmpty_or_nonempty (Path.Homotopic.Quotient y₀ y) with h | ⟨⟨δ⟩⟩
  · refine Set.Countable.mono (s₂ := ∅) ?_ countable_empty
    rintro ⟨_, c⟩ rfl
    exact h.elim c
  · haveI : Countable (Path.Homotopic.Quotient y₀ y) := by
      refine Function.Injective.countable
        (f := fun c : Path.Homotopic.Quotient y₀ y =>
          FundamentalGroup.fromPath (c.trans δ.symm)) ?_
      intro a b hab
      have h1 : a.trans δ.symm = b.trans δ.symm := hab
      have h2 := congrArg (fun q => Path.Homotopic.Quotient.trans q δ) h1
      simpa [Path.Homotopic.Quotient.trans_assoc] using h2
    refine (countable_range
      (fun c : Path.Homotopic.Quotient y₀ y => (⟨y, c⟩ : UniversalCover Y y₀))).mono ?_
    rintro ⟨_, c⟩ rfl
    exact ⟨c, rfl⟩

/-- `\widetilde Y^S` has a countable basis if `Y` has one (`Y` connected, Hausdorff, locally path-connected, `S` skeletal, `Y ∖ S`
semi-locally simply connected). `GX.SpreadEnd.secondCountableTopology` asks that the source of the spread, here the universal
covering of `Y ∖ S`, have a countable basis; this is not needed here. -/
theorem maxBranched_secondCountableTopology [T2Space Y] [LocPathConnectedSpace Y]
    [SecondCountableTopology Y] [ConnectedSpace Y] {S : Set Y} (hS : IsSkeletal S)
    (hSc : SemilocallySimplyConnected (Sᶜ : Set Y)) (y₀ : (Sᶜ : Set Y)) :
    SecondCountableTopology (MaxBranchedCover S y₀) := by
  obtain ⟨-, hb, -, hpre, hl, -⟩ := maxBranched_basic hS hSc y₀
  haveI := hl
  have hO : IsPortly (Sᶜ : Set Y) := isSkeletal_iff.1 hS
  haveI : LocPathConnectedSpace (Sᶜ : Set Y) := hO.isOpen.locPathConnectedSpace
  set p : MaxBranchedCover S y₀ → Y := SpreadEnd.base
  -- the space is separable
  haveI : TopologicalSpace.SeparableSpace (MaxBranchedCover S y₀) := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Sᶜ : Set Y)
    have hD' : Dense (((↑) : (Sᶜ : Set Y) → Y) '' D) := by
      refine DenseRange.dense_image ?_ continuous_subtype_val hDd
      rw [DenseRange, Subtype.range_coe]; exact hO.dense
    refine ⟨⟨p ⁻¹' (((↑) : (Sᶜ : Set Y) → Y) '' D), ?_,
      hD'.preimage (spread_connected_image hb).1⟩⟩
    have : p ⁻¹' (((↑) : (Sᶜ : Set Y) → Y) '' D) ⊆
        ⋃ d ∈ D, SpreadEnd.ofPoint (univCoverProj S y₀) ''
          {c : UniversalCover (Sᶜ : Set Y) y₀ | c.pt = d} := by
      rintro e ⟨d, hd, hde⟩
      have he : e ∈ p ⁻¹' Sᶜ := by
        show p e ∈ Sᶜ
        rw [← hde]; exact d.2
      rw [hpre] at he
      obtain ⟨c, rfl⟩ := he
      exact mem_biUnion hd ⟨c, Subtype.ext hde.symm, rfl⟩
    exact (hDc.biUnion fun d _ =>
      (UniversalCover.countable_fiber hSc y₀ d).image _).mono this
  -- the components over the sets of a countable basis
  let 𝓑 : Set (Set (MaxBranchedCover S y₀)) :=
    ⋃ U ∈ TopologicalSpace.countableBasis Y,
      {V | ∃ x ∈ p ⁻¹' U, V = connectedComponentIn (p ⁻¹' U) x}
  have hopen : ∀ V ∈ 𝓑, IsOpen V := by
    intro V hV
    obtain ⟨U, hU, x, -, rfl⟩ := mem_iUnion₂.1 hV
    exact ((TopologicalSpace.isOpen_of_mem_countableBasis hU).preimage
      hb.isSpread.continuous).connectedComponentIn
  have h𝓑 : 𝓑.Countable := by
    refine (TopologicalSpace.countable_countableBasis Y).biUnion fun U hU => ?_
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
      rw [Function.onFun, id, id, disjoint_left]
      intro z hz hz'
      exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
    · rintro _ ⟨x, hx, rfl⟩
      exact ((TopologicalSpace.isOpen_of_mem_countableBasis hU).preimage
        hb.isSpread.continuous).connectedComponentIn
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, mem_connectedComponentIn hx⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hopen ?_).secondCountableTopology
    h𝓑
  intro a O haO hO
  obtain ⟨U, hU, haU, h⟩ := (isSpread_iff.1 hb.isSpread).2.2 a O hO haO
  obtain ⟨W, hW, haW, hWU⟩ :=
    (TopologicalSpace.isBasis_countableBasis Y).exists_subset_of_mem_open haU hU
  exact ⟨_, mem_iUnion₂.2 ⟨W, hW, a, haW, rfl⟩, mem_connectedComponentIn haW,
    (connectedComponentIn_mono a (preimage_mono hWU)).trans h⟩

end GX
