import Causal.IdealPoints
import Causal.GluingCausality

/-!
# Added points are ideal points

Target `T-abs-ideal-points`, questions (3) and (4), the part which is common to the two kinds of added
points: the BTZ-points of a BTZ-extension, and the points of a branched covering above the closed set.

`φ : M → N` is a map with a dense image between two spacetimes, which keeps and reflects the
chronological relation: `φ a ≪ φ b` iff `a ≪ b`. For `N ∖ S → N`, `S` closed with a dense complement, it
says that two regular points which are chronologically related are so in the complement of `S`. A
point `x` of `N` is read in `M` by its **trace** `φ⁻¹(I⁺(x))`.

## What is proved (no `sorry` in this file)

`N` is `T1`. No topology is compared: neither continuity nor openness of `φ` is used.

* `isIndecomposableFuture_preimage`: the trace of an indecomposable future of `N` is one of `M`.
* `IsIndecomposableFuture.preimage_image`, `isIndecomposableFuture_image`: conversely, `F ↦ I⁺(φ(F))`.
* **`idealFutureEquiv`**: these two maps are inverse to each other: **`M` and `N` have the same
  completion**. A point added to `M` in this manner is an ideal point of `M` (`trace_eq_iff`).
* `idealFutureEquiv_onOpen`: the case of the complement of a closed set `S`: if it is dense, and if two
  regular points which are chronologically related are so off `S`, then `N` and `N ∖ S` have the same
  completion. It is the case of a branched covering above the massive lines, and of a BTZ-extension.
* `idealLt_idealFutureEquiv_iff`: the bijection keeps and reflects the chronological relation of the
  completion too.
* `trace_injective`: if `x ↦ I⁺(x)` is injective on `N`, a point of `N` is given by its trace.

## SCOPE (disclosed)

* The equivalence is one of sets, of the inclusion (`idealFutureEquiv_le_iff`) and of the chronological
  relation (`idealLt_idealFutureEquiv_iff`). The topology and
  the relations of the open sets are discussed in the notes of the campaign.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N] {C : Causality M}
  {D : Causality N} {φ : M → N} {F G : Set N} {x y : N}

namespace Causality

/-- The trace of an indecomposable future of `N` is an indecomposable future of `M`. -/
theorem isIndecomposableFuture_preimage [T1Space N] (hd : DenseRange φ)
    (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) (hG : D.IsIndecomposableFuture G) :
    C.IsIndecomposableFuture (φ ⁻¹' G) := by
  have hF := hG.isFutureSet
  refine isIndecomposableFuture_of_directed (isFutureSet_iff.2 ⟨fun a ha b hab =>
    hF.mem_of_lt ha ((hφ a b).2 hab), fun b hb => ?_⟩) ?_ fun a ha b hb => ?_
  · obtain ⟨z, hz, hzb⟩ := hF.exists_lt hb
    obtain ⟨c, hc, hcb⟩ := hd.exists_mem_open (hF.isOpen.inter (D.isOpen_lt_left ⊤ (φ b)))
      ⟨z, hz, hzb⟩
    exact ⟨c, hc, (hφ c b).1 hcb⟩
  · obtain ⟨c, hc⟩ := hd.exists_mem_open hF.isOpen hG.nonempty
    exact ⟨c, hc⟩
  · obtain ⟨z, hz, hza, hzb⟩ := hG.directed ha hb
    obtain ⟨c, hc, hca, hcb⟩ := hd.exists_mem_open
      (hF.isOpen.inter ((D.isOpen_lt_left ⊤ (φ a)).inter (D.isOpen_lt_left ⊤ (φ b))))
      ⟨z, hz, hza, hzb⟩
    exact ⟨c, hc, (hφ c a).1 hca, (hφ c b).1 hcb⟩

/-- `I⁺(φ(F))` is an indecomposable future of `N`, for `F` one of `M`. -/
theorem isIndecomposableFuture_image [T1Space M] [T1Space N]
    (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) {F : Set M} (hF : C.IsIndecomposableFuture F) :
    D.IsIndecomposableFuture (D.Iplus ⊤ (φ '' F)) := by
  refine isIndecomposableFuture_of_directed (isFutureSet_Iplus _) ?_ ?_
  · obtain ⟨a, ha⟩ := hF.nonempty
    obtain ⟨b, hb, hba⟩ := hF.isFutureSet.exists_lt ha
    exact ⟨φ a, φ b, mem_image_of_mem φ hb, (hφ b a).2 hba⟩
  · rintro p ⟨_, ⟨a, ha, rfl⟩, hap⟩ q ⟨_, ⟨b, hb, rfl⟩, hbq⟩
    obtain ⟨c, hc, hca, hcb⟩ := hF.directed ha hb
    obtain ⟨c', hc', hc'c⟩ := hF.isFutureSet.exists_lt hc
    exact ⟨φ c, ⟨φ c', mem_image_of_mem φ hc', (hφ _ _).2 hc'c⟩,
      D.lt_trans ((hφ _ _).2 hca) hap, D.lt_trans ((hφ _ _).2 hcb) hbq⟩

/-- The trace of `I⁺(φ(F))` is `F`. -/
theorem IsFutureSet.preimage_image (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) {F : Set M}
    (hF : C.IsFutureSet F) : φ ⁻¹' (D.Iplus ⊤ (φ '' F)) = F := by
  refine Subset.antisymm ?_ fun b hb => ?_
  · rintro b ⟨_, ⟨a, ha, rfl⟩, hab⟩
    exact hF.mem_of_lt ha ((hφ a b).1 hab)
  · obtain ⟨a, ha, hab⟩ := hF.exists_lt hb
    exact ⟨φ a, mem_image_of_mem φ ha, (hφ a b).2 hab⟩

omit [TopologicalSpace M] in
/-- A future set of `N` is given by its trace. -/
theorem IsFutureSet.image_preimage (hd : DenseRange φ) (hG : D.IsFutureSet G) :
    D.Iplus ⊤ (φ '' (φ ⁻¹' G)) = G := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro p ⟨_, ⟨a, ha, rfl⟩, hap⟩
    exact hG.mem_of_lt ha hap
  · obtain ⟨z, hz, hzp⟩ := hG.exists_lt hp
    obtain ⟨a, ha, hap⟩ := hd.exists_mem_open (hG.isOpen.inter (D.isOpen_lt_left ⊤ p)) ⟨z, hz, hzp⟩
    exact ⟨φ a, mem_image_of_mem φ ha, hap⟩

omit [TopologicalSpace M] in
/-- The inclusion of two future sets of `N` is read on their traces. -/
theorem IsFutureSet.preimage_subset_iff (hd : DenseRange φ) (hF : D.IsFutureSet F)
    (hG : D.IsFutureSet G) : φ ⁻¹' F ⊆ φ ⁻¹' G ↔ F ⊆ G := by
  refine ⟨fun h => ?_, fun h => preimage_mono h⟩
  rw [← hF.image_preimage hd, ← hG.image_preimage hd]
  exact Precausality.Iplus_mono (image_mono h)

omit [TopologicalSpace M] in
/-- **A point of `N` is given by its trace** on `M`, if it is given by its chronological future. -/
theorem trace_injective [T1Space N] (hd : DenseRange φ)
    (hi : Function.Injective fun x => D.Iplus ⊤ {x}) :
    Function.Injective fun x => φ ⁻¹' D.Iplus ⊤ {x} := fun _ _ h => hi
  (((isFutureSet_Iplus _).preimage_subset_iff hd (isFutureSet_Iplus _)).1 h.le |>.antisymm
    (((isFutureSet_Iplus _).preimage_subset_iff hd (isFutureSet_Iplus _)).1 h.ge))

/-- The trace of a point `x` is the future of a point `m` of `M` iff `x` and `φ m` have the same
future. So when `x ↦ I⁺(x)` is injective, an added point is an ideal point of `M`. -/
theorem trace_eq_iff [T1Space N] (hd : DenseRange φ)
    (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) {m : M} :
    φ ⁻¹' D.Iplus ⊤ {x} = C.Iplus ⊤ {m} ↔ D.Iplus ⊤ {x} = D.Iplus ⊤ {φ m} := by
  have hm : C.Iplus ⊤ {m} = φ ⁻¹' D.Iplus ⊤ {φ m} := ext fun b => by simp [hφ]
  rw [hm]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact ((isFutureSet_Iplus _).preimage_subset_iff hd (isFutureSet_Iplus _)).1 h.le |>.antisymm
    (((isFutureSet_Iplus _).preimage_subset_iff hd (isFutureSet_Iplus _)).1 h.ge)

end Causality

/-- **`M` and `N` have the same completion**: the trace is a bijection from the indecomposable futures
of `N` onto those of `M`. -/
def idealFutureEquiv [T1Space M] [T1Space N] (hd : DenseRange φ)
    (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) : IdealFuture D ≃ IdealFuture C where
  toFun G := ⟨φ ⁻¹' G.carrier, Causality.isIndecomposableFuture_preimage hd hφ
    G.isIndecomposableFuture⟩
  invFun F := ⟨D.Iplus ⊤ (φ '' F.carrier), Causality.isIndecomposableFuture_image hφ
    F.isIndecomposableFuture⟩
  left_inv G := by
    cases G with
    | mk G hG => simp only [hG.isFutureSet.image_preimage hd]
  right_inv F := by
    cases F with
    | mk F hF => simp only [hF.isFutureSet.preimage_image hφ]

theorem idealFutureEquiv_le_iff [T1Space M] [T1Space N] (hd : DenseRange φ)
    (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) (F G : IdealFuture D) :
    (idealFutureEquiv hd hφ F).carrier ⊆ (idealFutureEquiv hd hφ G).carrier ↔
      F.carrier ⊆ G.carrier :=
  F.isIndecomposableFuture.isFutureSet.preimage_subset_iff hd G.isIndecomposableFuture.isFutureSet

/-- The bijection keeps and reflects the chronological relation of the completion. -/
theorem idealLt_idealFutureEquiv_iff [T1Space M] [T1Space N] (hd : DenseRange φ)
    (hφ : ∀ a b, D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) (F G : IdealFuture D) :
    (idealFutureEquiv hd hφ F).IdealLt (idealFutureEquiv hd hφ G) ↔ F.IdealLt G := by
  have hF := F.isIndecomposableFuture.isFutureSet
  have hG := G.isIndecomposableFuture.isFutureSet
  constructor
  · rintro ⟨a, ha, hGa⟩
    refine ⟨φ a, ha, fun p hp => ?_⟩
    rw [← hG.image_preimage hd] at hp
    obtain ⟨_, ⟨b, hb, rfl⟩, hbp⟩ := hp
    exact Precausality.mem_Iplus_singleton.2
      (D.lt_trans ((hφ a b).2 (Precausality.mem_Iplus_singleton.1 (hGa hb))) hbp)
  · rintro ⟨x, hx, hGx⟩
    obtain ⟨z, hz, hzx⟩ := hF.exists_lt hx
    obtain ⟨a, ha, hax⟩ := hd.exists_mem_open (hF.isOpen.inter (D.isOpen_lt_left ⊤ x)) ⟨z, hz, hzx⟩
    exact ⟨a, ha, fun b hb => Precausality.mem_Iplus_singleton.2 ((hφ a b).1
      (D.lt_trans hax (Precausality.mem_Iplus_singleton.1 (hGx hb))))⟩

/-- **The points of a closed set with a dense complement `W`** are given by indecomposable futures of
`W`, when two points of `W` which are chronologically related are so in `W`: `N` and `W` have the
same completion. -/
def idealFutureEquiv_onOpen [T1Space N] (D : Causality N) (W : Opens N) (hd : Dense (W : Set N))
    (hW : ∀ a ∈ W, ∀ b ∈ W, D.lt ⊤ a b → D.lt W a b) :
    IdealFuture D ≃ IdealFuture (GluedCausality.onOpen D W) :=
  idealFutureEquiv (φ := (Subtype.val : W → N)) hd.denseRange_val fun a b => by
    have h : imageOpens (⊤ : Opens W) = W := SetLike.coe_injective (by
      show Subtype.val '' (univ : Set W) = _
      rw [image_univ, Subtype.range_coe])
    rw [GluedCausality.onOpen_lt_iff, h]
    exact ⟨hW a a.2 b b.2, D.lt_mono le_top⟩

end Causal
