import Causal.CBG.CorrespondingCompact
import Causal.Flat.CBG

/-!
# CGHD data over flat spacetimes for which `CorrespondingCompact` fails

Programme target `T-abs-cbg-corresponding-compact`, the witness (model flat-gx, no paper label).

`M = 𝐌` (Minkowski space, `ℝ × ℝᵈ`, `d ≥ 1`), `N = 𝐌 ∖ J⁺(a)` with `a = (1, 0)`, `U = {t < 1}`,
`ψ = id`, `S = {t = 0}`. `N` and `U` are open sets containing `S`, causally convex because
past-closed, so `S` is a Cauchy surface of both.
Every `(1, v)`, `v ≠ 0`, is in `∂U` and in `N`, and corresponds to itself; as `v → 0`
these points converge to `a ∈ ∂U` in `M` and leave every compact set of `N`, for `a ∉ N`.

## What is proved (no `sorry`)

* `cghdData_offCone`: these are `CGHDData` over `flatGeometry d` (any `d`).
* `not_correspondingCompact_offCone`: the property fails (`d ≥ 1`); closed form
  `exists_cghdData_not_correspondingCompact`.
* `correspondingCompact_offCone_swap`: from `N` to `M` the property holds.
* `correspondingCompact_below`: an instance of the positive criterion with corresponding points:
  `N = {t < 2}`, `U = {t < 1}`, `C = {t = 1}` closed and non-empty.

## SCOPE (disclosed)

* `U` is not maximal: `ψ = id` extends to `N`. For a pair with no corresponding boundary point, as a
  maximal one, the property is vacuous (`CGHDData.correspondingCompact_of_correspondingSet_eq_empty`).
* The flat geometry is regular: nothing singular occurs (`sing = ∅`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace CBG

open Set Topology Filter Function TopologicalSpace Flat

variable (d : ℕ)

/-- Minkowski space as a structure of the flat geometry. -/
noncomputable def mStr : (flatGeometry d).Str (Minkowski d) :=
  flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus (Minkowski d)

theorem causality_mStr : (flatGeometry d).causality (mStr d) = minkowski d :=
  (causality_flatStr (Minkowski d)).trans flatCausality_self

/-- The slab `{t < c}`. -/
def below (c : ℝ) : Opens (Minkowski d) :=
  ⟨{x | x.1 < c}, isOpen_lt continuous_fst continuous_const⟩

/-- `{t < 1 + ‖x‖}`: Minkowski space minus the causal future of `(1, 0)`
(`coe_offCone`). -/
def offCone : Opens (Minkowski d) :=
  ⟨{x | x.1 < 1 + ‖x.2‖}, isOpen_lt continuous_fst (continuous_const.add continuous_snd.norm)⟩

variable {d}

theorem mem_below {c : ℝ} {x : Minkowski d} : x ∈ below d c ↔ x.1 < c := Iff.rfl

theorem mem_offCone {x : Minkowski d} : x ∈ offCone d ↔ x.1 < 1 + ‖x.2‖ := Iff.rfl

theorem coe_offCone :
    (offCone d : Set (Minkowski d)) = ((minkowski d).Jplus ⊤ {((1, 0) : Minkowski d)})ᶜ := by
  ext x
  rw [SetLike.mem_coe, mem_offCone, mem_compl_iff, Precausality.mem_Jplus_singleton,
    minkowski_le_top_iff, sub_zero, not_le]
  constructor <;> intro h <;> linarith

theorem below_causallyConvexIn {c : ℝ} :
    ((flatGeometry d).causality (mStr d)).CausallyConvexIn (below d c : Set (Minkowski d)) ⊤ := by
  refine ⟨fun _ _ => trivial, fun _ _ x hx y hy => ?_⟩
  have hyx := (Precausality.mem_diamond.1 hy).2
  rw [causality_mStr, minkowski_le_top_iff] at hyx
  rw [SetLike.mem_coe, mem_below] at hx ⊢
  linarith [norm_nonneg (x.2 - y.2)]

theorem offCone_causallyConvexIn :
    ((flatGeometry d).causality (mStr d)).CausallyConvexIn (offCone d : Set (Minkowski d)) ⊤ := by
  refine ⟨fun _ _ => trivial, fun _ _ x hx y hy => ?_⟩
  have hyx := (Precausality.mem_diamond.1 hy).2
  rw [causality_mStr, minkowski_le_top_iff] at hyx
  rw [SetLike.mem_coe, mem_offCone] at hx ⊢
  linarith [norm_sub_norm_le x.2 y.2]

theorem frontier_below (c : ℝ) : frontier (below d c : Set (Minkowski d)) = {x | x.1 = c} := by
  have h : (below d c : Set (Minkowski d)) = Prod.fst ⁻¹' Iio c := rfl
  rw [h, ← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst, frontier_Iio]
  rfl

instance connectedSpace_below (c : ℝ) : ConnectedSpace (below d c) := by
  refine isConnected_iff_connectedSpace.1 ?_
  have h : (below d c : Set (Minkowski d)) = Iio c ×ˢ univ := by
    ext x; simp [mem_below]
  rw [h]
  exact isConnected_Iio.prod isConnected_univ

instance connectedSpace_offCone : ConnectedSpace (offCone d) := by
  refine isConnected_iff_connectedSpace.1 ?_
  have h : (offCone d : Set (Minkowski d)) =
      (fun x : Minkowski d => ((x.1 + ‖x.2‖, x.2) : Minkowski d)) '' (Iio 1 ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      rw [SetLike.mem_coe, mem_offCone] at hx
      exact ⟨(x.1 - ‖x.2‖, x.2), ⟨by show x.1 - ‖x.2‖ < 1; linarith, trivial⟩, by simp⟩
    · rintro ⟨y, ⟨hy, -⟩, rfl⟩
      have hy' : y.1 < 1 := hy
      show y.1 + ‖y.2‖ < 1 + ‖y.2‖
      linarith
  rw [h]
  exact (isConnected_Iio.prod isConnected_univ).image _ (by fun_prop)

theorem gh_mStr : ((flatGeometry d).causality (mStr d)).GloballyHyperbolic := by
  rw [causality_mStr]; exact minkowski_globallyHyperbolic

theorem cauchy_mStr :
    ((flatGeometry d).causality (mStr d)).IsCauchySurface (minkowskiSlice d 0) := by
  rw [causality_mStr]; exact minkowski_isCauchySurface_slice 0

theorem slice_subset_below {c : ℝ} (hc : 0 < c) :
    minkowskiSlice d 0 ⊆ (below d c : Set (Minkowski d)) := fun x hx => by
  have hx : x.1 = 0 := hx
  show x.1 < c
  rwa [hx]

theorem below_le_offCone : below d 1 ≤ offCone d := fun x hx => by
  have hx : x.1 < 1 := hx
  show x.1 < 1 + ‖x.2‖
  linarith [norm_nonneg x.2]

/-- A base point of the open sets below. -/
def basePt (W : Opens (Minkowski d)) (h : ((0, 0) : Minkowski d) ∈ W) : W := ⟨(0, 0), h⟩

theorem zero_mem_offCone : ((0, 0) : Minkowski d) ∈ offCone d := by
  rw [mem_offCone]; simp

theorem zero_mem_below {c : ℝ} (hc : 0 < c) : ((0, 0) : Minkowski d) ∈ below d c := hc

/-- **The witness data**: `M = 𝐌`, `N = 𝐌 ∖ J⁺((1, 0))`, `U = {t < 1}`, `ψ = id`, `S = {t = 0}` satisfy
every hypothesis of `CGHDData` over the flat geometry. -/
theorem cghdData_offCone :
    CGHDData (flatGeometry d) (mStr d) ((flatGeometry d).restrict (mStr d) (offCone d)) (below d 1)
      (corestr (offCone d) (basePt _ zero_mem_offCone)) (minkowskiSlice d 0) :=
  cghdData_restrict (mStr d) gh_mStr cauchy_mStr (slice_subset_below one_pos) below_le_offCone
    below_causallyConvexIn offCone_causallyConvexIn _

/-- `(1, 0) ∈ ∂U` is a limit of points `(1, v)`, `v ≠ 0`, which correspond to themselves, and is not in
`N`: `C = ∂U ∩ N` is not closed. -/
theorem not_isClosed_frontier_below_inter_offCone [NeZero d] :
    ¬ IsClosed (frontier (below d 1 : Set (Minkowski d)) ∩ offCone d) := by
  intro h
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨EuclideanSpace.single 0 1, 0, fun h0 => by simpa using congrArg norm h0⟩
  have hcl : (0 : EuclideanSpace ℝ (Fin d)) ∈ closure ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [(dense_compl_singleton (0 : EuclideanSpace ℝ (Fin d))).closure_eq]; trivial
  have hmaps : MapsTo (fun v : EuclideanSpace ℝ (Fin d) => ((1, v) : Minkowski d)) {0}ᶜ
      (frontier (below d 1 : Set (Minkowski d)) ∩ offCone d) := fun v hv => by
    refine ⟨by rw [frontier_below]; rfl, ?_⟩
    show (1 : ℝ) < 1 + ‖v‖
    linarith [norm_pos_iff.2 hv]
  have := map_mem_closure (Continuous.prodMk_right (1 : ℝ)) hcl hmaps
  rw [h.closure_eq] at this
  have h2 : (1 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖ := this.2
  simp at h2

/-- **CGHD data do not keep corresponding points in a compact set**: the property fails for the data of
`cghdData_offCone`, in every space dimension `d ≥ 1`. -/
theorem not_correspondingCompact_offCone [NeZero d] :
    ¬ Gluing.CorrespondingCompact (Subtype.val : below d 1 → Minkowski d)
      (corestr (offCone d) (basePt _ zero_mem_offCone) ∘ Subtype.val) := by
  rw [cghdData_offCone.correspondingCompact_iff, correspondingSet_corestr below_le_offCone]
  exact not_isClosed_frontier_below_inter_offCone

/-- The property holds from the other side: it fails on one side only. -/
theorem correspondingCompact_offCone_swap :
    Gluing.CorrespondingCompact
      (corestr (offCone d) (basePt _ zero_mem_offCone) ∘ (Subtype.val : below d 1 → Minkowski d))
      Subtype.val := by
  haveI : LocallyCompactSpace (offCone d) := (offCone d).isOpen.locallyCompactSpace
  exact correspondingCompact_restrict_swap below_le_offCone _

/-- **The answer to the target, closed form**: over the flat geometry of every space dimension `d ≥ 1`,
there are admissible CGHD data for which `CorrespondingCompact` fails. -/
theorem exists_cghdData_not_correspondingCompact (d : ℕ) [NeZero d] :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N) (s : (flatGeometry d).Str M)
      (t : (flatGeometry d).Str N) (U : Opens M) (ψ : M → N) (S : Set M),
      T2Space M ∧ ConnectedSpace M ∧ SecondCountableTopology M ∧ T2Space N ∧ ConnectedSpace N ∧
      SecondCountableTopology N ∧ CGHDData (flatGeometry d) s t U ψ S ∧
      ¬ Gluing.CorrespondingCompact (Subtype.val : U → M) (ψ ∘ Subtype.val) :=
  ⟨Minkowski d, offCone d, inferInstance, inferInstance, mStr d, _, below d 1, _, minkowskiSlice d 0,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    cghdData_offCone, not_correspondingCompact_offCone⟩

/-- **An instance of the positive criterion with corresponding points**: `N = {t < 2}`, `U = {t < 1}`,
`ψ = id`. `C = {t = 1}` is closed and non-empty, and the property holds. -/
theorem correspondingCompact_below :
    CGHDData (flatGeometry d) (mStr d) ((flatGeometry d).restrict (mStr d) (below d 2)) (below d 1)
        (corestr (below d 2) (basePt _ (zero_mem_below two_pos))) (minkowskiSlice d 0) ∧
      correspondingSet (below d 1 : Set (Minkowski d))
        (corestr (below d 2) (basePt _ (zero_mem_below two_pos))) = {x | x.1 = 1} ∧
      ({x | x.1 = 1} : Set (Minkowski d)).Nonempty ∧
      Gluing.CorrespondingCompact (Subtype.val : below d 1 → Minkowski d)
        (corestr (below d 2) (basePt _ (zero_mem_below two_pos)) ∘ Subtype.val) := by
  have hle : below d 1 ≤ below d 2 := fun x hx => lt_trans (show x.1 < 1 from hx) one_lt_two
  have hD := cghdData_restrict (mStr d) gh_mStr cauchy_mStr (slice_subset_below one_pos) hle
    below_causallyConvexIn below_causallyConvexIn (basePt _ (zero_mem_below two_pos))
  have hC : correspondingSet (below d 1 : Set (Minkowski d))
      (corestr (below d 2) (basePt _ (zero_mem_below two_pos))) = {x | x.1 = 1} := by
    rw [correspondingSet_corestr hle, frontier_below]
    refine inter_eq_left.2 fun x hx => ?_
    have hx : x.1 = 1 := hx
    show x.1 < 2
    rw [hx]; exact one_lt_two
  refine ⟨hD, hC, ⟨(1, 0), rfl⟩, hD.correspondingCompact_iff.2 ?_⟩
  rw [hC]
  exact isClosed_eq continuous_fst continuous_const

end CBG

end Causal
