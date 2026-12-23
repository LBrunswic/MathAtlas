import Mathlib

/-!
# The frontier of an open disc is connected, that of an open annulus is the union of its two ends

Target `T-bbs-region-frontier` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N62 § 4), general part: point-set topology only, no import from the package. **No label is marked.**
`papers/bbs/legacy/labeled/colI_v1.tex` l.2066–2069 uses the facts proved here, for a de Sitter
region:

> If $T$ is a disk, we are done. Hence we can assume that $T$ is homeomorphic to the annulus. […]
> Let $C'$ be the other connected boundary component of $T$, \textit{i.e.} its future boundary.
> (l.2066–2069)

## Main declarations (all proved, 0 `sorry`)

* `GX.EndsFrontier.isConnected_iInter_of_directed`: a directed intersection of compact
  connected sets of a Hausdorff space is connected (`IsConnected`, so non-empty).
* `GX.EndsFrontier.limitSet`: `⋂ₙ closure (e⁻¹ (S n))` for `e : U ≃ₜ Y`, `S n ⊆ Y`.
* **Discs.** `GX.EndsFrontier.isConnected_frontier_of_disk`: `U` open, `closure U` compact,
  `U ≃ₜ ℝ²`: `frontier U` is connected and non-empty. The same for every proper real normed space of
  rank `> 1`: `GX.EndsFrontier.isConnected_frontier_of_homeomorph_normedSpace`.
* **The ends of an annulus.** `GX.EndsFrontier.annulusEnd e b` (`b = true`: `t → +∞`), for
  `e : U ≃ₜ Y × ℝ`; `GX.EndsFrontier.annulusEnds U`, the set of the end sets of all
  `e : U ≃ₜ Circle × ℝ`. `GX.EndsFrontier.annulusEnds_eq`: any one `e` gives them,
  `annulusEnds U = {annulusEnd e true, annulusEnd e false}`
  (`GX.EndsFrontier.exists_annulusEnd_eq`: a change of parametrisation permutes the ends).
* **The frontier of an annulus.** `GX.EndsFrontier.exists_annulus_ends`:
  `frontier U = A ∪ B` with `annulusEnds U = {A, B}`, `A` and `B` compact, connected, non-empty.
  `GX.EndsFrontier.existsUnique_other_end`: given one end `A`, « the other » `B` is unique.
* **The ends may meet, and may be equal.** `GX.EndsFrontier.onePoint_ends_equal` (both ends
  are `{∞}` in the one-point compactification of `Circle × ℝ`),
  `GX.EndsFrontier.exists_ends_meet_ne` (in a compact Hausdorff space, they meet and
  differ). `GX.EndsFrontier.components_frontier_annulus`: disjoint, they are the two
  connected components of `frontier U`; if they meet, `frontier U` is connected.
* **Inside a set `P ⊇ frontier U`.** `GX.EndsFrontier.componentsMeeting P F` (the components
  of `P` met by `F`); a disc meets one
  (`GX.EndsFrontier.exists_componentsMeeting_eq_singleton`), an annulus one or two
  (`GX.EndsFrontier.exists_componentsMeeting_annulus`).
  `GX.EndsFrontier.frontier_eq_or_exists_other_end`: a component `C` of `P` with
  `C ⊆ frontier U`, `U` an annulus, is the whole frontier or one of the two ends, the other end
  being then disjoint from `C`.
* **Two frontier lemmas.** `GX.EndsFrontier.disjoint_frontier_connectedComponentIn`,
  `GX.EndsFrontier.frontier_subset_of_subset_closure`.

## Hypothesis checklist

| roadmap, N62 § 4 | here |
|---|---|
| « in a compact Hausdorff space » | ⚠ weakened: a Hausdorff space in which `closure U` is compact. Some compactness is needed: `U = X = ℝ²` has empty frontier |
| « an open U ≃ₜ EuclideanSpace ℝ (Fin 2) » | ✓ carried |
| « an open U ≃ₜ Circle × ℝ » | ✓ carried; the ends are defined for `Y × ℝ`, and `Y` compact connected is what the proofs use |
| « A and B non-empty, compact and connected » | ✓ |
| « the limit sets of the two ends » | ✓ `annulusEnd`, independent of the parametrisation up to order |

Instances: `GX.EndsFrontier.isConnected_frontier_unitBall` (disc, the ambient space not
compact), `GX.EndsFrontier.onePoint_ends_equal` and
`GX.EndsFrontier.exists_ends_meet_ne` (annuli); disjoint ends: `dS²` in `HS²`, in
`GX.BBS.HSRegionFrontier`.

## SCOPE (disclosed)

* **(a)** No homeomorphism type of the frontier or of an end is claimed, and no collar.
* **(b)** « the other connected boundary component » is the other end; it is a second connected
  component of the frontier only when the two ends are disjoint, which is a hypothesis here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology

namespace GX

namespace EndsFrontier

/-! ## 1. Decreasing intersections of continua -/

/-- **A directed (decreasing) intersection of compact connected sets of a Hausdorff space is
connected** (non-empty included). -/
theorem isConnected_iInter_of_directed {X ι : Type*} [TopologicalSpace X] [T2Space X] [Nonempty ι]
    {K : ι → Set X} (hd : Directed (· ⊇ ·) K) (hc : ∀ i, IsCompact (K i))
    (hK : ∀ i, IsConnected (K i)) : IsConnected (⋂ i, K i) := by
  have hcl : IsClosed (⋂ i, K i) := isClosed_iInter fun i => (hc i).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd
    (fun i => (hK i).nonempty) hc fun i => (hc i).isClosed, ?_⟩
  have hcc : IsCompact (⋂ i, K i) :=
    (hc (Classical.arbitrary ι)).of_isClosed_subset hcl (iInter_subset _ _)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hcl]
  intro u v hu hv huv hdisj
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hcc.inter_right hu) (hcc.inter_right hv) (hdisj.mono inter_subset_right inter_subset_right)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hd hc (U := U ∪ V) fun x hx =>
    (hU.union hV).mem_nhds ((huv hx).imp (fun h => huU ⟨hx, h⟩) fun h => hvV ⟨hx, h⟩)
  rcases (hK i).isPreconnected.subset_or_subset hU hV hUV hi with h | h
  · refine Or.inl fun x hx => (huv hx).resolve_right fun hxv => ?_
    exact Set.disjoint_left.1 hUV (h (iInter_subset _ i hx)) (hvV ⟨hx, hxv⟩)
  · refine Or.inr fun x hx => (huv hx).resolve_left fun hxu => ?_
    exact Set.disjoint_left.1 hUV (huU ⟨hx, hxu⟩) (h (iInter_subset _ i hx))

/-! ## 2. The limit set of a decreasing sequence through a parametrisation -/

section LimitSet

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X}

/-- **The limit set in `X` of a sequence `S n` of subsets of `Y`**, read in `U ⊆ X` through
`e : U ≃ₜ Y`: `⋂ₙ closure (e⁻¹ (S n))`, the closures taken in `X`. -/
def limitSet (e : U ≃ₜ Y) (S : ℕ → Set Y) : Set X :=
  ⋂ n, closure ((fun y => (e.symm y : X)) '' S n)

theorem image_subset (e : U ≃ₜ Y) (S : Set Y) : (fun y => (e.symm y : X)) '' S ⊆ U := by
  rintro _ ⟨y, -, rfl⟩
  exact (e.symm y).2

theorem continuous_param (e : U ≃ₜ Y) : Continuous fun y => (e.symm y : X) :=
  continuous_subtype_val.comp e.symm.continuous

theorem isClosed_limitSet (e : U ≃ₜ Y) (S : ℕ → Set Y) : IsClosed (limitSet e S) :=
  isClosed_iInter fun _ => isClosed_closure

theorem limitSet_subset_closure (e : U ≃ₜ Y) (S : ℕ → Set Y) : limitSet e S ⊆ closure U :=
  (iInter_subset _ 0).trans (closure_mono (image_subset e _))

theorem isCompact_limitSet (hc : IsCompact (closure U)) (e : U ≃ₜ Y) (S : ℕ → Set Y) :
    IsCompact (limitSet e S) :=
  hc.of_isClosed_subset (isClosed_limitSet e S) (limitSet_subset_closure e S)

/-- The limit set of a decreasing sequence of connected sets is connected (non-empty included), when
`closure U` is compact. -/
theorem isConnected_limitSet [T2Space X] (hc : IsCompact (closure U)) (e : U ≃ₜ Y)
    {S : ℕ → Set Y} (hS : Antitone S) (hSc : ∀ n, IsConnected (S n)) :
    IsConnected (limitSet e S) := by
  refine isConnected_iInter_of_directed (directed_of_isDirected_le fun m n h => ?_) (fun n => ?_)
    fun n => ((hSc n).image _ (continuous_param e).continuousOn).closure
  · exact closure_mono (image_mono (hS h))
  · exact hc.of_isClosed_subset isClosed_closure (closure_mono (image_subset e _))

/-- If the `S n` leave every point of `Y`, their limit set avoids `U`. -/
theorem disjoint_limitSet (hU : IsOpen U) (e : U ≃ₜ Y) {S : ℕ → Set Y}
    (hS : ∀ y, ∃ n, y ∉ closure (S n)) : Disjoint (limitSet e S) U := by
  refine Set.disjoint_left.2 fun x hx hxU => ?_
  obtain ⟨n, hn⟩ := hS (e ⟨x, hxU⟩)
  have hW : IsOpen (((↑) : U → X) '' (e ⁻¹' (closure (S n))ᶜ)) :=
    hU.isOpenMap_subtype_val _ (isClosed_closure.isOpen_compl.preimage e.continuous)
  obtain ⟨z, ⟨w, hw, rfl⟩, ⟨y, hy, hyz⟩⟩ :=
    mem_closure_iff.1 (mem_iInter.1 hx n) _ hW ⟨⟨x, hxU⟩, hn, rfl⟩
  have : e.symm y = w := Subtype.ext hyz
  exact hw (subset_closure (by rw [← this, e.apply_symm_apply]; exact hy))

theorem limitSet_subset_frontier (hU : IsOpen U) (e : U ≃ₜ Y) {S : ℕ → Set Y}
    (hS : ∀ y, ∃ n, y ∉ closure (S n)) : limitSet e S ⊆ frontier U := by
  rw [hU.frontier_eq]
  exact fun x hx => ⟨limitSet_subset_closure e S hx,
    Set.disjoint_left.1 (disjoint_limitSet hU e hS) hx⟩

/-- If the complements of the `S n` are compact, the frontier of `U` lies in the limit set. -/
theorem frontier_subset_limitSet [T2Space X] (hU : IsOpen U) (e : U ≃ₜ Y) {S : ℕ → Set Y}
    (hS : ∀ n, IsCompact (S n)ᶜ) : frontier U ⊆ limitSet e S := by
  rw [hU.frontier_eq]
  rintro x ⟨hx, hxU⟩
  refine mem_iInter.2 fun n => ?_
  have hsub : U ⊆ (fun y => (e.symm y : X)) '' S n ∪ (fun y => (e.symm y : X)) '' (S n)ᶜ := by
    intro z hz
    rw [← image_union, union_compl_self, image_univ]
    exact ⟨e ⟨z, hz⟩, by simp⟩
  have h := closure_mono hsub hx
  rw [closure_union, ((hS n).image (continuous_param e)).isClosed.closure_eq] at h
  exact h.resolve_right fun h' => hxU (image_subset e _ h')

theorem limitSet_union (e : U ≃ₜ Y) {S T : ℕ → Set Y} (hS : Antitone S) (hT : Antitone T) :
    limitSet e (fun n => S n ∪ T n) = limitSet e S ∪ limitSet e T := by
  refine subset_antisymm (fun x hx => ?_) (union_subset ?_ ?_)
  · by_contra h
    simp only [limitSet, mem_union, mem_iInter, not_or, not_forall] at h
    obtain ⟨⟨m, hm⟩, n, hn⟩ := h
    have h1 := mem_iInter.1 hx (max m n)
    rw [image_union, closure_union] at h1
    rcases h1 with h1 | h1
    · exact hm (closure_mono (image_mono (hS (le_max_left m n))) h1)
    · exact hn (closure_mono (image_mono (hT (le_max_right m n))) h1)
  · exact iInter_mono fun n => closure_mono (image_mono subset_union_left)
  · exact iInter_mono fun n => closure_mono (image_mono subset_union_right)

end LimitSet

/-! ## 3. Discs -/

section Disk

variable {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The outside of a closed ball about `0` is connected in real dimension `> 1`. -/
theorem isConnected_norm_gt (h : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected {x : E | r < ‖x‖} := by
  have h1 : IsConnected (Ioi r ×ˢ Metric.sphere (0 : E) 1) :=
    isConnected_Ioi.prod (isConnected_sphere h 0 zero_le_one)
  have h2 := h1.image (fun p : ℝ × E => p.1 • p.2) (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · intro hx
    have hx0 : 0 < ‖x‖ := hr.trans_lt hx
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    · simp only [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    have hs' : r < s := hs
    have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    show r < ‖s • y‖
    rw [norm_smul, hy', mul_one, Real.norm_eq_abs, abs_of_nonneg (hr.trans hs'.le)]
    exact hs'

/-- **The frontier of an open cell of dimension `> 1` is connected and non-empty**: `U` open with
compact closure in a Hausdorff space, `U ≃ₜ E`, `E` a proper real normed space of rank `> 1`. -/
theorem isConnected_frontier_of_homeomorph_normedSpace [ProperSpace E]
    (hE : 1 < Module.rank ℝ E) (hU : IsOpen U) (hc : IsCompact (closure U)) (e : U ≃ₜ E) :
    IsConnected (frontier U) := by
  have hcpl : ∀ n : ℕ, {x : E | (n : ℝ) < ‖x‖}ᶜ = Metric.closedBall 0 n := fun n => by
    ext x; simp
  have h : frontier U = limitSet e fun n => {x : E | (n : ℝ) < ‖x‖} := by
    refine subset_antisymm (frontier_subset_limitSet hU e fun n => ?_)
      (limitSet_subset_frontier hU e fun y => ?_)
    · rw [hcpl]; exact isCompact_closedBall _ _
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      refine ⟨n, fun hy => ?_⟩
      have h1 : closure {x : E | (n : ℝ) < ‖x‖} ⊆ {x : E | (n : ℝ) ≤ ‖x‖} :=
        closure_minimal (fun x (hx : (n : ℝ) < ‖x‖) => hx.le)
          (isClosed_le continuous_const continuous_norm)
      exact absurd (h1 hy) (not_le.2 hn)
  rw [h]
  refine isConnected_limitSet hc e (fun m n hmn x hx => ?_) fun n =>
    isConnected_norm_gt hE n.cast_nonneg
  exact lt_of_le_of_lt (Nat.cast_le.2 hmn) (show (n : ℝ) < ‖x‖ from hx)

/-- **The frontier of an open disc is non-empty and connected**: `U` open with compact closure in a
Hausdorff space, `U ≃ₜ ℝ²`. -/
theorem isConnected_frontier_of_disk (hU : IsOpen U) (hc : IsCompact (closure U))
    (h : Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2))) : IsConnected (frontier U) := by
  refine isConnected_frontier_of_homeomorph_normedSpace ?_ hU hc h.some
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- **Instance in a space that is not compact**: the open unit ball of `ℝ²`, with compact closure;
its frontier is connected. -/
theorem isConnected_frontier_unitBall :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    IsOpen U ∧ IsCompact (closure U) ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) ∧ IsConnected (frontier U) := by
  intro U
  have hc : IsCompact (closure U) := Metric.isBounded_ball.isCompact_closure
  have he : Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)) := ⟨Homeomorph.unitBall.symm⟩
  exact ⟨Metric.isOpen_ball, hc, he,
    fun h => (not_compactSpace_iff.2 inferInstance : ¬ CompactSpace (EuclideanSpace ℝ (Fin 2))) h,
    isConnected_frontier_of_disk Metric.isOpen_ball hc he⟩

end Disk

/-! ## 4. The two ends of `Y × ℝ` -/

section Model

/-- The sign `±1` of a Boolean, `true ↦ 1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- **The `n`-th neighbourhood of the end `b` of `Y × ℝ`**: `n < t` for `b = true`, `t < −n` for
`b = false`. -/
def endNhd (Y : Type*) (b : Bool) (n : ℕ) : Set (Y × ℝ) := {p | (n : ℝ) < sgn b * p.2}

variable {Y Y' : Type*}

theorem antitone_endNhd (b : Bool) : Antitone (endNhd Y b) :=
  fun _ n h p hp => lt_of_le_of_lt (Nat.cast_le.2 h) (show (n : ℝ) < sgn b * p.2 from hp)

theorem disjoint_endNhd (b : Bool) (m n : ℕ) : Disjoint (endNhd Y b m) (endNhd Y (!b) n) := by
  refine Set.disjoint_left.2 fun p hp hq => ?_
  have h1 : (m : ℝ) < sgn b * p.2 := hp
  have h2 : (n : ℝ) < sgn (!b) * p.2 := hq
  rw [sgn_not] at h2
  linarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]

theorem nonempty_endNhd [Nonempty Y] (b : Bool) (n : ℕ) : (endNhd Y b n).Nonempty := by
  refine ⟨(Classical.arbitrary Y, sgn b * (n + 1)), ?_⟩
  show (n : ℝ) < sgn b * (sgn b * (n + 1))
  rw [← mul_assoc, sgn_mul_self]; linarith

theorem mem_endNhd_union (b : Bool) (n : ℕ) (p : Y × ℝ) :
    p ∈ endNhd Y b n ∪ endNhd Y (!b) n ↔ (n : ℝ) < |p.2| := by
  have : p ∈ endNhd Y b n ∪ endNhd Y (!b) n ↔ (n : ℝ) < sgn b * p.2 ∨ (n : ℝ) < sgn (!b) * p.2 :=
    Iff.rfl
  rw [this, lt_abs]
  cases b <;> simp [sgn, or_comm]

variable [TopologicalSpace Y] [TopologicalSpace Y']

theorem isOpen_endNhd (b : Bool) (n : ℕ) : IsOpen (endNhd Y b n) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_snd)

theorem isConnected_endNhd [ConnectedSpace Y] (b : Bool) (n : ℕ) :
    IsConnected (endNhd Y b n) := by
  have h := (isConnected_univ (α := Y)).prod (isConnected_Ioi (a := (n : ℝ)))
  have h2 := h.image (fun p : Y × ℝ => (p.1, sgn b * p.2)) (by fun_prop)
  convert h2 using 1
  ext ⟨y, t⟩
  constructor
  · intro ht
    refine ⟨(y, sgn b * t), ⟨mem_univ _, ht⟩, ?_⟩
    simp only [← mul_assoc, sgn_mul_self, one_mul]
  · rintro ⟨⟨y', s⟩, ⟨-, hs⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    show (n : ℝ) < sgn b * (sgn b * s)
    rw [← mul_assoc, sgn_mul_self, one_mul]; exact hs

theorem notMem_closure_endNhd (p : Y × ℝ) :
    ∃ n, p ∉ closure (endNhd Y true n ∪ endNhd Y false n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
  refine ⟨n, fun hp => ?_⟩
  have h1 : closure (endNhd Y true n ∪ endNhd Y false n) ⊆ {q | (n : ℝ) ≤ |q.2|} :=
    closure_minimal (fun q hq => ((mem_endNhd_union true n q).1 hq).le)
      (isClosed_le continuous_const continuous_snd.abs)
  exact absurd (h1 hp) (not_le.2 hn)

theorem isCompact_compl_endNhd [CompactSpace Y] (n : ℕ) :
    IsCompact (endNhd Y true n ∪ endNhd Y false n)ᶜ := by
  have : (endNhd Y true n ∪ endNhd Y false n)ᶜ = univ ×ˢ Icc (-(n : ℝ)) n := by
    ext p
    have := mem_endNhd_union true n p
    rw [Bool.not_true] at this
    rw [mem_compl_iff, this, not_lt, abs_le]
    simp
  rw [this]
  exact isCompact_univ.prod isCompact_Icc

/-- A homeomorphism `Y × ℝ ≃ₜ Y' × ℝ`, `Y`, `Y'` compact, `Y` connected, sends each end into an
end. -/
theorem exists_end_mapsTo [ConnectedSpace Y] [CompactSpace Y'] (h : Y × ℝ ≃ₜ Y' × ℝ) (b : Bool) :
    ∃ b' : Bool, ∀ n, ∃ m, MapsTo h (endNhd Y b m) (endNhd Y' b' n) := by
  have step : ∀ n, ∃ b' m, MapsTo h (endNhd Y b m) (endNhd Y' b' n) := by
    intro n
    have hK : IsCompact (h ⁻¹' (endNhd Y' true n ∪ endNhd Y' false n)ᶜ) :=
      h.isCompact_preimage.2 (isCompact_compl_endNhd n)
    obtain ⟨r, hr⟩ := (hK.image (f := fun p : Y × ℝ => |p.2|) (by fun_prop)).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_gt r
    have hsub : h '' endNhd Y b m ⊆ endNhd Y' true n ∪ endNhd Y' false n := by
      rintro _ ⟨p, hp, rfl⟩
      by_contra hcon
      have h1 : |p.2| ≤ r := hr ⟨p, hcon, rfl⟩
      have h2 := (mem_endNhd_union b m p).1 (Or.inl hp)
      linarith
    have hpre := ((isConnected_endNhd b m).image h h.continuous.continuousOn).isPreconnected
    rcases hpre.subset_or_subset (isOpen_endNhd _ _) (isOpen_endNhd _ _)
      (disjoint_endNhd true n n) hsub with h' | h'
    · exact ⟨true, m, mapsTo_iff_image_subset.2 h'⟩
    · exact ⟨false, m, mapsTo_iff_image_subset.2 h'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨n₁, h₁⟩ := hcon true
  obtain ⟨n₂, h₂⟩ := hcon false
  obtain ⟨b', m, hm⟩ := step (max n₁ n₂)
  cases b'
  · exact h₂ m (hm.mono_right (antitone_endNhd false (le_max_right _ _)))
  · exact h₁ m (hm.mono_right (antitone_endNhd true (le_max_left _ _)))

end Model

/-! ## 5. The two ends of an open annulus -/

section Annulus

variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- **The limit set in `X` of the end `b` of `U ≃ₜ Y × ℝ`** (`b = true`: `t → +∞`):
`⋂ₙ closure (e⁻¹ {n < ±t})`. -/
def annulusEnd (e : U ≃ₜ Y × ℝ) (b : Bool) : Set X := limitSet e (endNhd Y b)

/-- **`frontier U` is the union of the two end sets**, `U` open in a Hausdorff space, `U ≃ₜ Y × ℝ`,
`Y` compact. -/
theorem frontier_eq_union_annulusEnd [T2Space X] [CompactSpace Y] (hU : IsOpen U)
    (e : U ≃ₜ Y × ℝ) : frontier U = annulusEnd e true ∪ annulusEnd e false := by
  rw [annulusEnd, annulusEnd, ← limitSet_union e (antitone_endNhd _) (antitone_endNhd _)]
  exact subset_antisymm (frontier_subset_limitSet hU e isCompact_compl_endNhd)
    (limitSet_subset_frontier hU e notMem_closure_endNhd)

theorem isConnected_annulusEnd [T2Space X] [ConnectedSpace Y] (hc : IsCompact (closure U))
    (e : U ≃ₜ Y × ℝ) (b : Bool) : IsConnected (annulusEnd e b) :=
  isConnected_limitSet hc e (antitone_endNhd b) (isConnected_endNhd b)

theorem isCompact_annulusEnd (hc : IsCompact (closure U)) (e : U ≃ₜ Y × ℝ) (b : Bool) :
    IsCompact (annulusEnd e b) := isCompact_limitSet hc e _

theorem annulusEnd_mono {e : U ≃ₜ Y × ℝ} {e' : U ≃ₜ Y' × ℝ} {b b' : Bool}
    (h : ∀ n, ∃ m, MapsTo (e.symm.trans e') (endNhd Y b m) (endNhd Y' b' n)) :
    annulusEnd e b ⊆ annulusEnd e' b' := by
  refine subset_iInter fun n => ?_
  obtain ⟨m, hm⟩ := h n
  refine (iInter_subset _ m).trans (closure_mono ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, hm hp, by simp⟩

/-- **The end sets do not depend on the parametrisation, up to their order**: for `e : U ≃ₜ Y × ℝ`
and `e' : U ≃ₜ Y' × ℝ`, `Y`, `Y'` compact and connected, a bijection `σ` of the two ends with
`annulusEnd e b = annulusEnd e' (σ b)`. -/
theorem exists_annulusEnd_eq [CompactSpace Y] [ConnectedSpace Y] [CompactSpace Y']
    [ConnectedSpace Y'] (e : U ≃ₜ Y × ℝ) (e' : U ≃ₜ Y' × ℝ) :
    ∃ σ : Bool ≃ Bool, ∀ b, annulusEnd e b = annulusEnd e' (σ b) := by
  choose σ hσ using exists_end_mapsTo (e.symm.trans e')
  choose τ hτ using exists_end_mapsTo (e'.symm.trans e)
  have h1 : ∀ b, τ (σ b) = b := by
    intro b
    by_contra hne
    have hb : τ (σ b) = !b := by cases b <;> cases h : τ (σ _) <;> simp_all
    obtain ⟨m, hm⟩ := hτ (σ b) 0
    obtain ⟨k, hk⟩ := hσ b m
    obtain ⟨p, hp⟩ := nonempty_endNhd (Y := Y) b k
    have hq := hm (hk hp)
    rw [hb] at hq
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.apply_symm_apply] at hq
    exact Set.disjoint_left.1 (disjoint_endNhd b k 0) hp hq
  have h2 : ∀ b, σ (τ b) = b := by
    intro b
    by_contra hne
    have hb : σ (τ b) = !b := by cases b <;> cases h : σ (τ _) <;> simp_all
    obtain ⟨m, hm⟩ := hσ (τ b) 0
    obtain ⟨k, hk⟩ := hτ b m
    obtain ⟨p, hp⟩ := nonempty_endNhd (Y := Y') b k
    have hq := hm (hk hp)
    rw [hb] at hq
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.apply_symm_apply] at hq
    exact Set.disjoint_left.1 (disjoint_endNhd b k 0) hp hq
  refine ⟨⟨σ, τ, h1, h2⟩, fun b => subset_antisymm (annulusEnd_mono (hσ b)) ?_⟩
  have := annulusEnd_mono (hτ (σ b))
  rwa [h1 b] at this

/-- **The ends of an open annulus `U ⊆ X`**: the sets of the form `annulusEnd e b`, over all
`e : U ≃ₜ Circle × ℝ` and `b`. It is a pair `{A, B}`, possibly with `A = B`
(`GX.EndsFrontier.annulusEnds_eq`). -/
def annulusEnds (U : Set X) : Set (Set X) :=
  {A | ∃ (e : U ≃ₜ Circle × ℝ) (b : Bool), A = annulusEnd e b}

/-- **Every parametrisation gives the ends.** -/
theorem annulusEnds_eq (e : U ≃ₜ Circle × ℝ) :
    annulusEnds U = {annulusEnd e true, annulusEnd e false} := by
  ext A
  constructor
  · rintro ⟨e', b, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_annulusEnd_eq e' e
    rw [hσ b]
    cases σ b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨e, true, rfl⟩
    · exact ⟨e, false, rfl⟩

/-- **« The other » end**: for an end `A` of an open annulus `U` with compact closure in a Hausdorff
space, there is exactly one `B` with `annulusEnds U = {A, B}`; `A` and `B` are compact, connected
and non-empty, and `frontier U = A ∪ B`. `A` and `B` may meet, and may be equal. -/
theorem existsUnique_other_end [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U)) {A : Set X}
    (hA : A ∈ annulusEnds U) :
    ∃! B, annulusEnds U = {A, B} ∧ IsCompact A ∧ IsConnected A ∧ IsCompact B ∧ IsConnected B ∧
      frontier U = A ∪ B := by
  obtain ⟨e, b, rfl⟩ := hA
  refine ⟨annulusEnd e (!b), ⟨?_, isCompact_annulusEnd hc e _, isConnected_annulusEnd hc e _,
    isCompact_annulusEnd hc e _, isConnected_annulusEnd hc e _, ?_⟩, ?_⟩
  · rw [annulusEnds_eq e]; cases b
    · exact pair_comm _ _
    · rfl
  · rw [frontier_eq_union_annulusEnd hU e]; cases b
    · exact union_comm _ _
    · rfl
  · rintro B ⟨hB, -⟩
    have hB' : annulusEnds U = {annulusEnd e b, annulusEnd e (!b)} := by
      rw [annulusEnds_eq e]; cases b
      · exact pair_comm _ _
      · rfl
    rw [hB'] at hB
    have h1 : B ∈ ({annulusEnd e b, annulusEnd e (!b)} : Set (Set X)) := hB ▸ Or.inr rfl
    have h2 : annulusEnd e (!b) ∈ ({annulusEnd e b, B} : Set (Set X)) := hB ▸ Or.inr rfl
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [h1, h2]
      · exact h2.symm
    · exact h1

/-- **The frontier of an open annulus**: `U` open with compact closure in a Hausdorff space,
`U ≃ₜ Circle × ℝ`. `frontier U = A ∪ B`, `A` and `B` the two ends, compact, connected and
non-empty. They may meet, and may be equal. -/
theorem exists_annulus_ends [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    (h : Nonempty (U ≃ₜ Circle × ℝ)) :
    ∃ A B, annulusEnds U = {A, B} ∧ IsCompact A ∧ IsConnected A ∧ IsCompact B ∧ IsConnected B ∧
      frontier U = A ∪ B :=
  let ⟨B, hB, _⟩ := existsUnique_other_end hU hc ⟨h.some, true, rfl⟩
  ⟨_, B, hB⟩

end Annulus

/-! ## 6. The frontier inside a set `P`: which components of `P` it meets -/

section Components

variable {X : Type*} [TopologicalSpace X] {U P : Set X}

/-- The connected components of `P` met by `F` (for `F ⊆ P`; at a point outside `P` the component is
empty by convention, so such points are left out). -/
def componentsMeeting (P F : Set X) : Set (Set X) :=
  {C | ∃ x ∈ F ∩ P, C = connectedComponentIn P x}

/-- A connected `F ⊆ P` meets one component of `P`, which contains it. -/
theorem exists_componentsMeeting_eq_singleton {F : Set X} (hF : IsConnected F) (hFP : F ⊆ P) :
    ∃ C, componentsMeeting P F = {C} ∧ F ⊆ C := by
  obtain ⟨x, hx⟩ := hF.nonempty
  have hsub := hF.isPreconnected.subset_connectedComponentIn hx hFP
  refine ⟨connectedComponentIn P x, ?_, hsub⟩
  ext C
  constructor
  · rintro ⟨y, ⟨hy, -⟩, rfl⟩
    exact (connectedComponentIn_eq (hsub hy)).symm
  · rintro rfl
    exact ⟨x, ⟨hx, hFP hx⟩, rfl⟩

theorem componentsMeeting_union (P F G : Set X) :
    componentsMeeting P (F ∪ G) = componentsMeeting P F ∪ componentsMeeting P G := by
  ext C
  constructor
  · rintro ⟨x, ⟨hx | hx, hP⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, hP⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hP⟩, rfl⟩
  · rintro (⟨x, ⟨hx, hP⟩, rfl⟩ | ⟨x, ⟨hx, hP⟩, rfl⟩)
    · exact ⟨x, ⟨Or.inl hx, hP⟩, rfl⟩
    · exact ⟨x, ⟨Or.inr hx, hP⟩, rfl⟩

/-- If `F ⊆ P` is connected and contains a component `C` of `P`, then `F = C`. -/
theorem eq_of_component_subset {F C : Set X} (hF : IsPreconnected F) (hFP : F ⊆ P)
    (hC : ∃ x ∈ P, C = connectedComponentIn P x) (hCF : C ⊆ F) : F = C := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact subset_antisymm
    (hF.subset_connectedComponentIn (hCF (mem_connectedComponentIn hx)) hFP) hCF

/-- **An annulus whose frontier lies in `P`: the frontier meets one or two components of `P`**, the
ones containing the two ends. -/
theorem exists_componentsMeeting_annulus [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    (h : Nonempty (U ≃ₜ Circle × ℝ)) (hP : frontier U ⊆ P) :
    ∃ A B C D, annulusEnds U = {A, B} ∧ frontier U = A ∪ B ∧ A ⊆ C ∧ B ⊆ D ∧
      componentsMeeting P (frontier U) = {C, D} := by
  obtain ⟨A, B, hAB, -, hA, -, hB, hf⟩ := exists_annulus_ends hU hc h
  rw [hf] at hP
  obtain ⟨C, hC, hAC⟩ := exists_componentsMeeting_eq_singleton hA (subset_union_left.trans hP)
  obtain ⟨D, hD, hBD⟩ := exists_componentsMeeting_eq_singleton hB (subset_union_right.trans hP)
  exact ⟨A, B, C, D, hAB, hf, hAC, hBD, by
    rw [hf, componentsMeeting_union, hC, hD, singleton_union]⟩

/-- **A component `C` of `P ⊇ frontier U` inside the frontier of an annulus `U`**: either it is the
whole frontier, or it is one of the two ends, and the other end `C'` is disjoint from it and is the
rest of the frontier. -/
theorem frontier_eq_or_exists_other_end [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    (h : Nonempty (U ≃ₜ Circle × ℝ)) (hP : frontier U ⊆ P) {C : Set X}
    (hC : ∃ x ∈ P, C = connectedComponentIn P x) (hCU : C ⊆ frontier U) :
    frontier U = C ∨ ∃ C', annulusEnds U = {C, C'} ∧ IsCompact C' ∧ IsConnected C' ∧
      Disjoint C C' ∧ frontier U = C ∪ C' := by
  have key : ∀ A B : Set X, annulusEnds U = {A, B} → IsConnected A → IsCompact B →
      IsConnected B → frontier U = A ∪ B → (C ∩ A).Nonempty → frontier U = C ∨
        ∃ C', annulusEnds U = {C, C'} ∧ IsCompact C' ∧ IsConnected C' ∧ Disjoint C C' ∧
          frontier U = C ∪ C' := by
    intro A B hAB hA hBc hB hf hCA
    have hin : ∀ F : Set X, IsConnected F → F ⊆ P → (C ∩ F).Nonempty → F ⊆ C := by
      rintro F hF hFP ⟨y, hyC, hyF⟩
      obtain ⟨x, -, rfl⟩ := hC
      rw [connectedComponentIn_eq hyC]
      exact hF.isPreconnected.subset_connectedComponentIn hyF hFP
    have hAC : A ⊆ C := hin A hA (subset_union_left.trans (hf ▸ hP)) hCA
    by_cases hCB : (C ∩ B).Nonempty
    · left
      refine subset_antisymm ?_ hCU
      rw [hf]
      exact union_subset hAC (hin B hB (subset_union_right.trans (hf ▸ hP)) hCB)
    · right
      have hdis : Disjoint C B := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hCB)
      have hCA' : C = A := subset_antisymm (fun x hx => by
        have := hCU hx
        rw [hf] at this
        exact this.resolve_right (Set.disjoint_left.1 hdis hx)) hAC
      subst hCA'
      exact ⟨B, hAB, hBc, hB, hdis, hf⟩
  obtain ⟨A, B, hAB, hAc, hA, hBc, hB, hf⟩ := exists_annulus_ends hU hc h
  obtain ⟨x, hxP, hCx⟩ := id hC
  have hx : x ∈ C := by rw [hCx]; exact mem_connectedComponentIn hxP
  have hx' := hCU hx
  rw [hf] at hx'
  rcases hx' with hx' | hx'
  · exact key A B hAB hA hBc hB hf ⟨x, hx, hx'⟩
  · exact key B A (hAB.trans (pair_comm _ _)) hB hAc hA (hf.trans (union_comm _ _)) ⟨x, hx, hx'⟩

/-- **The connected components of the frontier of an annulus**: if the ends `A`, `B` are disjoint
they are the components of `frontier U` (two of them); if they meet, `frontier U` is connected. -/
theorem components_frontier_annulus [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    {A B : Set X} (hAB : annulusEnds U = {A, B}) :
    (Disjoint A B → A ≠ B ∧ componentsMeeting (frontier U) (frontier U) = {A, B}) ∧
      (¬ Disjoint A B → IsConnected (frontier U)) := by
  have hAm : A ∈ annulusEnds U := hAB ▸ Or.inl rfl
  obtain ⟨B', ⟨hAB', hAc, hA, hBc, hB, hf⟩, huniq⟩ := existsUnique_other_end hU hc hAm
  have hBB : B = B' := by
    rw [hAB] at hAB'
    have h1 : B ∈ ({A, B'} : Set (Set X)) := hAB' ▸ Or.inr rfl
    have h2 : B' ∈ ({A, B} : Set (Set X)) := hAB' ▸ Or.inr rfl
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [h1, h2]
      · exact h2.symm
    · exact h1
  subst hBB
  constructor
  · intro hd
    refine ⟨fun h => ?_, ?_⟩
    · subst h
      exact hA.nonempty.ne_empty (disjoint_self.1 hd)
    have hcomp : ∀ S T : Set X, IsConnected S → IsConnected T → IsClosed S → IsClosed T →
        Disjoint S T → frontier U = S ∪ T → ∀ x ∈ S, connectedComponentIn (frontier U) x = S := by
      intro S T hS _ hSc hTc hST hfST x hx
      have hsub : S ⊆ frontier U := hfST ▸ subset_union_left
      refine subset_antisymm ?_ (hS.isPreconnected.subset_connectedComponentIn hx hsub)
      have hpre := isPreconnected_connectedComponentIn (F := frontier U) (x := x)
      have hcl : IsClosed (connectedComponentIn (frontier U) x) :=
        hpre.connectedComponentIn (mem_connectedComponentIn (hsub hx)) ▸
          (by
            refine isClosed_of_closure_subset ?_
            rw [hpre.connectedComponentIn (mem_connectedComponentIn (hsub hx))]
            exact hpre.closure.subset_connectedComponentIn
              (subset_closure (mem_connectedComponentIn (hsub hx)))
              (closure_minimal (connectedComponentIn_subset _ _) isClosed_frontier))
      rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hcl).1 hpre S T hSc hTc
        (hfST ▸ connectedComponentIn_subset _ _) hST with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn (hsub hx))) (Set.disjoint_left.1 hST hx)
    ext C
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      have hx' := hx
      rw [hf] at hx'
      rcases hx' with hx' | hx'
      · exact Or.inl (hcomp A B hA hB hAc.isClosed hBc.isClosed hd hf x hx')
      · exact Or.inr (hcomp B A hB hA hBc.isClosed hAc.isClosed hd.symm
          (hf.trans (union_comm _ _)) x hx')
    · rintro (rfl | rfl)
      · obtain ⟨x, hx⟩ := hA.nonempty
        have hx' : x ∈ frontier U := hf ▸ Or.inl hx
        exact ⟨x, ⟨hx', hx'⟩, (hcomp _ _ hA hB hAc.isClosed hBc.isClosed hd hf x hx).symm⟩
      · obtain ⟨x, hx⟩ := hB.nonempty
        have hx' : x ∈ frontier U := hf ▸ Or.inr hx
        exact ⟨x, ⟨hx', hx'⟩, (hcomp _ _ hB hA hBc.isClosed hAc.isClosed hd.symm
          (hf.trans (union_comm _ _)) x hx).symm⟩
  · intro hd
    rw [hf]
    exact hA.union (Set.not_disjoint_iff_nonempty_inter.1 hd) hB

/-- **A component `U` of an open set `Q` of a locally connected space has its frontier outside
`Q`.** -/
theorem disjoint_frontier_connectedComponentIn [LocallyConnectedSpace X] {Q : Set X}
    (hQ : IsOpen Q) (x : X) : Disjoint (frontier (connectedComponentIn Q x)) Q := by
  refine Set.disjoint_left.2 fun y hy hyQ => ?_
  rw [hQ.connectedComponentIn.frontier_eq] at hy
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy.1 _ hQ.connectedComponentIn
    (mem_connectedComponentIn hyQ)
  exact hy.2 (by
    rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
    exact mem_connectedComponentIn hyQ)

/-- Adding to an open `H` points of its closure does not enlarge the frontier. -/
theorem frontier_subset_of_subset_closure {H S : Set X} (hH : IsOpen H) (h1 : H ⊆ S)
    (h2 : S ⊆ closure H) : frontier S ⊆ frontier H := by
  rw [hH.frontier_eq]
  exact fun x hx => ⟨closure_minimal h2 isClosed_closure hx.1,
    fun h => hx.2 (interior_maximal h1 hH h)⟩

end Components

/-! ## 7. The two ends may be equal, and may meet without being equal -/

section Examples

/-- The image of an open embedding of `Circle × ℝ`, as a parametrised annulus. -/
noncomputable def rangeHomeo {X : Type*} [TopologicalSpace X] {j : Circle × ℝ → X}
    (hj : IsEmbedding j) : range j ≃ₜ Circle × ℝ := hj.toHomeomorph.symm

theorem annulusEnd_rangeHomeo {X : Type*} [TopologicalSpace X] {j : Circle × ℝ → X}
    (hj : IsEmbedding j) (b : Bool) :
    annulusEnd (rangeHomeo hj) b = ⋂ n, closure (j '' endNhd Circle b n) := rfl

/-- **Instance, the two ends are equal**: in the one-point compactification of `Circle × ℝ`
(compact, Hausdorff), the open annulus `Circle × ℝ` has frontier `{∞}` and its two ends are both
`{∞}`. -/
theorem onePoint_ends_equal :
    let U : Set (OnePoint (Circle × ℝ)) := range OnePoint.some
    IsOpen U ∧ Nonempty (U ≃ₜ Circle × ℝ) ∧ frontier U = {OnePoint.infty} ∧
      annulusEnds U = {{OnePoint.infty}, {OnePoint.infty}} := by
  intro U
  have hj : IsOpenEmbedding ((↑) : Circle × ℝ → OnePoint (Circle × ℝ)) :=
    OnePoint.isOpenEmbedding_coe
  have hU : IsOpen U := hj.isOpen_range
  have hN : Nonempty (U ≃ₜ Circle × ℝ) := ⟨rangeHomeo hj.isEmbedding⟩
  obtain ⟨A, B, hAB, -, hA, -, hB, hf⟩ := exists_annulus_ends hU isClosed_closure.isCompact hN
  have hsub : frontier U ⊆ {OnePoint.infty} := by
    rw [hU.frontier_eq]
    rintro x ⟨-, hx⟩
    by_contra hne
    obtain ⟨p, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact hx ⟨p, rfl⟩
  have hA' : A = {OnePoint.infty} :=
    (hA.nonempty.subset_singleton_iff).1 (subset_union_left.trans (hf ▸ hsub))
  have hB' : B = {OnePoint.infty} :=
    (hB.nonempty.subset_singleton_iff).1 (subset_union_right.trans (hf ▸ hsub))
  exact ⟨hU, hN, by rw [hf, hA', hB', union_self], by rw [hAB, hA', hB']⟩

/-- The annulus `(z, t) ↦ (z, arctan t · |z − 1|)` with a first coordinate in the one-point
compactification, for `exists_ends_meet_ne`. -/
noncomputable def pinchMap (p : Circle × ℝ) : OnePoint (Circle × ℝ) × Circle × ℝ :=
  (↑p, p.1, Real.arctan p.2 * ‖(p.1 : ℂ) - 1‖)

theorem continuous_pinchMap : Continuous pinchMap := by
  refine OnePoint.continuous_coe.prodMk (continuous_fst.prodMk ?_)
  exact (Real.continuous_arctan.comp continuous_snd).mul (by fun_prop)

/-- The compact space of `exists_ends_meet_ne`: the closure of the image of `pinchMap`. -/
abbrev PinchSpace : Type := closure (range pinchMap)

theorem isCompact_closure_range_pinchMap : IsCompact (closure (range pinchMap)) := by
  have hK : IsCompact ((univ : Set (OnePoint (Circle × ℝ))) ×ˢ (univ : Set Circle) ×ˢ
      Icc (-4 : ℝ) 4) := isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨p, rfl⟩
  refine ⟨mem_univ _, mem_univ _, ?_⟩
  show Real.arctan p.2 * ‖(p.1 : ℂ) - 1‖ ∈ Icc (-4 : ℝ) 4
  have h1 : ‖(p.1 : ℂ) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have h2 : |Real.arctan p.2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan p.2, Real.arctan_lt_pi_div_two p.2,
      Real.pi_le_four]
  have h3 : |Real.arctan p.2 * ‖(p.1 : ℂ) - 1‖| ≤ 4 := by
    rw [abs_mul, abs_norm]
    nlinarith [norm_nonneg ((p.1 : ℂ) - 1), abs_nonneg (Real.arctan p.2)]
  exact abs_le.1 h3

/-- `pinchMap` into `PinchSpace`. -/
noncomputable def pinchEmb (p : Circle × ℝ) : PinchSpace :=
  ⟨pinchMap p, subset_closure (mem_range_self p)⟩

theorem continuous_pinchEmb : Continuous pinchEmb := continuous_pinchMap.subtype_mk _

theorem isEmbedding_pinchEmb : IsEmbedding pinchEmb :=
  IsEmbedding.of_comp continuous_pinchEmb (continuous_fst.comp continuous_subtype_val)
    OnePoint.isOpenEmbedding_coe.isEmbedding

theorem isOpen_range_pinchEmb : IsOpen (range pinchEmb) := by
  have h : range pinchEmb = (fun x : PinchSpace => x.1.1) ⁻¹' range ((↑) : Circle × ℝ → _) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      refine ⟨p, Subtype.ext ?_⟩
      -- `x` is a limit of points `pinchMap q` with `q → p`
      have hx := x.2
      rw [mem_closure_iff_ultrafilter] at hx
      obtain ⟨F, hF, hFx⟩ := hx
      obtain ⟨G, rfl⟩ : ∃ G : Ultrafilter (Circle × ℝ), G.map pinchMap = F := by
        refine ⟨Ultrafilter.ofComapInfPrincipal (m := pinchMap) (s := univ) (by simpa using hF),
          Ultrafilter.ofComapInfPrincipal_eq_of_map _⟩
      have h1 : Tendsto pinchMap G (𝓝 x.1) := hFx
      have h2 : Tendsto (fun q : Circle × ℝ => (q : OnePoint (Circle × ℝ))) G
          (𝓝 (p : OnePoint (Circle × ℝ))) := by
        rw [hp]; exact (continuous_fst.tendsto _).comp h1
      have h3 : Tendsto id (G : Filter (Circle × ℝ)) (𝓝 p) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h2
      exact tendsto_nhds_unique ((continuous_pinchMap.tendsto p).comp h3) h1
  rw [h]
  exact OnePoint.isOpenEmbedding_coe.isOpen_range.preimage
    (continuous_fst.comp continuous_subtype_val)

/-- The limit of `pinchMap (z, ± n)` is in the end `±`. -/
theorem exists_mem_pinch_end (z : Circle) (b : Bool) :
    ∃ x : PinchSpace, x.1 = (OnePoint.infty, z, sgn b * (Real.pi / 2) * ‖(z : ℂ) - 1‖) ∧
      x ∈ annulusEnd (rangeHomeo isEmbedding_pinchEmb) b := by
  have hs : Tendsto (fun n : ℕ => pinchMap (z, sgn b * n)) atTop
      (𝓝 (OnePoint.infty, z, sgn b * (Real.pi / 2) * ‖(z : ℂ) - 1‖)) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds tendsto_const_nhds
      (Tendsto.mul_const _ ?_))
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact]
      refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
      obtain ⟨r, hr⟩ := (hK.image (f := fun p : Circle × ℝ => |p.2|) (by fun_prop)).bddAbove
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop r] with n hn hnK
      have h1 : |sgn b * n| ≤ r := hr ⟨_, hnK, rfl⟩
      have h2 : |sgn b * n| = n := by cases b <;> simp [sgn]
      linarith
    · have h1 : ∀ n : ℕ, Real.arctan (sgn b * n) = sgn b * Real.arctan n := by
        intro n; cases b <;> simp [sgn, Real.arctan_neg]
      simp only [h1]
      exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        tendsto_natCast_atTop_atTop).const_mul _
  have hcl := mem_closure_of_tendsto hs (Eventually.of_forall fun n => mem_range_self _)
  refine ⟨⟨_, hcl⟩, rfl, ?_⟩
  rw [annulusEnd_rangeHomeo]
  refine mem_iInter.2 fun n => ?_
  have hs' : Tendsto (fun n : ℕ => pinchEmb (z, sgn b * n)) atTop (𝓝 ⟨_, hcl⟩) :=
    tendsto_subtype_rng.2 hs
  refine mem_closure_of_tendsto hs' ?_
  filter_upwards [eventually_gt_atTop n] with k hk
  refine ⟨_, ?_, rfl⟩
  show (n : ℝ) < sgn b * (sgn b * k)
  rw [← mul_assoc, sgn_mul_self, one_mul]
  exact Nat.cast_lt.2 hk

/-- **Instance, the two ends meet and are not equal**: an open annulus `U` in a compact Hausdorff
space with `annulusEnds U = {A, B}`, `A ∩ B ≠ ∅`, `A ≠ B`. -/
theorem exists_ends_meet_ne :
    CompactSpace PinchSpace ∧ T2Space PinchSpace ∧ ∃ U : Set PinchSpace, IsOpen U ∧
      Nonempty (U ≃ₜ Circle × ℝ) ∧ ∃ A B, annulusEnds U = {A, B} ∧ (A ∩ B).Nonempty ∧ A ≠ B := by
  refine ⟨isCompact_iff_compactSpace.1 isCompact_closure_range_pinchMap, inferInstance,
    range pinchEmb, isOpen_range_pinchEmb, ⟨rangeHomeo isEmbedding_pinchEmb⟩, _, _,
    annulusEnds_eq (rangeHomeo isEmbedding_pinchEmb), ?_, fun heq => ?_⟩
  · obtain ⟨x, hx, hxt⟩ := exists_mem_pinch_end 1 true
    obtain ⟨y, hy, hyf⟩ := exists_mem_pinch_end 1 false
    have : x = y := Subtype.ext (by rw [hx, hy]; simp)
    exact ⟨x, hxt, this ▸ hyf⟩
  · obtain ⟨x, hx, hxt⟩ := exists_mem_pinch_end (-1) true
    rw [heq, annulusEnd_rangeHomeo] at hxt
    have h0 : closure (pinchEmb '' endNhd Circle false 0) ⊆ {w | w.1.2.2 ≤ 0} := by
      refine closure_minimal ?_ (isClosed_le
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) continuous_const)
      rintro _ ⟨p, hp, rfl⟩
      have hp' : ((0 : ℕ) : ℝ) < sgn false * p.2 := hp
      simp only [sgn, Bool.false_eq_true, if_false, Nat.cast_zero] at hp'
      show Real.arctan p.2 * ‖(p.1 : ℂ) - 1‖ ≤ 0
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (norm_nonneg _)
      exact Real.arctan_zero ▸ Real.arctan_mono (by linarith)
    have h1 : x.1.2.2 ≤ 0 := h0 (mem_iInter.1 hxt 0)
    rw [hx] at h1
    have h2 : ‖((-1 : Circle) : ℂ) - 1‖ = 2 := by
      rw [show ((-1 : Circle) : ℂ) - 1 = -2 by simp; norm_num]; simp
    simp only [h2, sgn, if_true] at h1
    linarith [Real.pi_pos]

end Examples

end EndsFrontier

end GX
