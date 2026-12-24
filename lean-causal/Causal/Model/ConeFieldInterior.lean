import Causal.InteriorChronology
import Causal.Model.ConeFieldConstant
import Causal.Lines
import Causal.Port.E0SingularFlat

/-!
# The interior of `≤` on `E₀` and on the lines, and the cone pairs of the lines

ETT programme, layer 3 (from target `T-cone-causality`, DEC-343 (3)). No label of ETT is certified; cited:
`defi:causal_E0` — `ETT.tex:1344`, `ex:causalities_lines` — `ETT.tex:265`, items 1 and 2, `rem:droites_pas_plates` — `ETT.tex:299`.

* `E0.lt_iff_mem_interior_le`: on `E₀`, `≪_U` is the interior of `≤_U` in `M × M`, for every open `U`, BTZ line included.
* `E0.not_isOpen_interior_Jplus_left`: the relation `y ∈ Int J⁺(x)` is no chronology on `E₀`.
* `lightlikeLine_mem_interior_iff`: on the lightlike line, where `≪` is empty, the interior of `≤` is the `≪` of the timelike line.
* `timelikePair_causality`, `lightlikePair_causality`: these two lines are the causalities of the cone pairs with closed cone `v > 0`
  and, as open cone, `v > 0` and nothing.

## SCOPE (disclosed)

* `E₀` is not entered here as a cone pair (target `T-loc-singular-cone-hull`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace
open scoped Manifold

noncomputable section

namespace Causal

/-! ### The interior of `≤` -/

/-- **On `E₀`, `≪_U` is the interior of `≤_U`**, for every open `U`, points of the BTZ line included. -/
theorem E0.lt_iff_mem_interior_le {U : Opens E0} {x y : E0} :
    E0.causality.lt U x y ↔ (x, y) ∈ interior {z : E0 × E0 | E0.causality.le U z.1 z.2} :=
  E0.causality.lt_iff_mem_interior_le E0.causallyArcConnected E0LM.e0_pushUp E0LM.e0_locZplus

/-- **On `E₀`, `y ∈ Int J⁺(x)` is not a chronology**: for `y = (1, 0)` on the BTZ line, the set of the `x` with
`y ∈ Int J⁺(x)` contains `(0, 0)` and only points of the line, so it is not open. -/
theorem E0.not_isOpen_interior_Jplus_left :
    ¬ IsOpen {x : E0 | ((1, 0) : E0) ∈ interior (E0.causality.Jplus ⊤ {x})} := by
  intro h
  have hq : ((1, 0) : E0) ∈ E0.axis := rfl
  have hp : ((0, 0) : E0) ∈ E0.axis := rfl
  have h0 : ((0, 0) : E0) ∈ {x : E0 | ((1, 0) : E0) ∈ interior (E0.causality.Jplus ⊤ {x})} := by
    rw [mem_setOf_eq, E0.Jplus_axis hp]
    refine mem_interior.2 ⟨{y | 0 < E0.fcoord y}, fun y (hy : 0 < E0.fcoord y) ↦ hy.le,
      isOpen_lt continuous_const E0.continuous_fcoord, ?_⟩
    rw [mem_setOf_eq, E0.fcoord_of_axis hq]
    exact one_pos
  have hc : Tendsto (fun s : ℝ ↦ ((0, (s : ℂ)) : E0)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have : Continuous fun s : ℝ ↦ ((0, (s : ℂ)) : E0) := by fun_prop
    have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h1
  obtain ⟨s, hs, hs0⟩ := ((hc.eventually (h.mem_nhds h0)).and self_mem_nhdsWithin).exists
  have h2 : ((1, 0) : E0) ∈ E0.causality.Jplus ⊤ {((0, (s : ℂ)) : E0)} := interior_subset hs
  rw [Precausality.mem_Jplus_singleton, E0.le_top_iff, E0.le_axis_iff' hq] at h2
  have h3 : (s : ℂ) = 0 := h2.1
  exact (ne_of_gt hs0) (by exact_mod_cast h3)

/-- **The interior of `≤` on the lightlike line is the `≪` of the timelike line**: it does not see that the
line has no timelike vector. -/
theorem lightlikeLine_mem_interior_iff {U : Opens ℝ} {x y : ℝ} :
    (x, y) ∈ interior {z : ℝ × ℝ | lightlikeLine.le U z.1 z.2} ↔ timelikeLine.lt U x y := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ : x ≤ y ∧ Icc x y ⊆ (U : Set ℝ) := lightlikeLine.le_of_mem_interior h
    refine ⟨h1.lt_of_ne ?_, h2⟩
    rintro rfl
    have hc : Tendsto (fun s : ℝ ↦ (s, x)) (𝓝[>] x) (𝓝 (x, x)) :=
      ((Continuous.prodMk_left x).tendsto x).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := ((hc.eventually (isOpen_interior.mem_nhds h)).and self_mem_nhdsWithin).exists
    have h3 : s ≤ x := (lightlikeLine.le_of_mem_interior hs).1
    exact absurd hs' (not_lt.2 h3)
  · rintro ⟨h1, h2⟩
    refine timelikeLine.mem_interior_le_of_lt_of_lt (z := (x + y) / 2) ⟨by linarith, fun t ht ↦ h2 ⟨ht.1, ?_⟩⟩
      ⟨by linarith, fun t ht ↦ h2 ⟨?_, ht.2⟩⟩ <;> linarith [ht.1, ht.2]

/-! ### The cone pairs of the lines -/

theorem isCone_Ioi : IsCone (Ioi (0 : ℝ)) :=
  ⟨fun _ _ hk hv ↦ mul_pos hk hv, fun _ _ hv hw ↦ add_pos (α := ℝ) hv hw⟩

theorem isRegularCone_Ioi : IsRegularCone (Ioi (0 : ℝ)) := ⟨ContinuousLinearMap.id ℝ ℝ, fun _ h ↦ h⟩

theorem Ioi_union_zero : Ioi (0 : ℝ) ∪ {0} = Ici 0 := by rw [union_comm]; exact Ioi_insert

theorem isClosed_Ioi_union_zero : IsClosed (Ioi (0 : ℝ) ∪ {0}) := by rw [Ioi_union_zero]; exact isClosed_Ici

/-- The closed cone `v > 0` on `ℝ`, without timelike vector. -/
def lightlikePair : ConePair ℝ ℝ :=
  constPair ∅ (Ioi 0) ⟨fun _ _ _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩ isOpen_empty isCone_Ioi (Or.inr isRegularCone_Ioi)
    isClosed_Ioi_union_zero (empty_subset _)

/-- The cone `v > 0` on `ℝ`, all timelike. -/
def timelikePair : ConePair ℝ ℝ :=
  constPair (Ioi 0) (Ioi 0) isCone_Ioi isOpen_Ioi isCone_Ioi (Or.inr isRegularCone_Ioi) isClosed_Ioi_union_zero
    Subset.rfl

theorem line_le_iff {U : Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) {x y : ℝ} :
    x ≤ y ∧ Icc x y ⊆ (U : Set ℝ) ↔ x ∈ U ∧ y ∈ U ∧ y - x ∈ Ioi (0 : ℝ) ∪ {0} := by
  rw [Ioi_union_zero, mem_Ici, sub_nonneg]
  exact ⟨fun h ↦ ⟨h.2 ⟨le_rfl, h.1⟩, h.2 ⟨h.1, le_rfl⟩, h.1⟩, fun h ↦ ⟨h.2.2, hU.ordConnected.out h.1 h.2.1⟩⟩

/-- **The lightlike line of ETT is the causality of a cone pair**, the one with closed cone `v > 0` and no timelike
vector. -/
theorem lightlikePair_causality : lightlikePair.causality = lightlikeLine := by
  refine constPair_causality_eq (fun U hU x y ↦ line_le_iff hU) fun U _ x y ↦ ?_
  rw [lightlikeLine_lt]
  exact ⟨False.elim, fun h ↦ h.2.2⟩

/-- **The timelike line of ETT is the causality of a cone pair.** -/
theorem timelikePair_causality : timelikePair.causality = timelikeLine := by
  refine constPair_causality_eq (fun U hU x y ↦ line_le_iff hU) fun U hU x y ↦ ?_
  rw [timelikeLine_lt, mem_Ioi, sub_pos]
  exact ⟨fun h ↦ ⟨h.2 ⟨le_rfl, h.1.le⟩, h.2 ⟨h.1.le, le_rfl⟩, h.1⟩, fun h ↦ ⟨h.2.2, hU.ordConnected.out h.1 h.2.1⟩⟩

end Causal
