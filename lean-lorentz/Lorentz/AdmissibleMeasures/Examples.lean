import Lorentz.AdmissibleMeasures.Theorem
import Lorentz.GloballyHyperbolic

/-!
# Minkowski space: an instance, and which measures are admissible

Programme target T-loc-smooth-admissible-measures (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/orig/ETT.tex`, `prop:mesure_dieckmann_Lorentz`, `:1054–1061`, and
`defi:mesure_dieckmann`, `:1032–1041`. **No label is marked.**

* `minkowskiTime_exists_admissible`: the theorem on Minkowski space.
* **`exists_not_admissible_of_points`**: a finite regular measure positive on the open sets, null on `∂I⁺(p)` and `∂I⁻(p)` for every **point** `p`, is not always admissible: condition 4 is for all the subsets `A`.
  These three properties are the definition of an admissible measure in Sánchez, gr-qc/0411143, § 3.1, which the printed proof cites (`:1059–1060`). The measure he constructs, of the class of the volume element, is
  admissible in the sense of ETT too (`TimeOrientation.admissible_of_frontier_null`).
* `interior_diamond_lightlike`: the diamond of two points on a light ray has empty interior; the « diamonds » of `:1058` are those with `p ≪ q`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of `mesure_dieckmann_Lorentz` | ✓ all proved for Minkowski space |

## SCOPE (disclosed)

* The counterexample is about the measure, not about the statement of the proposition, which is true.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Instance**: Minkowski space `ℝ × F` has a measure admissible on both sides. -/
theorem minkowskiTime_exists_admissible : ∃ μ : Measure (ℝ × F), (minkowskiTime F).causality.AdmissiblePast μ ∧ (minkowskiTime F).causality.AdmissibleFuture μ :=
  (minkowskiTime F).mesure_dieckmann_Lorentz (minkowski_isCkMetric F ∞) (minkowskiTime_globallyHyperbolic.stronglyCausal (minkowskiTime F).causality_tarentin)

/-- **Null boundaries of the pasts and futures of the points are not enough for condition 4.** On Minkowski space `ℝ × F`, `dim F ≥ 1`, there is a finite regular measure, positive on the non-empty open sets, for which
`∂I⁺(p)` and `∂I⁻(p)` are null for every point `p`, and which is admissible neither in the past nor in the future: a measure of the class of Lebesgue plus one carried by the slice `S = {t = 0}`. For `A = S` the set
`J⁻(A) \ K⁻(A)` is `S`. -/
theorem exists_not_admissible_of_points [Nontrivial F] : ∃ μ : Measure (ℝ × F), μ.Regular ∧ μ univ < ⊤ ∧ (∀ O : Set (ℝ × F), IsOpen O → O.Nonempty → 0 < μ O) ∧
    (∀ p, μ (frontier ((minkowskiTime F).causality.Iminus ⊤ {p})) = 0 ∧ μ (frontier ((minkowskiTime F).causality.Iplus ⊤ {p})) = 0) ∧
      ¬ (minkowskiTime F).causality.AdmissiblePast μ ∧ ¬ (minkowskiTime F).causality.AdmissibleFuture μ := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := exists_measure_frontier_null (minkowskiTime F)
  set C := (minkowskiTime F).causality with hC
  let i : F → ℝ × F := fun x ↦ (0, x)
  have hi : Measurable i := measurable_const.prodMk measurable_id
  let l : Measure F := (volume : Measure F).toFinite
  haveI : IsFiniteMeasure ν := ⟨h2⟩
  let μ : Measure (ℝ × F) := ν + l.map i
  have hsub : ∀ p : ℝ × F, frontier (C.Iminus ⊤ {p}) ⊆ {x | ‖p.2 - x.2‖ = p.1 - x.1} ∧ frontier (C.Iplus ⊤ {p}) ⊆ {x | ‖x.2 - p.2‖ = x.1 - p.1} := fun p ↦ by
    have e1 : C.Iminus ⊤ {p} = {x | ‖p.2 - x.2‖ < p.1 - x.1} := by
      ext x; rw [Causal.Precausality.mem_Iminus_singleton]; exact minkowskiTime_lt_iff
    have e2 : C.Iplus ⊤ {p} = {x | ‖x.2 - p.2‖ < x.1 - p.1} := by
      ext x; rw [Causal.Precausality.mem_Iplus_singleton]; exact minkowskiTime_lt_iff
    rw [e1, e2]
    exact ⟨frontier_lt_subset_eq (by fun_prop) (by fun_prop), frontier_lt_subset_eq (by fun_prop) (by fun_prop)⟩
  have hsph : ∀ (c : F) (r : ℝ), l (_root_.Metric.sphere c r) = 0 := fun c r ↦ by
    rw [toFinite_apply_eq_zero_iff]; exact Measure.addHaar_sphere volume c r
  have hslice : ∀ T : Set (ℝ × F), (∀ x : F, ((0 : ℝ), x) ∈ T) → μ T ≠ 0 := fun T hT h0 ↦ by
    have a1 : (l.map i) T = 0 := by
      have : μ T = ν T + (l.map i) T := Measure.add_apply _ _ _
      rw [this, add_eq_zero] at h0; exact h0.2
    have a2 : l univ = 0 := by
      refine measure_mono_null ?_ (le_antisymm ((Measure.le_map_apply hi.aemeasurable T).trans a1.le) zero_le)
      exact fun x _ ↦ hT x
    rw [toFinite_apply_eq_zero_iff] at a2
    exact (isOpen_univ.measure_pos (volume : Measure F) univ_nonempty).ne' a2
  have hK := fun p ↦ (minkowskiTime F).causality_K_eq_I ((minkowski_isCkMetric F 1).isLocallyLipschitz_of_one_le le_rfl) p
  refine ⟨μ, inferInstance, measure_lt_top _ _, fun O hO hne ↦ (h3 O hO hne).trans_le (Measure.le_add_right le_rfl O), fun p ↦ ⟨?_, ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have a1 : (l.map i) (frontier (C.Iminus ⊤ {p})) = 0 := by
      refine measure_mono_null (hsub p).1 ?_
      rw [Measure.map_apply hi (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet]
      refine measure_mono_null (fun x hx ↦ ?_) (hsph p.2 p.1)
      have hx : ‖p.2 - x‖ = p.1 - 0 := hx
      rw [_root_.Metric.mem_sphere, dist_comm, dist_eq_norm, hx, sub_zero]
    rw [show μ (frontier (C.Iminus ⊤ {p})) = ν _ + (l.map i) _ from Measure.add_apply _ _ _, a1, add_zero]
    refine h4 _ Causal.Causality.isOpen_Iminus (.inl ?_)
    rintro x y hxy ⟨a, ha, hya⟩; exact ⟨a, ha, C.lt_trans hxy hya⟩
  · have a1 : (l.map i) (frontier (C.Iplus ⊤ {p})) = 0 := by
      refine measure_mono_null (hsub p).2 ?_
      rw [Measure.map_apply hi (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet]
      refine measure_mono_null (fun x hx ↦ ?_) (hsph p.2 (-p.1))
      have hx : ‖x - p.2‖ = 0 - p.1 := hx
      rw [_root_.Metric.mem_sphere, dist_eq_norm, hx, zero_sub]
    rw [show μ (frontier (C.Iplus ⊤ {p})) = ν _ + (l.map i) _ from Measure.add_apply _ _ _, a1, add_zero]
    refine h4 _ Causal.Causality.isOpen_Iplus (.inr ?_)
    rintro x y hxy ⟨a, ha, hya⟩; exact ⟨a, ha, C.lt_trans hya hxy⟩
  · refine hslice (C.Jminus ⊤ {z | z.1 = 0} \ C.Kminus ⊤ {z | z.1 = 0}) (fun x ↦ ⟨⟨(0, x), rfl, C.le_refl trivial⟩, fun hx ↦ ?_⟩) (h.null {z | z.1 = 0})
    rw [Causal.Causality.Kminus_eq_biUnion] at hx
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
    rw [(hK a).2, Causal.Precausality.mem_Iminus_singleton] at hx
    have h5 := minkowskiTime_lt_iff.1 hx
    have ha : a.1 = 0 := ha
    change ‖a.2 - x‖ < a.1 - 0 at h5
    rw [ha, sub_zero] at h5
    exact absurd h5 (not_lt.2 (norm_nonneg _))
  · refine hslice (C.Jplus ⊤ {z | z.1 = 0} \ C.Kplus ⊤ {z | z.1 = 0}) (fun x ↦ ⟨⟨(0, x), rfl, C.le_refl trivial⟩, fun hx ↦ ?_⟩) (h.null {z | z.1 = 0})
    rw [Causal.Causality.Kplus_eq_biUnion] at hx
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
    rw [(hK a).1, Causal.Precausality.mem_Iplus_singleton] at hx
    have h5 := minkowskiTime_lt_iff.1 hx
    have ha : a.1 = 0 := ha
    change ‖x - a.2‖ < 0 - a.1 at h5
    rw [ha, sub_zero] at h5
    exact absurd h5 (not_lt.2 (norm_nonneg _))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- **A diamond with empty interior in Minkowski space**: `J(p, q)`, for `p = (0, 0)` and `q = (1, e)`, `|e| = 1`, two points on a light ray. The diamonds with non-empty interior are those with `p ≪ q`. -/
theorem interior_diamond_lightlike {e : F} (he : ‖e‖ = 1) : interior ((minkowskiTime F).causality.diamond ⊤ ((0 : ℝ), (0 : F)) (1, e)) = ∅ := by
  have hsub : (minkowskiTime F).causality.diamond ⊤ ((0 : ℝ), (0 : F)) (1, e) ⊆ {x | x.1 ≤ ‖x.2‖} := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hx
    have h2 := minkowskiTime_le_iff.1 h2
    change ‖e - x.2‖ ≤ 1 - x.1 at h2
    have h3 := norm_sub_norm_le e x.2
    change x.1 ≤ ‖x.2‖
    linarith
  have hsub' : (minkowskiTime F).causality.diamond ⊤ ((0 : ℝ), (0 : F)) (1, e) ⊆ {x | ‖x.2‖ ≤ x.1} := fun x hx ↦ by
    have h1 := minkowskiTime_le_iff.1 (Causal.Causality.mem_diamond.1 hx).1
    change ‖x.2 - 0‖ ≤ x.1 - 0 at h1
    rwa [sub_zero, sub_zero] at h1
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  have hc : Continuous fun t : ℝ ↦ ((x.1 + t, x.2) : ℝ × F) := by fun_prop
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ((x.1 + t, x.2) : ℝ × F) ∈ (minkowskiTime F).causality.diamond ⊤ ((0 : ℝ), (0 : F)) (1, e) :=
    hc.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have h2 : x.1 + t ≤ ‖x.2‖ := hsub ht
  have h3 : ‖x.2‖ ≤ x.1 := hsub' (interior_subset hx)
  have ht0 : 0 < t := ht0
  linarith

end Lorentz
