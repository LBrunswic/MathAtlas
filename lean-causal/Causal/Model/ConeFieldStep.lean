import Causal.Cone.Step.Compact
import Causal.Model.ConeFieldConstant

/-!
# Step functions for Minkowski's cones

Target `T-cone-step-function`, an instance: the hypotheses of the step functions hold together. No label of ETT is certified.

On `ℝ × F`, `F` of finite dimension, `C` is the field of the closed cones `‖dx‖ ≤ dt`, the origin removed, and the wider pair is
`‖dx‖ < 2 dt`, `‖dx‖ ≤ 2 dt` (`slopePair F 2 2`).

* `slope_one_step`: `A = {(t, x) | ‖x‖ < 2 t}` is the future of the origin for the wider cones; for every open `N` which contains
  its closure, a `C^∞` function to `[0, 1]`, `1` on `A`, `0` off `N`, that does not decrease along Minkowski's cones.
* `slope_one_rising`: `K`, `L` compact, `L` without point in `J⁺(K) ∩ J⁻(K)` of the wider cones: a `C^∞` function `T` that does not
  decrease along Minkowski's cones, `0` on `K`, strictly increasing along them at the points of `L`.
* `slope_one_rising_point`: `K` the origin, `L` the point `(1, 0)`: the hypotheses on `K` and `L` can be met.

## SCOPE (disclosed)

* The cones are given by a norm; no quadratic form enters.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The global `≤` of the pair of slope `2`. -/
theorem slope_two_le_iff {x y : ℝ × F} : (slopePair F 2 2 two_pos le_rfl).causality.le ⊤ x y ↔
    ‖(y - x).2‖ ≤ 2 * (y - x).1 := by
  refine (constPair_le_iff_of_convex (U := ⊤) convex_univ).trans ?_
  rw [slopeClosed_union_zero]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨trivial, trivial, h⟩⟩

theorem slope_two_isClosed :
    IsClosed {z : (ℝ × F) × (ℝ × F) | (slopePair F 2 2 two_pos le_rfl).causality.le ⊤ z.1 z.2} := by
  simp only [slope_two_le_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem slope_two_isCausal : (slopePair F 2 2 two_pos le_rfl).causality.IsCausal := by
  intro x y h h'
  rw [slope_two_le_iff] at h h'
  have h0 := norm_nonneg (y - x).2
  have h0' := norm_nonneg (x - y).2
  simp only [Prod.fst_sub, Prod.snd_sub] at h h' h0 h0'
  have h1 : x.1 = y.1 := by linarith
  have h2 : ‖y.2 - x.2‖ ≤ 0 := by rw [h1] at h; linarith
  exact Prod.ext h1 (sub_eq_zero.1 (norm_le_zero_iff.1 h2)).symm

/-- Minkowski's closed cones are inside the open cones of slope `2`. -/
theorem slope_one_subset : (slopePair F 1 1 one_pos le_rfl).causal.carrier ⊆
    (slopePair F 2 2 two_pos le_rfl).timelike.carrier := by
  rintro ⟨x, (v : ℝ × F)⟩ hv
  have h1 : 0 < v.1 := fst_pos_of_slopeClosed one_pos hv
  have h2 : ‖v.2‖ ≤ 1 * v.1 := hv.2
  change ‖v.2‖ < 2 * v.1
  linarith

variable [FiniteDimensional ℝ F]

/-- **The step function at the future of the origin.** -/
theorem slope_one_step {N : Set (ℝ × F)} (hN : IsOpen N) (hAN : closure {y : ℝ × F | ‖y.2‖ < 2 * y.1} ⊆ N) :
    ∃ f : ℝ × F → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧ (∀ z : ℝ × F, ‖z.2‖ < 2 * z.1 → f z = 1) ∧
      (∀ z ∉ N, f z = 0) ∧ ∀ z, NondecAt (slopePair F 1 1 one_pos le_rfl).causal f z := by
  have hA : IsFutureSet (slopePair F 2 2 two_pos le_rfl).timelike {y : ℝ × F | ‖y.2‖ < 2 * y.1} := by
    intro a ha y hy
    have h1 : y - a ∈ slopeOpen F 2 := ((constPair_lt_iff_of_convex (U := ⊤) convex_univ).1 hy).2.2
    have h2 := (slopeOpen_isCone (F := F) 2).add ha h1
    rwa [add_sub_cancel] at h2
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := hA.exists_step (n := ∞) (C := (slopePair F 1 1 one_pos le_rfl).causal)
    (by exact_mod_cast le_top) le_rfl (fun p _ v hv ↦ slope_one_subset hv) hN (frontier_subset_closure.trans hAN)
  exact ⟨f, h1.contDiff, h2, fun z hz ↦ h3 z (subset_closure hz), fun z hz ↦ h4 z (fun h ↦ hz (hAN (subset_closure h))) hz, h5⟩

/-- **The piece of a time function, for Minkowski's cones.** -/
theorem slope_one_rising {K L : Set (ℝ × F)} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : Disjoint L ((slopePair F 2 2 two_pos le_rfl).causality.Jplus ⊤ K ∩
      (slopePair F 2 2 two_pos le_rfl).causality.Jminus ⊤ K)) :
    ∃ T : ℝ × F → ℝ, ContDiff ℝ ∞ T ∧ (∀ z, NondecAt (slopePair F 1 1 one_pos le_rfl).causal T z) ∧
      (∀ z ∈ K, T z = 0) ∧ ∀ x ∈ L, IncAt (slopePair F 1 1 one_pos le_rfl).causal T x := by
  obtain ⟨T, h1, h2⟩ := exists_rising_off_hull (n := ∞) (by exact_mod_cast le_top) le_rfl slope_one_subset
    slope_two_isClosed slope_two_isCausal hK hL hKL
    (fun x _ ↦ ⟨((1 : ℝ), (0 : F)), show ‖(0 : F)‖ < 2 * 1 by simp⟩)
    fun x _ ↦ slopeClosed_isRegular two_pos
  exact ⟨T, h1.contDiff, h2⟩

/-- `K` the origin, `L` the point `(1, 0)`. -/
theorem slope_one_rising_point : ∃ T : ℝ × F → ℝ, ContDiff ℝ ∞ T ∧
    (∀ z, NondecAt (slopePair F 1 1 one_pos le_rfl).causal T z) ∧ T 0 = 0 ∧
      0 < fderiv ℝ T (1, 0) (1, 0) := by
  obtain ⟨T, h1, h2, h3, h4⟩ := slope_one_rising (F := F) (K := {0}) (L := {((1 : ℝ), (0 : F))}) isCompact_singleton
    isCompact_singleton (by
      rw [disjoint_singleton_left]
      rintro ⟨-, h⟩
      rw [Precausality.mem_Jminus_singleton] at h
      have h5 := slope_two_le_iff.1 h
      have h6 := norm_nonneg ((0 : ℝ × F) - (1, 0)).2
      have h7 : ((0 : ℝ × F) - (1, 0)).1 = -1 := by simp
      rw [h7] at h5
      linarith)
  refine ⟨T, h1, h2, h3 0 rfl, ?_⟩
  have h5 := h4 (1, 0) rfl ((1 : ℝ), (0 : F)) (show ((1 : ℝ), (0 : F)) ∈ slopeClosed F 1 from
    ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by simp⟩)
  have h6 : dAt T (⟨((1 : ℝ), (0 : F)), ((1 : ℝ), (0 : F))⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) =
      fderiv ℝ T (1, 0) (1, 0) :=
    congrArg (fun L : ℝ × F →L[ℝ] ℝ ↦ L (1, 0)) (mfderiv_eq_fderiv (f := T) (x := ((1 : ℝ), (0 : F))))
  exact h6 ▸ h5

end Causal
