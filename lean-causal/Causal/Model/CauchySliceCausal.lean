import Causal.CauchySliceCausal
import Causal.Model.CompactSlabs
import Causal.Splitting
import Causal.Model.StaticCauchy

/-!
# Instances of the causal slice: the timelike line, and Minkowski space with `U = M ∖ J⁺(0)`

Programme target `T-abs-cauchy-slice-causal`, the instances of `Causal.CauchySliceCausal`
(kb/0011). This file imports models; the theorem's module does not. No label is marked.

* `timelikeLine_cauchy_slice_hypotheses`: `U = ]-∞, 1[`, `S = {0}`, `p = 1`.
* `minkowski_cauchy_slice_hypotheses`: `ℝ^{1,n}`, `U = M ∖ J⁺(0)`, `S = {t = -1}`, `p = 0`. For
  `n ≥ 1` the boundary `∂U` is the future light cone of `0`, not a point.

Each is followed by the theorem applied to it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

/-! ### The timelike line -/

/-- **Every hypothesis of `Causality.exists_cauchy_slice_future` holds** on the timelike line with
`U = ]-∞, 1[`, `S = {0}`, `p = 1`. -/
theorem timelikeLine_cauchy_slice_hypotheses :
    timelikeLine.GloballyHyperbolic ∧ timelikeLine.CausallyArcConnected ∧ timelikeLine.PushUp ∧
      timelikeLine.ChronalNeighbours ∧ ({0} : Set ℝ) ⊆ CBG.iioOne ∧
      timelikeLine.IsCauchySurface {0} ∧ timelikeLine.IsCauchySurfaceOn CBG.iioOne {0} ∧
      timelikeLine.CompactSlabs ⊤ {0} ∧ (1 : ℝ) ∈ frontier (CBG.iioOne : Set ℝ) ∧
      (1 : ℝ) ∈ timelikeLine.Jplus ⊤ {0} ∧
      timelikeLine.Jminus ⊤ {(1 : ℝ)} ∩ frontier (CBG.iioOne : Set ℝ) ∩
        timelikeLine.Jplus ⊤ {0} ⊆ {1} := by
  have hSU : ({0} : Set ℝ) ⊆ CBG.iioOne := by rintro _ rfl; show (0 : ℝ) < 1; norm_num
  have hS := timelikeLine_isCauchySurface_zero
  refine ⟨timelikeLine_globallyHyperbolic, timelikeLine_causallyArcConnected, timelikeLine_pushUp,
    timelikeLine_chronalNeighbours, hSU, hS,
    hS.of_causallyConvexIn CBG.timelikeLine_causallyConvexIn_iioOne hSU, fun x => ?_,
    CBG.timelikeLine_spacelike_hypotheses.2.2.2.2.2.2.2.2.1, ?_,
    CBG.timelikeLine_spacelike_hypotheses.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨timelikeLine_globallyHyperbolic.2 0 x, by
      rw [inter_comm]; exact timelikeLine_globallyHyperbolic.2 x 0⟩
  · rw [timelikeLine_Jplus_top_singleton]; norm_num

/-- **The slice, applied to the timelike line.** -/
theorem timelikeLine_cauchy_slice {O : Set ℝ} (hO : O ∈ 𝓝 (1 : ℝ)) :
    ∃ U' : Opens ℝ, 1 ∈ U' ∧ CBG.iioOne < U' ∧ (U' : Set ℝ) ⊆ CBG.iioOne ∪ O ∧
      timelikeLine.CausallyConvexIn (U' : Set ℝ) ⊤ ∧ timelikeLine.GloballyHyperbolicOn U' ∧
      timelikeLine.IsCauchySurfaceOn U' {0} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := timelikeLine_cauchy_slice_hypotheses
  exact Causality.exists_cauchy_slice_future h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hO

/-! ### Minkowski space -/

variable {n : ℕ}

/-- `M ∖ J⁺(0)` in Minkowski space. -/
def minkowskiOffFuture (n : ℕ) : Opens (Minkowski n) :=
  ⟨((minkowski n).Jplus ⊤ {0})ᶜ,
    (minkowski_globallyHyperbolic.isClosed_Jplus_singleton minkowski_tarentin 0).isOpen_compl⟩

theorem mem_minkowskiOffFuture {x : Minkowski n} :
    x ∈ minkowskiOffFuture n ↔ ¬ (minkowski n).le ⊤ 0 x := by
  show x ∉ (minkowski n).Jplus ⊤ {0} ↔ _
  rw [Precausality.mem_Jplus_singleton]

theorem minkowskiOffFuture_causallyConvexIn :
    (minkowski n).CausallyConvexIn (minkowskiOffFuture n : Set (Minkowski n)) ⊤ := by
  refine ⟨fun _ _ => trivial, fun a _ b hb z hz => ?_⟩
  rw [SetLike.mem_coe, mem_minkowskiOffFuture] at hb ⊢
  exact fun h => hb ((minkowski n).le_trans h (Causality.mem_diamond.1 hz).2)

theorem minkowskiSlice_subset_offFuture :
    minkowskiSlice n (-1) ⊆ minkowskiOffFuture n := by
  intro x hx
  rw [SetLike.mem_coe, mem_minkowskiOffFuture, minkowski_le_top_iff]
  have hx : x.1 = -1 := hx
  intro h
  have := norm_nonneg (x.2 - (0 : Minkowski n).2)
  simp only [Prod.fst_zero, hx] at h
  linarith

/-- The time is non-decreasing along `≤`. -/
theorem minkowski_fst_le {x y : Minkowski n} (h : (minkowski n).le ⊤ x y) : x.1 ≤ y.1 := by
  have := (norm_nonneg _).trans (minkowski_le_top_iff.1 h); linarith

theorem minkowski_mem_Jplus_slice {s : ℝ} {x : Minkowski n} :
    x ∈ (minkowski n).Jplus ⊤ (minkowskiSlice n s) ↔ s ≤ x.1 := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hσ : σ.1 = s := hσ
    exact hσ ▸ minkowski_fst_le h
  · intro h
    exact ⟨(s, x.2), rfl, minkowski_le_top_iff.2 (by simpa using h)⟩

theorem minkowski_mem_Jminus_slice {s : ℝ} {x : Minkowski n} :
    x ∈ (minkowski n).Jminus ⊤ (minkowskiSlice n s) ↔ x.1 ≤ s := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hσ : σ.1 = s := hσ
    exact hσ ▸ minkowski_fst_le h
  · intro h
    exact ⟨(s, x.2), rfl, minkowski_le_top_iff.2 (by simpa using h)⟩

theorem zero_mem_frontier_minkowskiOffFuture :
    (0 : Minkowski n) ∈ frontier (minkowskiOffFuture n : Set (Minkowski n)) := by
  rw [(minkowskiOffFuture n).isOpen.frontier_eq]
  refine ⟨?_, fun h => mem_minkowskiOffFuture.1 h ((minkowski n).le_refl trivial)⟩
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨x, hx, hxN⟩ := (minkowski_Zminus (n := n) ▸ mem_univ (0 : Minkowski n) :
    (0 : Minkowski n) ∈ (minkowski n).Zminus) N hN
  have hx0 : (minkowski n).lt ⊤ x 0 := by simpa using hx
  refine ⟨x, hxN, ?_⟩
  rw [SetLike.mem_coe, mem_minkowskiOffFuture]
  intro h
  have h1 := minkowski_fst_le h
  have h2 := (norm_nonneg _).trans_lt (minkowski_lt_top_iff.1 hx0)
  linarith

/-- **Every hypothesis of `Causality.exists_cauchy_slice_future` holds** on Minkowski space
`ℝ^{1,n}` with `U = M ∖ J⁺(0)`, `S = {t = -1}`, `p = 0`. -/
theorem minkowski_cauchy_slice_hypotheses :
    (minkowski n).GloballyHyperbolic ∧ (minkowski n).CausallyArcConnected ∧
      (minkowski n).PushUp ∧ (minkowski n).ChronalNeighbours ∧
      minkowskiSlice n (-1) ⊆ minkowskiOffFuture n ∧
      (minkowski n).IsCauchySurface (minkowskiSlice n (-1)) ∧
      (minkowski n).IsCauchySurfaceOn (minkowskiOffFuture n) (minkowskiSlice n (-1)) ∧
      (minkowski n).CompactSlabs ⊤ (minkowskiSlice n (-1)) ∧
      (0 : Minkowski n) ∈ frontier (minkowskiOffFuture n : Set (Minkowski n)) ∧
      (0 : Minkowski n) ∈ (minkowski n).Jplus ⊤ (minkowskiSlice n (-1)) ∧
      (minkowski n).Jminus ⊤ {0} ∩ frontier (minkowskiOffFuture n : Set (Minkowski n)) ∩
        (minkowski n).Jplus ⊤ (minkowskiSlice n (-1)) ⊆ {0} := by
  refine ⟨minkowski_globallyHyperbolic, minkowski_causallyArcConnected, minkowski_pushUp,
    staticCausality.chronalNeighbours, minkowskiSlice_subset_offFuture,
    minkowski_isCauchySurface_slice _,
    (minkowski_isCauchySurface_slice _).of_causallyConvexIn minkowskiOffFuture_causallyConvexIn
      minkowskiSlice_subset_offFuture,
    minkowski_compactSlabs_slice _, zero_mem_frontier_minkowskiOffFuture,
    minkowski_mem_Jplus_slice.2 (by simp), ?_⟩
  rintro x ⟨⟨hx0, hxf⟩, -⟩
  rw [(minkowskiOffFuture n).isOpen.frontier_eq] at hxf
  have h0x : (minkowski n).le ⊤ 0 x := by
    by_contra h; exact hxf.2 (mem_minkowskiOffFuture.2 h)
  exact minkowski_isCausal (by simpa using hx0) h0x

/-- **The slice, applied to Minkowski space**: `M ∖ J⁺(0)` enlarges across `0` inside every
neighbourhood `O` of `0`, keeping the Cauchy surface `{t = -1}`. -/
theorem minkowski_cauchy_slice {O : Set (Minkowski n)} (hO : O ∈ 𝓝 (0 : Minkowski n)) :
    ∃ U' : Opens (Minkowski n), 0 ∈ U' ∧ minkowskiOffFuture n < U' ∧
      (U' : Set (Minkowski n)) ⊆ minkowskiOffFuture n ∪ O ∧
      (minkowski n).CausallyConvexIn (U' : Set (Minkowski n)) ⊤ ∧
      (minkowski n).GloballyHyperbolicOn U' ∧
      (minkowski n).IsCauchySurfaceOn U' (minkowskiSlice n (-1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    minkowski_cauchy_slice_hypotheses (n := n)
  exact Causality.exists_cauchy_slice_future h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hO

end Causal
