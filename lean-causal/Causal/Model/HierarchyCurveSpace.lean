import Causal.Hierarchy.CurveSpaceUniform
import Causal.Minkowski

/-!
# The space of the causal segments of Minkowski space

Target T-abs-curve-space, an instance: the hypotheses of `CurveSpace` and `CurveSpaceUniform` are satisfied by Minkowski space of every dimension,
with the time as a strict clock. **No label is marked.** `minkowski_isCompact_causalSegments`: `𝒮(p,q)` is compact, and not empty if `p ≤ q`.
`minkowski_exists_subseq_tendstoUniformlyOn`: Ascoli's theorem for the causal curves, obtained without the Lipschitz constant.

## Hypothesis checklist

Nothing is assumed of Minkowski space: `(minkowski n)` is globally hyperbolic, tarentin and causally arc-connected in the library.

## SCOPE (disclosed)

* The curves are parametrised by `[0,1]`, affinely in the time.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

namespace Causal

open Causality

variable {n : ℕ} {p q : Minkowski n}

/-- The time of Minkowski space is a strict clock. -/
theorem minkowski_isStrictClock_time : (minkowski n).IsStrictClock Prod.fst := by
  refine ⟨continuous_fst, fun x y h hne => ?_⟩
  rw [minkowski_le_top_iff] at h
  refine lt_of_le_of_ne (sub_nonneg.1 ((norm_nonneg _).trans h)) fun e => hne (Prod.ext e ?_)
  have h1 : ‖y.2 - x.2‖ ≤ 0 := by linarith
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

/-- **In Minkowski space the space of the causal segments from `p` to `q` is compact**, and it is not empty if `p ≤ q`. -/
theorem minkowski_isCompact_causalSegments (p q : Minkowski n) :
    IsCompact ((minkowski n).causalSegments p q) ∧ ((minkowski n).le ⊤ p q → ((minkowski n).causalSegments p q).Nonempty) := by
  have hC : (minkowski n).forget.CausallyArcConnected := minkowski_causallyArcConnected.forget
  refine ⟨minkowski_globallyHyperbolic.isCompact_causalSegments minkowski_tarentin hC p q, fun h => ?_⟩
  have h1 : p ∈ (minkowski n).diamond ⊤ p q := mem_diamond.2 ⟨(minkowski n).le_refl trivial, h⟩
  rw [diamond_eq_biUnion_causalSegments hC] at h1
  obtain ⟨Γ, hΓ, -⟩ := mem_iUnion₂.1 h1
  exact ⟨Γ, hΓ⟩

/-- **Ascoli's theorem for the causal curves of Minkowski space, with the time as parameter**: if `p_n → p` and `q_n → q`, the causal curves `c_n`
from `p_n` to `q_n`, parametrised by the time, have a subsequence which converges uniformly to a causal curve from `p` to `q`. -/
theorem minkowski_exists_subseq_tendstoUniformlyOn {a b : ℕ → Minkowski n} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q))
    {Γ : ℕ → Set (Minkowski n)} {c : ℕ → ℝ → Minkowski n} (hc : ∀ k, (minkowski n).IsClockCurve Prod.fst (a k) (b k) (Γ k) (c k)) :
    ∃ (G : Set (Minkowski n)) (g : ℝ → Minkowski n) (φ : ℕ → ℕ), (minkowski n).IsClockCurve Prod.fst p q G g ∧ StrictMono φ ∧
      TendstoUniformlyOn (c ∘ φ) g atTop (Icc 0 1) := by
  have hG := minkowski_globallyHyperbolic (n := n)
  have hT := minkowski_tarentin (n := n)
  let Γ' : ℕ → NonemptyCompacts (Minkowski n) := fun k =>
    ⟨⟨Γ k, (hc k).isCausalSegment.isCompact⟩, (hc k).isCausalSegment.order.1.nonempty⟩
  obtain ⟨G, g, φ, hg, hφ, -, h⟩ := exists_subseq_tendstoUniformlyOn (Γ := Γ') minkowski_causallyArcConnected.forget hG.1 (hG.isClosed_le hT)
    minkowski_isStrictClock_time (CausallyCompact.compactJ hT hG.2 _ _ ha.isCompact_insert_range hb.isCompact_insert_range) ha hb hc
    fun k x hx => by
      have hx' := mem_diamond.1 (IsCausalSegment.subset_diamond (hc k).isCausalSegment hx)
      exact ⟨⟨a k, mem_insert_of_mem _ ⟨k, rfl⟩, hx'.1⟩, ⟨b k, mem_insert_of_mem _ ⟨k, rfl⟩, hx'.2⟩⟩
  exact ⟨G, g, φ, hg, hφ, h⟩

end Causal
