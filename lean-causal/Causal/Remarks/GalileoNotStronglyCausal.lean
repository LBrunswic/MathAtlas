import Causal.GalileoCurveForm
import Causal.Minkowski
import Causal.Port.ModelRowsE0

/-!
# Galileo's spacetime is not strongly causal, `n ≥ 1`

**`rem:galileo_spacetime_not_strongly`** — `ETT.tex:670`: `galileo_spacetime_not_strongly`, with « for `n ≥ 1` » added (DEC-383) and
Galileo's spacetime given by its curves (DEC-380).

> Galileo's spacetime is not strongly causal: if a causally convex open set contains two
> points with distinct times $t_0<t_1$ --- and every non-empty open set does --- then it contains the
> whole slab $\{t_0<t<t_1\}$, so no point has a basis of causally convex neighbourhoods. The flat
> model spacetimes of Section \ref{subsec:sing_spacetime_defi} are, by contrast, strongly causal.

## Hypothesis checklist

| paper | here |
|---|---|
| Galileo's spacetime `ℝ^{n+1}` | ⚠ as ruled (DEC-380): given by its curves, `Causal.galileoCurve n`, on `ℝ × (Fin n → ℝ)`, not by the printed relations |
| — | ⚠ strengthened, as ruled (DEC-383): `1 ≤ n`, in the two sentences « not strongly causal » and « no point has a basis » only. For `n = 0` it is the time-like line, which is strongly causal |
| a causally convex open set with points of times `t₀ < t₁` | ⚠ weakened: any causally convex set |
| every non-empty open set does | ✓ |
| no point has a basis of causally convex neighbourhoods | ✓, open or not |
| the flat model spacetimes | ✓ Minkowski space, every dimension; `E_α`, `α > 0`; `E₀`; in both readings of strong causality for the last two |

## SCOPE (disclosed)

* The slab and the open sets are said for every `n`; the two failures only for `n ≥ 1`.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

/-- **`rem:galileo_spacetime_not_strongly`**: for `n ≥ 1` Galileo's spacetime is not strongly causal; for every `n`, a causally convex set with two
points of times `t₀ < t₁` contains the slab `{t₀ < t < t₁}`, and a non-empty open set has two such points; for `n ≥ 1` no point has a basis
of causally convex neighbourhoods. Minkowski space, the `E_α` and `E₀` are strongly causal. -/
theorem galileo_spacetime_not_strongly {n : ℕ} :
    (1 ≤ n → ¬ (galileoCurve n).StronglyCausal) ∧
    (∀ V : Set (ℝ × (Fin n → ℝ)), (galileoCurve n).CausallyConvexIn V ⊤ → ∀ p ∈ V, ∀ q ∈ V, p.1 < q.1 →
      {r | p.1 < r.1 ∧ r.1 < q.1} ⊆ V) ∧
    (∀ V : Opens (ℝ × (Fin n → ℝ)), (V : Set (ℝ × (Fin n → ℝ))).Nonempty → ∃ p ∈ V, ∃ q ∈ V, p.1 < q.1) ∧
    (1 ≤ n → ∀ p : ℝ × (Fin n → ℝ), ¬ ∀ N ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ N ∧ (galileoCurve n).CausallyConvexIn V ⊤) ∧
    (∀ d : ℕ, (minkowski d).StronglyCausal) ∧
    (∀ (α : ℝ) [Fact (0 < α)], (massive α).StronglyCausal ∧ (massive α).StronglyCausalOpen) ∧
    E0.causality.StronglyCausal ∧ E0.causality.StronglyCausalOpen := by
  have slab : ∀ V : Set (ℝ × (Fin n → ℝ)), (galileoCurve n).CausallyConvexIn V ⊤ → ∀ p ∈ V, ∀ q ∈ V, p.1 < q.1 →
      {r | p.1 < r.1 ∧ r.1 < q.1} ⊆ V := fun V hV p hp q hq _ r hr =>
    galileoCurve_slab_subset_of_convex (W := ⊤) (by simpa using convex_univ) hV hp hq ⟨trivial, hr⟩
  have basis : 1 ≤ n → ∀ p : ℝ × (Fin n → ℝ), ¬ ∀ N ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ N ∧ (galileoCurve n).CausallyConvexIn V ⊤ := by
    intro hn p h
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x, hx⟩ := exists_ne p.2
    obtain ⟨V, hV, hVN, hconv⟩ := h (univ ×ˢ {x}ᶜ)
      (prod_mem_nhds Filter.univ_mem (isOpen_compl_singleton.mem_nhds hx.symm))
    obtain ⟨a, ha, b, hb, hap, hpb⟩ := exists_before_after_of_mem_nhds hV
    exact (hVN (slab V hconv a ha b hb (hap.trans hpb) (show ((p.1, x) : ℝ × (Fin n → ℝ)) ∈ _ from ⟨hap, hpb⟩))).2 rfl
  refine ⟨fun hn h => basis hn 0 (h 0), slab, fun V ⟨p, hp⟩ => ?_, basis, fun d => minkowski_stronglyCausal,
    ModelRowsE0.models_stronglyCausal⟩
  obtain ⟨a, ha, b, hb, hap, hpb⟩ := exists_before_after_of_mem_nhds (V.isOpen.mem_nhds hp)
  exact ⟨a, ha, b, hb, hap.trans hpb⟩

end Causal
