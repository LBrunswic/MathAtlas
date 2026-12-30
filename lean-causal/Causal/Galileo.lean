import Causal.Properties
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Galileo's spacetime is not strongly causal

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `galileoOn`, `galileo`, `galileoOn_lt`, `galileoOn_le`,
`galileoOn_le_fst`, `galileoOn_isCausal`, `galileoOn_diamond_top`, `galileoOn_slab_subset`,
`galileoOn_not_convex_basis`, `galileoOn_not_stronglyCausal`, `galileo_not_stronglyCausal`,
`galileoOn_stronglyCausal_of_subsingleton`, `galileo_zero_stronglyCausal`, in
`Causal.NoGluing.Galileo`. Where the text below calls one of them a causality, read a precausality
with an open chronology.

`rem:galileo_spacetime_not_strongly` — `ETT.tex:670`.

> Galileo's spacetime is not strongly causal: if a causally convex open set contains two
> points with distinct times $t_0<t_1$ --- and every non-empty open set does --- then it contains the
> whole slab $\{t_0<t<t_1\}$, so no point has a basis of causally convex neighbourhoods. The flat
> model spacetimes of Section \ref{subsec:sing_spacetime_defi} are, by contrast, strongly causal.

Galileo's spacetime is item 4 of `ex:causalities_lines` (`ETT.tex:265`):

> Galileo's spacetime $(\RR^{n+1},\leq,\ll)$, where for every open $\U$,
> $$(t,x_1,\cdots,x_n)\ll_{\U}  (t',x_1',\cdots,x_n')$$ if $t<t'$ and both points lie in the same
> connected component of $\U$; and $p\leq_\U q$ if $p\ll_\U q$ or $p=q$.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| Galileo's spacetime `ℝ^{n+1}`, `n` unrestricted | **⚠ strengthened: `n ≥ 1`** — for `n = 0` the statement is false (`galileo_zero_stronglyCausal`) |
| — `ℝ^{n+1}` | ✓ carried as `ℝ × (Fin n → ℝ)`, homeomorphic to it; the general construction `galileoOn X` is over `ℝ × X` |
| "a causally convex open set" | ⚠ weakened: any causally convex set (`CausallyConvexIn V ⊤`), open or not |
| — `M` connected (used: the slab is the full diamond) | ✓ carried: `ConnectedSpace (ℝ × X)` in the general form |

## SCOPE (disclosed)

* **The remark is certified for `n ≥ 1` only, and is false for `n = 0`.** Galileo's spacetime of
  dimension `1` is the timelike line (`ℝ`, `p ≪_U q` iff `p < q` in the same component of `U`),
  and it is strongly causal (`galileo_zero_stronglyCausal`); the argument of the remark needs a
  spatial direction for the slab to escape every small neighbourhood. `ex:causalities_lines`
  writes `ℝ^{n+1}` without bounding `n` (Minkowski space, item 5, has `n ≥ 1`). The label is
  therefore written without its mark.
* The paper's relation `p ≤_U q iff p ≪_U q or p = q` is carried with `p ∈ U` in the second
  case: the relations of a causality on `U` hold between points of `U` only.
* The last sentence ("the flat model spacetimes … are, by contrast, strongly causal") is about the
  model spaces of `subsec:sing_spacetime_defi`, which the library does not have; it is not stated.
* **As printed it does not glue** for `n ≥ 1` (`Causal.GluingModels.galileo_not_minimal`), so it is
  no topological spacetime under DEC-167: the remark is proved of a precausality. The curve form,
  which glues, is `Causal.galileoCurve` (`Causal.GalileoCurveForm`), the one of record (DEC-380).
* Proved besides: Galileo's spacetime is a precausality with an open chronology (`galileoOn`), it is causal
  (`galileoOn_isCausal`, so the converse of `rem:topological_spacetime_strongly_causal` fails),
  the full diamond between points of distinct times is the slab plus its two vertices
  (`galileoOn_diamond_top`), the slab lemma (`galileoOn_slab_subset`), and the stronger
  "no point has a basis of causally convex neighbourhoods" (`galileoOn_not_convex_basis`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

variable {X : Type*} [TopologicalSpace X]

/-! ### The construction -/

/-- The chronological relation of Galileo's spacetime over `ℝ × X`: later time, same connected
component of `U`. -/
def galileoLt (U : Opens (ℝ × X)) (p q : ℝ × X) : Prop :=
  p ∈ U ∧ p.1 < q.1 ∧ q ∈ connectedComponentIn (U : Set (ℝ × X)) p

theorem galileoLt.mem_right {U : Opens (ℝ × X)} {p q : ℝ × X} (h : galileoLt U p q) : q ∈ U :=
  connectedComponentIn_subset _ _ h.2.2

theorem galileoLt.trans {U : Opens (ℝ × X)} {p q r : ℝ × X} (h₁ : galileoLt U p q)
    (h₂ : galileoLt U q r) : galileoLt U p r := by
  refine ⟨h₁.1, h₁.2.1.trans h₂.2.1, ?_⟩
  rw [connectedComponentIn_eq h₁.2.2]
  exact h₂.2.2

theorem galileoLt.mono {U V : Opens (ℝ × X)} (hVU : V ≤ U) {p q : ℝ × X} (h : galileoLt V p q) :
    galileoLt U p q :=
  ⟨hVU h.1, h.2.1, connectedComponentIn_mono p hVU h.2.2⟩

/-- `q` is in the component of `p` iff `p` is in the component of `q`. -/
theorem mem_connectedComponentIn_comm {F : Set (ℝ × X)} {p q : ℝ × X} (hp : p ∈ F) :
    q ∈ connectedComponentIn F p ↔ q ∈ F ∧ p ∈ connectedComponentIn F q := by
  constructor
  · intro h
    refine ⟨connectedComponentIn_subset _ _ h, ?_⟩
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hp
  · rintro ⟨hq, h⟩
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hq

variable [LocallyConnectedSpace (ℝ × X)]

theorem isOpen_galileoLt_right (U : Opens (ℝ × X)) (p : ℝ × X) :
    IsOpen {q | galileoLt U p q} := by
  by_cases hp : p ∈ U
  · have : {q | galileoLt U p q} =
        {q : ℝ × X | p.1 < q.1} ∩ connectedComponentIn (U : Set (ℝ × X)) p := by
      ext q; simp [galileoLt, hp]
    rw [this]
    exact (isOpen_lt continuous_const continuous_fst).inter U.isOpen.connectedComponentIn
  · have : {q | galileoLt U p q} = ∅ := by
      ext q; simp [galileoLt, hp]
    rw [this]; exact isOpen_empty

theorem isOpen_galileoLt_left (U : Opens (ℝ × X)) (q : ℝ × X) :
    IsOpen {p | galileoLt U p q} := by
  by_cases hq : q ∈ U
  · have : {p | galileoLt U p q} =
        {p : ℝ × X | p.1 < q.1} ∩ connectedComponentIn (U : Set (ℝ × X)) q := by
      ext p
      simp only [galileoLt, mem_setOf_eq, mem_inter_iff]
      constructor
      · rintro ⟨hp, hpq, h⟩
        exact ⟨hpq, ((mem_connectedComponentIn_comm hp).1 h).2⟩
      · rintro ⟨hpq, h⟩
        have hp : p ∈ (U : Set (ℝ × X)) := connectedComponentIn_subset _ _ h
        exact ⟨hp, hpq, (mem_connectedComponentIn_comm hp).2 ⟨hq, h⟩⟩
    rw [this]
    exact (isOpen_lt continuous_fst continuous_const).inter U.isOpen.connectedComponentIn
  · have : {p | galileoLt U p q} = ∅ := by
      ext p
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => hq h.mem_right
    rw [this]; exact isOpen_empty

variable {U : Opens (ℝ × X)} {p q r : ℝ × X}

/-! ### The full diamond is a slab -/

omit [LocallyConnectedSpace (ℝ × X)] in
/-- "Every non-empty open set" contains two points of distinct times: a neighbourhood of `p`
contains a point before `p` and a point after `p`, at the same position. -/
theorem exists_before_after_of_mem_nhds {V : Set (ℝ × X)} (hV : V ∈ 𝓝 p) :
    ∃ a ∈ V, ∃ b ∈ V, a.1 < p.1 ∧ p.1 < b.1 := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨l, h, ⟨hl, hh⟩, hlh⟩ := mem_nhds_iff_exists_Ioo_subset.1 hu
  have hp2 : p.2 ∈ v := mem_of_mem_nhds hv
  refine ⟨((l + p.1) / 2, p.2), huv ⟨hlh ⟨by linarith, by linarith⟩, hp2⟩,
    ((p.1 + h) / 2, p.2), huv ⟨hlh ⟨by linarith, by linarith⟩, hp2⟩, ?_, ?_⟩
  · show (l + p.1) / 2 < p.1; linarith
  · show p.1 < (p.1 + h) / 2; linarith

end Causal
