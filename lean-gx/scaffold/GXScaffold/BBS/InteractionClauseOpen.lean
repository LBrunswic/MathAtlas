import GX.BBS.InteractionClause

/-!
# BBS l.1040–1042 at an interaction for the curves of record: the inclusion that needs germ independence at the vertex of `e(Σ)`

Target `T-bbs-interaction-clause` (`roadmap/roadmap.toml`; DEC-269 (c)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1040–1042. Imports `GX.BBS.InteractionClause`.
One tagged `sorry`.

* `sub.futpast` l.1040–1042 at an interaction, for the curves of record
  (`GX.SingularChartStructure.IsCurveV`) of `e(Σ)` with `𝒮 = ∅`, `κ = −1`:
  `GX.LiftedSingularHSStructure.chronFutureV_vertex_of_sing_eq_empty`, stated; `⊇` is proved
  (`suspCone_subset_chronFutureV`), `⊆` rests on the tagged `sorry`.

> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. (l.1040–1041)

## Hypothesis checklist

| BBS | here |
|---|---|
| `x` an interaction with local model `e(Σ_x)` | ⚠ `x` the vertex of `e(Σ)`, `𝒮 = ∅` (so the vertex is an interaction, `isInteraction_vertex`) |
| « the local future of `x` » | ✓ `chronFutureV`, the curves of record of `e(Σ)` as a singular AdS structure |

## SCOPE (disclosed)

* **(a) The obstruction.** A curve of record reads its vertex clause in *some* local model `e(Σ′)`
  through an isomorphism `φ` of germs at the vertices. To read it in the cone charts of `e(Σ)` one
  needs that the chart changes `g ∈ G₋₁` of `φ` near the vertex fix `p₀` (vertex germ rigidity
  for a general `Σ′`; for `Σ′ = 𝔢(L)` it is `vertex_germ_rigidity_all`). The cone charts of `e(Σ)`
  are not uniformly close to `p₀` near the vertex (the lifts may be unbounded on a non-compact
  `Σ`), so the limit argument at the vertex does not apply as it stands.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set

namespace GX

namespace LiftedSingularHSStructure

variable {S : Type} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **l.1040–1042 at the vertex of `e(Σ)` for the curves of record**, `𝒮 = ∅`, `κ = −1`. -/
theorem chronFutureV_vertex_of_sing_eq_empty (hB : B.sing = ∅) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.kSuspStructure (-1)).chronFutureV x = suspCone (B.hypRegion true) := by
  refine subset_antisymm ?_ (B.suspCone_subset_chronFutureV hB hx)
  sorry -- SORRY(T-bbs-interaction-clause): the vertex clause of a curve of record is read in some local model e(Σ′) through a germ isomorphism φ at the vertices; carrying it to the cone charts of e(Σ) needs that the chart changes of φ near the vertex fix p₀ (vertex germ rigidity for a general Σ′, proved only for Σ′ = 𝔢(L) by vertex_germ_rigidity_all)

end LiftedSingularHSStructure

end GX
