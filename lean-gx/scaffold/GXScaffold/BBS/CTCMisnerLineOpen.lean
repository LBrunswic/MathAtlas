import GX.BBS.FutPastLine

/-!
# BBS § 3.6, l.1059, open part: a point of a Misner line of a singular AdS spacetime has no local future and no local past for the curves of record

Target `T-bbs-ctc-misner-line` (`roadmap/roadmap.toml`; DEC-213, DEC-255, DEC-256). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.541 and l.1059. The statement the closer could not
close, tagged with its obstruction. Scaffold only: this file stays in `GXScaffold` and is not
graduated. Imports the strict `GX.BBS.FutPastLine` only (so the graduation of `CTCMisnerLine`
does not move it). 1 `sorry`, standard axioms otherwise.

* `bbsprop:classising` — `colI_v1.tex:531` — not marked: the Misner clause « no future and no
  past » (l.541, l.1059) in an arbitrary singular AdS spacetime, for the curves of record
  (`SingularChartStructure.IsCurve`, DEC-255 (a): read at a singular-line parameter in *some* local
  model), stated with a tagged `sorry`.

> Misner lines: they are space-like, but have no future and no past. (l.541)
>
> Points in Misner singularities have no future, and no past. Besides, any neighborhood of such a
> point contains closed time-like curves (CTC in short). (l.1059–1060)

## Main declarations

* `GX.SingularChartStructure.IsSingLinePointVia.futIn_eq_empty_of_misner`: at a point `x` of a
  singular AdS spacetime with a Misner local model, there is a neighbourhood `V` of `x` in every
  subset `U` of which the local future `I⁺_U(x)` and the local past `I⁻_U(x)` are empty.

## Hypothesis checklist

| BBS | here |
|---|---|
| a singular AdS spacetime (l.1026) | ✓ every singular κ-structure at `κ = −1`, `A : SingularKStructure (-1) M` |
| « points in Misner singularities » (l.1059) | ✓ `A.IsSingLinePointVia x Δ` with `C.linkType = .misner` |
| « have no future, and no past » (l.1059) | ⚠ reading (DEC-256 (a), the germ): `I^±_U(x) = ∅` for every subset `U` of a neighbourhood `V` of `x`, the curves of record of `M` (DEC-255 (a)); stated, `sorry`, SCOPE |
| « any neighborhood … contains CTC » (l.1059–1060) | not here: proved in `CTCMisnerLine` (`IsSingLinePointVia.exists_closedCurve_of_misner`) |

## SCOPE (disclosed)

* The statement is the closer's **[r]** expectation, not evidence: what is proved
  (`GX.BBS.CTCMisnerLine`) is the same emptiness for the curves read in the Misner local
  model (`GammaLinkCircle.DevData.comp_futPast_eq_empty_of_misner`) and in the model `e(𝔢(L))`
  itself at every point of its line (`futIn_singLine_eq_empty_of_misner`). A curve of record of `M`
  may be read at its first parameter in another local model `φ'` at `x`, not centred, of another
  circle `L'`; the step missing is that `φ'` reads the same developed relations as `φ` (germ
  independence, T-bbs-futpast-converse on T-bbs-vertex-germ-rigidity: `L'` then has line type
  Misner, `LinkType.toLine_antipode`, and the model argument applies through the centring
  translation of `φ'`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology

namespace GX

variable {M : Type*} [TopologicalSpace M]
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **l.1059 in every singular AdS spacetime, for the curves of record**: a point with a Misner
local model has no local future and no local past in every subset of a small neighbourhood. -/
theorem SingularChartStructure.IsSingLinePointVia.futIn_eq_empty_of_misner
    {A : SingularKStructure (-1) M} {x : M} {Δ : C.DevData} (hv : A.IsSingLinePointVia x Δ)
    (h : C.linkType = .misner) :
    ∃ V ∈ 𝓝 x, ∀ U ⊆ V, A.FutIn (KLt (-1)) U x = ∅ ∧ A.PastIn (KLt (-1)) U x = ∅ := by
  sorry -- SORRY(bbsprop:classising): a curve of record of `M` from `x` is read at `0` in some local model `φ'` of another circle `L'`, not necessarily the Misner `φ`; that `φ'` reads the developed relations of `φ` is germ independence at the vertex (T-bbs-futpast-converse, on T-bbs-vertex-germ-rigidity), not in the library

end GX
