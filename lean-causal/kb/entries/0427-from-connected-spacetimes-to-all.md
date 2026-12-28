---
id: 0427
title: "From connected spacetimes to all: pieces with one index, and a set that matches the components"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularComponents`, `.Pieces`, `.Angles`, `.Example`; `Causal.ClopenCurves`.

**Pieces.** `Pieces C CX e`: a family of connected spacetimes embedded in `M`, disjoint, that cover `M`. Give `M` and its extension `N` the same index. Then the order,
global hyperbolicity, the Cauchy surfaces and both kinds of embeddings are read piece by piece, one « if and only if » each (`Pieces.isCauchy_iff`, `Pieces.isBTZ_iff`).
The same statements serve for the components of `M`, for those of an extension, and for a sum.

**To match the components of `N` with those of `M`**, find a set `T` in the image of `M` that is connected and not empty in each component of `N`, and meets each piece of
`M` (`exists_matching`): the Cauchy surface, for a Cauchy extension; the regular points, for a BTZ-extension. So an extension neither joins components nor adds one.

**Uniqueness over `M`** without connectedness: each component of `N` meets the image of `M`, then rigidity on that component (`eq_of_comp_eq`).

**In Lean**, state each step over an abstract `Pieces`. With the pieces unfolded (`Sigma`, chosen extensions) the elaboration does not end.

**A theorem that rests on open sets of one `N` needs no reduction**: `BTZTower.eq_top_of_maximal` does not ask connected sets.
