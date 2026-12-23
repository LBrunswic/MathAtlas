---
id: 0360
title: "A generated precausality glues when its pieces do, with no compatibility"
kind: fact
created: 2026-12-23
---
`Precausality.generated_glues` asks only that each `P i` be absolutely minimal on every open subset of `U i`.

- So the pushout (`Gluing.precausality_glues`), the family gluing (`FamilyGlueData.precausality_glues`) and the
  causality of an atlas (`CBG.chartedPrecausality_glues`) glue as soon as their pieces, or the model, do. The
  transitions of the atlas need not be isomorphisms of the model.
- The pieces' gluing is needed: ℝ with its own atlas over `transparentLine` does not glue.
- Compatibility serves only to say that the generated relations restrict to the pieces (`generated_le_iff`).
