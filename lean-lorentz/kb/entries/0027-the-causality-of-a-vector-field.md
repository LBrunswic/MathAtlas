---
id: 0027
title: "The causality of a vector field, and extending a causal curve past a limit"
kind: pattern
created: 2026-12-23
---
- The causality of a vector field: Lorentz.fieldLines T; nested in any causality that contains its curves (inextensibleNestedOn_fieldLines) when T is C¹, without zero and without closed orbit in the open set.
- To extend a causal curve past a limit y, prove c(s) <=_N y for late s (Causal.Causality.IsCausalFutureEnd) and use futureExtensible_of_isCausalFutureEnd: it asks that <=_W be antisymmetric and that a causal curve of W leave y; no global closedness, strong causality or arc-connectedness.
- A maximal integral curve inside an open U: take ODE.flowDomain T U and ODE.flow T U directly, not the component of the global curve; not_isFutureEnd_flow says it has no end in U where T is not zero.
- grep treats ghd_02_19.tex as binary: use grep -a, or it finds nothing without saying so.
