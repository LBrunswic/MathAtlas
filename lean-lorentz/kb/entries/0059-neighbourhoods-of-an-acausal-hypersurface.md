---
id: 0059
title: "Globally hyperbolic neighbourhoods of an acausal hypersurface, and unions of developments"
kind: pattern
created: 2026-12-23
---
- In Minkowski space an acausal set `S` has, in every open `U` that contains it, a globally hyperbolic open `W ⊇ S` with Cauchy surface `S`, iff its projection along `t` is open: `exists_isDevelopmentIn_iff` (`Lorentz/HypersurfaceDevelopment/Theorems.lean`). Every acausal C¹ immersed hypersurface qualifies, null tangent vectors included. A set with an edge does not.
- A local domain of dependence without compactness: cut a cylinder by « not causally related to `S` over the sphere » (`graphBox`). The end point of a curve that misses `S` inherits one half of the condition from any point of the curve, and the other half from being on its side of the graph, so it is in the box.
- For a union of open sets with Cauchy surface `S`, first ask whether `S` is acausal in the union. If it is, `isCauchySurfaceOn_sSup_of_isAcausalOn` needs no comparison of the pieces, and each piece is causally convex in the union (`causallyConvexIn_of_isAcausalOn_of_secondCountable`): so their intersections have the Cauchy surface `S` too (`IsCauchySurfaceOn.of_causallyConvexIn`), which is the hypothesis of `globallyHyperbolicOn_iSup`. No connected overlap is needed.
- The two notions of « no end point »: ETT's inextensible curves of `W` have none in `W` (`minkowskiTime_not_isPastEnd_of_inextensible`); it is always `W`, not the whole space.
