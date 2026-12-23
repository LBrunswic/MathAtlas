import Lorentz.NullGeodesic.Examples

/-!
# Null geodesics as the causal curves without `≪`

Target T-lor-null-geodesics (`programme/roadmap.toml`; layer 3). O'Neill's Proposition 10.46 (number from memory; the
repository has no copy of the statement), for a time-oriented C² metric on a Hausdorff C³ manifold of finite
dimension and the causal curves of ETT, which are continuous and locally `≤`-increasing. No label is marked.

* `NullGeodesic.Corner`: `IsNullGeodesicOn`; the corner of a broken causal geodesic gives `≪`
  (`TimeOrientation.lt_of_corner`), by the Gauss lemma; in a convex set, `x ≤ z ≤ y` without `x ≪ y` puts `z` on the
  geodesic from `x` to `y`.
* `NullGeodesic.Curve`: the proposition, `TimeOrientation.isNullPregeodesicOn_of_not_lt`; the constant curve and the
  one that comes back to its starting point, `eqOn_or_isNullPregeodesicOn_of_not_lt`; the timelike curve near the given one,
  `lt_of_not_isNullPregeodesicOn`.
* `NullGeodesic.Achronal`: a causal curve in an achronal set `A` (any set; it is not open in the use) is constant or,
  up to its parameter, a null geodesic contained in `A`. It is causal for every metric whose future cones contain, along
  the curve, the null future-directed vectors of the first one (ERS 1802.03020, Theorem 4.64, Step 2).
* `NullGeodesic.Examples`: the light cone of Minkowski space, a corner, a curve that stops, two metrics that agree
  on one side of a null line.

## SCOPE (disclosed)

* Conjugate points, and null geodesics orthogonal to a submanifold, are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
