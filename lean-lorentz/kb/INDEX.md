# Knowledge base — working in `lean-lorentz`

What working in this library is like: conventions, patterns, pitfalls. Read before you start;
propose an entry when you finish. One fact per entry. `lean-causal/kb/INDEX.md` holds the hub's
older entries (the docstring contract is its `0006`; weakest hypotheses `0007`; no quiet weakening `0011`).

| id | kind | entry |
|---|---|---|
| [0001](entries/0001-one-metric-type.md) | convention | One type `Metric`, continuous; regularity is a hypothesis |
| [0002](entries/0002-constant-sections.md) | pattern | Constant sections over a vector space: bilinear forms, vector fields |
| [0003](entries/0003-innersl-is-conjugate-linear.md) | pitfall | `innerSL ℝ` is conjugate-linear in its type: name the real bilinear form |
| [0004](entries/0004-tangent-vectors-base-points.md) | pattern | Tangent vectors at different base points: compare in TangentBundle, or read them in a chart |
| [0005](entries/0005-past-from-future.md) | pattern | The past is the future of the reversed orientation |
| [0006](entries/0006-metric-name-clash.md) | pitfall | Inside namespace Lorentz, Metric means Lorentz.Metric |
| [0007](entries/0007-ode-flow.md) | pattern | Smooth dependence of an ODE on the initial point: ODE.contDiffOn_flow |
| [0008](entries/0008-inverse-function-theorem-on-manifolds.md) | pattern | The inverse function theorem on manifolds: Lorentz.isLocalDiffeomorphAt_of_mfderiv |
| [0009](entries/0009-open-subset-of-a-manifold.md) | pattern | An open subset W of M has the tangent spaces and coordinate changes of M |
| [0010](entries/0010-max-synth-pending-depth.md) | pitfall | Norms on E →L E →L ℝ: set_option maxSynthPendingDepth 3 |
| [0011](entries/0011-geodesics-chart-by-chart.md) | pattern | Geodesics: work in a chart, glue by uniqueness; time statements by preconnectedness |
| [0012](entries/0012-exponential-map.md) | pattern | The exponential map: Metric.exp and its API |
| [0013](entries/0013-chart-data-to-the-whole-space.md) | pattern | Extending chart data to the whole space; comparing cones locally |
| [0014](entries/0014-convex-and-normal-neighbourhoods.md) | pattern | Convex and normal neighbourhoods: IsConvexNormal for a set, IsNormalNbhd at a centre |
| [0015](entries/0015-differentiating-geodesics.md) | pattern | Differentiating a geodesic in its initial data for a C² metric |
| [0016](entries/0016-global-hyperbolicity-tests.md) | pattern | Testing global hyperbolicity on a model |
| [0017](entries/0017-causality-of-a-convex-set.md) | pattern | The causality of a convex set, and small globally hyperbolic neighbourhoods |
| [0018](entries/0018-morphisms-and-first-order-agreement.md) | pattern | Morphisms of Lorentzian manifolds and first-order agreement |
| [0019](entries/0019-cauchy-surfaces-by-timelike-curves.md) | pattern | Cauchy surfaces by timelike curves, and maps isometric on an open set |
| [0020](entries/0020-spacelike-hypersurfaces-and-level-sets.md) | pattern | Spacelike hypersurfaces, level sets and their normals |
| [0021](entries/0021-derivatives-of-real-functions-on-a-manifold.md) | pattern | Derivatives of a real function on a manifold, and limits at the light cone |
| [0022](entries/0022-second-countability-from-the-metric.md) | pattern | Second countability of a manifold from its metric |
| [0023](entries/0023-the-slice-at-a-boundary-point.md) | pattern | The spacelike slice at a boundary point |
| [0024](entries/0024-a-metric-on-an-open-set-and-cone-comparisons.md) | pattern | A metric on an open set only, and cone comparisons |
| [0025](entries/0025-timelike-cauchy-surfaces-in-smooth-spacetimes.md) | pattern | Timelike Cauchy surfaces: slabs, past forms, a test surface |
| [0026](entries/0026-gluing-metrics-and-orientations.md) | pattern | Gluing metrics and time orientations |
| [0027](entries/0027-the-causality-of-a-vector-field.md) | pattern | The causality of a vector field, and extending a causal curve past a limit |
| [0028](entries/0028-null-geodesics-and-corners.md) | pattern | Null geodesics: causal curves without ≪, corners, joining two geodesic pieces |
| [0029](entries/0029-a-causality-on-an-open-set-read-in-the-ambient-space.md) | pattern | A causality on an open set, read in the ambient space |
| [0030](entries/0030-the-restart-and-local-uniqueness.md) | pattern | The restart, local uniqueness of a class, small developments |
| [0031](entries/0031-the-geometry-of-a-class-of-metrics.md) | pattern | The geometry of a class of metrics, and maximal developments |
| [0032](entries/0032-the-ricci-tensor.md) | pattern | The Ricci tensor and the Ricci-flat class |
| [0033](entries/0033-the-two-notions-of-cauchy-surface.md) | pattern | The two notions of Cauchy surface, and when they agree |
| [0034](entries/0034-the-second-fundamental-form.md) | pattern | The second fundamental form, and the data `(ḡ, k̄)` |
| [0035](entries/0035-initial-data-and-their-developments.md) | pattern | Initial data and their developments |
| [0036](entries/0036-the-constraint-equations.md) | pattern | The constraint equations, and the equations of Gauss and Codazzi |
| [0037](entries/0037-timelike-curves-of-a-continuous-metric.md) | pattern | Timelike curves of a continuous metric, and Sbierski's definitions |
| [0038](entries/0038-two-metrics-that-agree-on-an-open-set.md) | pattern | Two metrics that agree on an open set, and curves in its frontier |
| [0039](entries/0039-the-quasilinear-equation.md) | pattern | The quasilinear equation, its data and its developments |
| [0040](entries/0040-the-printed-definitions-of-developments.md) | pattern | Sbierski's printed definitions of developments, bundled |
| [0041](entries/0041-uniqueness-for-wave-equations.md) | pattern | Uniqueness for wave equations, and energy estimates without slices |
| [0042](entries/0042-the-restart-for-a-quasilinear-equation.md) | pattern | The restart for a quasilinear equation, and a region that does not contain the Cauchy surface |
| [0043](entries/0043-one-timelike-curve-and-achronal-surfaces.md) | pattern | Arguments with one timelike curve, and an achronal surface that is not acausal |
| [0044](entries/0044-local-uniqueness-and-the-printed-uniqueness-theorems.md) | pattern | Local uniqueness in a region, the printed uniqueness theorems, and two developments that differ |
| [0045](entries/0045-the-born-infeld-scalar.md) | pattern | The Born–Infeld scalar in 1+1 dimensions: the hodograph map and its solutions |
| [0046](entries/0046-no-ughd-and-the-hypersurface.md) | pattern | No UGHD: explicit developments from a conformal map, and what an example proves |
| [0047](entries/0047-uniqueness-for-first-order-systems.md) | pattern | Uniqueness for first order systems: symmetric hyperbolic, with transport equations, Maxwell-like |
| [0048](entries/0048-conformal-metrics-and-stable-causality.md) | pattern | Conformal metrics, stable causality, and the causality of the Born–Infeld solutions |
| [0049](entries/0049-the-second-bianchi-identity.md) | pattern | The second Bianchi identity, and the curvature in a frame |
| [0050](entries/0050-two-developments-from-past-sets.md) | pattern | Past sets of Minkowski space, and two developments of the same data for the Born–Infeld equation |
| [0051](entries/0051-products-with-a-euclidean-space.md) | pattern | Products with a Euclidean space: global hyperbolicity without limit curves |
| [0052](entries/0052-manifolds-without-time-orientation.md) | pattern | Lorentzian manifolds without a time orientation, extensions, and Cauchy hypersurfaces as Sbierski defines them |
| [0053](entries/0053-enlarging-a-development.md) | pattern | Enlarging a development, the union of two, and maximal developments |
| [0054](entries/0054-near-minkowskian-charts.md) | pattern | Near-Minkowskian charts of a continuous metric, the cone sandwich, and extending a curve past its end |
| [0055](entries/0055-lengths-and-distance.md) | pattern | Lorentzian length, distance and timelike diameter of a continuous metric |
| [0056](entries/0056-vacuum-metrics-in-normal-coordinates.md) | pattern | Vacuum metrics in normal coordinates: the reduced system and uniqueness |
| [0057](entries/0057-warped-products.md) | pattern | Warped products `g_B + r² h`, the product manifold, and the round sphere |
| [0058](entries/0058-lengths-in-a-near-minkowskian-chart.md) | pattern | Lengths in a near-Minkowskian chart, the diameter of a diamond, and curves through an isometric map |
| [0059](entries/0059-neighbourhoods-of-an-acausal-hypersurface.md) | pattern | Globally hyperbolic neighbourhoods of an acausal hypersurface, and unions of developments |
| [0060](entries/0060-uniqueness-for-the-vacuum-equations.md) | pattern | Uniqueness for the vacuum equations: what replaces the cited Theorem 2.6 |
| [0061](entries/0061-inextendibility-by-the-distance-along-a-curve.md) | pattern | C⁰-inextendibility by the distance along a curve, and timelike curves with no time orientation |
| [0062](entries/0062-maximal-developments-as-unions.md) | pattern | Maximal developments as unions, and what the existence hypothesis is |
| [0063](entries/0063-patching-local-solutions.md) | pattern | Patching local solutions, and time orientations of `g(u, du)` |
| [0064](entries/0064-the-unique-maximal-development.md) | pattern | The unique maximal development: connected overlaps, and cones that turn |
| [0065](entries/0065-flow-charts.md) | pattern | Flow charts of a vector field, and charts with a prescribed inverse |
| [0066](entries/0066-schwarzschild-regions.md) | pattern | The Schwarzschild regions: points, vectors, curves, functions that increase |
| [0067](entries/0067-timelike-homotopies-in-warped-products.md) | pattern | Timelike homotopies in warped products: clocks, great circles, and the line in place of the sphere |
| [0068](entries/0068-lengths-of-a-degenerate-metric.md) | pattern | Lengths and diameters for a degenerate metric, Cauchy hypersurfaces of a continuous metric, orbits on a manifold |
| [0069](entries/0069-lower-bounds-of-lorentzian-distances.md) | pattern | Lower bounds of Lorentzian lengths and distances: conformal factor, right derivatives, stretching the time |
| [0070](entries/0070-changes-of-time-and-convex-combinations.md) | pattern | Homotopies of timelike curves by a change of time and convex combinations; the Schwarzschild exterior in the tortoise coordinate |
| [0071](entries/0071-reach-of-causal-curves-and-the-angle.md) | pattern | The distance of the round sphere, the reach of causal curves, and global hyperbolicity over a line |
| [0072](entries/0072-extensions-of-a-spacetime-and-curves-through-the-horizon.md) | pattern | Extensions of a spacetime: to prove one, to exclude one, and the Schwarzschild exterior through its horizon |
| [0073](entries/0073-cauchy-surfaces-of-open-subsets-and-graphs.md) | pattern | Cauchy surfaces of an open subset, graphs in the Schwarzschild interior, lower bounds of lengths in a hypersurface |
| [0074](entries/0074-the-maximal-schwarzschild-spacetime.md) | pattern | The maximal Schwarzschild spacetime: its regions, its isometries, and the ends of its timelike curves |
| [0075](entries/0075-from-an-extension-to-a-region-of-the-spacetime.md) | pattern | From an extension of a spacetime to one of a region: composition, the end of a curve, the direction of time |
| [0076](entries/0076-a-spacetime-inside-a-chart-of-its-extension.md) | pattern | A spacetime inside a chart of its extension: time orientations, pasts that stay inside, and a set-up to be refuted |
| [0077](entries/0077-regular-flow-charts.md) | pattern | Regular flow charts from a chart of an extension: pull-backs, causally convex sets, finite covers, finite coordinate diameters |
| [0078](entries/0078-cones-of-a-chart-by-their-slope.md) | pattern | Cones of a chart by their slope, a broken line on the boundary of a double cone, segments of a chart as curves of the spacetime |
| [0079](entries/0079-the-last-step-of-a-proof-by-contradiction.md) | pattern | The last step of a proof by contradiction cut into targets, and finitely many symmetries |
| [0080](entries/0080-maximal-flows-and-exit-times.md) | pattern | Maximal flows on a manifold, and how long a flow line stays in a globally hyperbolic open set |
| [0081](entries/0081-cutting-off-the-symbol-of-a-quasilinear-equation.md) | pattern | Cutting off the symbol of a quasilinear equation, and equations with conformal metrics |
| [0082](entries/0082-many-maximal-developments.md) | pattern | Many maximal developments of the same data, by Zorn's lemma and a crossing |
| [0083](entries/0083-changing-a-hodograph-solution-far-away.md) | pattern | Changing a hodograph solution far away: a profile with the same tails, and data of compact support |
| [0084](entries/0084-moving-the-pin-of-causal.md) | pattern | Moving the pin of lean-causal |
| [0085](entries/0085-future-one-connected-by-a-common-clock.md) | pattern | Future one-connected, by a common clock and common timelike segments |
| [0086](entries/0086-null-frontiers-by-density-points.md) | pattern | Null frontiers by density points, and a finite measure of the class of Lebesgue on a manifold |
| [0087](entries/0087-how-far-causal-curves-go-in-flrw.md) | pattern | How far causal curves of a warped product over the line go, and FLRW spacetimes without particle horizons |
| [0088](entries/0088-from-timelike-to-chronal-curves.md) | pattern | From timelike curves to chronal curves, up to homotopy |
| [0089](entries/0089-two-causalities-on-one-space.md) | pattern | Two causalities on one space: compare them on a basis |
| [0090](entries/0090-a-past-set-from-its-vertical-lines.md) | pattern | A past set for a cone from its vertical lines, and boundary statements for the two directions of time |
| [0091](entries/0091-one-chart-of-an-extension.md) | pattern | One chart of an extension: its cones when the image is not a cube, and its causality |
| [0092](entries/0092-from-a-time-orientation-to-a-complete-flow.md) | pattern | From a time orientation to a complete timelike flow, and Cauchy surfaces as graphs over it |
| [0093](entries/0093-past-inextendibility-of-closed-flrw.md) | pattern | Theorem 1.5 of 2312.07443: where each hypothesis goes |
| [0094](entries/0094-causal-bubbles-of-a-holder-metric.md) | pattern | Causal bubbles of a Hölder metric: where K = I and where it is not |
| [0095](entries/0095-flrw-with-negative-curvature.md) | pattern | FLRW with `K = -1`: the hyperboloid chart, the light cone, and where the regularity of `a` goes |
| [0096](entries/0096-move-a-boundary-chart.md) | pattern | Move a boundary chart instead of proving it again |
| [0097](entries/0097-cauchy-slices-in-a-boundary-chart.md) | pattern | Cauchy slices near a past boundary: read the time function in the chart |
| [0098](entries/0098-null-cones-of-open-sets.md) | pattern | The null hypothesis of `Causal.ChartReentry`, and null geodesics without cut points |
| [0099](entries/0099-a-quotient-by-a-local-homeomorphism.md) | pattern | The quotient of a Lorentzian manifold by a local homeomorphism, and its causality; causality from a Cauchy surface |
| [0100](entries/0100-tifs-by-a-limit-in-minkowski-space.md) | pattern | Past-inextendible curves of FLRW with `K = -1`: take the limit in Minkowski space |
| [0101](entries/0101-lower-bounds-for-lengths-in-a-slice.md) | pattern | Lower bounds for lengths in a slice: a coordinate that shrinks speeds, and one curve at a time |
| [0102](entries/0102-an-inextendibility-theorem-and-its-hypotheses.md) | pattern | An inextendibility theorem: its setting, its strongest form apart, and a case where a hypothesis fails |
| [0103](entries/0103-to-extend-a-spacetime.md) | pattern | To extend a spacetime: a smooth embedding built on a smooth scale factor, one curve, and coefficients as functions of the time |
| [0104](entries/0104-null-coordinates-in-dimension-two.md) | pattern | Dimension `1 + 1`: null coordinates for a fibre of dimension one; the circle in the punctured plane |
| [0105](entries/0105-a-distance-made-large-by-a-change-of-time.md) | pattern | A distance made large by a change of time: no geodesic of the fibre, no regularity of the scale factor |
| [0106](entries/0106-two-notions-of-inextendible.md) | pattern | Two notions of inextendible: prove the one with the class of the metric as a parameter, then transfer |
| [0107](entries/0107-a-metric-as-a-cone-field.md) | pattern | A metric as a cone field: which `≤`, and a continuous metric for which it matters |
| [0108](entries/0108-smooth-cauchy-time-functions-of-a-metric.md) | pattern | Smooth Cauchy time functions of a metric, and which causal curves |
| [0109](entries/0109-a-smooth-product-from-a-time-function.md) | pattern | A smooth product structure from a time function: glue the field in the open cones, complete it with a proper function |
| [0110](entries/0110-moving-modules-to-lean-causal.md) | pattern | Moving modules to lean-causal: keep the names by `export`, and compare all the constants |
