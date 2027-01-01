# The representation of Lorentzian manifolds

The design of T-pkg-smooth-lorentz. Rulings: DEC-147 (a package on mathlib's manifolds), DEC-307
(its name), DEC-310 (C⁰ and Lipschitz metrics live here too), DEC-162 (ERS's PDE facts are named
hypotheses), DEC-168 (plainness is to be proved for Lipschitz metrics), DEC-308 (gluing on every
open set). The definitions below are in the strict library and compile.

## 1. What the package is for

It is layer 3 of the ETT programme. lean-causal's abstract theorems take causal properties as
hypotheses. This package proves those properties for the causality of a Lorentzian metric, as
instances of the ladder's own definitions. A theorem of causality theory that needs no metric
belongs in lean-causal.

## 2. One type of metric, regularity as a hypothesis

`Lorentz.Metric E M` (`Lorentz/Metric.lean`) is a **continuous** field of symmetric bilinear forms
of signature `(-, +, …, +)` on a manifold `M` modelled on `E`. Regularity is a proposition on it:

| class | hypothesis | used by |
|---|---|---|
| C⁰ | none | Sbierski's extensions; the openness of `≪` |
| C^{0,1} | `g.IsLocallyLipschitz`, on a C² manifold | causal plainness (Chruściel–Grant, Th. 1.20); it fails for each Hölder exponent below 1 (`Lorentz.CausalBubble`) |
| C^n | `g.IsCkMetric n` on a C^{n+1} manifold | geodesics (n ≥ 2 suffices for uniqueness) |
| smooth | `g.IsCkMetric ∞` | exponential map, ERS, vacuum developments |

A theorem is stated at the weakest regularity its proof uses. One type means that a C⁰ extension of
a smooth spacetime and the spacetime itself have the same causality by definition, so an isometric
embedding compares two terms of one type. Separate types per regularity would need coercions and
would state each causal lemma several times.

- **Manifold.** `ChartedSpace E M`, `IsManifold 𝓘(ℝ, E) 1 M`, no boundary. `E` is a real normed
  space; a theorem that needs `[FiniteDimensional ℝ E]`, `[T2Space M]` or
  `[SecondCountableTopology M]` asks for it. ETT's spacetimes have all three.
- **Signature.** Some `t` has `g(t, t) < 0`, and `g` is positive on the nonzero vectors orthogonal
  to `t`. Every timelike vector then has this property (`Metric.IsTimelike.pos_of_orthogonal`), so a
  causal vector is never orthogonal to the orienting field (`TimeOrientation.val_field_ne_zero`).
- **Lipschitz metrics need a C² manifold** (C^{1,1} would do). The coefficients change by the
  derivative of the change of charts, which on a C¹ manifold is only continuous, so the property
  would depend on the chart. On a C² manifold it does not
  (`Metric.isLocallyLipschitz_iff_forall_chart`), it fails on a C¹ one
  (`ChartDependence.exists_c1_chart_not_lipschitz`), and a C¹ metric is Lipschitz
  (`Metric.IsCkMetric.isLocallyLipschitz`).
- **Continuity** is stated as mathlib does for Riemannian metrics, as a section of the bundle of
  bilinear forms (compare `Bundle.ContMDiffRiemannianMetric`).
- **Time orientation.** `TimeOrientation g` carries a continuous timelike field. Two orientations
  with the same future cones give the same relations; the equality of cones, not of fields, is
  what a comparison of two orientations should ask.
- **Structures on a bare space.** `LorentzStructure E k n M` (`Lorentz/StructureGlue/`) bundles an atlas of class
  C^k, a metric of class C^n and a time orientation: the `Str M` of `Causal.CBG.Geometry`. It is used only
  where the atlas is not given, as in transport and gluing; other theorems keep the atlas as an instance. Smooth
  is `k = n = ∞`, and the theorems ask `n + 1 ≤ k`. Nothing is asked of the topology of `M`, and no field
  equation is in it: a class of metrics is a predicate on it, `LorentzStructure.InClass`. A property of metrics that is local and kept by isometries (`IsLocalClass`)
  passes to transported and glued structures. Structures glue on a Hausdorff preconnected space for `n ≥ 2` in
  finite dimension: the metric first, then second countability by Geroch's theorem, then the time orientation
  by a partition of unity.
- **Instance.** `Lorentz.minkowski F` on `ℝ × F`, analytic, oriented by `∂_t`, so none of the
  structures is empty.

## 3. The causality

`TimeOrientation.precausality` (`Lorentz/Curves.lean`): `x ≪_U y` when a nonempty chain of C¹
future-directed timelike arcs of `U` goes from `x` to `y`; `x ≤_U y` when `x = y` or a chain of
causal arcs does. A chain of C¹ arcs is a piecewise C¹ curve. Taking `Relation.TransGen` of one-arc
steps makes concatenation, and so transitivity, free, and no theorem handles a partition of
`[a, b]`. Axioms (a), (b) and (c) are proved.

`TimeOrientation.causality` (`Lorentz/MetricCausality.lean`) makes it a `Causal.Causality`, for any
continuous metric:

1. `≪_U` is open, for a continuous metric: in a chart near the end point, a cone narrower than the
   metric's holds on a neighbourhood, so the last arc can be replaced by one ending at any near
   point. No exponential map is used (`isOpen_lt_right`, `isOpen_lt_left`).
2. A C¹ causal arc is an ETT causal curve, so `≤` is realised by causal curves and the causality is
   causally arc-connected. It then glues on every open set. This is proved for `τ.precausality`
   (`precausality_glues`, by `Causal.Precausality.glues_of_curves`), not for the `Causality` built from it: the
   proof is an input of that `Causality`, its field `glues` (DEC-167, DEC-308).
3. For Minkowski space it is lean-causal's: `(minkowskiTime F).causality = Causal.staticCausality F` for every
   real inner product space `F`, and `Causal.minkowski n` for `F = EuclideanSpace ℝ (Fin n)`, `n` the dimension of
   space. For `F` of finite dimension `n` it is causally isomorphic to `Causal.minkowski n`
   (`Lorentz/MinkowskiComparison.lean`).

## 4. Which causal curves, below smooth regularity

For a smooth metric, piecewise C¹ causal curves and piecewise smooth ones give the same `≤` and the same `≪`
(`Lorentz/SmoothCausal/SmoothCurves.lean`: piecewise C^m curves for a C^n metric, `m + 1 ≤ n`). Locally Lipschitz
ones give `τ.coneCausality`, the causality of the cones of the metric (`Lorentz/MetricCone/`; `Causal.ConePair`, DEC-343), with
the same `≪` for every continuous metric. Its `≤` contains the piecewise C¹ one. The two are equal, on every open set, for a C² metric
(`TimeOrientation.causality_eq_coneCausality`) and for the bubbling metric (`CausalBubble.causality_eq_coneCausality`). For a locally
Lipschitz metric they have the same closure, and are equal if and only if the C¹ `≤` is locally closed on arbitrarily small open sets
(`causality_eq_coneCausality_iff`); whether it always is, is not decided here. They differ for a continuous metric on `ℝ × ℂ`, where the C¹ `≤` is not
locally closed (`Spiral.spiral_causality_ne`, `Spiral.spiral_not_isLocallyClosedLE`); the other one is, for every continuous metric in finite
dimension (`coneCausality_isLocallyClosedLE`). For a locally Lipschitz metric, `τ.causality` globally hyperbolic gives the equality
(`causality_eq_coneCausality_of_globallyHyperbolic`, `Lorentz/SmoothCauchyTime/`). For the metric on `ℝ × ℂ` global hyperbolicity holds for `τ.coneCausality` and
fails for `τ.causality`. So a theorem on globally hyperbolic continuous metrics names its causality. Which `≤` is of record below smooth regularity is OQ-180, open; Chruściel and Grant
use locally Lipschitz curves.

- `≪` is defined with piecewise C¹ timelike curves at every regularity. Sbierski's Definitions 2.1
  and 2.2 take piecewise smooth ones; he remarks that smoothing gives the same `≪`, and that the
  argument fails for causal curves. The first is proved for a continuous metric and piecewise C¹ curves: `≪_W`
  is given by the piecewise C^n timelike curves of `W`, every `n ≠ 0` (`Lorentz/C0Curves/Smoothing.lean`,
  `causality_lt_iff_exists_curveOn_Icc`; chords in a chart, no exponential map). So `≪` is Sbierski's, and his
  definitions are in `Lorentz/C0Curves/`. The second is cited. Locally Lipschitz timelike curves are not treated.
- **A Lorentzian manifold without a time orientation** is a `Metric` with no `TimeOrientation`; its timelike curves are
  `Metric.IsPiecewiseTimelikeCurve`. It has no `Causality`: a causal argument is made on a neighbourhood with a time orientation
  (`Metric.exists_nhds_timeOrientation`) and its curves brought back (`Metric.IsPiecewiseTimelikeCurve.opens_val`). So the extensions of
  Sbierski's Definition 2.15 (`TimeOrientation.IsCkExtension`) ask none (`Lorentz/C0Extension/`).
- **Charts of a continuous metric** are near-Minkowskian charts, `Metric.IsNearMinkowskiChart`: onto a box, components within
  `δ` of Minkowski's, no exponential map (`Lorentz/C0ConeSandwich/`). With `δ = coneDelta d`, in the box, `x + C⁺_{5/6} ⊆ I⁺(x)`
  and `J⁺(x) ⊆ {x} ∪ (x + C⁺_{5/8})`. For a metric with no time orientation the box is oriented by `∂/∂x₀` (`IsChartOrientation`).
- **Lengths** are real integrals, `Metric.lorentzLength g c a b`; the distance and the timelike diameter have values in `ℝ≥0∞`
  (`TimeOrientation.lorentzDist τ n`, `timelikeDiam τ n`). They are suprema over the piecewise C^n timelike curves; Sbierski's are
  `n = ∞`. That they do not depend on `n ≠ 0` is proved for Minkowski space only (`Lorentz/TimelikeDiameter/`).
  In a near-Minkowskian chart the length of a timelike curve is bounded by its increase of `x₀` (`Lorentz/ChartDiameter/`). For a
  C⁰-extension `M̃` with no time orientation, argue on `(U, g|_U)`: `Metric.IsPiecewiseTimelikeCurve.lift_opens` brings a curve of
  `M̃` with values in `U` there, and `Metric.IsIsometricMap.isPiecewiseTimelikeCurve_comp` brings the curves of `M` to `M̃`;
  `Metric.IsIsometricMap.exists_lift` brings back those of `M̃` in `ι(M)`. A C⁰-inextendibility by lengths starts from
  `exists_lorentzDist_le_of_extends` (`Lorentz/MinkowskiInextendible/`).
  To make a distance large, write a curve: for a static metric, gain `δ` in `t` because `≪` is open, then replace `t` along the given curve by an affine
  function of `t` (`Schwarzschild.exists_stretch`, `Lorentz/SchwarzschildDivergence/`). No Riemannian distance is needed.
- **The boundary of a spacetime in an extension** (`Lorentz/BoundaryGraph/`): `TimeOrientation.IsExtensionOfClass gM l k ι` is an extension of a C^l metric by a C^k one, connectedness not asked;
  `IsCkExtension`, for a smooth metric, gives it. `futureBoundary gM ι`, `pastBoundary gM ι` are the ends of smooth timelike curves; no time orientation of `M̃`. `IsPastBoundaryChart` is a chart onto a box
  `]-ε₀, ε₀[ × ]-ε₁, ε₁[^d`, not a cube; `ε₁` can be made small with `ε₀` fixed.
  For a chart about a better point of the graph, move the one there is: `IsFutureBoundaryChart.recenter` (`Lorentz/BoundaryDifferentiable.lean`).
  The slices of a spacetime near its past boundary are those of a time function, `TimeOrientation.IsCauchyTime` (`Lorentz/ChartTwoEnds/Slices.lean`): smooth, positive, every level Cauchy. In the chart they are graphs. The length of
  a curve of a slice is the real integral of `√g(ċ, ċ)`, with `ċ` shown space-like, since the square root of a negative number is `0`.
  To apply a theorem of lean-causal there, take for `C'` the causality of the chart's domain, oriented by `∂/∂x₀`, carried to `M̃` (`TimeOrientation.ambientCausality`), and prove that `≪` agrees
  with that of `N` on one side of the graph (`IsPastBoundaryChart.lt_iff`, `Lorentz/PastBoundaryChart/`). The cones of a chart whose image is not a cube are those of `IsNearChart`.
- **Flow charts** (`Lorentz/FlowChart/`): `IsFlowChart T n Δ ε p φ` is a chart onto `(-Δ, Δ) × (-ε, ε)^d`, centred at `p`, with `T = ∂/∂x₀`;
  no metric in it. The timelike curves between its orbits are asked inside its domain (`HasTimelikeConnectedOrbits`).
  The flow itself, on the whole manifold and with its domain, is `IsMaximalFlow T I Φ` (`Lorentz/PrecompactDiameter/Flow.lean`): `I p` is the interval of `p`, and `Φ s p` has no meaning for `s ∉ I p`.
- **Riemannian lengths of a degenerate or only continuous metric** (`Lorentz/SpacelikeDiameter/`): `arcLength ℓ`, `pathEDist ℓ S`, `pathDiam ℓ S` for a speed `ℓ` on the
  tangent vectors, with values in `ℝ≥0∞`. The diameter of a set is by the curves in it, not `Metric.ediam`. `spacelikeDiam` is over the hypersurfaces of
  Definition 2.12.
- **Measures** (`Lorentz/AdmissibleMeasures/`): no volume form of `g`. A null set is null in the charts, and `exists_measure_frontier_null` gives one finite measure of that class. The frontier of an open past or future set is
  null for a continuous metric, by density points in a near-Minkowskian chart; that it is a Lipschitz graph is not proved.
- `≤` is the piecewise C¹ one. Sbierski's C⁰ paper never uses `≤`, so T-loc-c0-metric-causality is
  unaffected.
- **T-loc-lipschitz-plain** has a model to start from. The pinned lean-causal proves push-up and
  causal plainness for Lipschitz metrics on ℝ^{1+n} (`Causal.LipschitzMetric.{causality, pushUp,
  causallyPlain}`, `Causal/PlainnessModels/`, DEC-168), with `≤` by Lipschitz paths and `≪` by C¹
  timelike ones. The two `≤` need not be proved equal: the C¹ one is contained in the Lipschitz one
  with the same `≪`, and both properties pass to a smaller `≤`. The passage to a manifold
  is proved (`Lorentz/LipschitzPushUp/`): the coefficients of a chart are extended by a bump, not by the
  nearest-point retraction, so `TimeOrientation.causality_pushUp` and `causality_causallyPlain` hold for
  every locally Lipschitz metric in finite dimension.

## 5. The quasilinear setting (ERS)

A metric field `g(u, du)` on an open subset `U` of `E = ℝ^{d+1}` is a `Metric E U`, with mathlib's
manifold structure on `U : TopologicalSpace.Opens E`. `Metric.ofFormOn` and
`TimeOrientation.ofFieldOn` (`Lorentz/OpenFields.lean`) build it from a function on `U`, with exactly the
function's regularity. ERS compares developments inside one ambient
`ℝ^{d+1}`, so relations are read on open sets of one `M` wherever possible.

A property of the development is proved on the manifold `U` and carried to `ℝ^{d+1}` by an equivalence
(`Lorentz/AmbientReading/`). Use the forms on `U` (`TarentinOn U`, `ChronalNeighboursOn U`): the forms on all of
`ℝ^{d+1}` are false for `U ≠ ℝ^{d+1}`, a point outside `U` being related to itself only. `IsCausalityOf g D u U` says
that a causality `D` of `ℝ^{d+1}` is on `U` that of `g(u, du)`: what the theorems over all solutions (ERS 4.79, 4.80,
4.82) ask of `cau u`.

Two developments are two metrics, on two open sets of one `M`, that agree on an open `V` (`Metric.AgreeOn`,
`TimeOrientation.SameFutureOn`, `Lorentz/QuasilinearFrontier/Metric.lean`). Their relations are compared by the arcs of
`M` (`ambientCausality_le_of_cones`), or after restriction to `U₁ ∩ U₂` (`restrictOfLE`). On the closure of `V` only the
metrics are compared, not their relations: a causal curve in `∂V` is causal for the second metric because it is a null
geodesic, hence C¹. The time orientations are not a hypothesis when `S` is connected: they agree up to reversing one.
`Quasilinear.SameOrientationAt`, a common future timelike vector at a point, is a criterion for `SameFutureOn`
(`sameFutureOn_of_sameOrientationAt`).

The equation (4.61) is `Quasilinear.IsSolution g F U u` (`Lorentz/QuasilinearEquation/`): `u` smooth on `U`, `g(u, du)` Lorentzian there,
`formTrace (g(u, du)) (D²u) = F(u, du)`. **`g` has the covariant components `g_{μν}`**, the inverse is taken in the equation; `V` has finite
dimension wherever the equation is used. `g` and `F` carry no regularity in the definition: a theorem asks it. Data are `WaveData g K Sig`, an
embedded hypersurface with `f₀`, `α₀`; `D.Solves F` is the `sol` of the theorems, and it is local. A GHD is `D.IsGHD F U u`, for any `g`: some time
orientation, globally hyperbolic, `S` met in exactly one point by every inextendible timelike curve. For a subluminal `g` the orientation can be
taken to increasing `x⁰`, and `waveCausality hsub u` is the causality of `g(u, du)` for every function `u`, the `cau` of the theorems.

That two developments have a connected intersection (ERS 4.70, 4.72) is proved with one timelike curve, the integral curve of a smooth timelike field,
and Cauchy surfaces by timelike curves: no acausality of `S`, no ETT curve and no regularity of the metric beyond continuity
(`Lorentz/TimelikeLines/`, `Lorentz/AchronalOverlap/`). A second metric that bounds the light cones is a `Metric E W` on an open `W` that contains
both domains; the comparison of cones is asked on `U₂` only.

A maximal development is `WaveData.IsMaximalGHD` (ERS `:1094`), over the domains, not over a causality `cau` for all functions: Theorem 4.82 is for two
developments (`Lorentz/GluedRestart.lean`). To enlarge a development inside a larger one use `Causal.Causality.exists_enlargement`, then
`WaveData.IsGHD.sup`, which asks nothing of the time orientations. (4.83) with its chart is `PrintedBoundaryAt`; proofs use its topological content,
`Causal.Causality.OneSidedAt`.

In Minkowski space, a development of an acausal `S` inside a given open `U` is `Minkowski.IsDevelopmentIn S U W` (`Lorentz/HypersurfaceDevelopment/`), with both notions
of Cauchy surface. No domain of dependence is defined: `W` is the union of all the open subsets of `U` that have a Cauchy surface contained in `S`; small boxes show that it contains `S`, and it is globally hyperbolic because `S` is acausal in the whole space.

The unique maximal development of any equation is `WaveData.IsUMGHD` (`Lorentz/UniqueMaximalGhd/`): it exists iff a GHD exists and the domains of any two GHDs have a connected intersection
(`exists_isUMGHD_iff`). Agreement of the values on the overlaps is not enough, so a theorem on unions of GHDs asks that the intersections are GHDs (`IsGHD.iSup_of_inf`).

The maximal developments of a subluminal equation (`Lorentz/SubluminalMughd.lean`) are unions, for `S` acausal for `m`: glue the functions, then `WaveData.IsGHD.iSup` or
`WaveData.IsMGHD.iSup`. That the data have a GHD is the hypothesis `hex`, never a class or an axiom.

The Born–Infeld scalar of ERS § 3 (`Lorentz/BornInfeld/`) is this equation for `g = biForm c`, `F = 0`, on `ℝ × ℝ`, in the coordinates `(x⁰, x¹)`. `c` is a parameter,
`c ≠ 0`, with `m = -c (dx⁰)² + c (dx¹)²` as in the paper: for `c < 0` the time of `m` is `x¹`, and `m` is not the package's `minkowskiForm`. The null coordinates
`(ξ, η)` and `(ρ, σ)` are pairs of `ℝ × ℝ`; `inMink` reads a set of the `(ξ, η)` plane in `(x⁰, x¹)`. Nothing is cited.
Its causality (`Lorentz/BornInfeldCausal/`) is that of the flat `(V, m̂)`, by the conformal diffeomorphism `Ψ`. Conformal invariance is proved for any two
continuous metrics (`Metric.IsConformalTo`, `Metric.IsConformalMap`): use it instead of comparing cones by hand. « Stably causal » is `Metric.IsStablyCausal n g`: a
metric of class C^n whose timelike cones contain the causal cones of `g` is causal.
For an equation with `g` Lorentz metric valued for every `du`, take `cutG` (`Lorentz/BornInfeldCutoff/`): the Born–Infeld metric function cut off away from the values of `dΦ` on the two solutions of Theorem 3.45. With
`F = 0`, `WaveData.IsGHD.conformal` carries developments to a metric function that is a positive multiple of the first along the solution.
Its developments for `c > 0` (`Lorentz/BornInfeldGHDs/`) are images of open past sets of the plane `(ρ, σ)` on which `Ψ` is injective (`IsGHDRegion`): two regions that contain the
curve `x⁰ ∘ Ψ = t` give two developments of the same data on `{x⁰ = t}`. The regions of Theorem 3.45 are built for any profile with the properties `IsBump`, not for the Gaussian only.
Maximal developments (`Lorentz/BornInfeldMghds/`) come from Zorn's lemma and are never described: to tell two of them apart, find a point where two smaller developments already differ.
To change the data far away and keep them in a ball, change the profile and keep its two tail integrals (`IsCut`, `Lorentz/BornInfeldCompact/`): `Ψ`, the regions near the disc and `T` stay.

## 6. Geodesics and the exponential map

Geodesics are done (`Lorentz/Geodesic/`): integral curves of the spray **in a chart**, where
`ODE.contDiffOn_flow` gives the joint regularity, glued by uniqueness on `M`. One chart suffices near
the zero section, which is where the exponential map is first needed. The exponential map is
done near the zero section (`Lorentz/Exp/`): `Metric.exp` on a Hausdorff `M`, a local diffeomorphism at 0,
and `exists_uniform_normal_ball`, uniform in the base point. Its whole
domain is open and `exp` is C^m on it (`Lorentz/GaussLemma/ExpDomain.lean`). Convex neighbourhoods
(`Lorentz/ConvexNbhd/`): `Metric.IsConvexNormal g m V w` for a set, with `w x y` the initial velocity of the
geodesic from `x` to `y`. The Gauss lemma (`Lorentz/GaussLemma/`): `Metric.IsNormalNbhd g x Φ` at one centre,
where `≪` and `≤` from `x` are the timelike and causal vectors (`lt_iff`, `le_iff`; finite dimension for `≤`,
through push-up). The causality of a
convex set `V` (`Lorentz/ConvexCausality/`): `x ≪_V y` iff `w x y` is future timelike, `x ≤_V y` iff `y = x` or
it is future causal; `≤_V` is closed, `V` is strongly causal, and lenses |t| < a − c|x|² in a chart give
arbitrarily small neighbourhoods both convex and globally hyperbolic (a chart ball need not be). Rigidity
(`Lorentz/IsometryRigid/`): C² isometric maps that agree to first order at a point agree, and
`TimeOrientation.IsMorOn n W f` is the morphism of the smooth geometries of `Causal.CBG`. The time
separation of a convex set (`Lorentz/TimeSeparation/`): `τ.pastTimeSep V w q`. Lemma 3.8 (`Lorentz/ExtendIsometry/`)
and Corollary 3.2 (`Lorentz/Hypersurface/`) are stated for `IsTimelikeCauchyOn`, Cauchy surfaces met once by
the inextendible timelike curves, which ETT's satisfy; for a spacelike hypersurface in a globally hyperbolic open set the
two notions agree (`Lorentz/CauchyNotions.lean`). Null geodesics
(`Lorentz/NullGeodesic/`): a causal curve of ETT from `x` to `y`, not `x ≪_U y`, is constant or, up to its parameter, a
null geodesic (`TimeOrientation.eqOn_or_isNullPregeodesicOn_of_not_lt`), and a corner between two causal geodesics
gives `≪_U` (`lt_of_corner`), by the Gauss lemma and push-up. Conjugate points are not treated.

## 7. What stays cited

The existence of a vacuum development of data that satisfy the constraints (Choquet-Bruhat) and local existence for (4.61) are named
hypotheses, not proofs (DEC-162); uniqueness is proved for both equations. For (4.61) the hypothesis is `Quasilinear.LocalExistence g F`
(`Lorentz/QuasilinearExistence/`): a solution near each point of `S`, no global hyperbolicity; the patching to a development is proved. It is a theorem for the wave equation in the plane. A cited fact is a structure or a predicate whose docstring gives
the source, and the module that uses it says so in its SCOPE. Local well-posedness enters the restart
(`Lorentz/VacuumRestart/`) as `LocalUniqueness E K P`, on a class `P` of metrics: two metrics of the class with the same
first jet along a spacelike hypersurface, through a diffeomorphism, are isometric near each of its points. It is a theorem for the flat
metrics (`localUniqueness_flat`) and for the Ricci-flat ones (`vacuumLocalUniqueness`, `Lorentz/VacuumUniqueness/`).

For (4.61) local uniqueness is not cited: it is a theorem near one point (`Lorentz/WaveUniqueness/`), `Quasilinear.uniqueNear` for `g` C¹ and
`F` locally Lipschitz, `Quasilinear.smoothUniqueNear V` for all smooth `g` and `F`. The estimate has the weight `e^{-λs}` and a cut-off, and
integrates a divergence over the whole space: no slices, no Grönwall. A theorem on one equation may still take `Quasilinear.UniqueNear g F`,
which is weaker than `SmoothUniqueNear V`; for `F` only continuous it can be false (`not_uniqueNear_sqrt`). The step from there to a common
globally hyperbolic development, ERS Prop. 4.63, is geometry, `Lorentz/QuasilinearLocal/`: small double cones of a chart whose first coordinate is a smooth
local equation of `S` (`exists_slice_function`), then their union; no domain of dependence. So ERS Prop. 4.63, Theorem 4.64, Remark 4.67 and Corollaries 4.68,
4.69, 4.71 cite nothing (`Lorentz/QuasilinearUniqueness.lean`); what stays cited for (4.61) is local existence only. The step from there to a larger common development, Theorem 4.64, Steps 3 to 5, is
`Lorentz/QuasilinearSlice/`: a level of the time separation (`exists_isSlice`), uniqueness near one of its points, and
`Causal.Causality.exists_cauchy_slice_future`; no domain of dependence. In a region `L` that does not contain `S`, first pass to the
causally convex open set where `S ∩ L` is the Cauchy surface (`Causal.Causality.exists_regionOn`). The theorem is for one real unknown, so it says nothing on the vacuum equations.

A UGHD of ERS (`ghd_02_19.tex:1053`) is `Quasilinear.WaveData.IsUniqueGHD`, for any equation; `IsUGHD` is its case on `ℝ × X`. `WaveData` does not ask `S` to be closed or
achronal, so a negative statement on developments must say what its `S` is: for an `S` that winds round, uniqueness fails already for the linear wave equation (ERS `:930`).
`Lorentz/NoUGHD.lean` is of that kind; `Lorentz/NoUGHDLine.lean`, with `S` a closed straight line in the plane, is the scenario of Conjecture 4.81, and
`Lorentz/NoUGHDFlat.lean` is its product with `ℝ^{d-1}`. A product with a Euclidean space is stated by its two projections (`TimeOrientation.IsProductWith`), not on `M × F`.

The Schwarzschild exterior and interior (`Lorentz/Schwarzschild/`) are warped products over open sets of the plane `(t, r)`, for every
`d ≥ 3`, with `d` and `m` explicit and their inequalities as `Fact`s; a point is `((t, r), θ)`. They are two separate manifolds. The maximal
extension (`Lorentz/Kruskal/`) is the warped product over the open set `H` of the plane `(u, v)`, with `r(u, v)` the inverse function of `F̃` at `-uv`; the regions are the images of
`maxExt`, `maxInt` and of their composites with `(u, v) ↦ (v, u)` and `(-u, -v)`, not subsets with a metric of their own. The coordinates `(v^*, r)` give an extension of the exterior to `r > 0` (`eddMap`, `Lorentz/ExteriorInextendible/Eddington.lean`), not oriented in time
and not compared with `M_int`. The interior is globally hyperbolic (`intTime_globallyHyperbolic`, `Lorentz/InteriorReach/`): it lies over the line of the time function `-r`, and
`(t, θ)` moves along `≤` by at most a function of `r`, so `HasBoundedFibres` applies as for a product with a Euclidean space.
So does it for the FLRW spacetimes `-dt² + a(t)² h` (`Lorentz/FlrwCausal/`), where the bound comes from a map to Minkowski space in the conformal time and not from an integral of speeds.
Theorem 1.5 of Sbierski 2312.07443 is `sbierski_theorem_1_5` (`Lorentz/FlrwInextendible.lean`). It concludes `IsSettingManifold` and `IsCkMetric 2` beside `IsPastCkInextendible 2 0`, which would hold for no reason without them;
a statement of past inextendibility for another spacetime has the same form. Theorem 1.6, `K = -1`, is `sbierski_theorem_1_6` (`Lorentz/FlrwHyperbolicInextendible.lean`); `pastBoundary_eq_empty_of_long_slices` is its proof for any
spacetime with a Cauchy time function, where the early slices are long between two curves whose futures are not comparable. The other direction, a spacetime that is past extendible, is proved by `not_isPastCkInextendible_of_curve`
(`Lorentz/FlrwExtendible/Curve.lean`), from a smooth isometric map and one timelike curve; when the natural coordinates are not smooth, build them on a smooth scale factor near the given one.
There are two notions of « no extension »: `IsInextendibleOfClass l k` (2312.07443, Definition 1.2), for a metric of class C^l and with no connectedness, and `IsCkInextendible k` (1507.00601, Definition 2.15), for a smooth metric. Prove the
first, from one theorem for each direction of time (`IsFutureCkInextendible.isInextendibleOfClass`, `Lorentz/FlrwInextendibleBoth/Lemma.lean`); it gives the second by `IsInextendibleOfClass.isCkInextendible`.
Hyperbolic space is `hypMetric V` (`Lorentz/FlrwHyperbolicModel/`), the hyperboloid in its global chart `V`, not the ball nor the half-space. The FLRW spacetimes with `K = -1` are bands of the light cone of Minkowski space up to
a conformal factor (`coneDiffeo`): prove there what depends on `≤` and `≪` only. The map is of class C^{m+1} for `a` of class C^m, so what asks piecewise smooth curves is proved on the spacetime itself.
`HasLocalNullCones C` (`Lorentz/FlrwHyperbolicNull/`), « `x ≤_U y` and `x ≪ y` give `x ≪_U y` for every open `U` », is the hypothesis `hnull` of `Causal.ChartReentry`. It holds for Minkowski space and `K = -1`, and fails on
the static closed cylinder (`Causal.Model.ChartReentryCylinder`): do not state it for a general globally hyperbolic spacetime.
Its future one-connectedness (`Lorentz/InteriorOneConnected.lean`) takes `r` as the parameter of both curves, then convex combinations of `t` and `φ`.
In the coordinates `(t, r^*_int)` the cones of the plane are those of Minkowski, so a graph `{r = f(t)}` is spacelike when the slope of `r^*_int ∘ f` is less than 1
(`StepData.IsProfile`, `Lorentz/InteriorDiameter/`), and a region bounded by null lines is causally convex, so globally hyperbolic with the interior.

The proof of Theorem 4.11 is by contradiction and cut into several targets. Its hypotheses are the structure `Schwarzschild.InteriorExit` (`Lorentz/InteriorCompact/`), and nothing else is assumed: `ExitChart` is
proved to exist from it. A statement about an `InteriorExit` is a step of that proof only. The theorem is `sbierski_theorem_4_11` (`Lorentz/InteriorInextendible/`), and nothing else should use these steps. Step 1 ends in the chart
`StepOneChart` (`Lorentz/InteriorChart/`), the only thing that Step 3 takes from it. The general part of its Step 3
is `spacelikeDiam_lt_top_of_boundaryChart` (`Lorentz/RegularFlowCharts/`), which is not vacuous: no Schwarzschild is in it. An extension carries no time orientation; a chart of it does, and the two are compared on `TimeOrientation.agreeSet`.

A warped product `g_B + r² h` is `WarpedProduct.warpedMetric` on `B × F` (`Lorentz/WarpedProduct/`), after `open scoped Lorentz.WarpedProduct`, which gives the product the charts of
`E × E'`. Its causal facts are proved for `TimeOrientation.IsWarpedProductWith`, by the two projections; `IsProductWith` is its case `r = 1`, `F` Euclidean, and has the results on global
hyperbolicity. For two vector spaces the product charts are not those of `E × E'` by definition: use the projections there. A homotopy of timelike curves of `B × Sⁿ` keeps the curve of `B` and moves the other part under a clock
(`Lorentz/SphereHomotopy/`, `IsClocked`, `exists_clock`): the bound is on differences, not on a derivative, so corners at moving times cost nothing.

To compare two timelike curves up to homotopy, give them a common component by a change of time (`TimeOrientation.timelikeHomotopic_comp_time`, `exists_inverse_time`), then
take convex combinations of the others in coordinates where the cone is convex (`Lorentz/ExteriorOneConnected/`). No geodesic, no curvature.
`Lorentz/CommonClock.lean` does the first step for a function that increases on all future timelike vectors, and reduces the second to common timelike segments; the FLRW spacetimes with `K = 1`, `0`
(`Lorentz/FlrwOneConnected/`), `-1` (`Lorentz/FlrwHyperbolicModel/`) and the Schwarzschild interior are instances.

Two notions of future one-connected are in use: `TimeOrientation.IsFutureOneConnected n`, Sbierski's, with piecewise C^n timelike curves, and `Causal.Causality.FutureOneConnected`, ETT's, with chronal curves, which are
only continuous. Prove the first: for a C² metric it gives the second (`Lorentz/ChronalPolygons/`). The converse is not proved.

For first order systems the same estimate is `Lorentz/HyperbolicSystem/` (namespace `SymmetricHyperbolic`): `|A^i ∂_i U| ≤ C |U|`, `U = 0` on
`{φ = 0}` and `A(dφ)` positive definite give `U = 0` near the point. The principal part is an energy form `A : V → W →L W →L V`, so no inner product
and no basis is fixed. It serves the vacuum equations in a frame parallel along the normal geodesics, where the curvature solves a Maxwell-like
system coupled with transport equations for the frame and its connection (`eventuallyEq_zero_maxwell`). That system is `reduced_system`
(`Lorentz/VacuumReduced/`), for a metric `-dt² + h(t, y)`, `IsGaussianForm`; a smooth metric has this form in the coordinates of the normal exponential
map (`isGaussianForm_normalExpIn`), and there two Ricci-flat metrics with the same `(ḡ, k̄)` are equal (`pullField_normalExpIn_eventuallyEq`). No gauge
is solved for and no constraint equation is used. The isometry `exp(s N) ↦ exp(s N')` between the manifolds, `VacuumLocalUniqueness` and the
second half of Sbierski's Theorem 2.6 are in `Lorentz/VacuumUniqueness/Local.lean`. What stays cited for the vacuum equation is existence, `VacuumDevelopmentExists`.

A class `P` that is local and kept by isometries (`IsLocalClass`), passes to open subsets (`PassesToOpens`) and has
`LocalUniqueness` gives a `Causal.CBG.KGeometry`, `classGeometry` (`Lorentz/VacuumGeometry/`), and so Sbierski's Theorems 2.7 and 2.8
over a globally hyperbolic spacetime. Statements are over `classPreGeometry P`, which asks nothing of `P`; the
geometry appears in the proofs only.

The vacuum class is `IsRicciFlat` (`Lorentz/Ricci/`): `g` of class C² and `Ric = 0`. `Metric.riemann` and `Metric.ricci` are defined on
`T_x M` in the preferred chart at `x`, for every metric, with junk values below C², on a manifold that is not C³, and, for `ricci`, in
infinite dimension; `Metric.dchart_riemann` and `Metric.ricci_eq_curvatureIn` give them in any chart. `∇R` (`Lorentz/SecondBianchi/`) is
`Metric.covRiemann`, `covCurvature` in a chart: the direction of derivation is the first argument, `(u, a, b, c) ↦ (∇_u R)(a, b)c`. No connection on tensor
fields is defined in general; `covDeriv_intertwine` carries the formula through a change of chart or of frame. Signs:
`R(u, v)w = ∇_u∇_v w - ∇_v∇_u w - ∇_[u,v] w`, `Ric(v, w) = tr (u ↦ R(u, v)w)`, signature `(-, +, …, +)`, so de Sitter space has
`Ric = c g` with `c > 0`. `IsLocalClass` and `PassesToOpens` are proved for it; its `LocalUniqueness`,
`VacuumLocalUniqueness` (`Lorentz/Ricci/Vacuum.lean`), is a hypothesis there and a theorem in `Lorentz/VacuumUniqueness/`, which imports it.

The second fundamental form is `Metric.IsSpacelikeHypersurface.secondFundamentalForm` (`Lorentz/SecondFundamentalForm/`), a bilinear form on
`T_x S`. **Sign: `k(v, w) = g(∇_v N, dι w)`, `N` the future unit normal**, so `k > 0` where the hypersurface expands to the future; Sbierski
1309.7591 gives no sign. No connection is defined on `M`: `covHess` is the covariant second derivative of a map, in charts. The data
`(ḡ, k̄)` of two hypersurfaces are compared by `SameDataAt`, which is `FirstJetAgree` up to a diffeomorphism
(`sameData_iff_exists_firstJetAgree`).

Initial data are `InitialData K Sig`, with no spacetime (`Lorentz/InitialData.lean`), and a development of them is `IsGHD D s ι`, on the
manifold `M` itself; Hausdorff and connected stay instance arguments. The uniqueness hypothesis of a vacuum theorem on data is
`VacuumCommonDevelopment E K`, discharged by `vacuumCommonDevelopment`: Theorem 2.6 of Sbierski, second half, as printed; it is equivalent to `VacuumLocalUniqueness`
(`vacuumCommonDevelopment_iff`). The constraint equations are a predicate on data, `InitialData.SatisfiesVacuumConstraints`
(`Lorentz/Constraints/`), not a field of `InitialData`. Theorem 2.6 as printed, both halves, for data that satisfy them, is `VacuumLocalTheory E K`;
it is `VacuumDevelopmentExists E K ∧ VacuumCommonDevelopment E K` (`vacuumLocalTheory_iff`), since the data of a vacuum development satisfy
the constraints. Tensor fields on `Sig` are read in charts by `formIn`, and the scalar curvature is `ḡ^{ij} Ric_{ij}`, positive on round spheres.

A common development of two developments of the same data is an open set of the first with its map, `IsCommonGHD`
(`Lorentz/CommonDevelopments.lean`), Sbierski's Def 2.4; the maximal one is the one that contains the others.

The definitions as Sbierski prints them are bundled, in `Lorentz/PrintedDefinitions/`: `VacuumData K`, data on a connected manifold of dimension
`d ≥ 1` that satisfy the constraints, and `GHD E D`, a connected Hausdorff vacuum development of them. State a printed statement with these;
prove it with the unbundled `IsGHD`, `IsExtensionOf`, `IsCommonGHD` and translate (`GHD.isExtension_iff_isExtensionOf`, `GHD.isCGHDIn_iff`).
An isometry of GHDs preserves the time orientation and commutes with the embeddings of the data.

## 8. Imports and place

Mathlib, and named strict `Causal.*` modules of the pinned lean-causal; never the root `Causal`,
never `CausalScaffold.*`, no other hub package (`scripts/causal_import_gate.py`). ARCHITECTURE.md
§ 6 leaves open whether smooth Lorentzian manifolds end in Wave or in a part of Lorentzian that Wave
imports. A package of its own prejudges neither.
