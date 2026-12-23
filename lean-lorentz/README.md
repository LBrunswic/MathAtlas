# lean-lorentz — Lorentzian manifolds on mathlib's manifolds

Layer 3 of the ETT programme (DEC-147, DEC-307): Lorentzian metrics of any regularity from C⁰ to
smooth (DEC-310), the causality of their curves, exponential maps, and the localisation properties
that lean-causal's abstract theorems take as hypotheses. A strict library `Lorentz` and a scaffold
library `LorentzScaffold`, Lean `v4.31.0`, mathlib `fabf563a` (the hub's pin, `hub.toml`), and
lean-causal pinned by commit in `lakefile.toml`.

    python3 ../tools/dropbox_ignore.py                   # once, BEFORE any build: .lake must never sync
    taskset -c 0-11 lake build LorentzScaffold.<Module>  # one module — the iteration loop
    make check                                           # strict build, scaffold build, import gate, sorry count, axiom sweep

Read `docs/DESIGN.md` (the representation) before stating anything, and `docs/CAMPAIGN.md` (the
protocol) before writing a file.

| module | what |
|---|---|
| `Lorentz.Metric` | `Metric`, its regularity classes, `TimeOrientation`, timelike and causal vectors |
| `Lorentz.Curves` | C¹ arcs, `TimeOrientation.precausality` with axioms (a), (b), (c) |
| `Lorentz.Minkowski` | Minkowski space `ℝ × F`, the first instance |
| `Lorentz.MetricCausality` | `TimeOrientation.causality`: `≪` is open, the precausality glues, causally arc-connected, for a continuous metric; the light cone of Minkowski space |
| `Lorentz.MetricRegularity` | locally Lipschitz does not depend on the chart on a C² manifold; C¹ implies Lipschitz; orientations with the same cones |
| `Lorentz.OdeDependence.*` | pure analysis: the maximal flow of a C^n field on a Banach space is C^n jointly in time and initial point; variational equation (namespace `ODE`, stated as mathlib would) |
| `Lorentz.ChronalNeighbours` | the ladder's `chronal_neighbours`, `has_chronal_neighbour`, `tarentin` and Z^± = M for any continuous metric; a C¹ timelike arc leaves any proper open set |
| `Lorentz.C0Curves.*` | Sbierski 1507.00601, § 2.1–2.2, for a continuous metric, with his piecewise smooth timelike curves: Definitions 2.1, 2.2, 2.10, 2.13, 2.14, Remarks 2.3, 2.11, Propositions 2.6, 2.7; `≪` of the package is his `≪` on every open set: a piecewise C¹ timelike curve can be replaced by a piecewise C^n one with the same ends |
| `Lorentz.OpenFields` | a function on an open set as a metric, with exactly its regularity; restriction to an open subset; nested cones give nested causalities; the (t, r) plane of the Schwarzschild exterior |
| `Lorentz.IsometricEmbedding` | an injective isometric map of equal finite dimension preserving the time orientation is an open embedding and a causal isomorphism onto its image; `Causal.IsSpacetimeExtension`; the inverse function theorem on manifolds |
| `Lorentz.Geodesic.*` | Christoffel map by the Koszul identity, spray in a chart, geodesics on `M` (independence of the chart, existence, uniqueness, joint regularity, homogeneity), conservation of `g(γ′, γ′)` and of the future direction; the conformal formula as a curved test |
| `Lorentz.Exp.*` | the exponential map: C^m in a chart, `fst + snd` at the zero section, normal balls uniform in the base point; on a Hausdorff `M`, a local diffeomorphism at 0, natural under C² isometric maps; short future vectors give `≪` and `≤` |
| `Lorentz.LipschitzPushUp.*` | the ladder's `push_up`, `locally_push_up`, `causally_plain`, `causally_open` for any locally Lipschitz metric on a finite-dimensional C² manifold, hence for any C¹ one (DEC-168) |
| `Lorentz.GloballyHyperbolic` | O'Neill's global hyperbolicity is ETT's, for a continuous metric; closed `≤`, time function; `causality_geometryFacts`, the fields A2 of `Causal.CBG.Geometry` that name no Cauchy surface, for a locally Lipschitz metric; the light cones of Minkowski space |
| `Lorentz.ConvexNbhd.*` | Whitehead's convex neighbourhoods (`Metric.IsConvexNormal`): exactly one geodesic inside, depending C^m on its end points |
| `Lorentz.GaussLemma.*` | the Gauss lemma on the whole domain of `exp`, which is open; normal neighbourhoods (`Metric.IsNormalNbhd`), the radial function, and `≪`, `≤` from the centre |
| `Lorentz.ConvexCausality.*` | `≪` and `≤` in a convex set read off the geodesic between two points; closed `≤`, strongly causal; arbitrarily small convex globally hyperbolic neighbourhoods |
| `Lorentz.IsometryRigid.*` | Sbierski 1309.7591 Lemma 3.1: C² isometric maps of a connected manifold that agree to first order at a point agree; `TimeOrientation.IsMorOn`, the morphisms of `Causal.CBG.Geometry`, their laws and `rigid` |
| `Lorentz.TimeSeparation.*` | the time separation τ_q(r) in a convex set: C^{m+1} on the chronological past of q (C² for a C² metric), with gradient the unit initial velocity of the geodesic from r to q; 0 on the light cone; the greatest length of the causal C¹ arcs of the set from r to q; acausal level sets |
| `Lorentz.ExtendIsometry.*` | Sbierski 1309.7591 Lemma 3.8: an isometric embedding of a common development extends smoothly to the corresponding boundary points; inextendible timelike curves and `IsTimelikeCauchyOn`; the maximal geodesic |
| `Lorentz.Hypersurface.*` | spacelike hypersurfaces: unit normal, level sets, locally acausal; Sbierski Corollary 3.2: two time-orientation-preserving isometric immersions, of two open sets with the same Cauchy surface as the spacetime, that agree on it agree on the intersection |
| `Lorentz.SecondCountable` | Geroch's theorem: a connected Hausdorff manifold of finite dimension with a C² Lorentzian metric is second countable; the field `secondCountable_of_cauchy` of `Causal.CBG.Geometry` |
| `Lorentz.StructureGlue.*` | `LorentzStructure E k n M`: an atlas, a metric and a time orientation on a bare topological space; the fields `transport`, `isMor_transport` and `glue` of `Causal.CBG.Geometry`; the pull-back of a C^n metric by a C^{n+1} map is C^n; local classes of metrics (`IsLocalClass`) pass to glued structures |
| `Lorentz.SliceLevel` | the spacelike slice at a boundary point with (3.10) (Sbierski 1309.7591, proof of Theorem 3.6; ERS 1802.03020, Theorem 4.64, Step 4): a level of the time separation in a convex set, in a globally hyperbolic spacetime with compact slabs |
| `Lorentz.SmoothCausal.*` | the facts A2 of `Causal.CBG.Geometry` in one structure, with no singular point; compact slabs under a Cauchy surface, ETT's (locally Lipschitz metric) or of the timelike curves (C²); the enlargement across a boundary point with (3.10); Sbierski 1309.7591 Prop 3.7, Lemmas 3.3, 3.9, 3.11; piecewise C¹ and piecewise smooth curves give the same `≤`, `≪` for a smooth metric; a timelike Cauchy surface that is not one of ETT |
| `Lorentz.CauchyNotions` | for an embedded spacelike hypersurface in a globally hyperbolic open set, C² metric: met once by every inextendible timelike curve iff a Cauchy surface of ETT; for any set, ETT's notion is the timelike one with local acausality |
| `Lorentz.VacuumRestart.*` | the restart at a corresponding boundary point (Sbierski 1309.7591, Theorem 3.6) for smooth metrics of a class with `LocalUniqueness`, a named hypothesis: for the Ricci-flat metrics it is Theorem 2.6, cited; for the flat ones it is proved; in dimension two it is false for the class of all smooth metrics. The fields `restart_future`, `restart_past` of `Causal.CBG.Geometry`; small developments near a point of a spacelike slice; the time reversal of a `LorentzStructure` |
| `Lorentz.VacuumGeometry.*` | `classGeometry`: the `Causal.CBG.Geometry` of a class of smooth metrics that is local, kept by isometries, passes to open subsets and has `LocalUniqueness`; so a globally hyperbolic spacetime of the class with a Cauchy surface has a maximal globally hyperbolic development, unique up to a unique isometry (Sbierski 1309.7591, Theorems 2.7 and 2.8 over a spacetime, not over data `(ḡ, k̄)`), and so do data given by a first jet on a hypersurface; with no hypothesis on the class for the flat metrics; a geodesically complete development is the maximal one; the half-space `{t < a}`, `a > 0`, whose maximal flat development is Minkowski space |
| `Lorentz.SecondFundamentalForm.*` | the second fundamental form `k(v, w) = g(∇_v N, w)` of a spacelike hypersurface, `N` the future unit normal, in any charts; symmetric, smooth, kept by isometries that preserve the time orientation; Gaussian normal coordinates near the whole hypersurface; the same `(ḡ, k̄)` iff the same first jet of the metric up to a diffeomorphism, so `LocalUniqueness` is equivalent to its form on `(ḡ, k̄)`; the hyperboloid, `k = ḡ`, and the slices of `e^{2f} (-dt² + dx²)` |
| `Lorentz.Ricci.*` | the Riemann and Ricci tensors of a C² metric on a C³ manifold, from the Christoffel map of a chart: independent of the chart, natural under C² isometric maps, with their symmetries (conventions of Misner–Thorne–Wheeler); the class `IsRicciFlat`, local, kept by isometries, passing to open subsets; Ricci tensors of `e^{x²} (-dt² + dx²)` and of Kasner's metrics, one of them Ricci-flat and not flat; `Lorentz.VacuumGeometry.*` for `Ric = 0`, where local uniqueness (Choquet-Bruhat, cited) is the only hypothesis left on the class |
| `Lorentz.InitialData` | initial data `(ḡ, k̄)` on a manifold (the constraint equations are in `Lorentz.Constraints.*`), their globally hyperbolic developments and extensions (Sbierski 1309.7591, Defs 2.1, 2.2); Theorem 2.7, and Theorem 2.8 for data that have a development, for `Ric = 0`; the hypothesis is the uniqueness half of Theorem 2.6 (Choquet-Bruhat), cited, as printed, and equivalent to `LocalUniqueness`; Minkowski space for the flat data |
| `Lorentz.CommonDevelopments` | the maximal common globally hyperbolic development of two developments of the same data `(ḡ, k̄)`, and its absence of corresponding boundary points (Sbierski 1309.7591, Theorems 3.4, 3.6, 3.13), for `Ric = 0`, under the uniqueness half of Theorem 2.6, cited |
| `Lorentz.Constraints.*` | the vacuum constraint equations of initial data `(ḡ, k̄)`: scalar curvature, trace, norm, divergence, in any chart; the contracted equations of Gauss and Codazzi for any smooth metric, so the data of a vacuum development satisfy the constraints; Sbierski 1309.7591, Theorem 2.6 as printed, a cited proposition (`VacuumLocalTheory`), and Theorems 2.7 and 2.8 as printed from it; the hyperboloid, `R̄ = -d(d-1)`, and data that fail each equation |
| `Lorentz.QuasilinearNesting` | the metric `g(u, du)` of a quasilinear wave equation: in the subluminal case its causal curves are causal for Minkowski's metric, and it is causal; the slope-δ cone of (4.87) inside its cones; ERS Lemma 4.86 as printed, and Lemma 4.72 for an m-acausal `S` |
| `Lorentz.TimelikeLines.*` | the causality of the integral curves of a vector field; for a timelike field ((4.62) of ERS 1802.03020) its inextensible curves are inextensible causal curves of `g(u, du)`, up to the time orientation; ERS Lemma 4.70 as printed; inextensible nesting from curve nesting for a causal C² metric with a C¹ causal field |
| `Lorentz.NullGeodesic.*` | null geodesics of a C² metric: a causal curve of ETT without `≪` between its ends is constant or, up to its parameter, a null geodesic (O'Neill 10.46, number from memory); a corner between two causal geodesics gives `≪`; causal curves in an achronal set, and their transfer to a second metric that agrees with the first on one side only (for ERS 1802.03020, Theorem 4.64, Step 2) |
| `Lorentz.AmbientReading.*` | the properties of an open `W ⊆ M`, read in `M` or on the space `W`: equivalences for any causality (`Causal` namespace, to move to lean-causal), then for a metric given on `W` only: causally arc-connected and tarentin on `W`, absolutely minimal, compact slabs under a Cauchy surface; the theorems 4.64–4.82 of ERS 1802.03020 for `g(u, du)`, with the hypotheses that remain |
| `Lorentz.QuasilinearInextensible` | an inextensible causal curve of a subluminal `g(u, du)` (`g` C², `u` C³) is inextensible for Minkowski: the `hinext` of ERS Theorems 4.79 and 4.80 |
| `Lorentz.QuasilinearFrontier.*` | ERS 1802.03020, Theorem 4.64, Step 2: the frontier of a common development below a point of `U₁ ∩ U₂` stays in `U₂` (`Causal.Causality.FrontierStaysIn`), for two causalities, for two metrics that agree on `V`, and for `g(u, du)`, also in a component of `U₁ ∩ U₂`; Theorem 4.64, Remark 4.67, Corollaries 4.68, 4.69, 4.71, 4.73 and the agreement in Theorem 4.75 with two named hypotheses left, local uniqueness and the restart |
| `Lorentz.QuasilinearEquation.*` | the quasilinear wave equation (4.61) of ERS 1802.03020, `IsSolution`; initial data on a hypersurface, `WaveData`, and their globally hyperbolic developments, `WaveData.IsGHD`; solutions that agree have the same causality; one causality for all functions, `waveCausality`, for a subluminal equation; ERS Theorems 4.79 and 4.80 in the paper's notions, with five named hypotheses; local uniqueness across a spacelike hypersurface, `UniqueNear`, `SmoothUniqueNear`, propositions |

## Conventions

- **Strict and scaffold.** `Lorentz/` is `warningAsError`: no `sorry`, no warning.
  `scaffold/LorentzScaffold/` allows tagged `sorry -- SORRY(<label>): <obstruction>`; graduation into
  `Lorentz/` is a file move, by the master session only.
- **Weakest regularity.** State a theorem for a continuous metric unless its proof uses more.
- **Ladder properties by name.** A localisation property is an instance of lean-causal's definition
  (`Causal.Causality.PushUp`, …), never a restatement.
- **Names.** Namespace `Lorentz`. lean-causal has a namespace `Causal.Lorentz`: do not `open Causal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml` and `lake-manifest.json`.
