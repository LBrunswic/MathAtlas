# *Causality without a metric*: spine, plan and state

**The story** (general introduction). Three reasons, given by the author on 2026-12-30: (S) separate the causal arguments from the geometric
ones; (B) theorems which are not brittle: conformal and projective spacetimes, particles, low regularity, non-linear waves; (L) constructions: from pieces
(gluing, fibred coproducts, quotients), which need properties that can be localised, and by adding points (branched coverings, BTZ-extensions, boundaries and completions).

**The hierarchy.** The *spine* of each chapter gives its structural points: a point is there because something later collapses without it. Everything else is a tool or an example.

## The global structure (the author, 2026-12-31; DEC-385)

The author: a global structure is missing. (1) ETT in general: the causal hierarchy, and the three fundamental theorems (clock, splitting, maximal extension). The hierarchy is both
the global one (Penrose, Sánchez) and the local structure of a causality: its topologico-causal properties, and its construction by gluing, quotient, completion, cone fields,
metrics and their regularity. (2) The applications, with two views: *geometrical constructions* (quotients, simplicial complexes with facet correspondence, coverings) and *differential
constructions* (Banach-valued ODE first; hyperbolic PDE, whose causality is what an initial condition determines; PDE on metrics, where the causality of the metric and that of the equation may differ).

The author on the proposal: « The plan fits. One thing is that examples of structure should be introduced in a timely manner. General theory is better raw than mixed with definition of GX manifolds.
Minkowski or static (Hilbert space times R) can be defined fairly cheaply and give rise to many examples. The particle will have to wait for the Geometrical theory. » On « complicated points, easy restart »: « Exactly ».
On LeFloch: his paper with Ma on f(R) gravity is the one.

## One relation (the author, 2027-01-01; DEC-387, DEC-395)

A causality is the relation ≤ alone. I^± of a metric stays that of its time-like curves, as in the literature: a chronology is an additional datum, which ≤ does not determine. What ≤ gives by itself are *openings* (interiors of J^±, K^±,
and the same for ≤°, the largest causally open causality inside ≤). Four questions: (A) ≤ = ≤°? (B) the two sides of time give the same opening? (C) the chronology is the opening of ≤°? (D) K^± is the opening? Push-up is (A) and (C).
Each proof names the notion it uses, and each counter-example is the failure of a collapse: the bubble of Chruściel and Grant (A), the edge and the BTZ lines (B), the bubbles which ≤ does not see (C), the non-negative functions (D).
Audits: `audit/one-relation-{A,…,F}.json`.

### Part I. General theory (raw: `[theory]` in `lecture.toml`; done 2026-12-31)
| ch. | file | structural points |
|---|---|---|
| 1. Causalities | `01-causalities` | `def:causality`, `def:spacetime`, `thm:gluing` (sheaf). Static spacetimes just after the axioms: `def:static`, `prop:static` |
| 2. The local hierarchy | `02-local` | `def:curve`, `def:arc`, `thm:arc-local`; openings: `def:margin`, `def:causally-open`, `thm:open-local`; `def:tarentin`, `def:nontrivial`, `thm:hyp-local`; Section « Causality-induced chronological relations »: `def:chronology`, `def:pushup`, `def:openings`, `prop:openings`, `thm:core`, `def:strongly-tarentin`, `thm:collapse`, `thm:pushup-collapse` |
| 3. How a causality is made | `03-constructions` | `cor:transport`; `def:closure`, `thm:closure`; `def:conefield`, `thm:conefield-causality`, `thm:conefield-limits`; `def:metric`, `thm:lipschitz`; the table construction → local properties |
| 4. The global hierarchy | `04-global` | `def:loop`, `def:convex`; `thm:extend`, `def:complete`, `thm:escape`; `def:cauchy`, `thm:cauchy`; `def:hyperbolic`, `thm:hopf-rinow`, `thm:gh-consequences`; `def:stable`, `thm:stable`; the figure of the arrows; the four hierarchies (the author, 2027-01-02): `thm:wider`, `thm:curve-limits`, `thm:curve-space`, `prop:translations`, and the figure of Section `sec:global-hierarchy` |
| 5. Completion | `05-completion` | `def:ideal`, `thm:same-completion`. After Chapter 4 because it needs « complete » and « globally hyperbolic » |
| 6. Clocks | `06-clocks` | `def:time-function`, `def:admissible`, `thm:local-measures`, `thm:volume` |
| 7. Geroch | `07-geroch` | `def:cauchy-time`, `prop:levels`, `thm:geroch`, `cor:geroch`, `thm:cauchy-closed`, `thm:geroch-converse`, `cor:three-forms` |
| 8. The splitting | `08-splitting` | `thm:splitting`; `def:conefield-hyperbolic`, `thm:conefield-stability`, `thm:smooth-clock`, `cor:smooth-splitting`, `cor:metric` |
| 9. The maximal extension | `09-maximal` | `def:geometry`, `def:cauchy-extension`, `def:rigid`, `def:restart`, `thm:common-part`, `thm:pushout`, `thm:cbg` |
| 10. The categorical view | `09b-categories` | asked on 2027-01-02: `def:causal-map`, `thm:line`, `thm:universal`, `cor:limits`, `thm:local-universal`, `thm:curves-clocks`, `thm:germs`, `prop:etale`, `thm:terminal` |

**The global hierarchy is not a list of definitions copied from the smooth case.** Three facts.
* *It is not a line.* E₀ is globally hyperbolic and not past-distinguishing: the points of its line all have the same chronological past, the empty set (`Causal.E0.not_pastDistinguishing`). In Part I, where there is no particle, the light-like line says the same.
  So the arrow « globally hyperbolic ⟹ distinguishing » uses a local property (each point is a limit of its past, and push-up). This is why the two hierarchies have to be drawn together.
* *Stable causality has a topological form.* One cannot « open the cones » without cones. But Sorkin and Woolgar's relation is topological: the smallest closed preorder which contains ≤.
  « Stably causal » is then: this preorder is an order (for smooth metrics it is equivalent: Minguzzi, arXiv 0809.1214; for closed cone structures, arXiv 1709.06494).
* *Then a strict clock exists with no measure*: Levin's theorem (a closed preorder on a locally compact space with a countable basis has a continuous strictly increasing function). So the clock
  of this rung needs neither curves nor admissible measures, and Geroch's theorem is the next rung (a *Cauchy* clock). Levin's theorem was already in our library (`Causal.Levin.exists_utility`); `Causal.StablyCausal`
  has the rung, and: a strict clock ⟹ strongly causal, if the relation is locally closed. A strict clock ⟹ stably causal: false in general (Galileo's spacetime, whose closed hull is t ≤ t': `Causal.galileoCurve_hull_iff`, `Causal.galileoCurve_not_stablyCausal`), true under the same hypotheses (`HasTimeFunction.stablyCausal`).
  « Locally compact » is needed for the clock: `Causal.clockless_separates` is stably causal, metrizable with a countable basis, and has no strict clock (`ex:clockless`).

### Part II. Geometrical constructions
| ch. | file | state |
|---|---|---|
| 11. Manifolds modelled on a spacetime | `10-quotients` | `def:gx`, `cor:gx`, flat spacetimes, Misner's cone |
| 12. The flat models | `11-flat-models` | E_α, E₀ |
| 13. Particles | `12-particles` | the local properties, Geroch, maximal extension, a smooth clock; polyhedra with a correspondence of facets (`thm:polyhedra`, by hand, read by a second reader; not in Lean) |
| 14. Adding lines | `13-adding-lines` | the regular part determines the causality, branched coverings, BTZ-extensions, three steps |

Its theme: **complicated points, easy restart.** The local structure can be bad (a point without chronological past), but a morphism is an isometry of a model: it is determined by a small open set, and
continued by hand (`prop:singular-restart`).

### Part III. Differential constructions
Its theme, the opposite one: **ordinary points, difficult restart.** The points are those of a manifold; rigidity and restart are the local uniqueness and the local existence of an equation.
| ch. | file | structural points |
|---|---|---|
| 15. Ordinary differential equations | `14-ode` | `thm:ode-maximal`: the maximal solution is an instance of Choquet-Bruhat and Geroch; `thm:ode-events`: the events form a globally hyperbolic spacetime; `thm:ode-domain`: the domain of the flow is the domain of dependence, and a product. In Lean (`Causal.Ode.*`) |
| 16. What an initial condition determines | `15-determination` | `def:equation`, `def:dependence`, `def:determined`, `thm:determination`: determined near each event ⟹ determined on D⁺(S); only curves are needed. In Lean (`Causal.Determination`). `thm:linear-waves` is proved in 16, and in Lean for a metric of class C¹ (`Lorentz.Dominating.LinearWave`) |
| 17. Dominating causalities | `16-dominating` | `def:dominating`: the solution is determined by the past and by the future (DEC-386); `thm:bridge` and `thm:bridge-converse`: unique across the hypersurfaces of a cone field ⟺ its causality dominates; `thm:energy`: the energy current is in the cones; `thm:slab`: a bound on the speed ⟹ a static dominating causality, and each slice is a Cauchy surface. In Lean (`Causal.Dominating`, `Causal.Cone.DominatingBridge`, `Causal.DominatingSlab`, and in lean-lorentz `Lorentz.Dominating` for `thm:energy` and what follows from it, 2026-12-31) |
| 18. Non-linear waves | `17-waves` | Eperon, Reall, Sbierski |
| 19. Equations on metrics | `18-two-causalities` | `thm:two`: what passes from a faster causality to a slower one. Cases: vacuum, f(R) (LeFloch, Ma: conformal metrics, one causality), fluids, Lovelock and Horndeski, extensions of low regularity |

« The causality of the equation is the slowest one which controls it » was proposed and given up: there may be no slowest one (du = 0, `ex:no-slowest`). Instead: the causalities which dominate the equation (`def:dominating`), and a faster causality determines less (`prop:faster`).

### What could come next
(a) `thm:polyhedra` in Lean; (b) a maximal extension for a theory whose causality is not that of the light cones; (c) the ladder (`programme/ladder.toml`): the node « stably causal » and its arrows are written; its separations are in `Causal.Model.StablyCausal`.

## Questions to the author, by chapter
1: none left. 2: 200, 201. 3: 180, 136, 198. 4: 201. 6: 199, 205, 201. 7: 202 (the mark only), 209. 8: 225. 9: 207, 219. 11: 199 (two rows). 12: 210, 217. 13: 218. Waves: 161, 188, 194.

## State
The chapter numbers in this table and in `audit/` are those of before 2026-12-31: 1 causalities, 2 curves, 3 clocks, 4 Geroch, 5 maximal, 6 cone fields, 7 models, 8 particles, 9 adding points, 10 waves.
| ch. (first numbers) | text | audit |
|---|---|---|
| intro, 1 | rewritten 2026-12-30 on the author's comments (structure first, Minkowski space an example) | `audit/01-v2.json`: 28 corrections (6 major, all in the introduction or on what Lean has) and 20 cuts, applied. The four assertions of `cor:transport` are proved (`Causal.Transport`, 3c76d0d8) |
| 2 | written 2026-12-30, in the notes | `audit/02.json`: 20 corrections (2 major) and 10 cuts, applied; `thm:hyp-local` added, with its Lean |
| 3, 4 | written 2026-12-30, in the notes | `audit/03.json`, `audit/04.json`: 20 corrections (one false sentence in each) and 7 cuts, applied. The example of a spacetime which does not split: T-abs-no-splitting |
| 5 | written 2026-12-30, in the notes | `audit/05.json`: 18 edits to Chapter 5, 2 to Chapter 2 (`thm:extend` (2); its Lean: T-abs-extend-one-end), applied |
| 8 | written 2026-12-30, in the notes | `audit/08.json`: 20 corrections (5 major, all in the prose or on a missing step) and 6 cuts, applied |
| 6 | written 2026-12-30, in the notes | `audit/06.json`: 30 corrections (one false step in a proof, attributions to Fathi-Siconolfi and Chruściel-Grant) and 11 cuts, applied |
| 7 | written 2026-12-30, in the notes | `audit/07.json`: 23 edits and 6 cuts (no false statement; one missing step in a proof), applied |
| 9 | written 2026-12-30, in the notes | `audit/09.json`: 14 corrections (3 major, in the prose) and 3 cuts, applied. Then revised with the ideal points (T-abs-ideal-points): `audit/09d.json`: 2 sentences which said too much and 10 small corrections, applied |
| 10 | written 2026-12-30, in the notes | `audit/10.json`: 13 corrections (2 major, in the prose) and 3 cuts, applied |
| after 2026-12-31 | three parts; Chapters 2 to 5 recomposed; 14, 15, 17 and the polyhedra new | `audit/parts.json`: 56 edits (15 major findings), applied; `audit/polyhedra.json`: 20 edits (4 major), applied; the Lean of 14, 15, 17: three audits, minor, in `lean-causal/campaign/T-abs-determination`, `T-loc-ode-events`, `T-loc-ode-maximal` |
| all | one reading of the whole (`audit/whole.json`): 37 corrections applied. Its structure proposals 1 to 10 are carried out (`audit/structure-report.json`); read again by another reader (`audit/structure.json`: 10 small corrections, applied) | |
