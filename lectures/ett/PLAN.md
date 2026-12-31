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

### Part I. General theory (raw: `[theory]` in `lecture.toml`; done 2026-12-31)
| ch. | file | structural points |
|---|---|---|
| 1. Causalities | `01-causalities` | `def:causality`, `def:spacetime`, `thm:gluing` (sheaf). Static spacetimes just after the axioms: `def:static`, `prop:static` |
| 2. The local hierarchy | `02-local` | `def:curve`, `def:arc`, `thm:arc-local`; `def:pushup`, `thm:local`; `def:tarentin`, `def:nontrivial`, `thm:hyp-local`; `def:strongly-tarentin`, `prop:local-arrows` |
| 3. How a causality is made | `03-constructions` | `cor:transport`; `def:closure`, `thm:closure`; `def:conefield`, `thm:conefield-causality`, `thm:conefield-limits`; `def:metric`, `thm:lipschitz`; the table construction → local properties |
| 4. The global hierarchy | `04-global` | `def:loop`, `def:convex`; `thm:extend`, `def:complete`, `thm:escape`; `def:cauchy`, `thm:cauchy`; `def:hyperbolic`, `thm:hopf-rinow`, `thm:gh-consequences`; `def:stable`, `thm:stable`; the figure of the arrows |
| 5. Completion | `05-completion` | `def:ideal`, `thm:same-completion`. After Chapter 4 because it needs « complete » and « globally hyperbolic » |
| 6. Clocks | `06-clocks` | `def:time-function`, `def:reach`, `def:admissible`, `thm:local-measures`, `thm:volume` |
| 7. Geroch | `07-geroch` | `def:cauchy-time`, `prop:levels`, `thm:geroch`, `cor:geroch`, `thm:cauchy-closed`, `thm:geroch-converse`, `cor:three-forms` |
| 8. The splitting | `08-splitting` | `thm:splitting`; `def:conefield-hyperbolic`, `thm:conefield-stability`, `thm:smooth-clock`, `cor:smooth-splitting`, `cor:metric` |
| 9. The maximal extension | `09-maximal` | `def:geometry`, `def:cauchy-extension`, `def:rigid`, `def:restart`, `thm:common-part`, `thm:pushout`, `thm:cbg` |

**The global hierarchy is not a list of definitions copied from the smooth case.** Three facts.
* *It is not a line.* E₀ is globally hyperbolic and not past-distinguishing: the points of its line all have the same chronological past, the empty set (`Causal.E0.not_pastDistinguishing`). In Part I, where there is no particle, the light-like line says the same.
  So the arrow « globally hyperbolic ⟹ distinguishing » uses a local property (each point is a limit of its past, and push-up). This is why the two hierarchies have to be drawn together.
* *Stable causality has a topological form.* One cannot « open the cones » without cones. But Sorkin and Woolgar's relation is topological: the smallest closed preorder which contains ≤.
  « Stably causal » is then: this preorder is an order (for smooth metrics it is equivalent: Minguzzi, arXiv 0809.1214; for closed cone structures, arXiv 1709.06494).
* *Then a strict clock exists with no measure*: Levin's theorem (a closed preorder on a locally compact space with a countable basis has a continuous strictly increasing function). So the clock
  of this rung needs neither curves nor admissible measures, and Geroch's theorem is the next rung (a *Cauchy* clock). Levin's theorem was already in our library (`Causal.Levin.exists_utility`); `Causal.StablyCausal`
  has the rung, and: a strict clock ⟹ strongly causal, if the relation is locally closed. Open: a strict clock ⟹ stably causal.

### Part II. Geometrical constructions
| ch. | file | state |
|---|---|---|
| 10. Manifolds modelled on a spacetime | `10-quotients` | `def:gx`, `cor:gx`, flat spacetimes, Misner's cone. To write: polyhedra with a correspondence of facets: when the result is a spacetime, and which local structure appears along the edges (the holonomy around an edge gives the type of the particle) |
| 11. The flat models | `11-flat-models` | E_α, E₀ |
| 12. Particles | `12-particles` | the local properties, Geroch, maximal extension, a smooth clock |
| 13. Adding lines | `13-adding-lines` | the regular part determines the causality, branched coverings, BTZ-extensions, three steps |

Its theme: **complicated points, easy restart.** The local structure can be bad (a point without chronological past), but a morphism is an isometry of a model: it is determined by a small open set, and
continued by hand (`prop:singular-restart`).

### Part III. Differential constructions
Its theme, the opposite one: **ordinary points, difficult restart.** The points are those of a manifold; rigidity and restart are the local uniqueness and the local existence of an equation.

**12. Ordinary differential equations in a Banach space.** [new] x' = f(t,x), x in a Banach space E, f continuous and locally Lipschitz in x. Two causalities, each of which shows one half of the course.
* *On the line of time.* M = ℝ, the time-like line; a solution on U is a map U → E; S = {0}. This is a causal equation in the sense of `def:solutions`. The developments are the solutions on the intervals which
  contain 0. Local uniqueness and restart are the theorem of Cauchy and Lipschitz. Two such intervals have a connected intersection, so `thm:wave-max` gives *the maximal solution*. It is the maximal extension
  theorem in dimension 1, and the reader sees each hypothesis at work before any PDE.
* *On the space of events ℝ × E.* (t,x) ≤_U (t',x') if t ≤ t' and the solution through (t,x) goes to (t',x') in U; ≪ is empty. This is a causality; its inextensible curves are the maximal solutions. It is complete, and globally
  hyperbolic, for every f. {t = 0} is a Cauchy surface of the open set of the events whose solution is defined at time 0, which is the domain of the flow: *the domain which the initial condition determines*, in its simplest case. The flow,
  with its time changed, gives the splitting. What fails: it is not tarentin (E ≠ 0), and ≤ need not be closed when solutions blow up. If E has infinite dimension, the space is not locally compact: this is a reason to have put *complete* first.
* If the norm of f is at most L, this causality is slower than the static one of ℝ × E with speed L (Ch. 8): the first example of two causalities on one space.
Mathlib has the theorem of Picard and Lindelöf and Grönwall's lemma in Banach spaces.

**13. The causality of a hyperbolic equation.** [new] The author's definition: what the data on S determine is the set of the points p such that every past curve from p meets S. To be made formal in both directions:
* *from a causality to a domain*: D(S) (`Causal.Causality.dependenceDomain`, in Lean, two-sided; D⁺(S) to be added);
* *from an equation to a causality*: a causality 𝒞 on M **controls** the equation if, for every open set U, every S ⊂ U, and all solutions u, v on U which are equal near S, u = v on D_{𝒞,U}(S). A faster causality has smaller domains (`dependenceDomainOn_subset_of_nested`,
  if inextensible curves are nested), so it controls too. *The* causality of the equation is the slowest one which controls it. Whether there is a slowest one, for a given class of equations, is a theorem to prove or to quote, not a definition.
* For which equations is it known? Linear hyperbolic systems with local uniqueness at space-like surfaces: the points which no influence curve reaches from outside Ω ⊂ {t = 0} form a domain of determinacy (Joly, Métivier, Rauch, Séminaire Goulaouic-Schwartz
  2004-2005, exposé 5; « nearly optimal », in their words). Influence curves are curves tangent to a field of closed convex cones: so this is the causality of a *cone field* (Ch. 2). For second order equations: the light cones; see also Le Rousseau and Rauch, arXiv 2602.03715.
* The causality may be given in advance (linear), or depend on the solution (`def:solutions`, now Ch. 10).

**14. Non-linear waves.** [have] Ch. 10: developments, slower and faster, the largest development (Eperon, Reall, Sbierski).

**15. Equations on metrics: two causalities on one spacetime.** [new] A solution g gives the causality 𝒞_g of its light cones, and the equation, at this solution, its own, 𝒞_eq.
| case | 𝒞_g and 𝒞_eq |
|---|---|
| Einstein in vacuum | the same (Choquet-Bruhat, Geroch; Sbierski without Zorn; `Lorentz.vacuum_exists_isUniversal`) |
| f(R) gravity (LeFloch, Ma, arXiv 1412.8151: one maximal development) | the same: the second metric is conformal to g |
| matter with its own cones (fluids: sound; non-linear electrodynamics) | the cones of matter differ from the light cones |
| Lovelock, Horndeski, effective theories (Reall, PRD 103 (2021)) | different, and no nesting with the cones of g is claimed there; the causal cone is the dual of a convex cone, and may be a convex hull of several sheets |
| coordinates chosen by an equation (Kovács, Reall, arXiv 2003.08398) | auxiliary cones, which carry no physical signal |
What the theory says, once the two are separated:
* the maximal development is for 𝒞_eq: « Cauchy surface », « globally hyperbolic », restart are those of the equation. `thm:cbg` applies with 𝒞_eq as the causality, and g is one more structure carried by the morphisms;
* what passes from one to the other is the nesting: global hyperbolicity and Cauchy surfaces go to the slower one, if inextensible curves are nested and its intervals are closed (`Causal.NestedCausalities`). So if 𝒞_eq is slower than 𝒞_g, a maximal
  development may fail to be globally hyperbolic for its own metric.
* Sbierski on extensions which are only continuous or Lipschitz: the causality of the metric continues where the equation no longer has a meaning.

### Order of work
(a) move, with the introduction rewritten for three parts: done; (b) Ch. 12, which is short and can be proved in Lean; (c) Ch. 4, with Levin's theorem; (d) Ch. 13 and 15; (e) Ch. 9.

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
| all | one reading of the whole (`audit/whole.json`): 37 corrections applied. Its structure proposals 1 to 10 are carried out (`audit/structure-report.json`); read again by another reader (`audit/structure.json`: 10 small corrections, applied) | |
