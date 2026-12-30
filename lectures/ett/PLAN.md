# *Causality without a metric*: spine, plan and state

**The story** (general introduction). Three reasons, given by the author on 2026-12-30: (S) separate the causal arguments from the geometric
ones; (B) theorems which are not brittle: conformal and projective spacetimes, particles, low regularity, non-linear waves; (L) constructions: from pieces
(gluing, fibred coproducts, quotients), which need properties that can be localised, and by adding points (branched coverings, BTZ-extensions, boundaries and completions).

**The hierarchy.** What follows is the *spine*: the structural points of each chapter, in order, with the label they have in the text. Writing
starts from it. A point is there because something later collapses without it (last column). Everything else is a tool or an example.

## Part I. The theory: no metric, no model

### 1. Causalities (L) — `01-causalities.tex`, written
| label | point | used by |
|---|---|---|
| `def:causality`, `def:spacetime` | two relations on each open set, four axioms | everything |
| `def:future`, `def:induced`, `def:isomorphism` | futures and pasts; induced and opposite causalities; isomorphisms and local isomorphisms | everything |
| `thm:gluing`, `cor:transport` | the causalities on the open sets of M form a sheaf (the author, 2026-12-30: the intent of the thesis; `prop:cosheaf`: one causality is a cosheaf); they pass to coverings, quotients, (G,X)-manifolds, amalgams | 5, 6, 7 |
| `def:pushup`, `thm:local` | the two relations together; it is local | 3, 5, 8 |
Causal plainness is a tool (it is how push-up is recognised): no main theorem uses it in Lean. The author is asked to agree.

### 2. Curves and completeness (S) — rewritten on DEC-376 (completeness in place of compact intervals)
| label | point | used by |
|---|---|---|
| `def:curve`, `def:arc` | a causal curve is a continuous map which is locally increasing; *arc-connected*: the relations are given by curves | 3, 4 |
| `thm:arc-local` | arc-connectedness is local, by gluing | 9, 6 |
| `def:complete` | every bounded monotone sequence converges; it excludes time loops | 4, 8 |
| `def:tarentin` | each point is inside small intervals (local) | 3, 4 |
| `def:nontrivial` | each event has another one before it and another one after it: *without end point* (a hypothesis of Geroch) | 3, 4 |
| `thm:hyp-local` | tarentin and without end point are local | 6, 7 |
| `def:inextensible`, `thm:extend` | inextensible curves; every curve extends to one (points closed, countable basis) | 4 |
| `thm:escape` | with arcs, without end point, ≤ closed on small open sets: complete ⟺ no inextensible curve is bounded, end by end | 4 |
| `def:cauchy` | *Cauchy surface*: met exactly once by each inextensible causal curve | 4, 5 |
| `thm:cauchy` | with arcs it is acausal; without time loop it cuts M into past and future | 4, 5 |
| `def:hyperbolic` | no time loop; intervals compact: *globally hyperbolic* | 4 to 10 |
| `thm:hopf-rinow` | globally hyperbolic ⟹ complete; the converse if M is locally compact, with ≤ closed or local hypotheses (`Causal.Complete.*`) | 4, 7 |
| `thm:gh-consequences` | globally hyperbolic and tarentin: the relation is closed, J⁺(K) ∩ J⁻(K') is compact, small causally convex neighbourhoods exist | 4, 5, 9 |
Tools: `lem:minimal` (going down), `cor:escape` (no inextensible curve stays in a compact set).
Examples: ℝ × X (complete and not compact); Minkowski space without the light; Galileo; the half-plane; the loop fan; Misner's cone.

### 3. Clocks (S)
| label | point | used by |
|---|---|---|
| `def:time-function` | continuous, open, increasing along ≤, strictly along ≪; *strict* if strictly along ≤ | 4, 9 |
| `def:reach` | K⁻(x), what is reached continuously from the past; it is I⁻(x) where x is a limit of its chronological past and push-up holds | 4, 5, 7 |
| `def:admissible` | a finite measure for which boundaries of pasts are negligible, and J⁻(q) without J⁻(p) has positive measure when p < q: *one-sided* | 4 |
| `thm:local-measures` | such a measure can be made from local ones (countable basis): without it nobody can check the hypothesis of Geroch; the best example of localisation (`Causal.Causality.exists_admissiblePast_of_local`) | 4, 9, 7 |
| `thm:volume` | if ≤ is closed the volume of the past is continuous, and strictly increasing along ≤ | 4 |
Examples: why one side at a time (a line without chronological past); the light-like line.

### 4. The theorem of Geroch (S, B)
| label | point | used by |
|---|---|---|
| `def:cauchy-time` | a time function from −∞ to +∞ along each inextensible curve | 9, 7 |
| `prop:levels` | every level of a strict Cauchy time function is a Cauchy surface | next, 9 |
| `thm:geroch` | complete ⟺ a strict Cauchy time function (`Causal.GerochComplete`); its levels are Cauchy surfaces | next |
| `cor:geroch` | the usual theorem: globally hyperbolic in place of complete | 5, 9, 7 |
| `thm:cauchy-closed` | S, J⁺(S), J⁻(S) are closed: tarentin, arcs, no time loop are enough (`Causal.GerochClosedOnly`) | next, 5, 7 |
| `thm:geroch-converse` | a Cauchy surface ⟹ globally hyperbolic, if ≤ is closed on small open sets | next, 7 (`Causal.CauchyClosedOrder`) |
| `cor:three-forms` | globally hyperbolic ⟺ a strict Cauchy time function ⟺ no time loop and a Cauchy surface: the theorem of the paper | a goal of the course |
| `thm:splitting` | a flow along causal curves and a Cauchy surface S: M ≃ S × ℝ | 9, 7 |

### 5. Maximal Cauchy extensions (S, L)
| label | point | used by |
|---|---|---|
| `def:geometry` | which spacetimes and which maps are allowed: without it « every other extension » has no meaning | 7 |
| `def:cauchy-extension` | Cauchy extensions of M₀; *maximal*: every other one embeds in it, in one way | 7, 8 |
| `def:rigid`, `def:restart` | the two local properties: isomorphisms are determined by an open set; an extension continues at a corresponding boundary point | 7 |
| `def:common-part` | an open set of one extension with a Cauchy surface, embedded in the other | next |
| `thm:common-part` | two extensions have a greatest common part (rigidity is used here first) | next |
| `def:corresponding` | corresponding boundary points: limits of the same sequence of the common part; they are the failure of Hausdorff, and the restart is stated with them | next |
| `thm:pushout` | the amalgam along the greatest common part is Hausdorff: there are no corresponding points | next |
| `thm:cbg` | there is one maximal Cauchy extension: the limit of all; the extensions form a set, and the limit has a countable basis | 7, 8 |

## Part II. Where the theory is used

Order since 2026-12-30 (`audit/structure-report.json`): concrete spacetimes first. The files and the audits keep their first numbers: `07-flat-models` is Chapter 6,
`08-particles` 7, `09-adding-points` 8, `06-cone-fields` 9.

### 6. The flat models (L)
`def:static` (R × X: one proof for Minkowski space and the cones), `def:cones` (E_α), `def:btz` (E₀), `thm:models` (what each satisfies: table), `prop:btz-past` (a point of the line of E₀ has no chronological past), `prop:isometries` (near a point of its line a model has only rotations and translations: the angle, and the kind of particle, can be read locally).

### 7. Flat spacetimes with particles (L, B)
`def:singular`, `prop:singular-type` (the type of a particle, the causality, the smooth structure along the lines), `thm:singular-local` (the local properties of Part I hold), `thm:singular-geroch` (complete, on each side of time, globally hyperbolic, a clock: equivalent), `prop:singular-restart` (rigidity and restart), `thm:singular-cbg`, `thm:singular-smooth`; the example with two kinds of lines.

### 8. Adding points: branched coverings, boundaries, BTZ extensions (L, S)
The author, 2026-12-30: branched coverings of (G,X)-manifolds, the BTZ-extension, the Penrose boundary, completions (of Dedekind's kind; the boundaries of Sánchez
for semi-metrics) are constructions too. They add points, and the question is what the relations are there. Two answers, two structural points.
| label | point | Lean |
|---|---|---|
| `def:closure`, `thm:closure` | *by continuity*: near a closed set S, ≤ is the limit of ≤ outside S; then ≤ is determined by what is outside S; ≪ too, if both causalities are given by curves, have push-up, and each point is a limit of its future (the author's criterion, DEC-341) | `Causal.SingularClosure*` |
| `thm:particles-closure` | flat spacetimes with particles are continuous along their singular lines: their causality is determined by the regular part | `Causal.SingularClosure*` |
| `thm:branched` | the causality of a branched covering: the one of its (G,X_A)-structure, and it is given by the criterion | for flat spacetimes with particles: `SingularClosure.Manifolds`, `BranchedMorphisms`; for a general model (G,X), open |
| `def:ideal` | *by its future*: a new point is an open set of M, its chronological future (Geroch, Kronheimer, Penrose) | what `thm:btz-max` needs is there (`SingularBTZExists`, `fut_injective`); ideal points in general: T-abs-ideal-points |
| `thm:btz-points` | in a BTZ-extension, what is after an old point is old, and x ≤ y if and only if the future of y is contained in that of x | `SingularCBG.BTZExtension.fut_subset_iff` |
| `thm:same-completion` | a spacetime and a dense part with the same ≪ have the same indecomposable futures: the points were already there | `Causal.IdealPoints*` |
| `def:btz-extension`, `thm:btz-max` | the maximal BTZ-extension is a completion of this kind, and has no arbitrary choice | `SingularBTZExists` |
| `thm:three-steps` | Cauchy, then BTZ, then Cauchy | `SingularComponents` |
Examples: the Penrose boundary of Minkowski space (`Causal.Flat.Penrose`); order completions: compact intervals and Dedekind completeness of maximal
chains (`Causal.ChainsOrder`), after Minguzzi 2608.03476 for smooth spacetimes. Not in Lean, by hand: the completion of a globally hyperbolic
spacetime (`thm:completion`), which ideal points are BTZ-points (`prop:btz-ideal`), the inversion which exchanges a BTZ line and Penrose's boundary (`ex:inversion`).

### 9. Cone fields and continuous metrics (B)
`def:conefield`, `thm:conefield-causality` (curves of a closed cone field and of an open one inside it: a causality), `thm:conefield-limits` (limits of causal curves), `def:conefield-hyperbolic`, `thm:conefield-stability` (hyperbolicity is stable under a small opening of the cones),
`thm:smooth-clock` (a smooth clock, after Fathi-Siconolfi and Bernard-Suhr), `cor:smooth-splitting`, `def:metric`, `cor:metric` (the three for continuous metrics), `thm:lipschitz` (a locally Lipschitz metric is causally plain, hence has push-up: without it Chapter 5 applies to no metric; `Lorentz.TimeOrientation.causality_pushUp`); the bubble of Chapter 1, with its proof (reserve: `parts/`).

### 10. Non-linear waves: a causality for each solution (B)
`def:nested` (a causality contained in another one), `thm:agree` (two developments whose common domain is connected agree on it, if solutions are locally unique: the same argument as the restart of
Chapter 5), `thm:connected` (it is connected if every solution is faster than a fixed causality, or if all are slower than one for which the first domain is hyperbolic), `thm:wave-max` (then there is a largest development). « Slower » alone is not enough: this is the point of the paper. After Eperon, Reall and Sbierski.

## Questions to the author, by chapter
1: none left. 2: 200, 201, 136, 198. 3: 199, 205. 4: 202 (the mark only), 209. 5: 207, 219. 6: 199 (two rows). 7: 210. 8: 218. 9: 180, 217. 10: 161, 188, 194. 4 also: 225.

## State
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
