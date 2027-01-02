# *Spacetimes with particles*: story, plan and state

The author, 2027-01-02: « We need to proceed the same way as for topological spacetime: write lecture notes developing the theory built ».
The theory built is that of gx, btz and bbs. The course rests on the first one (`lectures/ett`) for causality, quotes it (`\Iref{label}`), and does not repeat it.
Style: `lectures/STYLE.md`. Material: `audit/dossier-{1,2,3,4}-*.md` (what is structural, shortest proofs, examples, what is wrong or missing, with the Lean names).

## The story (proposed; the author has not answered on it yet)
Three questions: what can a singular line be; what can come out of a collision; how many spacetimes have given singular lines.
Three ideas: (R) the singular set is what resists, never a datum; (T) one turns around it: around a line one sees a circle, around a collision a surface, around the whole a group; (O) order, connectedness and compactness replace estimates.

## The structure
### Part I. Singular geometric structures (raw: `[theory]` in `lecture.toml`: no spacetime, no particle)
| ch. | file | structural points | material |
|---|---|---|---|
| 1. Singular manifolds | `01-singular` | `def:portly`, `thm:maximal`, `def:singular`, `prop:cylinder`, `thm:rigidity`, `thm:pullback`, `thm:quotient`, `def:type`, `thm:glue` | dossier 1, P1 to P5 |
| 2. Coverings which branch | | spreads and their completion, what makes a branched covering (paths), the universal one; Galois theory may be left out | dossier 1, P6 to P9 |
| 3. Developing maps | | developing map and holonomy of a singular manifold; tame is local; wild: the sphere, the cusp | dossier 1, P10 |

### Part II. Around a point
| ch. | structural points | material |
|---|---|---|
| 4. What can a singular line be? | the model of curvature κ, one sphere of directions; a circle is an interval of a line modulo one increasing homeomorphism; the model of a line; one link along a line; the list; its future; the sign | dossier 2, S1 to S8 |
| 5. Making spacetimes with lines | two theorems: adjoining lines, sectors; the table of the constructions; the black holes without rotation | dossier 2, S9, S10 and § 8 |
| 6. The sphere of a collision | singular HS-surfaces and their suspension; the future of a collision; closed causal curves; causal and attracting; doubles of triangles, and the number Δ | dossier 3, S1 to S4, T7 |
| 7. What can come out? | regions and circles of light; two ends; the full turn; the four cases; black holes | dossier 3, S5 to S10 |

### Part III. The whole spacetime
| ch. | structural points | material |
|---|---|---|
| 8. Surfaces and spears | three global adjectives; spears; a disc or a cusp | dossier 4, P1 to P3 |
| 9. Maximality | a compact initial surface leaves no room; the regular part determines the spacetime; completing destroys nothing | dossier 4, P4 to P6 |
| 10. From a spacetime to a group | uniformization; markings, admissible representations; the holonomy is injective | dossier 4, P7, P8 |
| 11. From a group to a spacetime | horoballs, counting triangles, the surface κx + f(x), filling; the main theorem | dossier 4, P9 |
| 12. Particles in anti-de Sitter space | clock, one maximal extension; two when collisions are allowed; surgery | dossier 4, P10 |

## Choices made, which the author can change
* One course for the three papers. Benzécri is not in it. The 3+1 notes enter where their results are in the strict library, and are said to be theirs.
* A singular manifold is the one of gx (maximal atlas). In bbs the singular set is declared. The comparison is `cor:datum` (Chapter 1) and, for the spacetimes of bbs, GX/BBS/SingularCompare.lean: the declared set is skeletal, and the singular points are the declared points which are not removable.
* « Positive » is attracting (DEC-388). The word « BTZ line » is kept for the light-like line of btz; the space-like lines of bbs § 7.3 get another name.
* The black hole theorem is stated in place of `bbsprop:hyphyp`: it is stronger, with the same proof.

## Lean still missing for the course
| what | where it is needed | state |
|---|---|---|
| the two notions of singular manifold compared | every chapter which quotes bbs | proved: `GX.existsUnique_maximalAEAtlas_of_isSkeletal`, `GX.IsSingularKSpacetime.existsUnique_singularGXStructure`, `GX.IsSingularKSpacetime.isIso_iff` |
| the flat cones are the flat models | Chapter 4, and the bridge to the first course | T-gx-flat-cones, proved: GX.FlatCones.massive_cone, GX.FlatCones.btz_cone; for the types GX.FlatCones.hasType_iff_hasLineClass, GX.FlatCones.hasType_zero_iff_hasLineType. Not proved: that the causal relations agree |
| adjoining lines with any link (Theorem 1 of dossier 2 § 8); sectors (Theorem 2) | Chapter 5 | the gluing is general (`GX.Adjoin`); the whole for BTZ-like lines only |
| the complete invariants of a line | Chapter 4 | by hand |
| the table of Δ: the case Δ = 1, and the table as one statement | Chapter 6 | by hand |
| the converse in `prop:cylinder` (2) | Chapter 1 | proved: `GX.cylinder_regular_iff` |
| from the total momentum to the lifted holonomy (Theorem G) | Chapter 7 | scaffold |

## State
| ch. | text | audit |
|---|---|---|
| introduction, 1 | written 2027-01-02 | `audit/01.json` |
