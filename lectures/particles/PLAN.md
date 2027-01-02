# *Spacetimes with particles*: story, plan and state

The author, 2027-01-02: « We need to proceed the same way as for topological spacetime: write lecture notes developing the theory built ».
The theory built is that of gx, btz and bbs. The course rests on the first one (`lectures/ett`) for causality, quotes it (`\Iref{label}`), and does not repeat it.
Style: `lectures/STYLE.md`. Material: `audit/dossier-{1,2,3,4,5}-*.md` (what is structural, shortest proofs, examples, what is wrong or missing, with the Lean names).

## The story
The author, 2027-01-02, on the first version: « The notion of particles is more general than a line. As stated, question 1 fails to include string/leaf particles that we want to consider in higher dimensions. The other two (2=scattering moduli space, 3=global deformation space) ».
Then, asked what « leaf » means: « By "leaf" I mean "sheet": spacetime diagram of particles that don't necessary correspond to a particle with intrinsic dimension 0. »
So a particle has an intrinsic dimension p, and its *sheet*, the history, has dimension p+1. The course says « sheet », never « leaf », which is kept for the foliations by light rays. Alone, and with a conical neighbourhood, a particle has p = n−2; for a smaller p it is a place where sheets of codimension two meet (in 3+1, a point particle with strings attached: a time-like junction). The names of the Lean targets keep « leaf ».
Read as: question 1 is about particles in any dimension; questions 2 and 3 are the two moduli spaces. So each question asks for a space.
1. **What is a particle?** A sheet of codimension two; the space of the *types* (one circle).
2. **The scattering space**: all the collisions which given incoming particles can make (one surface).
3. **The deformation space**: all the spacetimes with given particles (one group).

Three ideas: (R) the singular set is what resists, never a datum; (T) one turns around it: around a particle one sees a circle, around a collision a surface, around the whole a group; (O) order, connectedness and compactness replace estimates.

**The lemma which carries dimension n+1.** Let P be a linear subspace of codimension 2 of ℝ^{1,n}. It contains a positive definite W of dimension n−2, and P = W ⊕ ℝp with p in W^⊥ ≅ ℝ^{1,2}. The isometries which fix P pointwise are those of W^⊥ which fix p, and the circle of directions S(V/P) is the one of p in W^⊥. So at κ = 0 a sheet is (a line of 2+1) × W. In the same way a space-like subspace of codimension 3 is a W: a collision along it is (a collision of 2+1) × W. A time-like subspace of codimension 3 has a spherical surface as link: strings in equilibrium, not a collision. Codimension 4 is open (papers/bbs/REVIEW.md § D).
**Why two.** A sheet of codimension k ≥ 3 with no other singular point near it, along which the space is a cone, and whose directions form a sphere, is regular: S^{k−1} is compact and simply connected, so its developing map is a homeomorphism.

## The structure
### Part I. Singular geometric structures (raw: `[theory]` in `lecture.toml`: no spacetime, no particle)
| ch. | file | structural points | material |
|---|---|---|---|
| 1. Singular manifolds | `01-singular` | `def:portly`, `thm:maximal`, `def:singular`, `prop:cylinder`, `thm:rigidity`, `thm:pullback`, `thm:quotient`, `def:type`, `thm:glue` | dossier 1, P1 to P5 |
| 2. Coverings which branch | `02-branched` | `def:spread`, `def:end`, `def:completion`, `thm:completion`, `def:branched`, `thm:paths`, `prop:over`, `thm:universal`, `thm:lift`. Galois theory is left out; what is kept of it is `prop:deck` (a tool): the automorphisms, and their transitivity on a discrete fibre | dossier 1, P6 to P8 |
| 3. Developing maps | `03-developing` | `thm:develop`, `def:pair`, `thm:pair`, `thm:image`, `cor:same-image`, `def:tame`, `thm:tame`, `cor:models`, `thm:isolated`. The topologies which tame the extreme lines are left out | dossier 1, P10; T-gx-leaf-codim-three |

### Part II. Around a point
| ch. | structural points | material |
|---|---|---|
| 4. What is a particle? (`04-particle`) | `def:cone`, `thm:two`, `def:model`, `def:particles`, `thm:reduction`, `thm:circle`, `def:types`, `thm:list`, `thm:type`, `thm:future` | the lemma above; dossier 2, S1 to S8; T-gx-leaf-reduction |
| 5. Making spacetimes with particles | two theorems: adjoining lines, sectors; the table of the constructions; the black holes without rotation | dossier 2, S9, S10 and § 8 |
| 6. The sphere of a collision | singular HS-surfaces and their suspension; the future of a collision; closed causal curves; causal and attracting; doubles of triangles, and the number Δ | dossier 3, S1 to S4, T7 |
| 7. What can come out? | regions and circles of light; two ends; the full turn; the four cases; black holes | dossier 3, S5 to S10 |
| 8. The scattering space | the momentum of a particle, and its conservation as a real number; the space of the collisions with given particles, its map to the incoming data; the count 2N − 6; two into one, two into two; the symplectic form, and the author's question: does this space carry the law of what comes out? | dossier 5 (and papers/bbs/NOTES-3+1.md N3 to N5, N11) |

### Part III. The whole spacetime
| ch. | structural points | material |
|---|---|---|
| 9. Surfaces and spears | three global adjectives; spears; a disc or a cusp | dossier 4, P1 to P3 |
| 10. Maximality | a compact initial surface leaves no room; the regular part determines the spacetime; completing destroys nothing | dossier 4, P4 to P6 |
| 11. From a spacetime to a group | uniformization; markings, admissible representations; the holonomy is injective | dossier 4, P7, P8 |
| 12. From a group to a spacetime | horoballs, counting triangles, the surface κx + f(x), filling; the main theorem | dossier 4, P9 |
| 13. Particles in anti-de Sitter space | clock, one maximal extension; two when collisions are allowed; surgery | dossier 4, P10 |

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
| a sheet of codimension 2 of ℝ^{1,n}, and a space-like junction of codimension 3, are 2+1 models times a Euclidean space | Chapter 4, introduction | proved for the sheets: `GX.Leaf.codim_two`, `GX.Leaf.leaf_model`, `GX.Leaf.sheetClass_eq`; of a junction, the linear algebra (`GX.Leaf.exists_link_of_codim_three`) and the products N × ℝᵐ (`GX.Leaf.flat_prod`) |
| the type of a sheet at a point | Chapter 4 | proved: `GX.Leaf.HasSheetType.unique`, `GX.Leaf.HasSheetType.eventually`, for n = 2 `GX.Leaf.hasSheetType_iff_hasLineClass`. When the sheet is regular, and one circle along a whole particle: T-gx-sheet-point |
| a sheet of codimension ≥ 3 along which the space is a cone is regular; an isolated singular point in dimension ≥ 3 | Chapter 4, introduction; Chapter 3 | T-gx-leaf-codim-three, proved: `GX.mem_support_of_cone_charts`, `GX.mem_support_of_leaf`; `GX.exists_dev_not_tendsto_of_isolated` |
| the scattering space: the momenta | Chapter 8, introduction | proved: the count (T-gx-scatter-submersion: `GX.Scatter.turn_submersion`, `GX.Scatter.slice_chart`, `GX.Scatter.action_proper`), the total angle of two particles (T-gx-scatter-pair-angle: `GX.Scatter.pair_angle`), a part of a system slower than light (T-gx-scatter-subsystem: `GX.Scatter.isSlow_part`). The quotient is a topological manifold of dimension 2N − 6 (T-gx-scatter-quotient: `GX.Scatter.mod_chart`, `GX.Scatter.mod_t2`, `GX.Scatter.mod_secondCountable`) |
| the scattering space: the collisions | Chapter 8, introduction | proved: two discs and a projective `h` make a collision (T-gx-scatter-glue: `GX.ScatterGlue.exists_collision`, `GX.ScatterGlue.isProj_of_leaves`); isomorphic if and only if the `h` differ by isometries of the discs, and a circle of length Θ (T-gx-scatter-twist: `GX.ScatterGlue.iso_iff`, `GX.ScatterGlue.exists_circle`, `GX.ScatterGlue.isRigid_triangle`). To write: two into two in one statement, and the momenta of s and s + 2π (T-gx-scatter-two-two). Without a target: the momentum of a disc is the product of the momenta of its particles (F8), every disc with two particles is a double (F7), from the momenta to the collisions (§ 3, step 2) |
| the complete invariants of a line, or of a sheet | Chapter 4 | proved: the neighbourhoods are isomorphic iff the circles are (`GX.Leaf.SheetDev.nonempty_iso_of_germ`, `GX.Leaf.exists_isIso_of_isSheetIso`). By hand: which numbers decide it |
| the table of Δ: the case Δ = 1, and the table as one statement | Chapter 6 | by hand |
| the converse in `prop:cylinder` (2) | Chapter 1 | proved: `GX.cylinder_regular_iff` |
| from the total momentum to the lifted holonomy (Theorem G) | Chapter 7 | scaffold |

## State
| ch. | text | audit |
|---|---|---|
| introduction, 1 | written 2027-01-02 | `audit/01.json` |
| 2 | written 2027-01-02 | `audit/02.json`, `audit/02-second.json` |
| 3 | written 2027-01-02 | `audit/03.json`, `audit/03-second.json` |
| 4 | written 2027-01-02 | not yet |
