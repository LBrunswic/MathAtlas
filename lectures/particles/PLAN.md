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
| 5. Making spacetimes with particles (`05-making`) | `prop:one-sector`, `def:faces`, `thm:sector`, `thm:adjoin`, `thm:table`, `thm:btz`, `thm:extreme` | dossier 2, S9, S10 and § 8; T-gx-sector-gluing |
| 6. The sphere of a collision (`06-sphere`) | `def:surface`, `thm:suspension`, `def:collision`, `thm:vertex`, `def:good`, `thm:double`, `thm:pair-table` | dossier 3, S1 to S4, T7 |
| 7. What can come out? (`07-outcomes`) | `def:regions`, `thm:regions`, `thm:rays`, `def:turn`, `thm:turn`, `thm:outcomes`, `thm:black-hole`, `thm:momentum` | dossier 3, S5 to S10 |
| 8. The scattering space (`08-scattering`) | `def:scattering`, `thm:conservation`, `thm:twist`, `thm:two-two`, `thm:count`, `thm:same-momenta` | dossier 5 (and papers/bbs/NOTES-3+1.md N3 to N5, N11) |

### Part III. The whole spacetime
| ch. | structural points | material |
|---|---|---|
| 9. Surfaces and spears (`09-surfaces`) | `def:initial`, `def:spear`, `thm:spears`, `thm:graph`, `thm:cusp`, `thm:cap` | dossier 4, P1 to P3 |
| 10. Maximality (`10-maximality`) | `def:absolute`, `thm:no-room`, `thm:star-maximal`, `thm:regular-part`, `thm:lines-free` | dossier 4, P4 to P6 |
| 11. From a spacetime to a group (`11-to-a-group`) | `thm:uniform`, `def:marking`, `def:deformation`, `def:admissible`, `thm:holonomy-map`, `thm:hol-injective` | dossier 4, P7, P8 |
| 12. From a group to a spacetime (`12-from-a-group`) | `thm:cusps`, `thm:kappa`, `thm:fill`, `thm:main`, `thm:teichmuller` | dossier 4, P9 |
| 13. Particles in anti-de Sitter space (`13-anti-de-sitter`) | `def:ads`, `thm:ads-clock`, `thm:ads-max`, `thm:surgery`, `thm:two-futures`, `thm:freedom`; the last section says what is not known | dossier 4, P10 |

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
| adjoining lines with any link (Theorem 1 of dossier 2 § 8); sectors (Theorem 2) | Chapter 5 | proved. Adjoining, any (G, X): `GX.Adjoin.t2Space_iff`, `GX.Adjoin.existsUnique_gx_of_regular` (T-gx-adjoin-sheets). Sectors, flat, every dimension: `GX.SectorData.t2Space`, `GX.Leaf.sector_gluing`, `GX.Leaf.exists_one_sector`, `GX.Leaf.exists_two_particles` (T-gx-sector-gluing). By hand: sectors of one turn or more; several sectors around one edge |
| a sheet of codimension 2 of ℝ^{1,n}, and a space-like junction of codimension 3, are 2+1 models times a Euclidean space | Chapter 4, introduction | proved for the sheets: `GX.Leaf.codim_two`, `GX.Leaf.leaf_model`, `GX.Leaf.sheetClass_eq`; of a junction, the linear algebra (`GX.Leaf.exists_link_of_codim_three`) and the products N × ℝᵐ (`GX.Leaf.flat_prod`) |
| the type of a sheet at a point | Chapter 4 | proved: `GX.Leaf.HasSheetType.unique`, `GX.Leaf.HasSheetType.eventually`, for n = 2 `GX.Leaf.hasSheetType_iff_hasLineClass`. When the sheet is regular, `GX.Leaf.SheetDev.regular_iff`; one circle and one type along a whole particle, `GX.Leaf.onSheet_of_isPreconnected`, `GX.Leaf.HasSheetType.of_isPreconnected` (T-gx-sheet-point) |
| a sheet of codimension ≥ 3 along which the space is a cone is regular; an isolated singular point in dimension ≥ 3 | Chapter 4, introduction; Chapter 3 | T-gx-leaf-codim-three, proved: `GX.mem_support_of_cone_charts`, `GX.mem_support_of_leaf`; `GX.exists_dev_not_tendsto_of_isolated` |
| the scattering space: the momenta | Chapter 8, introduction | proved: the count (T-gx-scatter-submersion: `GX.Scatter.turn_submersion`, `GX.Scatter.slice_chart`, `GX.Scatter.action_proper`), the total angle of two particles (T-gx-scatter-pair-angle: `GX.Scatter.pair_angle`), a part of a system slower than light (T-gx-scatter-subsystem: `GX.Scatter.isSlow_part`). The quotient is a topological manifold of dimension 2N − 6 (T-gx-scatter-quotient: `GX.Scatter.mod_chart`, `GX.Scatter.mod_t2`, `GX.Scatter.mod_secondCountable`) |
| the scattering space: the collisions | Chapter 8, introduction | proved: two discs and a projective `h` make a collision (T-gx-scatter-glue: `GX.ScatterGlue.exists_collision`, `GX.ScatterGlue.isProj_of_leaves`); isomorphic if and only if the `h` differ by isometries of the discs, and a circle of length Θ (T-gx-scatter-twist: `GX.ScatterGlue.iso_iff`, `GX.ScatterGlue.exists_circle`, `GX.ScatterGlue.isRigid_triangle`). Two into two, and the collisions s and s + 2π with the same momenta (T-gx-scatter-two-two: `GX.ScatterGlue.incoming_not_enough`, `GX.ScatterGlue.TwoTwo.named_iso_iff`, `GX.ScatterGlue.TwoTwo.sameMomenta`, `GX.ScatterGlue.TwoTwo.turn_not_iso`). The disc of two particles is the one of a triangle, so two into one is one collision and two into two is the set of the pairs (Θ, s) (T-gx-scatter-pair-double: `GX.ScatterPair.exists_triangle`, `GX.ScatterPair.two_into_one_unique`, `GX.ScatterPair.two_into_two_classification`); the momentum of a disc is a product of turns of the angles of its particles, in some order (T-gx-scatter-product: `GX.ScatterProduct.holonomy_eq_total`, `GX.ScatterProduct.isSlow_of_lt`). By hand: the same momenta only if s′ − s ∈ 2πℤ + Θℤ; that these turns are those of given loops; a disc of three particles or more has no isometry which fixes them. Without a target: from the momenta to the collisions (§ 3, step 2) |
| the complete invariants of a line, or of a sheet | Chapter 4 | proved: the neighbourhoods are isomorphic iff the circles are (`GX.Leaf.exists_isIso_iff`). By hand: which numbers decide it |
| the table of Δ | Chapter 6 | proved: `GX.PairTable.IsPairTriangle.table`, `GX.PairTable.pair_table`; by hand: that the light-like vertex is an end if Δ = 1 |
| a collision determines its sphere | Chapters 6 and 8 | proved, every κ: `GX.SphereOfCollision.vertex_germ_eq_scaledSusp`, `GX.SphereOfCollision.exists_iso_of_charts` |
| the local future of a collision, in any spacetime | Chapter 6 | proved, every κ: `GX.interaction_futures_all`; the curves do not depend on the cone: `GX.isCurveVSurf_iff_isOwnCurve` |
| the local future of a point of a sheet, κ = 0, every dimension; Misner | Chapter 4 | T-gx-flat-futures, proved: `GX.Leaf.local_future`, `GX.Leaf.futureCount_table`, `GX.Leaf.HasSheetType.exists_closed_of_misner`. Not written: for n = 2, that these curves are those of `GX.BBS.FutPast` |
| the vertex at κ = 0, the closed causal curves | Chapter 6 | T-gx-flat-futures, proved: `GX.LiftedSingularHSStructure.ownChronFuture_vertex_all` and the three others (every κ), `GX.IsSingularHSSurface.bbslem_CTC_flat`. By hand: at a singular point of Σ, that the causal curves defined by the unit vectors are those of Lean |
| the converse in `prop:cylinder` (2) | Chapter 1 | proved: `GX.cylinder_regular_iff` |
| from the total momentum to the lifted holonomy (Theorem G) | Chapter 7 | proved for massive particles, of angles < 2π, without singular point on the circle: `GX.ScatterPair.isSlow_or_fixed`; scaffold: with photons on the circle, or angles equal to 2π (`GX.types_of_pair`) |
| a collision in the place of a point of a particle, and the freedom | Chapter 13 | proved: one particle arrives (T-gx-surgery-any-collision: `GX.SurgeryAnyCollision.surgery_any_collision`, `GX.SurgeryAnyCollision.exists_iso_of_common`, `GX.SurgeryAnyCollision.exists_circle_of_universes`); several arrive (T-gx-surgery-several-particles: `GX.SurgerySeveral.exists_initial`, `GX.SurgerySeveral.surgery_several_particles`, `GX.SurgerySeveral.gluing_eq_of_embedding`, `GX.SurgerySeveral.instance_two_into_two`). In the text only: the rigidity of a disc of three particles or more. Not wanted now: a given initial surface far before the point |

## State
| ch. | text | audit |
|---|---|---|
| introduction, 1 | written 2027-01-02 | `audit/01.json` |
| 2 | written 2027-01-02 | `audit/02.json`, `audit/02-second.json` |
| 3 | written 2027-01-02 | `audit/03.json`, `audit/03-second.json` |
| 4 | written 2027-01-02 | `audit/04.json`, `audit/04-second.json` |
| 5 | written 2027-01-02 | `audit/05.json` |
| 6 | written 2027-01-02 | `audit/06.json` |
| 7 | written 2027-01-02 | `audit/07.json`, `audit/07-second.json` |
| 8 | written 2027-01-02 | `audit/08.json` |
| 9 | written 2027-01-02 | `audit/09.json` |
| 10 | written 2027-01-02 | `audit/10.json` |
| 11 | written 2027-01-02 | `audit/11.json` |
| 12 | written 2027-01-02 | `audit/12.json` |
| 13 | written 2027-01-02 | `audit/13.json` |

The whole was read in a row on 2027-01-02: `audit/whole-1.json` (74 edits applied; eight ranked cuts proposed, for the author). The scattering space is written Scat(θ; θ′) in the text.
