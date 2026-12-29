# Four questions on *Collisions of particles in locally AdS spacetimes I*

Lines of `colI_v1.tex`. Of the 68 statements to certify, 55 are certified; the other 13 wait only on these answers. With those recommended, 11 are certified and 2 leave the count, with no proof left to write. « All as recommended » is enough as an answer.

**OQ-179 (l.896–921). Is a tachyon, or a photon, called « positive » when it attracts the light rays?** YES or NO.
The text says so at l.1249, l.1476 and l.1505; the definition says the opposite if its g is the one of l.739. The definition l.1508, of a positive surface or line, is certified for either sign, and does not choose.
- YES: g is the isometry by which one glues. Nine statements are certified, among them the classification theorem (l.2175). Words change at l.897 (with l.750, l.922), l.1235 and l.1429 (the second line is positive too), and l.1310 (« future » for « past »). YES also accepts a correction at l.2242 that does not concern the sign: J must lie in the open interval where the past time-like rays from q end. If you refuse that one, say so: the remark l.2231 then stays open.
- NO: the proposition l.2056 and the theorem l.2175 are false as printed, by examples. None of the nine is certified, and the passages that say « attracting » are to be corrected.
- A fact, checked in Lean: the line of l.1268–1275 (the wedge between two space-like half-planes is removed) has the sign opposite to that of the lines c and c₊ of l.1218–1229. « Negative », l.1275, is right with YES, and to be corrected with NO.
- A fact, checked in Lean: the criterion of l.1290–1293 (cut along L₁⁺, glue back by γ), « γ sends every point in L₁⁺ in its own causal past », is right with YES; with NO, « past » becomes « future ».
- A fact, checked in Lean: the same criterion for photons, l.1446–1447 (cut along L⁺), is right with YES; with NO, « past » becomes « future ».
- A fact, checked in Lean: « positive », l.1278 (V is inserted instead of removed), is right with YES; with NO, it becomes « negative ».
- **Recommended: YES.** Only words change, and the theorems are true.

**OQ-211 (l.3031–3050). (1) Is « a spacelike slice through p » ACAUSAL, or a CAUCHY surface? (2) In § 7.2, are the singular lines of M massive particles only, YES or NO?**
- CAUCHY, YES: the remark and the corollary are certified. The « open retract » of l.3038 cannot exist; it becomes an open slab whose closure is a deformation retract, for arbitrarily small neighbourhoods.
- ACAUSAL, YES: both are certified, but l.3038 also needs that the inclusion of the slice in M is a homotopy equivalence.
- NO to (2): neither is certified. M may then have BTZ-like lines; their points have no future, or no past, hence no cylindrical neighbourhood. With ACAUSAL, the first sentence of the remark is then false, by a proved example: an acausal disc through a point of such a line. With CAUCHY that example decides nothing; against the remark with CAUCHY, and against the corollary with either word, we have an example by hand only, not checked in Lean. A slice that crosses a photon or a tachyon is not treated.
- **Recommended: CAUCHY, YES.** § 7 is about globally hyperbolic examples, § 7.2 about conical singularities, and l.3038 needs no new hypothesis.

**OQ-212 (l.1394–1402). May the report on Matschull's spacetimes be left out, as a report on another paper?** YES or NO.
- YES: the remark leaves the count, and nothing of it is certified.
- NO: it stays open. For two massive particles, and for two light-like ones, we have built a spacetime with the three lines and a closed time-like curve, by an extension beyond the BTZ-like line; neither is claimed to be Matschull's. For the light-like ones the word « positive » needs YES to OQ-179.
- In both cases, please look at l.1400–1402. In [matschull], p. 25 of the arXiv version, the closed curves are in the spacetimes where the particles do not collide, and these do not have the BTZ-like line; or in an extension beyond that line. « These examples » joins the two.
- **Recommended: YES.** No proof of the paper uses these lines.

**OQ-216 (l.1832–1842). May the theorem on convex polyhedra be left out of the count?** YES or NO.
Its proof is, in the text, « a direct translation » of Theorem 1.3 of [cpt]. We have compared the two and not proved it; its uniqueness fails when there are only two singular points.
- YES: it leaves the count, and our public page says that it is not proved here, since the introduction announces it (l.305–309).
- NO: it stays open. The convex polyhedra of HS³ have to be built, and the theorem of [cpt] proved or assumed.
- **Recommended: YES.** It is presented as a theorem of another paper, and no other statement rests on it.
