# Dossier 3: collisions

Region: paper bbs § 3.6 (local future and past, closed causal curves), § 4 (polyhedra, cited), § 5 (classification), and the notes N4, N5, N9, N75 to N78 of `papers/bbs/NOTES-3+1.md`.
All Lean names are in the strict library `lean-gx/GX` unless the word **scaffold** is there. « By hand » means argued, not in Lean. Every name was checked against the sources of lean-gx on 2027-01-02.
The ledger has every row of this region closed except two: `bbsthm:converse` (polyhedra, cited, OQ-216 open) and `bbsrem:kind_singularity_appears_several` (the report on Matschull, OQ-212 open).

**Words used here.** `Σ` is a singular HS-surface, `𝒮` its singular points. `dS²(Σ)`, `ℍ²₊(Σ)`, `ℍ²₋(Σ)` are the points whose chart values are in `dS²`, `ℍ²₊`, `ℍ²₋`, the singular points included. A *photon* is a point over `∂ℍ²₊ ∪ ∂ℍ²₋`.
A *tachyon* is a space-like singular point of degree 2. A *hole* is a BTZ-like singular point (space-like, degree 0, not Misner), or an extreme one (light-like, degree 0, seen from the de Sitter side). `ℝP̃¹ = ℝ`, `G̃` is the universal cover of `PSL(2,ℝ)`, `δ : x ↦ x + 1` generates its centre.
**Taken from the dossier on singular lines:** the list of links `(Γ_p, ℓ(p))`, their degree, the suspension `𝔢(L)`, the lifted holonomy `δᵏg` of a link, and « positive ».

---

## 1. Structural points

### S1. A collision is a closed surface, and the surface is the spacetime near it
**Definition.** A singular HS-surface is a surface with a discrete closed set `𝒮`, an HS-structure on the complement, and near each point of `𝒮` an HS-isomorphism onto an open set of a suspension `𝔢(L)`. `GX.IsSingularHSSurface`.
Its *κ-suspension* `e(Σ)` is the cone `Σ × ℝ₊ / Σ × {0}`. Its charts are `[σ, r] ↦ Ξ_κ(r V(σ))`, where `V` lifts the chart of `σ` to `ℝ^{1,2}` and `Ξ_κ` is the exponential of the model at `p₀`. It is singular at the vertex and on the rays over `𝒮`. `GX.LiftedSingularHSStructure.kSuspStructure`.
**Theorem.** If `Σ` is paracompact, continuous lifts exist, compatible with those of the links near `𝒮` (`GX.IsSingularHSSurface.exists_lifted`). If moreover `Σ ≃ S²`, then `e(Σ)` is a singular spacetime of curvature κ, for every real κ, and is homeomorphic to `ℝ³` (`GX.IsSingularHSSurface.exists_isSingularKSpacetime`, `GX.suspHomeoR3`).
**Definition.** A singular spacetime is a 3-manifold with a closed singular set, regular outside it, and isomorphic near each singular point to an open set of some `e(Σ)` (`GX.IsSingularKSpacetime`). A point of it is *on a singular line* if its germ is that of the vertex of `e(𝔢(L))`; the other singular points are the *interactions* (`GX.SingularChartStructure.IsInteraction`).
**Theorem.** The line through the vertex of `e(𝔢(L))` is homogeneous: a translation of the model along the geodesic commutes with `Γ_p` and is an isomorphism of `e(𝔢(L))` (`GX.GammaLinkCircle.DevData.centrePH_spec`). So the interactions are closed and discrete (`GX.IsSingularKSpacetime.isDiscrete_isClosed_interactions`), and a link with at least three singular points is the link of an interaction (`GX.SurgeryExample.isInteraction_vertex_of_three`).
*Needs:* the links and the suspension. *On it rests:* everything below.

### S2. The future and the past of a collision are read on its link
**Theorem** (κ = −1). Let `Σ` be a singular HS-surface with lifts. In `e(Σ)`, `I⁺(vertex) = e(ℍ²₊(Σ))` and `J⁺(vertex) = {vertex} ∪ e(ℍ²₊(Σ) ∪ ∂ℍ²₊(Σ))`, singular points included; the same for the past.
`GX.LiftedSingularHSStructure.ownChronFuture_vertex`, `ownChronPast_vertex`, `ownCausalFuture_vertex`, `ownCausalPast_vertex`. The inclusions `⊆` hold for every κ (`ownChronFuture_subset`, `ownCausalFuture_subset`).
The curves are those of `e(Σ)` itself: causal off the vertex, free to run along a singular line, and with a condition at the vertex which asks that they arrive in the closed past cone and leave in the closed future cone (`GX.LiftedSingularHSStructure.IsOwnCurve`).
*Consequence, one line by hand from S2 and S6:* when a positive causal collision makes a black hole, nothing is in the future of the collision, and the line of the hole is in neither its future nor its past.

### S3. Closed causal curves near a collision
**Theorem** (`bbslem:CTC`, corrected form). Let `Σ` be a paracompact singular HS-surface.
(1) `e(Σ)` contains a closed causal curve if and only if `dS²(Σ)` contains one, **with the same kind of curves on both sides**: either those that may pass through the singular points, or those that avoid them.
(2) (κ = −1) Then every neighbourhood of the vertex contains closed causal curves of arbitrarily small length.
Lean: `GX.IsSingularHSSurface.bbslem_CTC` (both clauses, κ = −1, curves through the singular points allowed); for every κ, `GX.LiftedSingularHSStructure.exists_isClosedOwnCurve_iff` and, for the curves that avoid the singular points, `GX.LiftedSingularHSStructure.bbslem_CTC_iff_reg`.
A closed causal curve of `e(Σ)` meets neither the vertex nor its light cone: `GX.LiftedSingularHSStructure.IsClosedOwnCurve.notMem_causHull`, `mem_suspCone_dsPart`.
*On it rests:* the definition of causal. Causality of a collision is a condition on a Lorentzian surface, not on a 3-manifold.

### S4. Causal and positive
**Definition.** `Σ` is *causal* if no singular point has degree ≥ 4 and no closed causal curve lies in its regular part. `GX.SingularHSStructure.IsCausal`. It is *positive* if its time-like singular points have cone angle `< 2π` and its space-like and light-like singular points of degree ≥ 2 are attracting. `GX.SingularHSStructure.IsPositiveGlue` (DEC-388: « positive means attracting »).
**Theorem** (what causal excludes). Every neighbourhood of a Misner point contains a closed time-like curve (`GX.MisnerNear.exists_ctc_near`). So on a causal surface every singular point of `dS²(Σ)` is a BTZ-like point or a tachyon, or a regular point declared singular (`GX.MisnerNear.sing_of_isCausal`, `GX.MisnerNear.linkType_of_isCausal`).
**Caution.** The converse is false: « causal » is not a condition on the types of the singular points (example E6).
*Advice for the course:* ask in the definition that the points of `𝒮` have a non-regular link. Then the hypothesis « no tachyon has trivial holonomy », added in Lean (DEC-323), disappears from every statement below.

### S5. Regions, photons, and the graph
**Theorem.** Let `Σ` be a compact singular HS-surface no photon of which has degree ≥ 4. The photons are finitely many isolated points and finitely many disjoint circles. An isolated photon is a cusp (its punctured neighbourhoods are hyperbolic) or an extreme hole (they are de Sitter). Light-like particles are on the circles.
Each circle has a sign, one hyperbolic region on one side and one de Sitter region on the other.
Lean: `GX.IsSingularHSSurface.photonPart_global` with `GX.CompactOneManifold.compactOneManifoldInput`; `GX.PhotonSides.component_sides`, `GX.PhotonSides.Sides`.
**Theorem.** If `Σ` is connected, the graph whose vertices are the regions and whose edges are the circles is connected, and bipartite (hyperbolic, de Sitter). `GX.RegionGraph.region_mem_of_closed_under_component_sides`, `GX.RegionGraph.star_of_subsingleton`.
*On it rests:* S8. The classification is the list of the possible graphs.

### S6. A de Sitter region has exactly two ends
**Theorem.** Let `Σ` be closed, connected, causal, `T` a de Sitter region. Then `T` has one past end and one future end; each end is a hole of that sign, or a circle of photons of that sign. Hence `T` is an open annulus without BTZ-like point, an open disc with exactly one, or the whole sphere with exactly two.
Lean: `GX.DSShapesRegular.dsRegions_shapes`, `GX.DSShapesRegular.ends_of_region` (no sign, no condition on the tachyons).
**Theorem.** If `Σ` is moreover positive, every isotropic leaf of `T`, continued through the tachyons, goes from the past end to the future end: its ω-limit set is one point, a future hole, or a future photon of the frontier. `GX.Thierry.leaves_limitSets`. The leaves are then the lines of a product `T ∖ {holes} ≃ circle × ℝ`: `GX.ExtLeafProduct.extRegionOver`, `GX.RegionShapesTachyon.end_cases`, `GX.RegionShapesTachyon.dsShape`.
*Needs:* S4 and the half-leaf lemma T1. *On it rests:* S7, S8.

### S7. Across an annulus between two circles, the light turns fully; then the hyperbolic regions are discs
This is the heart of § 5. It replaces `bbsprop:hyphyp` and makes `bbsprop:hypdegree0` unnecessary for the classification.
**Definition.** A circle of photons `C` has a projective structure from each of its two sides, given by a developing map `D : ℝ → ℝP̃¹` with `D(s + 1) = f(D(s))`, `f ∈ G̃`. They coincide if `C` has no light-like particle. `GX.DeSitterSide.IsSidePair`, `GX.HypExpDisc.IsHypSidePair`, `GX.SideLocal.Hyps.isSidePair_iff_isHypSidePair`.
**Theorem.** Let `Σ` be closed, causal and positive.
(1) If both ends of a de Sitter region `T` are circles of photons, `D` is onto `ℝP̃¹` on each of them, from the side of `T`: `GX.TurnTachyon.turn_tachyon`.
(2) If `D` is onto from the de Sitter side, it is onto from the hyperbolic side: `GX.SideLocal.Hyps.surjective_of_positiveGlue` (only the sign of the particles on `C` is used).
(3) If `D` is onto from the side of a hyperbolic region `H` whose cone angles are at most `2π`, then `H` is an open disc, without cusp, with boundary `C`: `GX.HypDegreeZero.isOpenDisk_of_surjective`.
Together: `GX.HyphypTachyon.disc_or_concl`; the paper's proposition is `GX.HyphypTachyon.hyphypConcl_of_hyps`.

### S8. The classification of positive causal collisions
**Theorem** (`bbsthm:thierry`, corrected). Let `Σ` be a closed connected causal positive singular HS-surface. It has at most one past and at most one future hyperbolic region, and it is in exactly one of the following situations.
1. *Scattering.* One past hyperbolic region and one future one, both discs, and one de Sitter region, an annulus between them, without BTZ-like point.
2. *Holes.* Exactly one hyperbolic region `H`, and at least one de Sitter region. Each de Sitter region touches `H` along one circle of photons, and its other end is one hole, extreme or not. The holes are black (future) if `H` is past, white (past) if `H` is future.
3. *Big Bang, Big Crunch.* No de Sitter region; one hyperbolic region, and `Σ` is this region with its cusps.
4. *A white hole and a black hole.* No hyperbolic region; `Σ` is a sphere, one de Sitter region with one past and one future hole, extreme or not.
Lean: `GX.Thierry.thierry` (closed and connected), `GX.Thierry.thierry_printed` (on a sphere), `GX.Thierry.situations_described` with `GX.Thierry.RegularPicture`, `GX.Thierry.HolePicture`, `GX.Thierry.WhiteBlackPicture`, `GX.Thierry.bigBang_picture`.
No cited theorem is left. The Lean hypothesis that is not printed: a tachyon has non-trivial holonomy (see S4).

### S9. The black hole theorem
**Theorem.** Let `Σ` be closed, connected, causal and positive; `H` a hyperbolic region of sign `b`, `T` a de Sitter region beside it along a circle `C`. Suppose that `D : ℝ → ℝP̃¹` is **not onto** from the side of `H`. Then the other end of `T` is a hole, of the sign opposite to `b`; `T` touches no other hyperbolic region; and `H` is the only hyperbolic region of `Σ`, each de Sitter region of which ends in such a hole.
« Not onto » means: the lifted holonomy `f` of `C` has a fixed point; equivalently `f` is hyperbolic or parabolic, with a fixed point.
Lean: `GX.BlackHole.black_hole`, `GX.BlackHole.whole_surface`, `GX.BlackHole.fixed_iff_not_surjective`, `GX.BlackHole.hyperbolic_or_parabolic_iff`.
**Theorem** (the holonomy of the hole). If moreover `T` has no tachyon and `C` no light-like particle: `f` is hyperbolic if and only if the hole is BTZ-like, parabolic if and only if it is extreme; and the holonomy around the hole is conjugate in `SO₀(1,2)` to that of `C` or to its inverse (to both, in the hyperbolic case). `GX.HoleHolonomy.table`; from the side of `T`, without sign, `GX.HoleHolonomy.hole_btz`, `GX.HoleHolonomy.hole_extreme`.
*It is the same proof as S8*, stopped before its last step. Nothing is asked of `H`: it may be a disc with particles, which is the physical case and is outside `bbsprop:hyphyp`.

### S10. What two particles do
**Theorem.** Massive particles of cone angles `2β₁`, `2β₂`, `β_i ∈ ]0, π[`, and relative rapidity `η > 0` are given; let `Δ = cosh η · sin β₁ sin β₂ − cos β₁ cos β₂`. There is a triangle of `HS²` with two vertices in `ℍ²₋`, angles `β₁`, `β₂` at them, side `η` between them, and the third vertex in `dS²`, if and only if `Δ > 1`. Its double is then a causal positive sphere in situation 2, with these two particles and one black hole as only singular points. The holonomy of its circle of photons is a boost of rapidity `2ℓ`, `cosh ℓ = Δ`.
Lean: `GX.GottHole.exists_iff`, `GX.GottHole.HoleTriangle.black_hole`, `cosh_rap_eq`, `momentum_boost`; the spacetime, `GX.GottHole.HoleTriangle.collision`.
*Not claimed:* that every causal positive sphere with two cone points and this holonomy is such a double.

---

## 2. Tools, and the shortest proofs known

**T1. A half-leaf is not trapped.** In the regular part of `dS²(Σ)` a non-empty compact set stable along the future of one isotropic foliation forces a closed causal curve in any neighbourhood of it. `GX.LeafNotTrapped.hasCCC_of_isCompact_stable_future`, `exists_ccc_subset_of_stable_future`. *Proof:* Zorn gives a recurrent point; the leaves of the **other** foliation are transversals, on which the time orientation is a causal order; a return to such a transversal is closed by a piece of it, in the future direction, now or at the next return. No Poincaré–Bendixson, no planarity, no index. With tachyons: `GX.LeafExtended.closure_extHalfLeaf_meets`.
**T2. Holes and photons are sinks.** A future half-leaf which accumulates at a future hole or at a future photon converges to it, and no past half-leaf accumulates there. `GX.LeafSink.futureEnd_of_sink`, and by types `GX.LeafSink.futureEnd_near_btzFuture`, `GX.LeafSinkExtreme.futureSink`, `GX.LeafSinkLight.future_sink`, `GX.LeafEndsRegular.exists_ray_near`.
**T3. No leaf closes up through attracting tachyons.** If `T` has no closed causal curve and its tachyons are positive, no continued leaf of `T` is closed. `GX.TachyonCycle.noClosedExtLeafIn_surface`, from `GX.CycleReturn.closed_chain_return`. *Proof:* going once around a closed leaf, the leaves on its two sides return with factors `m` (past side) and `p` (future side) on the null direction; each attracting tachyon multiplies `p/m` by a number `> 1`; the absence of closed causal curves gives `m ≥ 1 ≥ p`.
**T4. One leaf for each photon.** At a photon of a circle, of degree 2, exactly one leaf of each foliation ends. `GX.RegionAnnulus.ends_at_circle_point`. False in degree 4: `GX.RegionAnnulus.degree_needed`.
**T5. Geodesics towards a photon.** The hyperbolic charts at a regular photon continue along all the geodesics which end at it, as long as no cone point is met. `GX.HypExpDisc.exp_disc`; the first cone point, `GX/BBS/HSHypFirstCone.lean`; the change of charts which makes it regular, `GX/BBS/HSConeRecut.lean`, `GX/BBS/HSConeRecutCircle.lean`.
**T6. The annulus is its holonomy.** A de Sitter region without singular point between two circles of photons is the strip `{x − 1 < y < x}` of `ℝP̃¹ × ℝP̃¹` modulo `(f, f)`, `f ∈ G̃` without fixed point; its two circles have the same lifted holonomy; two such regions are isomorphic when their `f` are conjugate. `GX.AnnulusNormalForm.annulus_normal_form`, `GX.AnnulusIso.exists_iso_of_conj`. Not needed for S8; it is what makes the scattering of situation 1 look, from outside, like one particle (`GX.AnnulusIso.iso_suspension`), and the base of the surgeries.
**T7. Doubles of triangles.** Any triangle of `HS²` with sides in time-like planes has a double, a structure on `S²`, with the links at its vertices computed, and without closed causal curve. `GX.HSTri.SideTriangle.double`, `GX.GottHole.no_ccc_double`, `GX.HSTri.SideTriangle.isApexLink_vertex`, `GX.PhotonPair.exists_link_lightlike`.

### The shortest complete proof of the classification (S8)
Σ is closed, connected, causal and positive. The idea: *count the circles of photons around each de Sitter region; there are at most two, and two force discs.*
1. (S5) The photons are circles and isolated points; the graph of the regions is connected.
2. (S4) In `dS²(Σ)` the singular points are BTZ-like points and tachyons, since a Misner point carries small closed time-like curves.
3. (T3) The tachyons are attracting, so no continued leaf is closed.
4. (T1, T2) So each half-leaf of a de Sitter region `T` converges to a hole or a photon of the right sign. « Which end » is locally constant, and `T` minus its holes is connected: all the leaves of `T` come from one past end and go to one future end, each a hole or a circle; with T4, `T` minus its holes is `circle × ℝ`. So `T` is an annulus, a disc or a sphere, with at most one circle of each sign.
5. Suppose that some `T` has two circles. It is an annulus without hole. Follow a leaf `c` of `𝓕₁` from one circle to the other: the end `D(β(s))` of the leaf of `𝓕₂` through `c(s)` runs over a whole turn of `ℝP¹`, and more if there are attracting tachyons. So the image of `D` contains points on both sides of `D(a)` at distance one, and no interval between two fixed points of `f` can contain it: `D` is onto (S7 (1)).
6. Passing a circle from the de Sitter side to the hyperbolic one, each attracting light-like particle pushes the holonomy further forward: `D` is onto from the side of `H` too (S7 (2)).
7. Continue the chart at a photon along the geodesics which end at it. Without cone point this gives all of `ℍ²`, injectively since `D` is onto, and onto `H`. With a cone point of angle `≤ 2π`, recut `H` along a thin sector so that the point becomes regular; `D` stays onto; induct. So `H` is a disc with boundary `C` (S7 (3)).
8. So both neighbours of `T` are discs, which are leaves of the graph: the graph is `H₋ — T — H₊`. Situation 1.
9. Otherwise each `T` has at most one circle. In the connected graph each de Sitter region is then a leaf or isolated, so there is at most one hyperbolic region: none of the other kind, situation 3; none at all, one `T` with two holes, situation 4; both kinds, a star around `H`, and by step 4 the other end of each `T` is a hole of the other sign, situation 2.
Lean: `GX.Thierry.thierry_of_shapes_ends`, `GX.Thierry.thierryRegular_of_two_circles`, then `GX.Thierry.thierry`.
*Where each hypothesis is used.* Causal: steps 2, 4, 5. Attracting tachyons: 3, 5. Attracting light-like particles: 6. Cone angles `≤ 2π`: 7. Sphere: nowhere, except for the word « sphere » in situation 3. Orientation: nowhere.
*What this route avoids:* the index formula of Poincaré–Hopf, the theorem of Poincaré–Bendixson, a shortest loop in `H` (the printed proof of `bbsprop:hypdegree0`), the regularization of the singularities and the return maps (the printed proof of `bbsprop:hyphyp`), Mess's Proposition 17.
*The sign-free form of S6* (`GX.DSShapesRegular.dsRegions_shapes`) has a longer proof (3154 lines; a maximal open future set, `GX.DSShapesRegular.homeo_of_grid`) and is **not** needed here: state it, and prove the positive form.

### Other proofs in brief
* **S1, lifts.** A chart of `Σ` is a ray of `ℝ^{1,2}`; choosing a vector on it is a positive cocycle; take logarithms and a partition of unity equal to 1 near `𝒮`. Idea: `SO₀(1,2)` has no invariant length, so the radius is a choice, and the choice is harmless.
* **S1, lines.** An explicit linear map `R_μ` of the model, polynomial in κ, moves `p₀` along the geodesic of direction `p` and commutes with `Γ_p`. One formula for the three types of `p`.
* **S2 and S3 (1).** Let `Q` be the quadratic form on the lifts. In the closed future cone `Q` does not increase along a causal curve, and is constant only when the curve follows one light ray outwards. So the cone traps, and a closed curve never meets it. Over `Q > 0`, normalise to `Q = 1`: a causal chord of the model gives a causal chord of `dS²`.
* **S3 (2).** The dilation `tanh(ρ/2) ↦ c tanh(ρ/2)`, `0 < c ≤ 1`, `ρ` the distance to the vertex, keeps causal curves (`GX.kle_dil`). No slice, no projection.
* **S4, Misner.** In the suspension of a Misner circle take the height where the segment of direction `σ` meets `p + η û(σ)`, `û(σ)` on a branch of a hyperbola of `p^⊥`. For small `η` it is a closed time-like curve as near the point as one wants.
* **S5, the graph.** A family of regions which contains one side of each circle whenever it contains the other is everything, since the union of the closures is open and closed. An isolated photon does not separate.
* **S9.** If `T` had two circles, `D` would be onto by S7 (1) and (2). So `T` has one, and its other end is a hole, of the other sign by S6. The whole surface is then in situation 2, by S8.
* **S9, the holonomy.** All the leaves of `T` join the hole to the circle, and the ends give a map, equivariant for the two holonomies, from the directions at the hole to `C̃`. Its degree is ±1, because `T` minus the hole is an annulus.
* **`bbsprop:hypdegree0`**, if the course wants it: for a positive causal closed `Σ`, if `H` with its cusps is not a disc, the circle `C` is hyperbolic of degree 0. *Proof:* if `D` is onto, `H` is a disc (S7 (3)). If `f` is parabolic with a fixed point, `H` is a disc, or an annulus whose other end is a cusp. `GX.HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle`, `GX.HypDegreeHyperbolic.isOpenDisk_of_parabolic`.

---

## 3. Examples and counter-examples

| example | what it shows | Lean |
|---|---|---|
| E1. `HS²`, the suspension of a particle, of a tachyon, of a light-like line of degree 2 | situation 1, the collision where nothing happens | `GX.Thierry.example_hs2`, `GX.Thierry.example_spacelike`, `GX.Thierry.example_lightlike` |
| E2. Two particles become one: the double of a triangle with vertices in `ℍ²₊`, `ℍ²₋`, `ℍ²₋` | situation 1 with a true interaction; exists iff `0 < γ`, `β₁, β₂ < π`, `γ + π < β₁ + β₂` | `GX.HSTri.HSTriangle.interaction`, `GX.HSTri.HSTriangle.exists_angles_iff`, `GX.HSTri.HSTriangle.isRegularSphere` |
| E3. Two massive particles make a black hole | situation 2, `H` a disc with two cone points; `D` is not onto. So « `H` is a disc » does not give a scattering | `GX.GottHole.HoleTriangle.black_hole`, `collision` |
| E4. Two light-like particles make a black hole | `H` is a whole `ℍ²`, the circle passes through the two particles, `D` **is onto** from the side of `H` and the outcome is still a hole: « not onto » in S9 is sufficient, not necessary | `GX.PhotonPair.PhotonTriangle.sphere`, `whole_plane`, `hole`, `collision`, `momentum` |
| E5. The suspensions of a BTZ-like and of an extreme BTZ-like circle | situation 2; in the extreme case `H` is an annulus and its completion a disc: the completion is needed in `bbsprop:hypdegree0` | `GX.Thierry.example_btz`, `GX.Thierry.example_extreme`, `GX.HypDegreeHyperbolic.completion_needed` |
| E6. The pillow: a sphere, four cone points of angle `π`, all singularities harmless and positive, and a closed causal curve | « causal » is not a list of types, even for spheres | `GX.TorusPillow.not_forall_sphere_isCausal_of_not_isExcluded` |
| E7. The HS-torus: one past annulus, one future annulus, two de Sitter annuli, no singular point | without causality `D` is not onto, and every conclusion fails | `GX.hsTorusQuotient_spec`, `GX.BlackHole.causal_needed`, `GX.SideLocal.instance_torus` |
| E8. The same torus cut along a leaf in each de Sitter region and glued by a large repelling parabolic | closed, causal, and in none of the four situations: « positive » is needed. The threshold is sharp: `λ < −tanh(ζ/4)` | `GX.HyphypNonPositive.hyphyp_statement_of_record`, `GX.PosposRule.surgery_every_photon`, `GX.Thierry.isPositive_not_enough` |
| E9. A **sphere** with one past annulus and two future discs, two repelling light-like points on the circles | the theorem fails on a sphere if light-like particles repel | `GX.LiteralSphere.exists_isLiteralSphere_angle`, `GX.LiteralSphere.literal_reading_fails` |
| E10. A torus with two repelling tachyons: no closed causal curve in the regular part, one leaf closed through a tachyon | the leaves spiral to a closed one; the two sides of S3 must use the same curves | `GX.LclosedCycle.lclosed_fails`, `GX.LclosedCycle.ctc_fails` |
| E11. The double of a hyperbolic triangle | situation 3, three particles born at the vertex, all of `e(Σ)` in its future | `GX.Thierry.example_hypDouble`, `GX.exists_hypTriangle_iff`, `GX.BigBangFuture.bigBang_future` |
| E12. The double of a de Sitter triangle with time-like sides | situation 4: a white hole, a black hole and one attracting tachyon | `GX.DSTriangle.double_thierryWhiteBlack`, `GX.Thierry.example_kite` |
| E13. The disc of the BTZ surface `Σ_m` around its hole, closed by gluing two time-like segments | the same spheres as E12, as the paper builds them | `GX.PrintedCut.glued_example`, `GX.PrintedCut.glued_isIso` |
| E14. Without tachyon, situation 4 is impossible on a causal surface | two holes alone force a closed causal curve | `GX.RegionShapes.not_whiteBlack` |
| E15. Gott's pair: two particles of cone angle `π` at distance `a`, relative rapidity `η`, in a flat spacetime | the lines are harmless one by one; a closed time-like curve exists iff `η ≠ 0` | `GX.GottPair.gott_pair`, `GX.GottPair.noCCC_particle` |
| E16. Gott's pair and the black hole have one condition | for cone angles `π` a hole triangle exists iff Gott's spacetime has a closed causal curve; the total momentum is the linear part of Gott's | `GX.GottHole.black_hole_iff_hasCCC`, `GX.GottHole.gott_black_hole`, `GX.GottHole.gott_holonomy` |
| E17. The collisions E3, E4, prolonged beyond a part of the line of the hole | three singular lines, all causal, and a closed time-like curve. It is owed to the line of the hole: any spacetime with such a line has one | `GX.BTZExtension.three_lines`, `GX.PhotonPair.PhotonTriangle.three_lines`, `GX.BTZExtension.exists_extension` |
| E18. Surfaces where a region between two circles has annuli on both sides | in S5 the graph alone does not exclude a cycle; the discs of S7 do | `GX.RegionGraph.exists_two_disks_needed` |

**A table for the course: all the doubles with two incoming particles** (by hand, assembled from three theorems of the library). With `Δ` as in S10, the third vertex `v₀` decides, and `Δ` is the second law of cosines continued through the light cone.

| `Δ` | `β₁ + β₂ > π` (deficits sum to less than `2π`) | `β₁ + β₂ < π` |
|---|---|---|
| `Δ < 1` | one particle of cone angle `2γ` leaves, `cos γ = Δ` (E2) | a third incoming particle of angle `2γ`, `cos γ = Δ`: a Big Crunch (E11) |
| `Δ = 1` | `v₀` is light-like: an extreme hole (not in Lean) | a cusp (not in Lean) |
| `Δ > 1` | a black hole, `cosh ℓ = Δ` (E3) | a black hole, the same |

If `β₁ + β₂ = π` then `Δ > 1` always: a black hole. This table contains situations 1, 2, 3, and situation 4 is the same with no vertex in `ℍ²`. In E2 the condition `γ + π < β₁ + β₂` says that the mass `1 − θ/2π` of the product is larger than the sum of the two masses.

---

## 4. The story

**The question.** Particles of a spacetime of constant curvature meet at a point. What can come out? The answer is on the sphere of the directions at the point, which carries a geometry with a hyperbolic past, a hyperbolic future, and a Lorentzian part between them; so the question is the classification of these spheres.

**What surprises.**
* There are four outcomes, and the list is rigid: if the directions of the past form a surface with a past and a future, both are discs and there is nothing else. No collision sends its products into two separate futures.
* When a black hole forms, the collision has *no future at all*: the particles meet and time stops for them. The line of the hole is space-like, and is not in the future of the collision.
* The dividing line between scattering and black hole is a topological property of a circle: does the projective structure of the horizon at infinity of the past make a full turn, or not? The total momentum decides it.
* The proof is about leaves and the order of `ℝ`. « Attracting » is used in the same way three times: everything turns a little more than it should.
* Positive masses do not prevent closed causal curves (pillow). Attraction does not create causality; it only makes causality rigid.

**What a naive reader would believe wrongly.**
* That a sphere with harmless singular points is causal (E6).
* That a black hole needs an exotic past: in E3 the past is a disc with two ordinary particles; in E4 it is a whole hyperbolic plane, without singular point.
* That « black hole » means here a horizon: no horizon and no region of no escape is defined. A black hole is a singular line with an empty future (future BTZ-like).
* That a future hole is in the future of the collision. « Future » is the type of the line.
* That the circle of photons has one projective structure: it has two, and they differ when light-like particles are on it (E4).
* That Gott's pair contradicts the theorem: its particles do not meet. When they do, with the same momenta, they make a black hole (E16). No map between the two spacetimes is claimed.

---

## 5. Generality: what the course can state

* **Curvature.** `e(Σ)`, its lines, its interactions, S3 (1), and the inclusions `⊆` of S2 hold for every real κ. The equalities of S2 and the small lengths of S3 (2) are proved for κ = −1.
* **Topology.** S8 and S9 need `Σ` closed and connected, not a sphere. In situation 4 `Σ` is proved to be a sphere. In situations 1 and 2 that `Σ` is a sphere is not stated in Lean; by hand it is immediate, discs being glued along circles in situation 1, and in situation 2 if `H` is planar. Situation 3 occurs on every closed hyperbolic surface.
* **Orientation** is never used.
* **Number.** Any number of particles, tachyons and light-like particles. Cone angles `≤ 2π` are enough for S7 (3).
* **S6** needs no sign at all. **S7 (3)** needs only that the closure of `H` is compact. **S9, holonomy**, from the side of `T`, needs no sign.
* **Situation 2 and the form of `bbsprop:hyphyp`.** The course should state S9, not the paper's proposition: « not onto » contains « `H̄` is not a disc », and the black holes made by particles.
* **Singular points may be regular points declared singular** in Lean; the course should forbid it in the definition, and lose nothing.

---

## 6. What is missing, by hand, or wrong in the paper

**Cited, not proved.**
* *Polyhedra of `HS³`* (§ 4, `bbsthm:converse`): a positive causal sphere with two hyperbolic regions and where each time-like line of the de Sitter region joins them is induced on a unique convex polyhedron of `HS³` if and only if its simple closed space-like geodesics have length `< 2π`. It is case D.2 of Theorem 1.3 of Schlenker, *Convex polyhedra in Lorentzian space-forms*, Asian J. Math. 5 (2001). Not in the library, and out of reach. As printed, uniqueness is false (by hand, N76 § 4) when there are only two singular points: every convex spherical triangle of perimeter `θ` gives a polyhedron whose boundary is the link of one particle of angle `θ`. « At least three singular points » is to be added. Whether « positive » of the paper is « convex » of Schlenker was not compared.
  In Lean there are only the definition of positive mass of a collision, `GX.SingularHSStructure.HasPositiveMass`, and the fact that the link of a particle has one simple closed space-like geodesic, of length its cone angle: `GX.GammaLinkCircle.DevData.link_simpleClosed_geodesic`.

**In the scaffold only** (without `sorry`, not read by the author, no mark).
* *Theorem M, products* (N4, M1 and M2): the holonomy of the circle of the past disc is the ordered product of those of its particles. `GX.theoremM`, **scaffold** `GXScaffold/Interaction/TheoremM.lean`. With both discs oriented by `Σ`, the relation is `hol(C₋) hol(C₊) = 1`, not equality.
* *Theorem M, the total angle* (M3, `Θ₋ = Θ₊` as real numbers): **strict** for a causal sphere in situation 1 all of whose singular points are massive particles, `GX.EndsProjective.projective_isomorphism`, `GX.EndsProjective.same_invariants` (same lifted holonomies, angle and degree). The form for any regular annulus, `GX.DSAnnulus.theta_eq_of_regular`, is in the scaffold. M4, with tachyons in the annulus, is not written.
* *Theorem G.* **Strict:** the outcome (S9), the holonomy of the hole, the examples. **Scaffold:** the passage from the total momentum `P_in ∈ PSL(2,ℝ)` to the lifted holonomy. `GX.types_of_pair`: for a hyperbolic region with cone angles `≤ 2π`, the lifted holonomy of its circle is hyperbolic or parabolic with a fixed point; or elliptic of angle in `]0, 2π[`; or `δ`. Then `GX.TheoremGData.outcome` (a hyperbolic or parabolic `P_in` gives black holes only) and `GX.TheoremGData.of_future` (if there is a future hyperbolic region, `P_in` is elliptic with `0 < Θ < 2π`, or there is no incoming particle). `types_of_pair` uses only strict tools, and is worth moving: it is step 7 of S8 read on holonomies.
  Two corrections to N5: a trivial `P_in` occurs with no particle in the past disc, and with light-like particles on the circle (E4); tachyons in `T` change the holonomy of the hole, not the outcome.
* *The relation (N)*, `f = δ^{1−a} P̃₁ ⋯ P̃_a`, is a hypothesis in the scaffold, proved by hand in N9. It is not needed for the outcome.
* *Notes only:* the laws of outcome 2 → 2 and 2 → 3 (N4, N5), which rest on a normalisation by Goldman, not checked.

**Not proved.**
* That a collision inside an arbitrary singular spacetime has the future given by S2 for curves defined without choosing a model: the independence of the model at an interaction is open in general (one `sorry`, **scaffold** `GXScaffold/BBS/InteractionClauseOpen.lean`). For the points of the lines it is proved.
* An example of situation 2 with a tachyon, of situation 3 with a cusp on a closed surface, of situation 4 with an extreme hole.
* That a cone angle `> 2π` breaks the classification: no example is known in the library.
* That with attracting tachyons « no closed causal curve in the regular part » excludes *all* closed causal curves through the tachyons. Only closed leaves are excluded (T3).
* That the spacetimes of E17 are Matschull's.
* (Another region.) The global theory of spacetimes with collisions, maximal extensions included, is § 6 of the paper: `GX.InteractionExists.exists_maximal_extension`, and uniqueness when no new collision is allowed, `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy` (N75 § 2).

**Wrong or imprecise in the paper.**
* l.1120–1125, « in other words, a singular HS-surface is causal if the following types are excluded »: false (E6).
* l.1069 and l.2044: it is not said whether closed causal curves may pass through the space-like singular points; if they may in `e(Σ)` and not in `Σ`, the lemma is false (E10).
* l.1080–1081, the metric of the future of the vertex is `−dt² + sin²t · g_hyp` on `]0, π[`, not `−dt² + cos²t · g_hyp` on `]0, +∞[`. The proof omits the curves that meet the light cone.
* l.896–921, « positive »: read literally, the sign is opposite to « attracting », and the theorem is then false on a sphere (E9). The author keeps « attracting » (DEC-388).
* l.2031–2038, the index formula allows a torus, and discs or spheres without hole; what excludes them is causality.
* l.2177–2193: as worded the cases are not exclusive; case (2) needs « exactly one hyperbolic region, and at least one de Sitter region ».
* l.2187: the « singular hyperbolic sphere » is the region with its cusps.
* l.2216–2217: « these components are discs » is obtained for the completions only; the theorem needs S7 for the regions themselves.
* l.2191, l.2037: on a causal surface two holes always come with a tachyon (E14). The text does not say it.
* l.2242–2247: the past of `q` must contain a closed fundamental domain in its interior, not in its closure (`GX.PrintedCut.closure_reading_fails`).
* l.1399–1402: Matschull's closed curves are in the spacetimes where the particles do *not* collide, or in an extension beyond the hole.

---

## 7. Proposed order, and pictures

The course has already, at this point, the links, « attracting », and the suspension of a circle. Two chapters are natural.

**Chapter A. The sphere of a collision.**
1. Singular HS-surfaces and their suspension (S1). Example at once: `HS²` and the suspension of one particle.
2. The future of a collision (S2); closed causal curves come from the de Sitter part (S3). Example: the Misner circle; then Gott's pair (E15), to say that the local theory does not see the distance.
3. Causal, positive (S4). The pillow just after the definition.
4. Doubles of triangles (T7): the doubles with two incoming particles and the table of `Δ`. It gives all the situations before the theorem, with a formula.

**Chapter B. What can come out.**
5. Photons, regions, the graph (S5).
6. The leaves of a de Sitter region are not trapped; two ends (T1, T2, T3, S6). The HS-torus as the counter-example.
7. The full turn, and the crossing of a circle (S7 (1), (2)); geodesics towards a photon, and discs (S7 (3)).
8. The classification (S8), nine steps of which seven are done; the counter-examples E8 and E9 for « attracting ».
9. Black holes (S9, S10): the total momentum; two massive particles; two photons; one table.
10. To go further: momentum and the total angle (Theorem M); convex polyhedra of `HS³` (cited); beyond the hole (E17).

Exercises: the pillow is a sphere; `Δ` and the law of cosines; the mass of the product in E2; E14; on the HS-torus the developing map of each circle is not onto.

**Pictures worth drawing.**
* The sphere `HS²` with its two discs, the annulus between, the two families of light rays; then the four situations as four spheres in the same style, each beside its graph (a segment of three vertices; a star; one point; one point).
* A light ray that returns to a transversal, and the closed causal curve it makes (T1).
* The strip `{x − 1 < y < x}`: a vertical leaf, and the end of the horizontal leaf that runs over a whole turn (S7 (1)); the same with a tachyon, a jump forward. It replaces the paper's figure of the return maps.
* The sector removed at a tachyon, and the two leaves on its two sides which come closer (T3).
* A hyperbolic region filled by the geodesics that end at one photon, and the first cone point (S7 (3)).
* The triangle with two vertices in the past, the third moving: inside the future disc, on the light cone, in the de Sitter annulus, as `η` increases. This is the picture of the chapter.
* The collision E3 in the spacetime: two lines which meet at `x`, the line of the hole leaving sideways, and nothing above `x`.
* The pillow, with its four points and its closed curve.
