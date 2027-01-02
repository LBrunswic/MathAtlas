# Knowledge base — working in `lean-gx`

Read `lean-causal/kb/INDEX.md` first: its house rules and pitfalls about mathlib at this pin apply
here (0004 names at this pin, 0005 build your own module, 0006 docstring contract, 0007
neighbourhoods not sequences, 0010 dot notation, 0011 never outrun the paper, 0015 graduation
checklist, 0016 namespace shadowing, 0018 charts and maximal atlases). The entries below are
gx-specific. One fact per entry; propose one when you finish.

| id | kind | entry |
|---|---|---|
| [0001](entries/0001-btz-terminology.md) | convention | gx's BTZ is BBS's *extreme* BTZ-like; BBS's BTZ-like is gx's `misner_btz` |
| [0002](entries/0002-pi1-product-order.md) | pitfall | mathlib's π₁ product runs the right factor first |
| [0003](entries/0003-polygonal-loops.md) | pattern | Relations among polygonal loops in a planar subspace need no explicit homotopy |
| [0004](entries/0004-annulus-and-winding.md) | pattern | The annulus lemma, and winding numbers as holonomies for counterexamples |
| [0005](entries/0005-cone-angle-invariance.md) | pattern | The cone angle of a conical model is an invariant of the apex |
| [0006](entries/0006-spherical-models.md) | pattern | The spherical models (`RaySphere`, `SpecialOrth`) and the Thurston suspension |
| [0007](entries/0007-thurston-atlas-transport.md) | pattern | Reusing `ConicStructure.mk_mem_sing` for the Thurston atlas: transport along `liftSO` |
| [0008](entries/0008-rw-motive-defeq-endpoints.md) | pitfall | `rw` fails on paths whose endpoints are defeq but not syntactic |
| [0009](entries/0009-van-kampen-chained.md) | pattern | A glued van Kampen invariant can be glued again: one gluing per bad point |
| [0010](entries/0010-infinitesimal-loops.md) | pattern | Detect an infinitesimal non-null loop with an invariant valued in a quotient group |
| [0011](entries/0011-maximal-atlas-morphism-tools.md) | pattern | Two tools for building cone spheres from charts of models (the football) |
| [0012](entries/0012-so3-from-frames.md) | pattern | Elements of SO(3) from matrices and orthonormal frames |
| [0013](entries/0013-chart-without-inverse.md) | pattern | A chart need not come with a continuous inverse: compactness gives it |
| [0014](entries/0014-xtheta-chart-on-open.md) | pattern | X_θ-charts onto a proper open subset of the model |
| [0015](entries/0015-doubled-convex-body.md) | pattern | A doubled convex body is 𝕊², through the gauge rescale |
| [0016](entries/0016-cone-charts-via-developing.md) | pattern | Comparing cone charts through the developing map |
| [0017](entries/0017-regular-is-cone-2pi.md) | pattern | A regular point is a cone point of angle 2π: rotate a chart onto the apex of C_{2π} |
| [0018](entries/0018-so-transitive-reflections.md) | pattern | SO(V) is transitive on the unit sphere (dim ≥ 2): compose two reflections |
| [0019](entries/0019-insertnth-removenth.md) | pitfall | Adding or removing a marked point: Fin.insertNth / Fin.removeNth, and one rfl per index |
| [0020](entries/0020-sph-polygon.md) | pattern | Convex spherical s-gons: GX.SphPolygon, built from the polar polygon inscribed in a circle |
| [0021](entries/0021-triangle-tools-are-generic.md) | pattern | TroyanovTriangle's generic lemmas sit in namespace GX.SphTriangle: reuse them for s-gons |
| [0022](entries/0022-star-polygon-double.md) | pattern | The double of a polygon, convex or not: GX.StarPolygon; reflex vertices via GX.StarFrames |
| [0023](entries/0023-union-of-convex-disc.md) | pattern | A union of two convex bodies with a common interior point is a closed disc |
| [0024](entries/0024-fin-cases-literal-pitfall.md) | pitfall | `fin_cases i` yields ⟨k, _⟩ indices that literal-index lemmas do not match |
| [0025](entries/0025-troyanov-condition-c.md) | pattern | Troyanov's condition of record is Theorem C's (GX.TroyanovAngleConditionC); the printed one is C plus χ' ≤ θ_j |
| [0026](entries/0026-troyanov-constructions-under-c.md) | pattern | The strict Troyanov constructions already work under Theorem C's condition; only s ≥ 5 with an angle above 2π is open |
| [0027](entries/0027-hs-d-is-gx-hs-d-raysphere-causal-minkows.md) | pattern | HS^d is GX.HS d = RaySphere (Causal.Minkowski d), acted on by Causal.Flat.lorentz d (GXScaffold.BBS. |
| [0028](entries/0028-rigidity-of-a-normalised-linear-action-o.md) | pattern | Rigidity of a normalised linear action on S(V): |
| [0029](entries/0029-transitivity-of-so-0-1-d-on-the-pieces-o.md) | pattern | Transitivity of SO_0(1,d) on the pieces of HS^d, d >= 2: |
| [0030](entries/0030-a-bbs-layer-module-outside-gx-btz-lorent.md) | pattern | A BBS-layer module outside GX/{BTZ,Lorentz}/ may not import Causal.* (scripts/causal_import_gate.py) |
| [0031](entries/0031-pitfall.md) | pitfall | Pitfall: |
| [0032](entries/0032-pitfall.md) | pitfall | Pitfall: |
| [0033](entries/0033-a-chartedspace-over-a-space-homeomorphic.md) | pattern | A ChartedSpace over a space homeomorphic to a charted one: |
| [0034](entries/0034-rays-over-singular-points-of-a-thurston.md) | pattern | Rays over singular points of a Thurston suspension are singular: |
| [0035](entries/0035-reading-a-e.md) | pattern | Reading a.e. |
| [0036](entries/0036-rotations-of-the-cone-c.md) | pattern | Rotations of the cone C_θ: |
| [0037](entries/0037-a-local-isomorphism-of-a-thurston-suspen.md) | pattern | A local isomorphism of a Thurston suspension fixing the centre is a suspension near O: |
| [0038](entries/0038-topological-rigidity-of-the-centre.md) | pattern | Topological rigidity of the centre: |
| [0039](entries/0039-what-remains-of-cex-start-singular-manif.md) | pattern | What remains of cex:start_singular_manifold_homeomorphic beyond Troyanov is exactly Aut(Σ) = {Id} (G |
| [0040](entries/0040-rp1-is-gx-rp1-mathlib-s-circle-the-line.md) | pattern | RP1 is GX.RP1 = mathlib's Circle, the line R z being z / conj z (GX.RP1.mk, mk_eq_mk_iff). |
| [0041](entries/0041-g-is-gx-gtilde-a-subgroup-of-circledeg1l.md) | pattern | G~ is GX.GTilde, a subgroup of CircleDeg1Lift units: |
| [0042](entries/0042-every-lift-of-g-in-sl-2-r-to-r-commutes.md) | pattern | Every lift of g in SL(2,R) to R commutes with t -> t + 1. |
| [0043](entries/0043-the-holonomy-of-an-rp1-circle-lifted-to.md) | pattern | The holonomy of an RP1-circle lifted to G~ is GX.HasLiftedHolonomy: |
| [0044](entries/0044-change-of-model-along-an-equivariant-map.md) | pattern | Change of model along an equivariant map q : |
| [0045](entries/0045-t-p-hs-2-is-causal-minkowski-2-quotiente.md) | pattern | T_p HS^2 is Causal.Minkowski 2 quotiented by R . |
| [0046](entries/0046-pitfall.md) | pitfall | Pitfall: |
| [0047](entries/0047-pitfall.md) | pitfall | Pitfall: |
| [0048](entries/0048-pitfall.md) | pitfall | Pitfall: |
| [0049](entries/0049-pitfall.md) | pitfall | Pitfall: |
| [0050](entries/0050-pitfall.md) | pitfall | Pitfall: |
| [0051](entries/0051-p-p-is-analytic-gx-isanalyticaction-link.md) | pattern | (Γ_p, ℓ(p)) is analytic (GX.isAnalyticAction_link, BBS/IPm). |
| [0052](entries/0052-2d-linear-algebra-in-t-p-hs-without-base.md) | pattern | 2D linear algebra in T_p HS² without bases: |
| [0053](entries/0053-explicit-elements-of-p-for-an-arbitrary.md) | pattern | Explicit elements of Γ_p for an arbitrary p. |
| [0054](entries/0054-pitfall.md) | pitfall | Pitfall: |
| [0055](entries/0055-pitfall.md) | pitfall | Pitfall: |
| [0056](entries/0056-coordinates-on-causal-minkowski-2.md) | pattern | Coordinates on Causal.Minkowski 2: |
| [0057](entries/0057-germs-at-0-of-s-p-s-w-in-hs-do-not-depen.md) | pattern | Germs at 0⁺ of s ↦ [p + s w] in HS² do not depend on the lift w (GX.eventually_rayNormalize_congr, r |
| [0058](entries/0058-s-has-two-components-reads-k-x-s-connect.md) | pattern | 'S has two components' reads {K / ∃ x ∈ S, connectedComponentIn S x = K} = {S₁, S₂}. |
| [0059](entries/0059-so-0-1-2-psl-2-r-is-gx-pslequivlorentz-t.md) | pattern | SO_0(1,2) ≅ PSL(2,R) is GX.pslEquivLorentz, through the spinor representation GX.spinLorentz (X ↦ g  |
| [0060](entries/0060-linearmap-det-on-causal-minkowski-2-is-v.md) | pattern | LinearMap.det on Causal.Minkowski 2 is vol3 of the images of e_t, e_x, e_y (GX.det_eq_vol3, through  |
| [0061](entries/0061-an-element-of-so-2-acting-on-euclideansp.md) | pattern | An element of SO(2) acting on EuclideanSpace ℝ (Fin 2) is multiplication by a unit complex number (G |
| [0062](entries/0062-to-restrict-a-chart-e.md) | pattern | To restrict a chart e : |
| [0063](entries/0063-which-piece-of-hs-a-point-of-an-hs-surfa.md) | pattern | Which piece of HS² a point of an HS-surface lies over is chart-independent: |
| [0064](entries/0064-in-hs-the-isotropic-projections-are-expl.md) | pattern | In HS² the isotropic projections are explicit. |
| [0065](entries/0065-pitfall.md) | pitfall | Pitfall: |
| [0066](entries/0066-pitfall.md) | pitfall | Pitfall: |
| [0067](entries/0067-pitfall.md) | pitfall | Pitfall: |
| [0068](entries/0068-lemma-f-s-g-toolkit-is-in-gxscaffold-int.md) | pattern | Lemma F's G~ toolkit is in GXScaffold.Interaction.FunnelGTilde: |
| [0069](entries/0069-a-parabolic-element-of-psl-2-r-has-exact.md) | pattern | A parabolic element of PSL(2,R) has exactly one fixed point on RP1: |
| [0070](entries/0070-pitfall.md) | pitfall | Pitfall: |
| [0071](entries/0071-pitfall.md) | pitfall | Pitfall: |
| [0072](entries/0072-a-continuous-integer-valued-function-on.md) | pattern | A continuous integer-valued function on R that vanishes at 0 vanishes everywhere: |
| [0073](entries/0073-d-s2-u-r-is-gx-dstilde-r-x-1-1-projected.md) | pattern | d~S2 u R+- is GX.DSTilde = R x [-1,1], projected by GX.dsCover |
| [0074](entries/0074-a-lifted-so0-1-2-equivariance-of-a-map-i.md) | pattern | A lifted equivariance into d~S2 u R+- acts by one element of G~ at every height |
| [0075](entries/0075-to-develop-a-map-of-a-simply-connected-s.md) | pattern | Developing a map of a simply connected space into an HS-surface |
| [0076](entries/0076-every-g-hs2-manifold-is-locally-path-con.md) | pattern | Every (G, HS2)-manifold is locally path-connected and semilocally simply connected |
| [0077](entries/0077-the-chart-of-isphotoncircle-rp1chartedsp.md) | pattern | The chart of IsPhotonCircle.rp1ChartedSpace is the HS-chart |
| [0078](entries/0078-projectively-isomorphic-rp1-circles-a-ho.md) | pattern | Projectively isomorphic RP1-circles have the same lifted holonomies and real angles |
| [0079](entries/0079-pitfall.md) | pitfall | Pitfall: |
| [0080](entries/0080-p-circles-are-classified-by-gx-rp1iso-if.md) | pattern | ℝP¹-circles are classified by GX.rp1Iso_iff_conj |
| [0081](entries/0081-the-universal-covering-p-p-is-gx-linkcov.md) | pattern | The universal covering ℝP̃¹ → ℓ(p) is GX.linkCover; lifting Γ_p to G̃ |
| [0082](entries/0082-a-hyperbolic-a-in-sl-2-is-conjugate-to-a.md) | pattern | A hyperbolic A in SL(2,ℝ) is conjugate to A⁻¹ by a traceless h |
| [0083](entries/0083-three-fixed-points-of-psl-2-on-p-force-1.md) | pattern | Three fixed points of PSL(2,ℝ) on ℝP¹ force 1 |
| [0084](entries/0084-at-p-in-ds-an-element-1-of-p-fixes-only.md) | pattern | At p in dS², an element ≠ 1 of Γ_p fixes only light-like rays |
| [0085](entries/0085-isomorphisms-of-gammalinkcircles-with-th.md) | pattern | Isomorphisms of GammaLinkCircles with the same p: destructure and subst |
| [0086](entries/0086-pitfall.md) | pitfall | Pitfall: |
| [0087](entries/0087-pitfall.md) | pitfall | Pitfall: |
| [0088](entries/0088-at-a-time-like-p-q-dsproj-is-positive-de.md) | pattern | At a time-like p, Q ∘ dsProj is positive definite and an eigen-ray forces ±id |
| [0089](entries/0089-at-a-light-like-p-p-is-unipotent-on-t-ph.md) | pattern | At a light-like p, Γ_p is unipotent on T_pHS² without a basis |
| [0090](entries/0090-the-topsl-bridge-for-a-lift-of-p-topsl-f.md) | pattern | The toPSL bridge for a lift of ρ ∈ Γ_p: toPSL f = pslMk (gammaToSL θ ρ) |
| [0091](entries/0091-pitfall.md) | pitfall | Pitfall: |
| [0092](entries/0092-sl-2-conjugacy-from-the-trace-and-the-fo.md) | pattern | SL(2,ℝ) conjugacy from the trace and the form slQuad A = det[v ∣ A v] |
| [0093](entries/0093-elliptic-or-central-f-in-g-is-h-r-angle.md) | pattern | Elliptic or central f in G̃ is h R̃(angle f) h⁻¹; lifting PSL conjugacies to G̃ |
| [0094](entries/0094-the-lift-with-a-fixed-point-of-1-s-0-1-i.md) | pattern | The lift with a fixed point of [[1, s], [0, 1]] is positive iff s < 0 |
| [0095](entries/0095-pitfall.md) | pitfall | Pitfall: |
| [0096](entries/0096-fin-two-induction-instead-of-the-set-wor.md) | pattern | fin_two_induction instead of the set workaround of kb/0071 |
| [0097](entries/0097-a-quotient-circle-j-f-is-gx-exists-gxquo.md) | pattern | A quotient circle J/⟨f⟩ is GX.exists_gxQuotientCircle |
| [0098](entries/0098-returning-a-p-p-circle-with-c-pt-p-from.md) | pattern | Returning a (Γ_p, ℓ(p))-circle with C.pt = p from an existential |
| [0099](entries/0099-pitfall.md) | pitfall | Pitfall: |
| [0100](entries/0100-pitfall.md) | pitfall | Pitfall: |
| [0101](entries/0101-pitfall.md) | pitfall | Pitfall: |
| [0102](entries/0102-a-lift-with-a-fixed-point-of-a-non-trivi.md) | pattern | A lift with a fixed point of a non-trivial A ∈ Γ_p at p ∈ dS²: GX.exists_gammaP_lift_fixed |
| [0103](entries/0103-a-p-p-circle-with-lifted-holonomy-g-gx-e.md) | pattern | A (Γ_p, ℓ(p))-circle with lifted holonomy δ²g: GX.exists_isLiftedDev_delta_sq_mul |
| [0104](entries/0104-stating-an-p-isomorphism-of-two-gammalin.md) | pattern | Stating an ℝP¹-isomorphism of two GammaLinkCircles' underlying circles inside an existential |
| [0105](entries/0105-l-is-gx-bisusp-l-with-gx-gammalinkcircle.md) | pattern | 𝔢(L) is GX.BiSusp L with GX.GammaLinkCircle.DevData.suspStructure |
| [0106](entries/0106-no-p-equivariant-product-chart-on-l-at-a.md) | pattern | No Γ_p-equivariant product chart on 𝔢(L) at a non-time-like p: build charts from one equivariant lift |
| [0107](entries/0107-pitfall.md) | pitfall | Pitfall: |
| [0108](entries/0108-pitfall.md) | pitfall | Pitfall: |
| [0109](entries/0109-continuity-on-gx-bisusp-at-regular-point.md) | pattern | Continuity on GX.BiSusp at regular points and at the apices |
| [0110](entries/0110-a-singular-hs-structure-is-gx-singularhs.md) | pattern | A singular HS-structure is GX.SingularHSStructure |
| [0111](entries/0111-the-arc-structure-of-p-at-p-ds-read-on-p.md) | pattern | The arc structure of ℓ(p) at p ∈ dS², read on ℝP̃¹: GX.arc_structure_of_deSitter |
| [0112](entries/0112-arguing-on-one-turn-of-p-reduce-into-a-a.md) | pattern | Arguing on one turn of ℓ(p): reduce into [a, a + 2) and split at a, b, a+1, b+1 |
| [0113](entries/0113-the-developed-image-of-a-degree-0-light.md) | pattern | The developed image of a degree-0 light-like link: GX.GammaLinkCircle.IsLiftedDev.null_degree_zero |
| [0114](entries/0114-i-l-l-or-from-the-values-of-the-developi.md) | pattern | i±(L) = L or ∅ from the values of the developing map |
| [0115](entries/0115-the-two-components-of-p-i-i-at-p-ds-gx-c.md) | pattern | The two components of ℓ(p) ∖ (i⁺ ∪ i⁻) at p ∈ dS²: GX.components_compl_ds |
| [0116](entries/0116-pitfall.md) | pitfall | Pitfall: |
| [0117](entries/0117-pitfall.md) | pitfall | Pitfall: |
| [0118](entries/0118-positivity-of-an-hs-singularity-or-singu.md) | pattern | Positivity of an HS-singularity or singular line: GX.GammaLinkCircle.IsPositive |
| [0119](entries/0119-a-positive-singular-hs-surface-gx-singul.md) | pattern | A positive singular HS-surface: GX.SingularHSStructure.IsPositive |
| [0120](entries/0120-the-cone-angle-of-a-p-p-circle-gx-gammal.md) | pattern | The cone angle of a (Γ_p, ℓ(p))-circle: GX.GammaLinkCircle.coneAngle |
| [0121](entries/0121-restricting-a-singular-hs-structure-to-a.md) | pattern | Restricting a singular HS-structure to an open set: GX.SingularHSStructure.restrictTo |
| [0122](entries/0122-pitfall.md) | pitfall | Pitfall: |
| [0123](entries/0123-isomorphism-invariance-of-a-property-of.md) | pattern | Isomorphism invariance of a property of GammaLinkCircles |
| [0124](entries/0124-p-at-a-non-time-like-p-is-a-one-paramete.md) | pattern | Γ_p at a non-time-like p is a one-parameter group |
| [0125](entries/0125-the-k-fold-cover-of-a-p-p-circle-islifte.md) | pattern | The k-fold cover of a (Γ_p, ℓ(p))-circle: IsLiftedDev.exists_kfold_cover |
| [0126](entries/0126-two-periodic-coverings-of-one-circle-dif.md) | pattern | Two periodic coverings of one circle differ by ψ with ψ(s+1) = ψ s ± 1 |
| [0127](entries/0127-a-branched-covering-of-suspensions-gx-is.md) | pattern | A branched covering of suspensions: GX.isBranchedCovering_susp_map |
| [0128](entries/0128-locpathconnectedspace-on-bisusp-l-from-i.md) | pattern | LocPathConnectedSpace on BiSusp L from IsTopologicalSurface |
| [0129](entries/0129-pitfall.md) | pitfall | Pitfall: |
| [0130](entries/0130-pitfall.md) | pitfall | Pitfall: |
| [0131](entries/0131-at-p-ds-every-n-so-1-2-with-n-p-p-is-an.md) | pattern | At p ∈ dS² every N ∈ SO₀(1,2) with N p = −p is an involution |
| [0132](entries/0132-lifting-an-orientation-reversing-map-of.md) | pattern | Lifting an orientation-reversing map of ℓ(p) to ℝP̃¹ |
| [0133](entries/0133-two-lifts-through-linkcover-of-the-same.md) | pattern | Two lifts through linkCover of the same map differ by a constant 2n |
| [0134](entries/0134-a-moved-isomorphism-of-p-p-circles-from.md) | pattern | A (moved) isomorphism of (Γ_p, ℓ(p))-circles from a lifted developing pair |
| [0135](entries/0135-two-open-intervals-with-p-ends-no-p-poin.md) | pattern | Two open intervals with P-ends, no P-point inside, that meet are equal: GX.Ioo_eq_of_ends |
| [0136](entries/0136-pitfall.md) | pitfall | Pitfall: |
| [0137](entries/0137-pitfall.md) | pitfall | Pitfall: |
| [0138](entries/0138-gx-isfuturetimelike-timeunit-restates-le.md) | convention | GX.isFutureTimelike_timeUnit restates lean-causal's, absent at lean-gx's pin |
| [0139](entries/0139-a-moved-p-isomorphism-transports-a-lifte.md) | pattern | A moved-p isomorphism transports a lifted developing pair |
| [0140](entries/0140-repelling-and-attracting-fixed-points-fr.md) | pattern | Repelling and attracting fixed points from the sign of g − id |
| [0141](entries/0141-write-the-set-of-nhdswithin-mono-explici.md) | pitfall | Write the set of nhdsWithin_mono explicitly |
| [0142](entries/0142-the-causal-relation-of-ds-2-in-hs-2-is-g.md) | pattern | The causal relation of dS² in HS² is GX.DSLe |
| [0143](entries/0143-to-exclude-cccs-use-gx.md) | pattern | To exclude closed causal curves, use an invariant time function |
| [0144](entries/0144-a-curve-in-e.md) | pattern | A curve in 𝔢(L) given by heights along the covering |
| [0145](entries/0145-at-p-in-ds-2-p-perp-span.md) | pattern | At p ∈ dS², p^⊥ = span(dsE0 p, jVec p) |
| [0146](entries/0146-any-property-of-the-developed-image-of-o.md) | pattern | Properties of one lifted pair's developed image are pair-independent |
| [0147](entries/0147-a-continuous-locally-injective-f.md) | pattern | A continuous locally injective f : ℝ → ℝ is monotone up to a sign |
| [0148](entries/0148-btz-embeddings-are-gx-isbtzembedding-on.md) | pattern | BTZ-embeddings are GX.IsBTZEmbedding on the bundled GX.E0Mfd |
| [0149](entries/0149-liouville-for-e-morphisms-of-manifolds-i.md) | pattern | Liouville for E₀-morphisms of manifolds in one line |
| [0150](entries/0150-ise0mor-is-an-abbrev-that-blocks-rw.md) | pitfall | IsE0Mor is an abbrev that blocks rw |
| [0151](entries/0151-the-inverse-of-a-bijective-e-morphism-is.md) | pattern | The inverse of a bijective E₀-morphism is an E₀-morphism |
| [0152](entries/0152-e0pushout-forgets-that-is-an-e-morphism.md) | pattern | E0Pushout records that ι₂ is an E₀-morphism |
| [0153](entries/0153-cauchy-maximality-of-reg-m-needs-no-surg.md) | pattern | Cauchy-maximality of Reg M needs no surgery |
| [0154](entries/0154-the-image-of-a-flat-cauchy-embedding-is.md) | pattern | The image of a flat Cauchy embedding is causally convex |
| [0155](entries/0155-an-e-comparison-without-angles-le-of-sma.md) | pattern | An E₀ comparison without angles: le_of_small_rad |
| [0156](entries/0156-ce-flate0-n-is-the-flat-causality.md) | pattern | CE (FlatE0 N) is the flat causality |
| [0157](entries/0157-a-blunt-spear-avoids-the-axis-along-caus.md) | pattern | A blunt spear avoids the axis along causal relations |
| [0158](entries/0158-inextensibility-of-regular-null-rays-in.md) | pattern | Inextensibility of regular null rays in a flat N is open |
| [0159](entries/0159-lift-a-closed-causal-curve-to-the-coveri.md) | pattern | Lift a closed causal curve to the covering when no invariant time function exists |
| [0160](entries/0160-the-regular-part-of-a-bi-suspension-is-s.md) | pattern | The regular part of a bi-suspension is S × ]0, π[ |
| [0161](entries/0161-on-a-single-l-a-ccc-exists-iff-l-is-misn.md) | pattern | On a single 𝔢(L), a CCC exists iff L is Misner |
| [0162](entries/0162-the-positive-sense-of-linkcover-is-vol3.md) | pattern | The positive sense of linkCover is vol3 x |
| [0163](entries/0163-a-boost-moves-the-future-time-like-direc.md) | pattern | A boost moves the future time-like directions up by the sign of ζ |
| [0164](entries/0164-cut-and-glue-along-a-light-like-ray-of-d.md) | pattern | Cut-and-glue along a light-like ray of dS² is IsCutGlueLink |
| [0165](entries/0165-cutglue-iscausalpast-is-gx-dsle-by-defin.md) | pattern | CutGlue.IsCausalPast is GX.DSLe by definition |
| [0166](entries/0166-an-injective-on-reg-e0-morphism-out-of-a.md) | pattern | Injectivity of a BTZ-embedding from Hausdorffness alone |
| [0167](entries/0167-the-codomain-restriction-of-an-e0-morphi.md) | pattern | isE0Mor_of_subtype, the converse of E0Spear.isE0Mor_corestrict_iff |
| [0168](entries/0168-c-b-for-a-btz-embedding-b-is-gx-pgcd-exi.md) | pattern | c ∘ b⁻¹ for a BTZ-embedding b is GX.Pgcd.exists_ext |
| [0169](entries/0169-sector-charts-are-in-btze0-s-maximal-a-e.md) | pattern | Sector charts lie in BTZE0's maximal a.e. atlas |
| [0170](entries/0170-rigidity-at-a-regular-limit-point-in-a-f.md) | pattern | Rigidity at a regular limit point in a flat target |
| [0171](entries/0171-the-strict-e0surgery-exists-spearsurgery.md) | pattern | The strict spear-surgery lemmas need only Cauchy plus the C¹ rim |
| [0172](entries/0172-locally-finite-spears-from-a-compact-exh.md) | pattern | Locally finite spears from a compact exhaustion |
| [0173](entries/0173-the-spear-data-need-only-iscauchysurface.md) | pattern | The spear data need only IsCauchySurface and RimC1 |
| [0174](entries/0174-one-continuity-lemma-for-an-e-morphism-w.md) | pattern | One continuity lemma for an E₀-morphism, with no HasGroupoid |
| [0175](entries/0175-the-chart-step-of-btz-5-is-gx-ppcmhausdo.md) | pattern | The chart step of btz §5 is GX.PpcmHausdorff.exists_ext_of_graphCluster |
| [0176](entries/0176-t-btz-pgcd-dom-gh-is-closed-in-substance.md) | pattern | T-btz-pgcd-dom-gh is closed in substance by PpcmHausdorff.globallyHyperbolicOn_maxDom |
| [0177](entries/0177-every-point-of-an-e0-manifold-has-a-char.md) | pattern | Every point of an E₀-manifold has a maximal-atlas chart landing in 𝔼₀ |
| [0178](entries/0178-lt-twins-of-spear-lean-s-transfer-lemmas.md) | pattern | lt twins of Spear.lean's transfer lemmas |
| [0179](entries/0179-a-chart-of-the-maximal-atlas-followed-by.md) | pattern | A chart of the maximal atlas followed by an element of G is in the maximal atlas |
| [0180](entries/0180-sigma-cauchy-in-reg-m-needs-neither-comp.md) | pattern | Sigma* Cauchy in Reg M needs neither compactness nor finiteness |
| [0181](entries/0181-the-strict-e0surgery-surgerydata-iscauch.md) | pattern | The strict isCauchySurface_sigmaStar asks for more than it needs |
| [0182](entries/0182-parabolic-holonomy-at-a-regular-limit-po.md) | pattern | Parabolic holonomy at a regular limit point without comparing two sector charts |
| [0183](entries/0183-before-stating-an-auxiliary-in-extensibi.md) | pattern | Carry 0 < R in auxiliary lemmas over a blunt spear chart |
| [0184](entries/0184-gluing-two-e0-manifolds-along-a-btz-embe.md) | pattern | Gluing two E0-manifolds along a BTZ-embedding φ : D → M₂ of an open D ⊆ M₁ with BTZ comple |
| [0185](entries/0185-an-e0-manifold-covered-by-the-images-of.md) | pattern | An E0-manifold covered by the images of two BTZ-embeddings of globally hyperbolic manifold |
| [0186](entries/0186-minimality-of-a-common-over-btz-extensio.md) | pattern | Minimality of a common over-BTZ-extension built as a gluing is the universal property Caus |
| [0187](entries/0187-to-break-an-import-cycle-without-renamin.md) | pattern | To break an import cycle without renaming, move declarations into a base file while keepin |
| [0188](entries/0188-the-strict-surgerydata-isspacelikelipsch.md) | pattern | The strict SurgeryData.isSpacelikeLipschitzAt_cusp_interior/_rim and the logRad stack (abs |
| [0189](entries/0189-on-the-rim-r-r-of-a-spear-the-printed-e0.md) | pattern | On the rim r = R of a spear the printed E0 metric -2dtau dr + dr^2 + r^2 dtheta^2 is R^2 d |
| [0190](entries/0190-completeness-of-sigma-reduces-to-cauchy.md) | pattern | Completeness of Sigma* reduces to « Cauchy tail in a compact of M » (LFSurgeryData.tendsto |
| [0191](entries/0191-the-union-of-a-chain-of-btz-extensions-o.md) | pattern | The union of a chain of BTZ-extensions of M lives in Type 0 as a set of germs comap ι (𝓝 x |
| [0192](entries/0192-gx-btzmax-globallyhyperbolic-of-icover.md) | pattern | A cover by images of GH BTZ-embeddings is GH (globallyHyperbolic_of_iCover) |
| [0193](entries/0193-a-union-of-a-chain-of-open-embeddings-wi.md) | pattern | A union of a chain of open embeddings with the final topology, plus Causal.CBG.gluedCharte |
| [0194](entries/0194-with-zorn-a-maximal-gh-btz-extension-is.md) | pattern | With Zorn, a maximal GH BTZ-extension is universal through GX.Ppcm.btz_ppcm and inextensib |
| [0195](entries/0195-e0groupoid-contains-no-reflection.md) | pattern | e0Groupoid contains no reflection |
| [0196](entries/0196-isom-e0-as-a-e.md) | pattern | isom(E₀) as a.e. morphisms and as an e0Groupoid element |
| [0197](entries/0197-from-the-singulargx-framework-to-e0group.md) | pattern | From the SingularGX framework to e0Groupoid |
| [0198](entries/0198-gx-btzisom-mem-e0groupoid-of-charts.md) | pattern | GX.BTZIsom.mem_e0Groupoid_of_charts |
| [0199](entries/0199-gx-btzisom-isregularon-reg-of-islocalhom.md) | pattern | GX.BTZIsom.isRegularOn_reg_of_isLocalHomeomorph |
| [0200](entries/0200-the-link-of-a-wedge-a-b-of-p-removed-and.md) | pattern | The link of a wedge [a, b] of ℓ(p) removed and glued back by h ∈ Γ_p is GX.GammaLinkCircle |
| [0201](entries/0201-at-a-non-time-like-p-a-wedge-with-no-dir.md) | pattern | At a non-time-like p, a wedge with no direction fixed by h is shorter than half a turn (GX |
| [0202](entries/0202-positivity-read-in-the-gluing-map-conven.md) | pattern | Positivity read in the gluing-map convention (OQ-144) |
| [0203](entries/0203-the-element-of-x-sending-a-null-q-into-q.md) | pattern | The element of Γ_x sending a null q₁ into ℝ₊ q₂ (B(x,q₁)B(x,q₂) > 0) |
| [0204](entries/0204-cramer-s-identity-in-1-2-vol3-a-b-c-z-b.md) | pattern | Cramer's identity in ℝ^{1,2}: vol3 a b c • z = B(z,a) • b ×ₗ c + B(z,b) • c ×ₗ a + B(z,c) |
| [0205](entries/0205-inside-namespace-gx-a-bare-minkq-resolve.md) | pitfall | inside namespace GX a bare minkQ resolves to GX.minkQ (on ℝ × ℂ), not Causal.Flat.minkQ; w |
| [0206](entries/0206-gammalinkcircle-coneangle-eq-h-hd-on-a-c.md) | pitfall | GammaLinkCircle.coneAngle_eq hθ hD on a circle GammaLinkCircle.mk p cs hcs hL times out at |
| [0207](entries/0207-the-causal-pin-of-lean-gx-is-51cbb00-202.md) | pattern | The Causal pin of lean-gx is 337f2ca4 (2026-12-29) |
| [0208](entries/0208-btzcor-common-reg-needs-no-richardsinput.md) | pattern | btzcor:common_reg needs no RichardsInput |
| [0209](entries/0209-a-bijective-ise0mor-f-is-a-homeomorphism.md) | pattern | A bijective IsE0Mor F is a homeomorphism via (Equiv.ofBijective F hb).toHomeomorphOfContin |
| [0210](entries/0210-the-cauchy-maximal-extension-of-a-gh-e0.md) | pattern | The Cauchy-maximal extension of a GH E0-manifold as a bundled E0Mfd with IsE0CauchyMaximal |
| [0211](entries/0211-the-image-of-a-cauchy-embedding-of-e0-ma.md) | pattern | The image of a Cauchy embedding of E0-manifolds is causally convex |
| [0212](entries/0212-btz-maximality-as-surjectivity.md) | pattern | BTZ-maximality as surjectivity |
| [0213](entries/0213-causal-flat-chartsys-2-t-t-reg-m-and-gx.md) | pattern | Causal.Flat.chartSys 2 T (T ⊆ Reg M) and GX.e0SliceSys S agree definitionally on common po |
| [0214](entries/0214-a-spear-s-rim-is-spearsurgerydatum-rimpt.md) | pattern | A spear's rim is SpearSurgeryDatum.rimPt φ = ψ(τ_Σ(R e^{iφ}), R e^{iφ}) |
| [0215](entries/0215-the-flat-chart-of-reg-m-along-the-rim-is.md) | pattern | The flat chart of Reg M along the rim is g • nullToMink (btzPaperNull (τ(φ), R, φ + k)) ne |
| [0216](entries/0216-a-curve-of-a-length-space-through-a-clos.md) | pattern | A curve of a length space through a closed set |
| [0217](entries/0217-path-surgery-without-concatenating-paths.md) | pattern | Path surgery without concatenating paths |
| [0218](entries/0218-finset-stronginduction-with-induction-f.md) | pattern | Finset.strongInduction with `induction F using Finset.strongInduction with / H F ih` pays  |
| [0219](entries/0219-to-break-an-import-cycle-state-the-downs.md) | pattern | To break an import cycle, state the downstream lemma with the upstream facts as hypotheses |
| [0220](entries/0220-a-hausdorff-chartedspace-x-with-hasgroup.md) | pattern | A Hausdorff ChartedSpace ℝ X with HasGroupoid X (gxGroupoid (Multiplicative ℝ) ℝ) has Lind |
| [0221](entries/0221-sing-of-any-e-manifold-is-a-chartedspace.md) | pattern | sing₀ of any E₀-manifold is a ChartedSpace ℝ with a translation structure |
| [0222](entries/0222-gx-btzmax-richardsinput-gx-btzline-count.md) | pattern | GX.BTZMax.RichardsInput ↔ GX.BTZLine.CountableLinesInput (richardsInput_iff_countableLines |
| [0223](entries/0223-translation-action.md) | pattern | Translation action |
| [0224](entries/0224-space-like-geodesics-of-a-singular-hs-su.md) | pattern | Space-like geodesics of a singular HS-surface are GX.SingularHSStructure.IsSpacelikeGeodes |
| [0225](entries/0225-a-time-like-frame-at-p.md) | pattern | A time-like frame at p ∈ ℍ²± |
| [0226](entries/0226-the-cone-angle-at-a-time-like-p-as-an-ex.md) | pattern | The cone angle at a time-like p as an explicit rotation angle |
| [0227](entries/0227-curves-of-the-regular-part-of-l-lift-to.md) | pattern | Curves of the regular part of 𝔢(L) lift to ℝ × ]0, π[ through GX.BiSusp.base (continuous o |
| [0228](entries/0228-continuous-angles-of-maps-into-0-or-circ.md) | pattern | Continuous angles of maps into ℂ ∖ 0 or Circle |
| [0229](entries/0229-directions-from-a-time-like-point-separa.md) | pattern | Directions from a time-like point separate the boundary |
| [0230](entries/0230-the-holonomy-of-reg-m-around-a-btz-point.md) | pattern | The holonomy of Reg M around a BTZ point is GX.BTZAdm.holonomy_circleLoop (rho = g * btzHo |
| [0231](entries/0231-points-paths-and-universalcover-elements.md) | pattern | Points, paths and UniversalCover elements of Reg M must be typed e0RegMFlat M, not the sub |
| [0232](entries/0232-btzpaperdev-is-an-open-map-on-any-open-s.md) | pattern | btzPaperDev is an open map on any open subset of {r > 0} |
| [0233](entries/0233-gx-btzisom-gshift-0-c-is-btzhol-0-c-1-gx.md) | pattern | GX.BTZIsom.gShift 0 c is (btzHol 0 c)^-1 (GX.BTZAdm.gShift_zero_inv); tangency of translat |
| [0234](entries/0234-the-existence-of-the-maximal-btz-extensi.md) | pattern | The existence of the maximal BTZ-extension on the narrowed input is GX.BTZMax.btz_ext_of_c |
| [0235](entries/0235-matching-a-btz-line-with-a-spear-chart-s.md) | pattern | Matching a BTZ line with a spear chart's axis is already in the strict library |
| [0236](entries/0236-causal-convexity-of-an-open-set-containi.md) | pattern | Causal convexity of an open set containing a causally convex A whose extra points are BTZ |
| [0237](entries/0237-barbot-in-2-1-for-a-holonomy-group.md) | pattern | Barbot in 2+1 for a holonomy group |
| [0238](entries/0238-the-metabelian-criterion-gx-btzadm-ismet.md) | pattern | The metabelian criterion GX.BTZAdm.isMetabelianOn_of_sign |
| [0239](entries/0239-stabilizer-of-a-spacelike-vector-in-so-0.md) | pattern | Stabilizer of a spacelike vector in SO_0(1,2) is abelian (GX.BTZAdm.frame_commute_of_fix); |
| [0240](entries/0240-lean-gx-s-pinned-causal-did-not-have-acd.md) | pattern | lean-gx's pinned Causal did not have ACDProof / MaxUnipProof / BieberbachProof built; `lak |
| [0241](entries/0241-to-refute-metabelianity-of-a-presented-g.md) | pattern | To refute metabelianity of a presented group, surject onto FreeGroup (Fin 2) via Presented |
| [0242](entries/0242-relator-checks-under-presentedgroup-togr.md) | pattern | Relator checks under PresentedGroup.toGroup |
| [0243](entries/0243-to-share-proofs-between-a-finite-and-a-l.md) | pattern | To share proofs between a finite and a locally finite family of spears, state them over th |
| [0244](entries/0244-behaviour-preservation-across-a-move-can.md) | pattern | Behaviour preservation across a move can be checked mechanically while the old .olean file |
| [0245](entries/0245-when-inserting-a-block-before-a-docstrin.md) | pattern | When inserting a block before a docstring anchor, the `omit … in` line above the docstring |
| [0246](entries/0246-the-e0-structure-of-flate0-e0regmflat-n.md) | pattern | The E0-structure of FlatE0 (e0RegMFlat N) is that of the open set E0LM.e0RegM N |
| [0247](entries/0247-an-isometric-embedding-e0regmflat-m-e0re.md) | pattern | An isometric embedding e0RegMFlat M → e0RegMFlat N is an E0-morphism of the regular open s |
| [0248](entries/0248-a-graph-whose-development-d-g-r-theta-r.md) | pattern | A graph whose development D(g(r,theta), r, theta) is a Causal.Flat.SpacelikeDevelopment is |
| [0249](entries/0249-for-a-curve-gamma-with-eventually-non-ti.md) | pattern | For a curve Gamma with eventually non-timelike chords, the velocity is non-timelike (GX.E0 |
| [0250](entries/0250-in-a-completeness-by-contradiction-argum.md) | pattern | In a completeness-by-contradiction argument on Causal.Flat.PulledLength F, Causal.Flat.Spa |
| [0251](entries/0251-open-bridge-wanted-by-t-btz-cauchy-spear.md) | pattern | Open bridge, wanted by T-btz-cauchy-spear and to make lem_surface_complete_two a corollary |
| [0252](entries/0252-flat-transport-along-a-bijective-isometr.md) | pattern | Flat transport along a bijective isometric embedding now exists for all of GH (lean-causal |
| [0253](entries/0253-an-e0-morphism-restricts-to-a-flat-local.md) | pattern | An E0-morphism restricts to a flat local isometry of the regular parts (GX.BTZCauchyEasy.i |
| [0254](entries/0254-pathlength-eq-of-local-generalizes-lean.md) | pattern | pathLength_eq_of_local generalizes lean-causal's pathLength_pulled_eq_of_local to two arbi |
| [0255](entries/0255-causal-flat-spacelikedevelopment-f-is-a.md) | pattern | Causal.Flat.SpacelikeDevelopment F is a no-boundary notion |
| [0256](entries/0256-no-boundary-test-without-invariance-of-d.md) | pattern | No-boundary test without invariance of domain |
| [0257](entries/0257-the-c-1-bridge.md) | pattern | The C^1 bridge |
| [0258](entries/0258-pulled-length-is-monotone-under-inclusio.md) | pattern | Pulled length is monotone under inclusion of the domain |
| [0259](entries/0259-t-btz-cauchy-spear-must-not-ask-spacelik.md) | pattern | T-btz-cauchy-spear must not ask SpacelikeDevelopment (graphDev tau_0 R) |
| [0260](entries/0260-rigidity-of-a-flat-e0-morphism-on-the-un.md) | pattern | Rigidity of a flat E0-morphism on the universal cover |
| [0261](entries/0261-a-curve-off-the-axis-lifts-to-the-univer.md) | pattern | A curve off the axis lifts to the universal cover inside one component (open-closed argume |
| [0262](entries/0262-a-blunt-spear-chart-into-a-flat-n-has-no.md) | pattern | A blunt spear chart into a flat N has no limit along ANY continuous curve of bspear v R wi |
| [0263](entries/0263-a-spacelikedevelopment-over-a-domain-wit.md) | pattern | A SpacelikeDevelopment over a domain with boundary (such as the closed strip (0,R]xR) is i |
| [0264](entries/0264-flate0-n-chart-lemma.md) | pattern | FlatE0 N chart lemma |
| [0265](entries/0265-the-development-btzpaperdev-is-globally.md) | pattern | The development btzPaperDev is globally injective on r > 0 |
| [0266](entries/0266-restricting-isspacelikelipschitzin-to-a.md) | pattern | Restricting IsSpacelikeLipschitzIn to a smaller open set |
| [0267](entries/0267-comparing-the-induced-length-of-n-with-t.md) | pattern | Comparing the induced length of Σ ⊆ N with the pulled length of a parametrisation |
| [0268](entries/0268-to-turn-a-sequence-with-summable-step-le.md) | pattern | To turn a sequence with summable step lengths into a continuous curve (for curve-based no- |
| [0269](entries/0269-when-a-shared-structure-is-already-expor.md) | pattern | When a shared structure is already exported (here E0Surgery.LFSpears), add a missing prope |
| [0270](entries/0270-if-a-corollary-must-keep-a-hypothesis-it.md) | pattern | If a corollary must keep a hypothesis its general form no longer needs (SurgeryData.isCauc |
| [0271](entries/0271-to-give-a-two-piece-glued-atlas-causal-c.md) | pattern | To give a two-piece glued atlas (Causal.CBG.gluedChartedSpace over Bool) its groupoid, use |
| [0272](entries/0272-when-a-piece-family-s-types-are-only-def.md) | pattern | When a piece family's types are only definitionally the Gluing's (pushPiece M N false = Fl |
| [0273](entries/0273-a-graduation-s-preservation-check-needs.md) | pattern | A graduation's preservation check needs no saved old oleans |
| [0274](entries/0274-for-an-indexed-glued-atlas-causal-cbg-gl.md) | pattern | For an indexed glued atlas (Causal.CBG.gluedChartedSpace over a chain/family), prove each  |
| [0275](entries/0275-a-per-module-behaviour-preservation-prob.md) | pattern | A per-module behaviour-preservation probe is the T-btz-trace-graduate probe_source with mo |
| [0276](entries/0276-to-compare-two-suspensions-near-their-ap.md) | pattern | To compare two suspensions near their apices, lift the punctured cone L̃ × ]0, δ[ (paramet |
| [0277](entries/0277-g-p-p-for-an-apex-reading.md) | pattern | G p = p′ for an apex reading |
| [0278](entries/0278-the-degree-of-a-p-p-circle-is-gx-linktyp.md) | pattern | The degree of a (Γ_p, ℓ(p))-circle is GX.LinkType.degree. Read it off any oriented lifted  |
| [0279](entries/0279-a-lift-d-of-the-developing-map-of-given.md) | pattern | A lift D of the developing map of given developing data Δ (GX.GammaLinkCircle.DevData.exis |
| [0280](entries/0280-hs-isomorphisms-of-singular-hs-structure.md) | pattern | HS-isomorphisms of singular HS-structures compose and invert (GX.SingularHSStructure.IsIso |
| [0281](entries/0281-the-corrected-light-like-arcs-of-bbs-3-3.md) | pattern | The corrected light-like arcs of BBS § 3.3.2 are GX.iPlusR / GX.iMinusR (IPmRulings), = in |
| [0282](entries/0282-to-turn-a-statement-about-a-component-k.md) | pattern | To turn a statement about a component K of a complement into one about K ∩ S |
| [0283](entries/0283-the-kappa-model-of-dec-214-is-gxscaffold.md) | pattern | The kappa-model of DEC-214 is GXScaffold.BBS.KappaModel |
| [0284](entries/0284-kmetric-kappa-v-v0-2-kappa-q-v-w-serves.md) | pattern | kMetric kappa v = v0^2 / kappa + Q(v_w) serves every kappa because Lean's x / 0 = 0 and ta |
| [0285](entries/0285-det-of-a-rotation-in-a-coordinate-2-plan.md) | pattern | det of a rotation in a coordinate 2-plane |
| [0286](entries/0286-pitfall.md) | pattern | Pitfall |
| [0287](entries/0287-differentiate-piecewise-cos-sqrt-z-cosh.md) | pattern | Differentiate piecewise cos sqrt z / cosh sqrt(-z) through explicit per-sign formulas (GX |
| [0288](entries/0288-h-e-l-is-gx-gammalinkcircle-devdata-hypp.md) | pattern | H±(e(L)) is GX.GammaLinkCircle.DevData.hypPart Δ b (b = true future), the cov-image of hyp |
| [0289](entries/0289-to-count-components-of-a-set-exhibit-a-p.md) | pattern | To count components of a set, exhibit a partition into open connected pieces |
| [0290](entries/0290-which-segments-v-meet-h2-at-a-non-time-l.md) | pattern | Which segments 𝔢(v) meet H2± at a non-time-like p |
| [0291](entries/0291-the-arcs-of-i-on-p-without-a-holonomy.md) | pattern | The arcs of i± on ℝP̃¹ without a holonomy |
| [0292](entries/0292-a-lift-g-g-with-a-fixed-point-fixes-the.md) | pattern | A lift g ∈ G̃ with a fixed point fixes the lift of every direction its Γ_p-element fixes |
| [0293](entries/0293-to-get-a-lifted-pair-along-given-develop.md) | pattern | To get a lifted pair along given developing data in the orientation you need, reverse the  |
| [0294](entries/0294-two-developing-data-of-one-gamma-p-l-p-c.md) | pattern | Two developing data of one (Gamma_p, l(p))-circle |
| [0295](entries/0295-the-existential-over-devdata-in-issingul.md) | pattern | The existential over DevData in IsSingularHSSurface and IsApexLink can be made universal |
| [0296](entries/0296-for-an-angle-in-the-closed-upper-half-pl.md) | pattern | For an angle in the closed upper half-plane use GX.upAngle (arccos of X / sqrt(X^2+Y^2)) |
| [0297](entries/0297-a-continuous-1-periodic-function-descend.md) | pattern | A continuous 1-periodic function descends along a periodic covering |
| [0298](entries/0298-pitfall.md) | pattern | Pitfall |
| [0299](entries/0299-the-developed-image-of-an-h-equivariant.md) | pattern | The developed image of an h-equivariant lift D  |
| [0300](entries/0300-rp1-circles-are-classified-by-their-lift.md) | pattern | RP1-circles are classified by their lifted holonomy |
| [0301](entries/0301-no-gx-dsannulus-with-theta-2pi-exists-in.md) | pattern | No GX.DSAnnulus with Theta != 2pi exists in the library |
| [0302](entries/0302-positivity-of-record-dec-232-is-gx-gamma.md) | pattern | Positivity of record (DEC-232) is GX.GammaLinkCircle.IsPositiveGlue / GX.SingularHSStructu |
| [0303](entries/0303-linktype-spacelike-true-lightlike-b-true.md) | pattern | LinkType.spacelike true / lightlike b true are library-positive, i.e. negative in the conv |
| [0304](entries/0304-gluing-pieces-of-a-g-space-along-a-g-x-m.md) | pattern | Gluing pieces of a G-space along a (G,X)-manifold's chart changes |
| [0305](entries/0305-the-key-lemma-for-the-quotient-topology.md) | pattern | The key lemma for the quotient topology of a gluing is GX.GXGlue.isOpen_chartFun_preimage |
| [0306](entries/0306-a-type-synonym-def-t-hs-d-carrying-a-sec.md) | pattern | A type synonym `def T := HS d` carrying a second ChartedSpace instance avoids a ChartedSpa |
| [0307](entries/0307-so-1-2-in-lean-gx-is-gx-so12-scaffold-gx.md) | pattern | SO(1,2) in lean-gx is GX.so12 (scaffold/GXScaffold/BBS/PPSO12.lean) |
| [0308](entries/0308-to-prove-a-time-orientation-free-version.md) | pattern | To prove a time-orientation-free version of an SO₀(1,2) argument, check where `lorentz` is |
| [0309](entries/0309-the-half-turn-s-u-gx-negrefl.md) | pattern | The half-turn −s_u (GX.negRefl |
| [0310](entries/0310-an-so0-1-d-equivariant-ray-preserving-ho.md) | pattern | An SO0(1,d)-equivariant, ray-preserving homeomorphism R^{1,d} ~ E_kappa(p0) for every kapp |
| [0311](entries/0311-a-radius-on-e-sigma-that-is-linear-along.md) | pattern | A radius on e*(Sigma) that is linear along the rays is sum_i rho_i(x) //Xi^-1(c_i z)// (GX |
| [0312](entries/0312-the-quotient-over-a-finite-atlas-is-a-co.md) | pattern | The quotient over a finite atlas is a cone only under bounded chart changes (GX.KAtlas.Bou |
| [0313](entries/0313-kernel-deterministic-timeout.md) | pattern | Kernel deterministic timeout |
| [0314](entries/0314-every-chart-c-of-the-maximal-atlas-of-a.md) | pattern | Every chart c of the maximal atlas of a (Gamma_p, l(p))-circle has a canonical Delta-lift  |
| [0315](entries/0315-the-quotient-topology-of-a-gluing-of-clo.md) | pattern | The quotient topology of a gluing of closed cones at the vertex depends on the atlas. With |
| [0316](entries/0316-to-build-a-gluing-with-extra-vertices-wi.md) | pattern | To build a gluing with extra vertices without proving an equivalence relation, quotient by |
| [0317](entries/0317-a-neighbourhood-of-an-apex-of-bisusp-s-s.md) | pattern | A neighbourhood of an apex of BiSusp S (S compact) contains a tube {t < ε} |
| [0318](entries/0318-an-isomorphism-of-p-p-circles-through-a.md) | pattern | An isomorphism of (Γ_p, ℓ(p))-circles through a move B gives a global HS-isomorphism of su |
| [0319](entries/0319-degree-0-apex-reading-at-de-sitter-apice.md) | pattern | Degree-0 apex reading at de Sitter apices |
| [0320](entries/0320-every-move-g-p-p-keeps-the-sign-of-the-c.md) | pattern | Every move G • p = p′ keeps the sign of the chirality of space-like directions |
| [0321](entries/0321-misner-circles-with-a-chirality.md) | pattern | Misner circles with a chirality |
| [0322](entries/0322-at-p-ds-an-element-of-p-fixing-a-vector.md) | pattern | At p ∈ dS², an element of Γ_p fixing a vector off ℝp is 1 (GX.eq_one_of_apply_eq_self_of_d |
| [0323](entries/0323-comparing-two-apex-links.md) | pattern | Comparing two apex links |
| [0324](entries/0324-lifted-holonomy-delta-2-is-regular-at-ev.md) | pattern | Lifted holonomy delta^2 is regular at every p |
| [0325](entries/0325-pitfall.md) | pattern | Pitfall |
| [0326](entries/0326-pitfall.md) | pattern | Pitfall |
| [0327](entries/0327-a-singular-kappa-spacetime-bbsdef-singul.md) | pattern | A singular kappa-spacetime (bbsdef:singular_ads_spacetime_manifold) is GX.IsSingularKSpace |
| [0328](entries/0328-e-sigma-for-a-singular-sigma-needs-a-rad.md) | pattern | e(Sigma) for a singular Sigma needs a radial trivialisation |
| [0329](entries/0329-e-sigma-minus-its-singular-set-is-homeom.md) | pattern | e(Sigma) minus its singular set is homeomorphic to gx's KSuspReg kappa 2 B.RegSurf (Lifted |
| [0330](entries/0330-pitfall.md) | pattern | Pitfall |
| [0331](entries/0331-to-compare-a-gxglue-point-across-two-cha.md) | pattern | To compare a GXGlue point across two charts, rewrite it with GXGlue.mk_chartFun and apply  |
| [0332](entries/0332-lift-existence-for-singular-hs-surfaces.md) | pattern | Lift existence for singular HS-surfaces is GX.IsSingularHSSurface.exists_lifted (Σ paracom |
| [0333](entries/0333-to-glue-positive-lifts-v-c-across-hs-cha.md) | pattern | To glue positive lifts V = c·χ across HS-charts, take V = exp(∑ ρ_i log λ_i)·χ, with ρ a p |
| [0334](entries/0334-liftedsingularhsstructure-chart-eventual.md) | pattern | LiftedSingularHSStructure.chart_eventually_of_lift in the strict SingularAdS lives in a se |
| [0335](entries/0335-a-translation-of-x-kappa-along-the-geode.md) | pattern | A translation of X_kappa along the geodesic through p0 in direction P (any kappa, any type |
| [0336](entries/0336-det-of-id-u-o-f-on-a-finite-free-module.md) | pattern | det of id + U o F on a finite free module |
| [0337](entries/0337-time-orientation-of-an-element-of-a-cont.md) | pattern | Time orientation of an element of a continuous path from 1 preserving F_kappa and the metr |
| [0338](entries/0338-maps-of-susp-bisusp-l-fibred-over-l.md) | pattern | Maps of susp(BiSusp L) fibred over L |
| [0339](entries/0339-the-singular-line-point-of-record-is-gx.md) | pattern | The singular-line point of record is GX.SingularChartStructure.IsSingLinePointVia A x Delt |
| [0340](entries/0340-pitfall.md) | pattern | Pitfall |
| [0341](entries/0341-an-elliptic-gamma-p-l-p-circle-of-cone-a.md) | pattern | An elliptic (Gamma_p, l(p))-circle of cone angle pi (positive mass) at every time-like p |
| [0342](entries/0342-reg-of-a-singularhsstructure.md) | pattern | Reg Σ of a SingularHSStructure |
| [0343](entries/0343-to-compute-in-e-l-choose-the-developing.md) | pattern | To compute in e(L), choose the developing data |
| [0344](entries/0344-p-at-a-time-like-point-offers-only-the-h.md) | pattern | Γ_p at a time-like point offers only the half-turn (gammaHalfTurn); links of cone angle kπ |
| [0345](entries/0345-e-phi-of-a-lifted-hs-isomorphism-phi-is.md) | pattern | e(phi) of a lifted HS-isomorphism phi is GX.Susp.posChart phi (off the vertex) or GX.suspC |
| [0346](entries/0346-the-flip-sigma-t-sigma-pi-t-is-a-lifted.md) | pattern | The flip [sigma, t] -> [sigma, pi - t] is a lifted isomorphism e(L) = e(L^-) reading the i |
| [0347](entries/0347-interactions-of-a-singular-kappa-spaceti.md) | pattern | Interactions of a singular kappa-spacetime |
| [0348](entries/0348-to-prove-a-property-constant-along-a-con.md) | pattern | To prove a property constant along a connected set from local propagation, cover it by u = |
| [0349](entries/0349-the-type-of-a-singular-line-of-record-de.md) | pattern | The type of a singular line of record (DEC-254) is GX.LinkType.antiClass t = {t, t.antipod |
| [0350](entries/0350-descending-an-apex-reading.md) | pattern | Descending an apex reading |
| [0351](entries/0351-converse-of-the-link-determines-the-hs-s.md) | pattern | Converse of « the link determines the HS-singularity » |
| [0352](entries/0352-the-image-of-a-p-p-circle-under-a-move-b.md) | pattern | The image of a (Γ_p, ℓ(p))-circle under a move B is GX.GammaLinkCircle.moveBy C B (charts  |
| [0353](entries/0353-the-local-causal-relation-of-x-kappa-is.md) | pattern | The local causal relation of X_kappa is GX.KLe kappa a b (polar > -1, tangent part b - <a, |
| [0354](entries/0354-the-achronality-of-the-light-cone-of-p0.md) | pattern | The achronality of the light cone of p0 in AdS is GX.klt_kBase_of_kle (barrier lemma); wit |
| [0355](entries/0355-chart-values-of-e-e-l-are-up-to-diag-1-g.md) | pattern | Chart values of e(e(L)) are, up to diag(1, g), g in Gamma_p, kStraight(alpha p + beta vlif |
| [0356](entries/0356-connectedcomponents-suspcone-h-is-equiva.md) | pattern | ConnectedComponents (suspCone H) is equivalent to ConnectedComponents H (GX.nonempty_conne |
| [0357](entries/0357-the-holonomies-of-germ-isomorphic-apices.md) | pattern | The holonomies of germ-isomorphic apices are conjugate in SO₀(1,2) with no hypothesis on p |
| [0358](entries/0358-a-lifted-developing-map-whose-lifted-hol.md) | pattern | A lifted developing map whose lifted holonomy has no fixed point is onto ℝP̃¹ in one line |
| [0359](entries/0359-the-kind-of-an-apex-sign-of-q-p-is-a-ger.md) | pattern | The kind of an apex (sign of Q(p)) is a germ invariant (sign_minkQ_eq_of_germIso); use it  |
| [0360](entries/0360-name-negative-facts-positively-hol-eq-on.md) | pattern | Name negative facts positively (hol_eq_one_of_…, …_lt_one_of_…) to keep the not_… prefix f |
| [0361](entries/0361-the-developed-values-of-e-l-transform-un.md) | pattern | The developed values of e(𝔢(L)) transform under the translation trPH as q' = diag(1, A)·R_ |
| [0362](entries/0362-local-futures-in-an-open-set.md) | pattern | Local futures in an open set |
| [0363](entries/0363-singularchartstructure-isiso-symm-for-si.md) | pattern | SingularChartStructure.IsIso.symm (for singular (G, X)-structures) is in GXScaffold.BBS.Fu |
| [0364](entries/0364-in-a-cone-chart-of-e-the-point-q-v-reads.md) | pattern | In a cone chart of e(Σ), the point [σ, ε/√Q(V(σ))] reads Ξ_κ(ε σ̂) with σ̂ = dsHat(chart σ |
| [0365](entries/0365-straightened-chords.md) | pattern | Straightened chords |
| [0366](entries/0366-neighbourhoods-of-the-vertex-of-susp-s-a.md) | pattern | Neighbourhoods of the vertex of Susp S are the balls {r < δ} (Susp.hasBasis_nhds_O); bound |
| [0367](entries/0367-gx-isfuturetimelike-smul-hscausal-takes.md) | pattern | GX.isFutureTimelike_smul (HSCausal) takes (hc  |
| [0368](entries/0368-achronality-notions-are-built-once-over.md) | pattern | Achronality notions are built once over a curve class Gamma  |
| [0369](entries/0369-positive-causal-facts-at-the-vertex-achr.md) | pattern | Positive causal facts at the vertex (achronal, edgeless) are available only for the model' |
| [0370](entries/0370-for-structure-level-instances-of-causal.md) | pattern | For structure-level instances of causal vocabulary use GX.flatStructure (kappa = 0, regula |
| [0371](entries/0371-j-of-the-vertex-of-e-e-l-at-1-is-gx-gamm.md) | pattern | J^± of the vertex of e(e(L)) at κ = −1 is GX.GammaLinkCircle.DevData.causalFuture_vertex |
| [0372](entries/0372-futpast-s-iscurve-admits-constant-curves.md) | pattern | FutPast's IsCurve admits constant curves (KLe κ is reflexive, GX.kle_refl) |
| [0373](entries/0373-the-closed-time-like-part-of-e-l-is-gx-g.md) | pattern | The closed time-like part of e(L) is GX.GammaLinkCircle.DevData.causPart (closedPiece b =  |
| [0374](entries/0374-positivity-of-record-on-one-lifted-pair.md) | pattern | Positivity of record on ONE lifted pair |
| [0375](entries/0375-the-deflection-form-of-positivity.md) | pattern | The deflection form of positivity |
| [0376](entries/0376-in-r-an-open-interval-inside-s-whose-end.md) | pattern | In R, an open interval inside S whose ends are outside S is the component in S of each of  |
| [0377](entries/0377-pitfall.md) | pattern | Pitfall |
| [0378](entries/0378-a-wedge-turning-k-times.md) | pattern | A wedge turning k times |
| [0379](entries/0379-rigidity-of-g-kappa-on-x-kappa-is-gx-kgr.md) | pattern | Rigidity of G_kappa on X_kappa is GX.kGroup_eq_of_eqOn (two elements agreeing on an open s |
| [0380](entries/0380-to-lift-a-vertex-germ-isomorphism-of-e-e.md) | pattern | To lift a vertex germ isomorphism of e(e(L)) take the region R x ]0,pi[ x ]0,delta[ as a s |
| [0381](entries/0381-the-winding-of-unbounded-lifts-at-a-non.md) | pattern | The winding of unbounded lifts at a non-light-like p is controlled by the diag(1, Gamma_p) |
| [0382](entries/0382-at-a-non-light-like-p-a-vector-fixed-by.md) | pattern | At a non-light-like p a vector fixed by an element /= 1 of Gamma_p is on R p |
| [0383](entries/0383-two-links-of-one-singular-line-point.md) | pattern | Two links of one singular-line point |
| [0384](entries/0384-chord-certificates-of.md) | pattern | Chord certificates of Ξ_κ |
| [0385](entries/0385-to-exclude-a-closed-curve-of-the-regular.md) | pattern | To exclude a closed curve of the regular part of e(Σ) from a closed invariant cone, use GX |
| [0386](entries/0386-kle-chords-of-a-curve-of-e-can-be-read-i.md) | pattern | KLe chords of a curve of e(Σ) can be read in any cone chart containing the point (GX.Lifte |
| [0387](entries/0387-kle-reversal.md) | pattern | KLe reversal |
| [0388](entries/0388-on-0-1.md) | pattern | On [0, 1] |
| [0389](entries/0389-the-lean-causal-precausality-of-a-singul.md) | pattern | The lean-causal Precausality of a singular kappa-structure is GX.SingularChartStructure.pr |
| [0390](entries/0390-to-prove-i-u-x-open-from-curves.md) | pattern | To prove I^+_U(x) open from curves |
| [0391](entries/0391-concatenating-futpast-curves-at-a-singul.md) | pattern | Two FutPast curves concatenate at any junction, singular lines included |
| [0392](entries/0392-smallness-of-a-parametrised-family-over.md) | pattern | Smallness of a parametrised family over [0,1] near the diagonal |
| [0393](entries/0393-closed-curves-of-a-singular-kappa-struct.md) | pattern | Closed curves of a singular kappa-structure move through isomorphisms by GX.SingularChartS |
| [0394](entries/0394-devdata-futin-curves-read-in-one-model-a.md) | pattern | DevData.FutIn (curves read in one model) and SingularChartStructure.FutIn (curves read in  |
| [0395](entries/0395-uads-is-gx-adscover-d-r-x-r-d-a-def-type.md) | pattern | uAdS is GX.AdSCover d = R x R^d (a def type synonym |
| [0396](entries/0396-a-product-covering-r-x-e-s-1-x-e.md) | pattern | A product covering R x E -> S^1 x E |
| [0397](entries/0397-reverse-cauchy-schwarz-on-t-b-x-kappa-ka.md) | pattern | Reverse Cauchy-Schwarz on T_b X_kappa (kappa<0) |
| [0398](entries/0398-cauchy-schwarz-for-a-form-that-is-non-po.md) | pattern | Cauchy-Schwarz for a form that is non-positive on a line (GX.kPolar_sq_le_of_nonpos) |
| [0399](entries/0399-germ-independence-of-two-local-models-e.md) | pattern | Germ independence of two local models e(e(L)), e(e(L')) is GX.GammaLinkCircle.DevData.DevT |
| [0400](entries/0400-line-values-through-a-vertex-germ.md) | pattern | Line values through a vertex germ |
| [0401](entries/0401-moved-isomorphisms-carry-a-hastype-witne.md) | pattern | Moved isomorphisms carry a HasType witness (theta, E, D, f) to (tangentAlong B h theta, ph |
| [0402](entries/0402-hs-boost-0-z-fixes-the-null-points-with.md) | pattern | HS.boost 0 z fixes the null points with x1 = 0, HS.base bdPlus included; use HS.boost 1 z  |
| [0403](entries/0403-tpmk-is-an-abbrev-for-submodule-quotient.md) | pattern | tpMk is an abbrev for Submodule.Quotient.mk |
| [0404](entries/0404-from-a-developed-reading-d-o-psi-diag-1.md) | pattern | From a developed reading D' o Psi = diag(1,B) o D |
| [0405](entries/0405-geodesics-totally-geodesic-planes-of-x-k.md) | pattern | Geodesics / totally geodesic planes of X_kappa are GX.kSection kappa P (IsKGeodesic, IsKTo |
| [0406](entries/0406-sylvester-bounds-for-kform-kappa-kappa-0.md) | pattern | Sylvester bounds for kForm kappa (kappa < 0, signature (2, d)) |
| [0407](entries/0407-lifts-of-g-g-1-to-adscover.md) | pattern | Lifts of g ∈ G_{-1} to AdSCover |
| [0408](entries/0408-the-points-of-span-p0-0-on-x-kappa-are-e.md) | pattern | The points of span(p0, (0,σ)) on X_kappa are ±exp_kappa(sσ) for every kappa and σ (GX.kSec |
| [0409](entries/0409-the-time-like-indeed-every-h-e-l-is-open.md) | pattern | The time-like (indeed every) H^+-(e(L)) is open |
| [0410](entries/0410-at-kappa-1-q-p-0-the-centring-translatio.md) | pattern | At kappa = -1, Q(p) < 0, the centring translation of singLine L c has mu = c/2 and sends t |
| [0411](entries/0411-to-open-i-u-at-a-singular-line-point-use.md) | pattern | To open I^+-_U at a singular-line point use a relay (DevData.exists_line_relay) |
| [0412](entries/0412-to-read-a-direction-from-a-developed-val.md) | pattern | To read a direction from a developed value D' = h D in the kappa-model, apply tpMk_{p'} co |
| [0413](entries/0413-gx-gammap-eq-smul-of-apply-eq-self-scaff.md) | pattern | GX.GammaP.eq_smul_of_apply_eq_self (scaffold VertexGermRigidityAll, to graduate) states Fi |
| [0414](entries/0414-the-cone-angle-of-a-time-like-singular-l.md) | pattern | The cone angle of a time-like singular-line point is a germ invariant |
| [0415](entries/0415-hastimelikelines-open-subset-reading-and.md) | pattern | HasTimelikeLines (open-subset reading) and IsParticleStructure (vertex reading) are equiva |
| [0416](entries/0416-absolute-minimality-of-the-chain-precaus.md) | pattern | Absolute minimality of the chain precausality of ANY singular kappa-structure, on every op |
| [0417](entries/0417-one-sheet-of-x-0-is-gx-sheetstructure.md) | pattern | One sheet of X_0 is GX.sheetStructure  |
| [0418](entries/0418-minkowski-is-absolutely-minimal-on-every.md) | pattern | Minkowski is absolutely minimal on every open set via Causal.minkowski_causallyArcConnecte |
| [0419](entries/0419-futpastconverse-without-q-p-0-or-rho-1-i.md) | pattern | FutPastConverse without Q(p) != 0 or rho = 1 is GXScaffold.BBS.FutPastConverseAll (names * |
| [0420](entries/0420-in-an-rcases-pattern-on-vertex-germ-rigi.md) | pattern | In an rcases pattern on vertex_germ_rigidity(_all), do not clear m with `-` |
| [0421](entries/0421-stable-causality-for-lean-causal-causali.md) | pattern | Stable causality for lean-causal Causalities is GX.Dominates / GX.IsChronological / GX.IsS |
| [0422](entries/0422-causal-lines-and-causal-morphism-timelik.md) | pattern | Causal.Lines and Causal.Morphism (timelikeLine, lightlikeLine, IsTimeFunction, timelikeLin |
| [0423](entries/0423-the-cauchy-surface-of-a-singular-kappa-s.md) | pattern | The Cauchy surface of a singular kappa-structure is GX.SingularChartStructure.IsCauchySurf |
| [0424](entries/0424-a-lean-causal-causality-is-determined-by.md) | pattern | A lean-causal Causality is determined by its precausality |
| [0425](entries/0425-at-an-apex-of-a-suspension-the-height-t.md) | pattern | At an apex of a suspension the height t is a radial coordinate |
| [0426](entries/0426-the-unused-variables-linter-ignores-clea.md) | pattern | The unused-variables linter ignores `clear` |
| [0427](entries/0427-the-trapping-argument-along-a-curve-thro.md) | pattern | The trapping argument along a curve through the vertex of e(Σ) is generic |
| [0428](entries/0428-kle-kbase-kstraight-u-gives-u-future-cau.md) | pattern | KLe κ (kBase) (kStraight κ u) gives u future causal and KLe κ (kStraight κ u) (kBase) give |
| [0429](entries/0429-pitfall.md) | pattern | Pitfall |
| [0430](entries/0430-a-vertex-of-e-with-is-an-interaction.md) | pattern | A vertex of e(Σ) with 𝒮 = ∅ is an interaction |
| [0436](entries/0436-the-graph-chart-sqrt-1-q-m-m-of-ads-near.md) | pattern | The graph chart (sqrt(1+Q M), M) of AdS near p0 is chronological for small M |
| [0437](entries/0437-curves-of-the-regular-part-of-e-l-at-a-t.md) | pattern | Curves of the regular part of e(𝔢(L)) at a time-like p |
| [0438](entries/0438-concatenate-regular-curves-of-the-model.md) | pattern | Concatenate regular curves of the model through the structure level |
| [0439](entries/0439-pitfall.md) | pattern | Pitfall |
| [0440](entries/0440-a-causal-curve-of-w-over-a-b-converging.md) | pattern | a causal curve of W over ]a,b[ converging at both ends to points off W is inextensible in  |
| [0441](entries/0441-to-get-a-curve-of-the-regular-part-out-o.md) | pattern | to get a curve of the regular part out of a FutPast IsCurve on [0,1] with singular ends an |
| [0442](entries/0442-at-a-singular-point-x-of-a-particle-stru.md) | pattern | at a singular point x of a particle structure, a second vertex reading at a nearby line po |
| [0443](entries/0443-a-regular-point-of-b-l-exists-as-soon-as.md) | pattern | a regular point of ℍ^b(𝔢(L)) exists as soon as the part is non-empty |
| [0444](entries/0444-an-achronal-set-meeting-the-singular-set.md) | pattern | an achronal set meeting the singular set of e(𝔢(L)) is not available (achronality of {x} i |
| [0445](entries/0445-the-global-push-off-is-gx-singularcharts.md) | pattern | The global push-off is GX.SingularChartStructure.pushOff (scaffold BBS/PushOff, to graduat |
| [0446](entries/0446-to-pass-a-property-along-a-curve-through.md) | pattern | To pass a property along a curve through overlapping local neighbourhoods, use GX.overlap_ |
| [0447](entries/0447-pitfall.md) | pattern | Pitfall |
| [0448](entries/0448-in-a-particle-structure-every-non-empty.md) | pattern | In a particle structure every non-empty open set has a regular point |
| [0449](entries/0449-a-time-function-transfers-from-g-to-g0-w.md) | pattern | A time function transfers from g to g0 whenever the relations of g0 are included in those  |
| [0450](entries/0450-to-restrict-the-relational-dominates-to.md) | pattern | To restrict the relational Dominates to an open W, use mem_nhds_subtype to get a neighbour |
| [0451](entries/0451-a-class-of-restrictions-stableclass-rest.md) | pattern | A class of restrictions StableClass.restrict must carry membership of the upper side in it |
| [0452](entries/0452-uads-3-as-a-singular-kappa-structure-is.md) | pattern | uAdS_3 as a singular kappa-structure is GX.adsCoverStructure (sing = ∅, atlas the maximal  |
| [0453](entries/0453-to-move-a-window-parwin-s-into-a-neighbo.md) | pattern | To move a window parWin s ε into a neighbourhood of γ s for a curve continuous on [0,1], u |
| [0454](entries/0454-a-future-time-like-curve-of-record-whose.md) | pattern | A future time-like curve of record whose origin is regular is non-trivial on [0,1] (GX.Sin |
| [0455](entries/0455-to-pass-from-x-u-y-on-closure-s-to-x-u-y.md) | pattern | To pass from x ≪_U y on closure S to x' ≪_U y' on S, apply mem_closure_iff twice with the  |
| [0456](entries/0456-the-conjugate-geodesic-of-a-set-c-in-ads.md) | pattern | The conjugate geodesic of a set c̃ in ũAdS₃ is GX.adsConjGeod c̃ = adsNegLift '' c̃ (DEC-2 |
| [0457](entries/0457-a-time-like-curve-from-z-to-adsneglift-z.md) | pattern | A time-like curve from z to adsNegLift z in AdSCover |
| [0458](entries/0458-the-lifts-of-z-are-exactly-k-1-k-y-k-gx.md) | pattern | The lifts of ±π z are exactly (θ + kπ, (−1)^k y), k ∈ ℤ (GX.mem_adsConjPoints_iff, from ad |
| [0459](entries/0459-an-isomorphism-of-singular-kappa-structu.md) | pattern | An isomorphism of singular kappa-structures is a lean-causal abstract M>=0-morphism of any |
| [0460](entries/0460-the-clauses-of-a-space-like-surface-edge.md) | pattern | The clauses of a space-like surface (edgeless, locally acausal, C^1 space-like) move along |
| [0461](entries/0461-isopenembedding-toopenpartialhomeomorph.md) | pattern | IsOpenEmbedding.toOpenPartialHomeomorph needs Nonempty; to avoid it, state an embedding as |
| [0462](entries/0462-uads-3-is-a-topological-3-manifold-gx-ad.md) | pattern | uAdS_3 is a topological 3-manifold (GX.adsCover_isTopologicalManifold, via ContinuousLinea |
| [0463](entries/0463-lake-env-lean-has-autoimplicit-on.md) | pattern | lake env lean has autoImplicit on |
| [0464](entries/0464-the-causality-of-uads-3-is-read-on-the-c.md) | pattern | The causality of uAdS_3 is read on the conformal hemisphere |
| [0465](entries/0465-mathlib-s-innerproductgeometry-angle-le.md) | pattern | Mathlib's InnerProductGeometry.angle_le_angle_add_angle and angle_eq_angle_add_add_angle_a |
| [0466](entries/0466-pitfall.md) | pattern | Pitfall |
| [0467](entries/0467-a-curve-of-record-of-e-sigma-inside-the.md) | pattern | A curve of record of e(Sigma) inside the ray over a singular point reads in the canonical  |
| [0468](entries/0468-kle-future-core-is-global-but-its-past-t.md) | pattern | kle_future_core is global, but its past twin goes through kle_kRefl, whose kappa > 0 form  |
| [0469](entries/0469-gx-gammalinkcircle-devdata-iscurve-struc.md) | pattern | GX.GammaLinkCircle.DevData.isCurve_structure lives in GX.BBS.Achronal, outside the CTC imp |
| [0470](entries/0470-the-chain-causality-of-every-singular-st.md) | pattern | The chain Causality of every singular κ-structure is causally arc-connected |
| [0471](entries/0471-causal-causality-causallyconvexin-of-isc.md) | pattern | Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn and Causal.Causality.curvesExtendOn |
| [0472](entries/0472-the-image-of-a-cauchy-embedding-of-singu.md) | pattern | The image of a Cauchy embedding of singular κ-structures is causally convex |
| [0473](entries/0473-a-causal-curve-gamma-of-e-sigma-avoiding.md) | pattern | A causal curve Gamma of e(Sigma) avoiding the vertex is literally equal (funext) to [dir o |
| [0474](entries/0474-in-the-only-if-off-the-vertex-split-on-w.md) | pattern | In the only-if off the vertex, split on whether dir o Gamma meets the singular set |
| [0475](entries/0475-to-restrict-a-singular-structure-to-an-o.md) | pattern | To restrict a singular structure to an open set, use GX.SingularChartStructure.restrictOpe |
| [0476](entries/0476-causal-flat-iscauchysurfaceon-timeslab-l.md) | pattern | Causal.Flat.isCauchySurfaceOn_timeSlab lives in Causal.Flat (not Causal). The only strict  |
| [0477](entries/0477-the-distance-from-a-point-of-the-conform.md) | pattern | The distance from a point of the conformal hemisphere to a lifted space-like geodesic thro |
| [0478](entries/0478-light-like-totally-geodesic-planes-of-x.md) | pattern | Light-like totally geodesic planes of X_-1 are kernels of kPolarBil at a null vector; IsKD |
| [0479](entries/0479-euclideanspace-norm-single-and-euclidean.md) | pattern | EuclideanSpace.norm_single and EuclideanSpace.single_apply are deprecated at this pin |
| [0480](entries/0480-every-singular-line-point-of-a-singular.md) | pattern | Every singular-line point of a singular kappa-structure (IsSingLinePointVia, any link type |
| [0481](entries/0481-local-topological-properties-of-the-regu.md) | pattern | Local topological properties of the regular part move through an isomorphism of singular ( |
| [0482](entries/0482-in-e-e-l-susp-ball-eps-minus-sing-is-sus.md) | pattern | In e(e(L)), Susp.ball eps minus sing is suspCone (BiSusp.poles L)ᶜ inter Susp.ball eps (GX |
| [0483](entries/0483-the-polar-form-of-kmetric-kappa-is-gx-km.md) | pattern | The polar form of kMetric kappa is GX.kMetricBil kappa d (a LinearMap.BilinForm, with GX.k |
| [0484](entries/0484-an-element-of-g-kappa-fixing-a-point-p-o.md) | pattern | An element of G_kappa fixing a point p of X_kappa and a hyperplane of T_p X_kappa is 1 (GX |
| [0485](entries/0485-two-isometric-embeddings-of-singular-kap.md) | pattern | Two isometric embeddings of singular kappa-structures agreeing on an IsSpacelikeC1 set agr |
| [0486](entries/0486-to-show-det-g-1-forces-g-id-when-g-id-u.md) | pattern | To show det g = 1 forces g = id when g = id + u ⊗ psi, write (g  |
| [0487](entries/0487-the-two-halves-s-of-the-frontier-of-an-o.md) | pattern | The two halves S± of the frontier of an open set are GX.bordPlus D U and GX.bordMinus D U  |
| [0488](entries/0488-edgelessness-of-a-frontier-piece-needs-n.md) | pattern | Edgelessness of a frontier piece needs no time function |
| [0489](entries/0489-global-push-up-of-a-chain-causality-of-a.md) | pattern | Global push-up of a chain Causality of a singular κ-structure from D.LocallyPushUp is (cau |
| [0490](entries/0490-is-a-reserved-token-in-lean-4-and-cannot.md) | pattern | Σ is a reserved token in Lean 4 and cannot name a binder |
| [0491](entries/0491-after-rw-subtype-range-coe-in-a-goal-wit.md) | pattern | After rw [Subtype.range_coe] in a goal with several refine holes, a hole introduced by fun |
| [0492](entries/0492-at-1-every-point-of-a-particle-structure.md) | pattern | At κ = −1 every point of a particle structure is in Zminus ∩ Zplus of any Causality extend |
| [0493](entries/0493-points-of-x-chronologically-after-a-near.md) | pattern | Points of X₋₁ chronologically after a near a, arbitrarily close |
| [0494](entries/0494-open-set-rigidity-of-g-kappa-at-every-po.md) | pattern | Open-set rigidity of G_kappa at every point of X_kappa is GX.kGroup_eq_of_eqOn_open (every |
| [0495](entries/0495-two-isometric-embeddings-of-singular-kap.md) | pattern | Two isometric embeddings of singular kappa-structures agreeing on a Cauchy surface are equ |
| [0496](entries/0496-in-a-particle-structure-an-edgeless-set.md) | pattern | In a particle structure an edgeless set has regular points near each of its points |
| [0497](entries/0497-a-clopen-set-is-neither-entered-nor-left.md) | pattern | A clopen set is neither entered nor left along a chain of curves continuous on [0, 1] |
| [0498](entries/0498-ads-is-the-static-spacetime-over-the-rou.md) | pattern | ũAdS₃ is the static spacetime over the round hemisphere |
| [0499](entries/0499-causal-iscausaliso-causal-iscausaliso-if.md) | pattern | Causal.IsCausalIso, Causal.isCausalIso_iff, Causal.Causality.transport and IsCausalIso.pus |
| [0500](entries/0500-to-give-a-type-synonym-of-euclideanspace.md) | pattern | To give a type synonym of EuclideanSpace a different metric, use a one-field structure (GX |
| [0501](entries/0501-the-basis-agreement-argument-of-causal-c.md) | pattern | The basis-agreement argument of Causal.Causality.eq_of_agree_on_basis runs across a homeom |
| [0502](entries/0502-curvesextend-gives-only-image-inclusion.md) | pattern | CurvesExtend gives only image inclusion; GX.exists_inextensible_monotone_of_t1_secondCount |
| [0503](entries/0503-an-achronal-cauchy-surface-of-a-causal-c.md) | pattern | An achronal Cauchy surface of a causal, causally arc-connected Causality on a T1 second co |
| [0504](entries/0504-the-section-6-causality-of-ads-adspartic.md) | pattern | The section 6 Causality of ũAdS₃ (adsParticleCausality adsCoverStructure_isParticleStructu |
| [0505](entries/0505-adscover-2-has-no-secondcountabletopolog.md) | pattern | AdSCover 2 has no SecondCountableTopology instance in GX; inferInstanceAs (SecondCountable |
| [0506](entries/0506-an-isomorphism-of-singular-kappa-structu.md) | pattern | An isomorphism of singular kappa-structures is a lean-causal ChartIso for any Causalities  |
| [0507](entries/0507-a-chart-at-a-regular-point-of-a-singular.md) | pattern | A chart at a regular point of a singular (-1)-structure lifts to an isomorphism onto adsCo |
| [0508](entries/0508-lean-causal-s-lem-pushup-local-holds-rel.md) | pattern | lean-causal's lem:pushup_local holds relative to an open W (pushUpOn_of_cover) |
| [0509](entries/0509-in-namespace-gx-iscomplete-resolves-to-g.md) | pattern | In namespace GX, IsComplete resolves to GX.IsComplete (an atlas notion of GX/Singular/Atla |
| [0510](entries/0510-a-causal-curve-of-an-open-set-w-of-a-sta.md) | pattern | A causal curve of an open set W of a static spacetime extends at an end once its tail has  |
| [0511](entries/0511-mathlib-at-this-pin-has-no-iscomplete-pr.md) | pattern | mathlib at this pin has no IsComplete.prod; take the two coordinates' limits separately (C |
| [0512](entries/0512-causal-causalisoinvariance-had-no-olean.md) | pattern | Causal.CausalIsoInvariance had no olean in lean-gx's pinned Causal package; it was built o |
| [0513](entries/0513-subtype-val-is-a-causal-isemorphism-from.md) | pattern | Subtype.val is a Causal.IsEMorphism from (C.restrict U).toSubtype to C for every Causality |
| [0514](entries/0514-a-cauchy-surface-of-record-of-an-open-re.md) | pattern | A Cauchy surface of record of an open restriction A.restrictOpens U at any κ is one applic |
| [0515](entries/0515-causal-imageopens-top-lean-causal-cbg-pg.md) | pattern | Causal.imageOpens_top (lean-causal CBG/Pgcd.lean, root namespace Causal) is reachable thro |
| [0516](entries/0516-a-chart-e-of-the-maximal-atlas-of-adscov.md) | pattern | A chart e of the maximal atlas of adsCoverStructure is, near x, g⁻¹ • π |
| [0517](entries/0517-the-kgroup-clause-p-kmodel-v-kpolar-p-v.md) | pattern | The kGroup clause ∀ p ∈ kModel, ∀ v, kPolar κ p v = 0 → kMetric κ (g v) = kMetric κ v (acc |
| [0518](entries/0518-secondcountabletopology-adscover-2-is-no.md) | pattern | SecondCountableTopology (AdSCover 2) is not a global instance; obtain it locally with have |
| [0519](entries/0519-at-1-on-ads-the-hypotheses-hsing-and-hc.md) | pattern | At κ = −1 on ũAdS₃ the hypotheses hsing and hC of isCauchySurfaceFor_restrictOpens_of_sing |
| [0520](entries/0520-for-any-causality-c-and-open-u-c-restric.md) | pattern | For any Causality C and open U, ((C.restrict U).toSubtype).IsCausal follows from C.IsCausa |
| [0521](entries/0521-the-static-domains-f-y-of-ads-are-gx-ads.md) | pattern | The static domains {/θ/ < f(Y)} of ũAdS₃ are GX.adsStaticDomainOf f hf; their image under  |
| [0522](entries/0522-a-nested-pair-v-u-of-opens-of-a-space-is.md) | pattern | A nested pair V <= U of opens of a space is read inside U as W := ⟨Subtype.val ⁻¹' V, V.is |
| [0523](entries/0523-secondcountabletopology-adscover-2-is-no.md) | pattern | SecondCountableTopology (AdSCover 2) is not a global instance; obtain it inside a proof by |
| [0524](entries/0524-the-sing-of-a-twice-restricted-adscovers.md) | pattern | The sing of a twice-restricted adsCoverStructure is ∅ by rw [restrictOpens_sing]; rfl (ads |
| [0525](entries/0525-a-quotient-of-a-singularchartstructure-i.md) | pattern | A quotient of a SingularChartStructure is GX.SingularChartStructure.quotient |
| [0526](entries/0526-multiplicative-acts-on-adscover-d-by-n-z.md) | pattern | Multiplicative ℤ acts on AdSCover d by n • z = adsDeck n z through the global instance GX |
| [0527](entries/0527-the-binders-of-singularchartstructure-is.md) | pattern | The binders of SingularChartStructure.IsIso's second clause are x, hx ∈ source, x ∉ sing,  |
| [0528](entries/0528-an-action-that-depends-on-a-parameter-he.md) | pattern | An action that depends on a parameter (here Z acting on E by the boost of rapidity zeta) i |
| [0529](entries/0529-to-prove-that-a-lift-of-g-in-g-1-is-an-i.md) | pattern | To prove that a lift of g in G_-1 is an isomorphism of adsCoverStructure restricted to an  |
| [0530](entries/0530-separation-of-orbits-of-a-z-action-by-a.md) | pattern | Separation of orbits of a Z-action by a shift of a real coordinate phi by zeta |
| [0531](entries/0531-on-the-domain-e-between-c-and-c-the-angl.md) | pattern | On the domain E between c and c_+, the angle is recovered as arccos (x0 / r) because t > 0 |
| [0532](entries/0532-causal-gluinghausdorff-iscorrespondingbo.md) | pattern | Causal.GluingHausdorff (IsCorrespondingBoundaryPair and the Sbierski criterion) is not rea |
| [0533](entries/0533-to-glue-two-singular-g-x-chart-structure.md) | pattern | To glue two singular (G, X)-chart structures, use GX.SingularChartStructure.glue with IsIs |
| [0534](entries/0534-a-chart-of-a-space-z-transported-along-a.md) | pattern | A chart of a space Z transported along an open embedding k  |
| [0535](entries/0535-gx-singularchartstructure-notmem-sing-of.md) | pattern | GX.SingularChartStructure.notMem_sing_of_mem_source already exists for κ-structures; the ( |
| [0536](entries/0536-a-local-model-phi-at-a-singular-line-poi.md) | pattern | A local model phi at a singular-line point has U_eps = phi.source ∩ phi^-1{r < eps} open,  |
| [0537](entries/0537-every-per-type-clause-of-bbsprop-classis.md) | pattern | Every per-type clause of bbsprop:classising follows from the two counts alone (isConnected |
| [0538](entries/0538-to-build-a-homeomorphism-from-an-orbit-s.md) | pattern | To build a homeomorphism from an orbit space Quotient (MulAction.orbitRel G X) onto Y, lif |
| [0539](entries/0539-in-a-homeomorph-structure-literal-on-a-s.md) | pattern | In a Homeomorph structure literal on a subtype product, congrArg Prod.snd h inside Prod.ex |
| [0540](entries/0540-1-1-r-at-this-pin-is-orderisoioonegoneon.md) | pattern | ]-1,1[ ≃ₜ R at this pin is (orderIsoIooNegOneOne ℝ).toHomeomorph.symm; the order topology  |
| [0541](entries/0541-the-type-of-cauchy-extensions-of-a-marke.md) | pattern | The type of Cauchy extensions of a marked singular kappa-spacetime is GX.SingularChartStru |
| [0542](entries/0542-isometric-embeddings-and-cauchy-embeddin.md) | pattern | Isometric embeddings and Cauchy embeddings compose (IsIsometricEmbedding.comp, IsCauchyEmb |
| [0543](entries/0543-local-notation-for-a-projection-term-suc.md) | pattern | Local notation for a projection term such as (adsCoverStructure.restrictOpens U).restrictO |
| [0544](entries/0544-the-isotropic-line-fields-of-ds2-in-the.md) | pattern | The isotropic line fields of dS2 in the target's form are GX.isoField eps (label = sign of |
| [0545](entries/0545-for-a-space-like-vector-sigma-that-is-no.md) | pattern | For a space-like vector sigma that is not on HS2, normalise by //sigma.2// (GX.isoNorm_coo |
| [0546](entries/0546-chart-independence-of-anything-so0-1-2-e.md) | pattern | Chart independence of anything SO0(1,2)-equivariant on a SingularHSStructure goes through  |
| [0547](entries/0547-zorn-for-the-cauchy-extensions-of-a-mark.md) | pattern | Zorn for the Cauchy extensions of a marked singular kappa-spacetime is GX.SingularChartStr |
| [0548](entries/0548-in-a-second-countable-class-a-chain-of-e.md) | pattern | In a second countable class, a chain of extensions with an upper bound has a countable cof |
| [0549](entries/0549-singularchartstructure-isisoembedding-ou.md) | pattern | SingularChartStructure.IsIsoEmbedding out of an empty space into a nonempty one is never t |
| [0550](entries/0550-for-a-sequence-n-n-with-maps-f-n-define.md) | pattern | For a sequence N n with maps f n, define the composites with Nat.leRecOn and identify poin |
| [0551](entries/0551-gx-singularchartstructure-isisoembedding.md) | pattern | GX.SingularChartStructure.isIsoEmbedding_of_forall, IsIsoEmbedding.comp, IsIsoEmbedding.of |
| [0552](entries/0552-the-rapidity-half-planes-of-e-are-gx-ads.md) | pattern | The rapidity half-planes of E are GX.adsBTZHalfPlane phi; the time-like totally geodesic p |
| [0553](entries/0553-to-show-a-subspace-v-of-kamb-2-containin.md) | pattern | To show a subspace V of KAmb 2 containing span(kBase, e1) has all its (t, y2)-parts on one |
| [0554](entries/0554-to-show-an-open-connected-set-w-is-the-c.md) | pattern | To show an open connected set W is the component of each of its points in F, prove frontie |
| [0555](entries/0555-in-lean-4-mathlib-s-t-u-does-not-parse-a.md) | pattern | In Lean 4 Mathlib, s ∩ t \ u does not parse (∩ and \ at the same precedence with different |
| [0556](entries/0556-the-strip-x0-2-y1-2-1-is-star-convex-abo.md) | pattern | The strip {x0^2 - y1^2 < 1} is star-convex about 0 (GX.starConvex_adsBTZStrip), which give |
| [0557](entries/0557-a-chain-of-curves-of-a-singular-kappa-st.md) | pattern | A chain of curves of a singular kappa-structure inside the union of a directed open cover  |
| [0558](entries/0558-to-transport-chains-or-curves-between-a.md) | pattern | To transport chains or curves between a piece of a family gluing and the open range of iot |
| [0559](entries/0559-a-set-of-familygluedata-glued-is-closed.md) | pattern | A set of FamilyGlueData.Glued is closed iff every iota i preimage is |
| [0560](entries/0560-the-closure-of-the-btz-fundamental-piece.md) | pattern | The closure of the BTZ fundamental piece W in ũAdS₃ is exactly adsBTZWHull (GX.closure_ads |
| [0561](entries/0561-to-prove-connectedness-of-an-explicit-op.md) | pattern | To prove connectedness of an explicit open set of ũAdS₃ = ℝ × ℝ², use isPreconnected_of_fo |
| [0562](entries/0562-the-global-isotropic-foliations-of-a-sin.md) | pattern | The global isotropic foliations of a singular HS-surface are GX.SingularHSStructure.IsoLea |
| [0563](entries/0563-to-show-an-equivalence-relation-is-const.md) | pattern | To show an equivalence relation is constant along an arc c on uIcc a b, use isPreconnected |
| [0564](entries/0564-a-singular-hs-structure-on-hs-with-a-pre.md) | pattern | A singular HS-structure on HS² with a prescribed singular set and identity charts on a cov |
| [0565](entries/0565-causal-maximalzorn-iscauchysurfaceon-ssu.md) | pattern | Causal.MaximalZorn (isCauchySurfaceOn_sSup_of_directedOn) is not reachable through the str |
| [0566](entries/0566-an-extension-changes-class-without-chang.md) | pattern | An extension changes class without changing the order |
| [0567](entries/0567-an-open-embedding-between-open-sets-of-u.md) | pattern | An open embedding between open sets of uAdS_3 that reads near every point as an element of |
| [0568](entries/0568-a-piecewise-map-on-two-disjoint-open-pie.md) | pattern | A piecewise map on two disjoint open pieces is an open embedding by IsOpenEmbedding.of_con |
| [0569](entries/0569-in-t2space-glue-iff-state-the-neighbourh.md) | pattern | In t2Space_glue_iff, state the neighbourhoods as (Subtype.val  |
| [0570](entries/0570-inside-a-proof-about-a-concrete-structur.md) | pattern | Inside a proof about a concrete structure value (adsTachyonD φ₁ hζ hδ), `set d := …` gener |
| [0571](entries/0571-continuity-of-a-map-on-a-subspace-that-a.md) | pattern | Continuity of a map on a subspace that agrees near a point with a continuous formula |
| [0572](entries/0572-gx-rel-of-local-icc-turns-a-local-rule-o.md) | pattern | GX.rel_of_local_Icc turns a local rule on increasing parameters of [a, b] into a relation  |
| [0573](entries/0573-future-causal-paths-futpathrel.md) | pattern | Future causal paths (FutPathRel |
| [0574](entries/0574-the-leaf-curve-isocurve-e-s-of-hs2-has-a.md) | pattern | The leaf curve isoCurve e s of HS2 has an explicit continuous inverse isoParam s (sqrt(Q s |
| [0575](entries/0575-isanalyticaction-kgroup-2-kmodel-2-is-no.md) | pattern | IsAnalyticAction (kGroup κ 2) (kModel κ 2) is now an instance for every κ (GX.isAnalyticAc |
| [0576](entries/0576-geroch-for-g-x-manifolds-whose-model-x-i.md) | pattern | Geroch for (G, X)-manifolds whose model X is covered by a separable real normed space |
| [0577](entries/0577-a-space-charted-over-x-is-charted-over-e.md) | pattern | A space charted over X is charted over E whenever there is a surjective local homeomorphis |
| [0578](entries/0578-to-declare-a-closed-set-singular-in-a-si.md) | pattern | To declare a closed set singular in a SingularChartStructure, use GX.SingularChartStructur |
| [0579](entries/0579-a-chain-of-extensions-is-a-directed-syst.md) | pattern | A chain of extensions is a directed system through GX.SingularChartStructure.ExtensionFor |
| [0580](entries/0580-countablecofinality-is-countablecofinali.md) | pattern | CountableCofinality is countableCofinality_iff_secondCountable |
| [0581](entries/0581-singularhsstructure-and-singularchartstr.md) | pattern | SingularHSStructure and SingularChartStructure (lorentz 2) (HS 2) are interchangeable by r |
| [0582](entries/0582-to-descend-future-causal-curves-or-orien.md) | pattern | To descend future causal curves or oriented leaf chains along a quotient map, use IsFuture |
| [0583](entries/0583-a-action-whose-parameter-is-not-in-the-c.md) | pattern | A ℤ-action whose parameter is not in the carrier type (here B_ζ^n on Ω) is set up on a typ |
| [0584](entries/0584-hasccc-of-isofutarc-cycle-asks-a-single.md) | pattern | hasCCC_of_isoFutArc_cycle asks a single non-constant step; from a TransGen chain x →+ y wi |
| [0585](entries/0585-at-kappa-1-q-p-0-the-time-oriented-prope.md) | pattern | At kappa = -1, Q(p) < 0, the time-oriented proper time of the singular line of e(e(L)) is  |
| [0586](entries/0586-centreph-1-c-shifts-the-line-parameter-t.md) | pattern | centrePH (-1) c shifts the line parameter theta by -theta(c) only modulo 2 pi on its sourc |
| [0587](entries/0587-pagea-is-the-continuous-inverse-of-the-s.md) | pattern | pageA is the continuous inverse of the singular line |
| [0588](entries/0588-the-chart-change-lemma-of-the-line-devel.md) | pattern | The chart-change lemma of the line development at kappa = -1, in the form of the trans fie |
| [0589](entries/0589-for-a-vertex-germ-vertex-reading-lineval.md) | pattern | For a vertex germ, vertex_reading_lineVal (FutPastConverse) gives psi(singLine L s) = sing |
| [0590](entries/0590-a-set-s-whose-points-have-arbitrarily-sm.md) | pattern | A set S whose points have arbitrarily small open neighbourhoods V with V \ S connected has |
| [0591](entries/0591-lindel-f-plus-locally-second-countable-g.md) | pattern | Lindelöf plus locally second countable gives second countable |
| [0592](entries/0592-e-l-susp-bisusp-l-is-hausdorff-and-conne.md) | pattern | e(𝔢(L)) = Susp (BiSusp L) is Hausdorff and connected for any GammaLinkCircle |
| [0593](entries/0593-two-future-isotropic-arcs-leaving-one-po.md) | pattern | Two future isotropic arcs leaving one point of a Hausdorff singular HS-surface are compara |
| [0594](entries/0594-to-compare-two-future-arcs-first-normali.md) | pattern | To compare two future arcs, first normalise each to a standard arc s -> e.symm (isoCurve e |
| [0595](entries/0595-a-continuation-argument-along-0-l-is-mat.md) | pattern | A continuation argument along [0, L] is mathlib's IsClosed.Icc_subset_of_forall_mem_nhdsWi |
| [0596](entries/0596-totality-of-refltransgen-r-on-eqvgen-cla.md) | pattern | Totality of ReflTransGen R on EqvGen classes from fork and join of single steps needs no c |
| [0597](entries/0597-a-non-hausdorff-singular-hs-surface-is-t.md) | pattern | A non-Hausdorff singular HS-surface is two copies of HS2 glued by SingularChartStructure.g |
| [0598](entries/0598-on-the-time-like-geodesic-a-cos-a-sin-a.md) | pattern | On the time-like geodesic a -> (cos a, sin a e) of AdS, with e future unit time-like, KLt  |
| [0599](entries/0599-to-move-a-curveon-from-0-1-to-a-b-use-ca.md) | pattern | To move a CurveOn from [0, 1] to [a, b], use Causal.CurveOn.comp_affine with k = 1/(b - a) |
| [0600](entries/0600-a-time-like-line-chart-of-a-singular-1-s.md) | pattern | A time-like line chart of a singular (−1)-structure is GX.TimelikeLineChart A (L, C, Δ, an |
| [0601](entries/0601-the-inverse-of-linetheta-p-on-is-gx-line.md) | pattern | The inverse of lineTheta P on ]−π, π[ is GX.lineThetaInv P u = 2 tan(ε_P u/2)/√(−Q(P)) (li |
| [0602](entries/0602-gx-bbs-modules-do-not-import-causal-dire.md) | pattern | GX/BBS modules do not import Causal.* directly (DEC-33 gate); anything stated with a Causa |
| [0603](entries/0603-causal-linedevelopment-had-no-olean-in-l.md) | pattern | Causal.LineDevelopment had no olean in lean-gx's Causal package cache before this target;  |
| [0604](entries/0604-a-particle-structure-at-1-is-locally-con.md) | pattern | A particle structure at κ = −1 is locally connected (GX.SingularChartStructure.IsParticleS |
| [0605](entries/0605-for-every-causality-c-and-open-k-closed.md) | pattern | For every Causality C and open K closed in M, C.Inextensible K I c ↔ C.Inextensible ⊤ I c  |
| [0606](entries/0606-a-restrictopens-u-adsparticlecausality-h.md) | pattern | (A.restrictOpens U).adsParticleCausality hA.restrictOpens = ((A.adsParticleCausality hA).r |
| [0607](entries/0607-gx-diagcausality-m-x-u-y-iff-x-y-u-no-ch.md) | pattern | GX.diagCausality M (x ≤_U y iff x = y ∈ U, no chronology) is a Causality on every space wh |
| [0608](entries/0608-the-singular-lines-of-a-hausdorff-partic.md) | pattern | The singular lines of a Hausdorff particle structure at kappa = -1 are inextensible chrona |
| [0609](entries/0609-the-inverse-chart-of-a-timelikelinechart.md) | pattern | The inverse chart of a TimelikeLineChart is chronal over every segment of its J for adsTim |
| [0610](entries/0610-model-free-for-any-causality-of-a-hausdo.md) | pattern | Model-free, for any Causality of a Hausdorff space and closed S with a causal translation  |
| [0611](entries/0611-topologicalspace-separablespace-iff-coun.md) | pattern | TopologicalSpace.separableSpace_iff_countable is namespaced at this mathlib pin; lean-caus |
| [0612](entries/0612-a-discrete-subspace-of-a-second-countabl.md) | pattern | A discrete subspace of a second countable subspace S is countable via separableSpace_iff_c |
| [0613](entries/0613-to-identify-a-component-of-a-union-of-pa.md) | pattern | To identify a component of a union of parallel lines indexed by ℤ, push the component forw |
| [0614](entries/0614-an-uncountable-discrete-space-for-a-nece.md) | pattern | An uncountable discrete space for a necessity witness is a one-line type synonym `def Disc |
| [0615](entries/0615-geroch-for-particle-structures-at-kappa.md) | pattern | Geroch for particle structures at kappa = -1 is GX.SingularChartStructure.IsParticleStruct |
| [0616](entries/0616-every-static-domain-adsstaticdomainof-f.md) | pattern | Every static domain adsStaticDomainOf f with f > 0 is preconnected (GX.isPreconnected_adsS |
| [0617](entries/0617-a-non-empty-second-countable-clopen-k-of.md) | pattern | A non-empty, second countable clopen K of a T1 space meets every Cauchy surface of every C |
| [0618](entries/0618-to-count-the-components-of-m-index-them.md) | pattern | To count the components of M, index them by ConnectedComponents M with K q = coe preimage  |
| [0619](entries/0619-an-empty-space-is-second-countable-by-to.md) | pattern | An empty space is second countable by (TopologicalSpace.isTopologicalBasis_empty.2 hE).sec |
| [0620](entries/0620-a-subset-of-the-range-of-an-open-embeddi.md) | pattern | A subset of the range of an open embedding of a second countable space is second countable |
| [0621](entries/0621-geroch-for-particle-structures-holds-wit.md) | pattern | Geroch for particle structures holds without connectedness |
| [0622](entries/0622-to-transport-a-property-from-an-opens-su.md) | pattern | To transport a property from an Opens subtype K to connectedComponent x, destructure K as  |
| [0623](entries/0623-the-trace-subtype-val-s-of-a-second-coun.md) | pattern | The trace Subtype.val ⁻¹' S of a second countable S inside a subspace K is second countabl |
| [0624](entries/0624-isiso-of-singular-chart-structures-is-lo.md) | pattern | IsIso of singular chart structures is local |
| [0625](entries/0625-to-glue-compatible-isometric-embeddings.md) | pattern | To glue compatible isometric embeddings of a chain of opens into one on sSup |
| [0626](entries/0626-an-isisometricembedding-from-an-empty-ty.md) | pattern | An IsIsometricEmbedding from an empty type into a nonempty one does not exist (the OpenPar |
| [0627](entries/0627-inside-namespace-gx-singularchartstructu.md) | pattern | Inside namespace GX.SingularChartStructure, `id h` resolves to IsIsometricEmbedding.id; co |
| [0628](entries/0628-writing-ssup-c.md) | pattern | Writing `(sSup c  |
| [0629](entries/0629-rewriting-j-i-s-in-a-goal-whose-opens-me.md) | pattern | Rewriting j '' (i '' S) in a goal whose Opens mentions hj.1.rangeOpens of a Cauchy embeddi |
| [0630](entries/0630-a-common-sub-extension-of-two-extensionf.md) | pattern | A common sub-extension of two ExtensionFor is best realised as an open of the first extens |
| [0631](entries/0631-a-cauchy-embedding-into-a-hausdorff-seco.md) | pattern | A Cauchy embedding into a Hausdorff, second countable, causal target reflects the causal r |
| [0632](entries/0632-to-place-a-whole-chain-of-curves-inside.md) | pattern | To place a whole chain of curves inside an open set, show every intermediate point lies be |
| [0633](entries/0633-the-pair-gluing-of-extensions-causal-glu.md) | pattern | The pair gluing of extensions (Causal.Gluing j1 j2) lives in Type u for extensions in Type |
| [0634](entries/0634-lean-causal-s-twopiece-is-imported-from.md) | pattern | lean-causal's TwoPiece is in Causal.TwoPiece |
| [0635](entries/0635-the-model-free-kside-sing-empty-is-deriv.md) | pattern | The model-free KSide (Sing empty) is derived from global hyperbolicity, Tarentin, push-up, |
| [0636](entries/0636-a-common-sub-extension-w-f-is-a-lean-cau.md) | pattern | A common sub-extension (W, f) is a lean-causal IsCorrPair for any extension psi of f and a |
| [0637](entries/0637-the-gluing-of-extensionglue-along-common.md) | pattern | The gluing of ExtensionGlue along commonSubExt is Causal.Gluing (val  |
| [0638](entries/0638-a3-at-a-regular-corresponding-pair-is-gx.md) | pattern | A3 at a regular corresponding pair is GX.SingularChartStructure.germExt_regular_future (an |
| [0639](entries/0639-the-identity-principle-for-isomorphisms.md) | pattern | The identity principle for isomorphisms of singular (G,X)-structures is GX.SingularChartSt |
| [0640](entries/0640-the-map-f.md) | pattern | The map f  |
| [0641](entries/0641-the-flat-sheet-sheetstructure-sheetcausa.md) | pattern | The flat sheet (sheetStructure, sheetCausality = Causal.minkowski 2) is a cheap fully prov |
| [0642](entries/0642-time-translations-t-x-t-c-x-are-causal-a.md) | pattern | Time translations (t, x) -> (t + c, x) are causal automorphisms of every static spacetime |
| [0643](entries/0643-a-cone-slice-the-localmodel-coneslicefut.md) | pattern | A cone slice (the LocalModel coneSliceFuture/coneSlicePast shape) transfers through any ch |
| [0644](entries/0644-gx-staticcausality-coneslice-is-the-stat.md) | pattern | GX.staticCausality_coneSlice is the static cone slice for every metric, geodesic, weakly l |
| [0645](entries/0645-adshemi-d-is-weakly-locally-compact-by-g.md) | pattern | AdSHemi d is weakly locally compact by GX.AdSHemi.weaklyLocallyCompactSpace (a theorem, us |
| [0646](entries/0646-gx-e0cbg-isemorphismon-of-chartiso-gx-bt.md) | pattern | GX.E0CBG.isEMorphismOn_of_chartIso (GX/BTZ/CBG.lean) is the generic chart-isomorphism-to-I |
| [0647](entries/0647-for-a-causally-convex-v-t-inside-v-and-q.md) | pattern | For a causally convex V, T inside V and q in closure V, I-(q) inter J+(T) is inside V with |
| [0648](entries/0648-the-chronal-segment-of-singular-points-e.md) | pattern | The chronal segment of singular points ending at a singular point of a particle structure, |
| [0649](entries/0649-the-enlargement-of-a-common-sub-extensio.md) | pattern | The enlargement of a common sub-extension at a corner point is GX.SingularChartStructure.E |
| [0650](entries/0650-an-inverse-germ-undoes-a-germ-near-a-fro.md) | pattern | An inverse germ undoes a germ near a frontier point of a particle structure |
| [0651](entries/0651-the-cauchy-clause-of-an-enlargement-need.md) | pattern | The Cauchy clause of an enlargement needs only causality, not global hyperbolicity |
| [0652](entries/0652-for-the-timelike-line-the-centre-of-any.md) | pattern | For the timelike line, the centre of any open interval is a Cauchy surface of it (GX.timel |
| [0653](entries/0653-causal-gatearc-0-0-is-unfold-causal-gate.md) | pattern | Causal.gateArc 0 = 0 is `unfold Causal.gateArc orderIsoIooNegOneOne; simp` (orderIsoIooNeg |
| [0654](entries/0654-gx-singular-quotient-carries-its-own-cop.md) | pattern | GX.Singular.Quotient carries its own copy of the flat-cone toolkit (GX.angDist, GX.coneE,  |
| [0655](entries/0655-the-spherical-triangle-inequality-is-mat.md) | pattern | The spherical triangle inequality is mathlib's InnerProductGeometry.angle_le_angle_add_ang |
| [0656](entries/0656-a-constant-speed-great-circle-arc-is-sin.md) | pattern | A constant-speed great-circle arc is (sin((1-s)D) u + sin(sD) v)/sin D; GX.slerp_identity  |
| [0657](entries/0657-in-a-long-proof-with-many-set-abbreviati.md) | pattern | In a long proof with many `set` abbreviations, linear_combination and nlinarith can time o |
| [0658](entries/0658-gx-sphcone-gx-spherical-conesurface-is-t.md) | pattern | GX.SphCone (GX.Spherical.ConeSurface) is the (G,X)-structure spherical cone with no metric |
| [0659](entries/0659-a-hypothesis-needed-in-both-time-orienta.md) | pattern | A hypothesis needed in both time orientations over a class not closed under D.dual can be  |
| [0660](entries/0660-maximal-iscommonsub-e1-e2-w-unfolds-to-a.md) | pattern | Maximal (IsCommonSub e1 e2) W unfolds to an And, so dot notation hmax.no_germs_of_maximal  |
| [0661](entries/0661-the-morphisms-of-commonsubext-hr-hw-into.md) | pattern | The morphisms of commonSubExt hR hW into e1 and e2 are Subtype.val and the map f of W |
| [0662](entries/0662-the-past-twin-of-corrtypeagree-s-segment.md) | pattern | The past twin of CorrTypeAgree's segment lemma is exists_segment_above (Icc (tau x) (tau x |
| [0663](entries/0663-pushangle-pt-reaches-every-point-near-th.md) | pattern | PushAngle.pt reaches every point near the vertex, singular ones included (rho = 0), and it |
| [0664](entries/0664-a-continuous-surjection-onto-a-hausdorff.md) | pattern | A continuous surjection onto a Hausdorff space is a quotient map as soon as its restrictio |
| [0665](entries/0665-on-a-time-like-line-at-kappa-1-the-line.md) | pattern | On a time-like line at kappa = -1, the line point of proper time theta with cos theta >= 0 |
| [0666](entries/0666-the-radius-of-e-e-l-is-not-an-invariant.md) | pattern | The radius of e(e(L)) is not an invariant |
| [0667](entries/0667-to-extend-a-vertex-germ-isomorphism-to-a.md) | pattern | To extend a vertex germ isomorphism to a global isomorphism of kappa-suspensions use GX.Ga |
| [0668](entries/0668-a-conical-identity-psi-x-r-f-x-c-x-r-pro.md) | pattern | A conical identity psi [x, r] = [F x, c(x) r] proved at the regular points of BiSusp exten |
| [0669](entries/0669-rcases-pattern-pitfall.md) | pattern | rcases pattern pitfall |
| [0670](entries/0670-causal-remarks-singularrowsdiamond-has-n.md) | pattern | isOpen_Jminus_of_pushUp of Causal.Remarks.SingularRowsDiamond is isOpen_Jplus_of_pushUp for the dual |
| [0671](entries/0671-the-past-slab-j-t-cap-j-x-is-cbg-iscompa.md) | pattern | The past slab J-(T) cap J+(x) is CBG.isCompact_Jplus_inter_Jminus_of_isCompact read on C.d |
| [0672](entries/0672-for-the-static-instance-tau-prod-fst-is.md) | pattern | For the static instance, tau = Prod.fst is strictly increasing along <= between distinct p |
| [0673](entries/0673-the-line-germ-at-a-line-point-of-e-e-l-a.md) | pattern | The line germ at a line point of e(e(L)) at kappa = -1 is GX.GammaLinkCircle.DevData.exist |
| [0674](entries/0674-the-global-rescaled-suspension-of-a-vert.md) | pattern | The global rescaled suspension of a vertex germ keeps the whole singular line with factor  |
| [0675](entries/0675-identity-principle-at-a-singular-or-regu.md) | pattern | Identity principle at a singular or regular point of a particle structure in one call |
| [0676](entries/0676-to-put-line-points-in-the-source-or-targ.md) | pattern | To put line points in the source or target of centrePH (-1) c without the 2π wrap, keep al |
| [0677](entries/0677-a-map-out-of-sphhemicone-is-defined-on-s.md) | pattern | A map out of SphHemiCone α is defined on SphHemiConePoint α and descended through Prod.map |
| [0678](entries/0678-continuity-at-the-apex-of-h-is-uniform-i.md) | pattern | Continuity at the apex of H_α is uniform in the direction |
| [0679](entries/0679-the-angle-section-of-every-pushangle-has.md) | pattern | The angle section ψ of every PushAngle has period C.coneAngle (PushAngle.ψ_add_int_iff, ex |
| [0680](entries/0680-the-subtype-c-restrict-w-tosubtype-inher.md) | pattern | The subtype (C.restrict W).toSubtype inherits Tarentin from the unfolded TarentinOn W and  |
| [0681](entries/0681-global-hyperbolicity-of-a-causally-conve.md) | pattern | Global hyperbolicity of a causally convex open set needs only the diamonds between its own |
| [0682](entries/0682-a-static-domain-g-t-f-with-f-g-1-lipschi.md) | pattern | A static domain {-g < t < f} with f, g 1-Lipschitz is causally convex without the positivi |
| [0683](entries/0683-a3-at-a-corresponding-pair-of-line-point.md) | pattern | A3 at a corresponding pair of line points (kappa = -1, particle structures) is GX.Singular |
| [0684](entries/0684-to-read-the-line-on-either-side-of-a-ver.md) | pattern | To read the line on either side of a vertex reading phi of x in M, use IsParticleStructure |
| [0685](entries/0685-when-two-isomorphisms-are-known-to-agree.md) | pattern | When two isomorphisms are known to agree only near singular points, run the identity princ |
| [0686](entries/0686-to-compare-a-chart-of-e-l-with-ads-stati.md) | pattern | To compare a chart of e(𝔢(L)) with ũAdS₃ statically, build the isomorphism explicitly (GX |
| [0687](entries/0687-gx-e0-chartiso-of-isonear-gx-e0-isonear.md) | pattern | GX.E0.chartIso_of_isoNear, GX.E0.IsoNear.congr, GX.E0.chartIso_trans (GX/BTZ/Causality.lea |
| [0688](entries/0688-gx-chartiso-prod-of-dist-eq.md) | pattern | GX.chartIso_prod_of_dist_eq |
| [0689](entries/0689-a-direction-on-sphhemicone-off-the-apex.md) | pattern | A direction on SphHemiCone off the apex is GX.SphHemiCone.dirOf (continuous off the apex)  |
| [0690](entries/0690-a-sorry-free-part-of-a-target-can-gradua.md) | pattern | A sorry-free part of a target can graduate if it is split into its own file |
| [0691](entries/0691-sphhemicone-0-is-weakly-locally-compact.md) | pattern | SphHemiCone α (α > 0) is weakly locally compact by the instance GX.SphHemiCone.instWeaklyL |
| [0692](entries/0692-the-causality-of-record-of-a-time-like-m.md) | pattern | The Causality of record of a time-like model e(𝔢(L)) for an IsIso.chartIso composition is  |
| [0693](entries/0693-a-prop-hypothesis-over-time-like-circles.md) | pattern | A Prop hypothesis over time-like circles that mentions staticCausality (SphHemiCone C.cone |
| [0694](entries/0694-for-the-slab-clause-of-k-on-any-t2-secon.md) | pattern | For the slab clause of (K) on any T2 second countable particle structure at κ = −1 with D  |
| [0695](entries/0695-a-t2-particle-structure-at-1-has-no-isol.md) | pattern | A T2 particle structure at κ = −1 has no isolated point (IsParticleStructure.not_isOpen_si |
| [0696](entries/0696-extensionfor-base-with-w-rangeopens-of-i.md) | pattern | ExtensionFor.base with W = ⊤ (rangeOpens of id rewritten to ⊤) is the cheapest way to disc |
| [0697](entries/0697-chart-transitions-of-e-l-are-in-p-not-on.md) | pattern | Chart transitions of e(𝔢(L)) are in Γ_p, not only in SO₀(1,2) |
| [0698](entries/0698-a-developed-relation-between-a-line-poin.md) | pattern | A developed relation between a line point and a point whose developed values are the Γ_p-t |
| [0699](entries/0699-near-a-time-like-line-at-1-the-developed.md) | pattern | Near a time-like line at κ = −1, the developed relations of a pair touching the line are t |
| [0700](entries/0700-the-curves-of-record-of-e-l-as-a-singula.md) | pattern | The curves of record of e(𝔢(L)) as a singular κ-structure are exactly its model curves |
| [0701](entries/0701-a-local-to-global-time-bound-along-a-cur.md) | pattern | A local-to-global time bound along a curve (d(x(s), x(s')) ≤ t(s') − t(s)) is a continuous |
| [0702](entries/0702-gx-exists-staticcurve-of-path-turns-any.md) | pattern | GX.exists_staticCurve_of_path turns any continuous path in ℝ × X along which t does not de |
| [0703](entries/0703-membership-in-causal-chartimage-e-v-is-b.md) | pattern | Membership in Causal.chartImage e V is best given by Causal.mem_chartImage_of_mem; an anon |
| [0704](entries/0704-to-prove-the-regular-clause-of-a-curve-g.md) | pattern | To prove the regular clause of a curve given in static coordinates near a regular point of |
| [0705](entries/0705-a-relation-of-staticcausality-is-witness.md) | pattern | A relation of staticCausality is witnessed by one Lipschitz graph, so the converse of a st |
| [0706](entries/0706-the-assembly-exists-isonear-line-t-bbs-s.md) | pattern | The assembly exists_isoNear_line (T-bbs-s6-line-time) needs hcos (cos θ_p(s) ≥ 0 on the li |
| [0707](entries/0707-the-arc-condition-hcos-cos-p-s-0-on-the.md) | pattern | The arc condition hcos (cos θ_p(s) ≥ 0 on the line points of Susp.ball ε) follows from hT  |
| [0708](entries/0708-gx-vertexstaticchartiso-proves-gx-vertex.md) | pattern | GX.vertexStaticChartIso proves GX.VertexStaticChartIso outright; the ConeSliceLine results |
| [0709](entries/0709-tarentin-and-push-up-of-a-causality-of-r.md) | pattern | Tarentin and push-up of a Causality of record of a particle structure at kappa = -1 are pr |
| [0710](entries/0710-the-unfolded-tarentinon-crosses-a-causal.md) | pattern | The unfolded TarentinOn crosses a Causal.ChartIso on opens inside the source (GX.ParticleC |
| [0711](entries/0711-at-a-singular-point-of-a-particle-struct.md) | pattern | At every point of a particle structure, exists_staticChartIso gives one |
| [0712](entries/0712-extensionfor-ofmem-re-reads-an-extension.md) | pattern | ExtensionFor.ofMem re-reads an extension in another class with the same data, and IsCommon |
| [0713](entries/0713-the-interface-s-exists-mor-t2space-needs.md) | pattern | The interface's exists_mor_t2Space needs its class closed under restriction; for a class t |
| [0714](entries/0714-to-refute-global-hyperbolicity-of-a-stat.md) | pattern | To refute global hyperbolicity of a static Causality ℝ × X with X non-compact of bounded d |
| [0715](entries/0715-every-point-of-a-particle-structure-at-k.md) | pattern | Every point of a particle structure at kappa = -1 has a static chart |
| [0716](entries/0716-in-staticcausality-x-the-open-vertical-d.md) | pattern | In staticCausality X the open vertical diamond {z / dist p.2 z.2 < z.1 - p.1 + eps and dis |
| [0717](entries/0717-causal-diamondconfinement-stronglycausal.md) | pattern | Causal.DiamondConfinement (StronglyCausalOn, LocallyStronglyCausal, stronglyCausalOn_top,  |
| [0718](entries/0718-stronglycausalon-crosses-a-chartiso-on-a.md) | pattern | StronglyCausalOn crosses a ChartIso on any open W inside the chart source by pulling back  |
| [0719](entries/0719-causal-diamondconfinement-lean-stronglyc.md) | pattern | Causal/DiamondConfinement.lean (StronglyCausalOn) has no olean in lean-gx's .lake at the p |
| [0720](entries/0720-gx-exists-first-mem-frontier-gives-the-f.md) | pattern | GX.exists_first_mem_frontier gives the first exit of a path from int N through frontier N  |
| [0721](entries/0721-the-past-form-of-a-statement-about-c-jpl.md) | pattern | The past form of a statement about C.Jplus, C.Tarentin and C.CausallyConvexIn is the same  |
| [0722](entries/0722-lean-causal-s-causal-totalline-causal-ch.md) | pattern | lean-causal's Causal.twoWayLine (Causal/DiamondConfinement.lean), a Causality on ℝ that is not strongly causal |
| [0723](entries/0723-timelikeline-isopen-jplus-jminus-causal.md) | pattern | timelikeLine_isOpen_Jplus / _Jminus (Causal/LemmaKBare.lean l.597–600) and timelikeLine_si |
| [0724](entries/0724-a-causal-chartiso-restricted-to-an-open.md) | pattern | A Causal.ChartIso restricted to an open set (OpenPartialHomeomorph.restrOpen) is a Causal |
| [0725](entries/0725-at-a-singular-point-of-any-particle-stru.md) | pattern | At a singular point of any particle structure (kappa = -1), GX.SingularChartStructure.exis |
| [0726](entries/0726-a-causal-curve-of-record-with-values-in.md) | pattern | A causal curve of record with values in V gives staticLe in the chart image directly from  |
| [0727](entries/0727-the-graph-lemma-at-a-line-point-is-gx-st.md) | pattern | The graph lemma at a line point is GX.StaticGraph.exists_lipschitz_graph |
| [0728](entries/0728-a-static-domain-g-t-f-with-f-g-1-lipschi.md) | pattern | A static domain {-g < t < f} with f, g 1-Lipschitz is chronologically convex for staticCau |
| [0729](entries/0729-punctured-balls-about-the-apex-of-sphhem.md) | pattern | Punctured balls about the apex of SphHemiCone α are preconnected for every α and radius (G |
| [0730](entries/0730-the-static-diamond-d-r-about-t0-a-is-gx.md) | pattern | The static diamond D_r about (t0, a) is GX.StaticGraph.staticDiamond a t0 r, a GX.staticDo |
| [0731](entries/0731-a-causal-chartiso-c-d-e-restricted-to-an.md) | pattern | A Causal.ChartIso C D e restricted to an open W ≤ chartSource e is a Causal.IsCausalIso of |
| [0732](entries/0732-any-property-transported-by-iscausaliso.md) | pattern | Any property transported by IsCausalIso (GH, Tarentin, push-up, causal, Cauchy surfaces, a |
| [0733](entries/0733-after-intro-d-t-on-a-goal-with-let-d-let.md) | pattern | After `intro D T` on a goal with `let D := …; let T := …`, a later `set W := <subterm> wit |
| [0734](entries/0734-a-theorem-in-a-section-with-fact-0-that.md) | pattern | A theorem in a section with `[Fact (0 < α)]` that does not use it fails warningAsError (un |
| [0735](entries/0735-isspacelikec1-is-local.md) | pattern | IsSpacelikeC1 is local |
| [0736](entries/0736-to-transport-the-c-space-like-clause-fro.md) | pattern | To transport the C¹ space-like clause from ũAdS₃ to a restricted structure B = A.restrictO |
| [0737](entries/0737-curve-clauses-of-record-on-a-domain-with.md) | pattern | Curve clauses of record on a domain with a static ChartIso need no window |
| [0738](entries/0738-to-transport-a-lean-causal-chronology-of.md) | pattern | To transport a lean-causal chronology of a restricted structure to the static time, rewrit |
| [0739](entries/0739-a-single-time-like-curve-of-record-gives.md) | pattern | A single time-like curve of record gives lt ⊤ for adsParticleCausality by Relation.TransGe |
| [0740](entries/0740-for-pastfor-futfor-single-curves-not-cha.md) | pattern | For pastFor/futFor (single curves, not chains), build the curve from Causal.staticLt_of_ba |
| [0741](entries/0741-when-mem-closure-image-is-fed-to-closure.md) | pattern | When mem_closure_image is fed to closure_mono with a goal about Subtype.val, give closure_ |
| [0742](entries/0742-sphhemicone-0-is-compact-gx-sphhemicone.md) | pattern | SphHemiCone α (α > 0) is σ-compact (GX.SphHemiCone.instSigmaCompactSpace |
| [0743](entries/0743-to-get-t2space-and-secondcountabletopolo.md) | pattern | To get T2Space and SecondCountableTopology on a chart preimage M_c = chartPreimage e V, us |
| [0744](entries/0744-the-chart-of-exists-particlestaticchart.md) | pattern | The chart of exists_particleStaticChart is existential, so a new clause about it (as hreg) |
| [0745](entries/0745-a-separable-non-empty-metric-space-carri.md) | pattern | A separable non-empty metric space carries an s-finite measure positive on every non-empty |
| [0746](entries/0746-lean-causal-s-staticcausality-stronglyca.md) | pattern | lean-causal's staticCausality.stronglyCausalOpen (Causal/Model/StaticCauchy.lean) is the c |
| [0747](entries/0747-exists-staticchartiso-hides-the-model-s.md) | pattern | exists_staticChartIso hides the model's separability; a closer who needs a measure on the  |
| [0748](entries/0748-geroch-s-i-ii-at-a-t2-second-countable-p.md) | pattern | Geroch's (i)=>(ii) at a T2, second countable particle structure at kappa = -1 with lean-ca |
| [0749](entries/0749-j-pm-p-p-at-every-point-of-a-t2-particle.md) | pattern | J^pm(p) /= {p} at every point of a T2 particle structure for every Causality of record is  |
| [0750](entries/0750-gx-e0spear-iscauchysurface-level-is-stat.md) | pattern | GX.E0Spear.isCauchySurface_level is stated for X  |
| [0751](entries/0751-a-regular-point-needs-no-rotation-onto-t.md) | pattern | A regular point needs no rotation onto the pole |
| [0752](entries/0752-the-record-clauses-of-a-static-slice-cur.md) | pattern | The record clauses of a static slice (curve to staticLe, acausal, edgeless, C¹ space-like  |
| [0753](entries/0753-model-free-candidates-for-lean-causal.md) | pattern | Model-free candidates for lean-causal |
| [0754](entries/0754-the-hyperbolic-cone-of-angle-is-gx-hyppl.md) | pattern | The hyperbolic cone of angle α is GX.HypPlaneCone α (GXScaffold/Lorentz/HypPlaneCone.lean) |
| [0755](entries/0755-the-hyperbolic-law-of-cosines-gx-hyplaw.md) | pattern | The hyperbolic law of cosines GX.hypLaw r s a = arcosh(cosh r cosh s − sinh r sinh s cos a |
| [0756](entries/0756-the-hyperbolic-geodesic-of-a-cone-sector.md) | pattern | The hyperbolic geodesic of a cone sector is the hyperboloid arc (sinh((1−s)D)u + sinh(sD)v |
| [0757](entries/0757-hypplanecone-2-is-gx-hypplaneconetwopiis.md) | pattern | HypPlaneCone (2π) ≃ᵢ ℍ is GX.hypPlaneConeTwoPiIso (apex ↦ I), inverse through cay, 2·artan |
| [0758](entries/0758-a-map-of-static-spacetimes-over-geodesic.md) | pattern | A map of static spacetimes over geodesic spaces that carries both global relations (d <= D |
| [0759](entries/0759-continuity-of-a-map-between-two-separati.md) | pattern | Continuity of a map between two separation-quotient cones is easiest through continuous_if |
| [0760](entries/0760-points-of-hypplanecone-and-sphhemicone-a.md) | pattern | Points of HypPlaneCone and SphHemiCone are equal iff the radii agree and, off the apex, th |
| [0761](entries/0761-inside-namespace-gx-a-theorem-named-cont.md) | pattern | Inside namespace GX a theorem named Continuous.foo is GX.Continuous.foo and dot notation o |
| [0762](entries/0762-sphhemicone-continuous-rad-already-exist.md) | pattern | SphHemiCone.continuous_rad already exists (GX/Lorentz/LineStaticCausal.lean l.203); do not |
| [0763](entries/0763-at-a-time-like-p-p-contains-the-rotation.md) | pattern | At a time-like p, Γ_p contains the rotation by every angle |
| [0764](entries/0764-a-time-like-p-p-circle-of-any-cone-angle.md) | pattern | A time-like (Γ_p, ℓ(p))-circle of any cone angle θ > 0 is GX.exists_elliptic_coneAngle (li |
| [0765](entries/0765-the-hyperbolic-cone-surface-of-record-is.md) | pattern | The hyperbolic cone surface of record is GX.HypConeStructure S (GXScaffold/Lorentz/HypCone |
| [0766](entries/0766-hypplanecone-2-is-the-upper-sheet-x-0-of.md) | pattern | HypPlaneCone (2π) is the upper sheet {x₀ > 0} of S_n = n^⊥ ∩ AdS₃ through GX.hypPlaneOPH ( |
| [0767](entries/0767-rotations-of-the-space-plane-of-1-2-are.md) | pattern | Rotations of the space plane of ℝ^{1,2} are GX.minkSpaceRot a ∈ Causal.Flat.lorentz 2, and |
| [0768](entries/0768-hypplanecone-has-its-own-dirof-sector-se.md) | pattern | HypPlaneCone has its own dirOf, sector, sectorMap, sectorPH (namespace GX.HypPlaneCone, Hy |
| [0769](entries/0769-changes-of-sector-charts-are-proved-loca.md) | pattern | Changes of sector charts are proved locally constant rotations by the model-free GX.eventu |
| [0770](entries/0770-a-theorem-name-kpolar-self-already-exist.md) | pattern | A theorem name kPolar_self already exists in GX.BBS.FutPast (kPolar κ a a = kForm κ a); do |
| [0771](entries/0771-a-total-inverse-into-the-subtype-hypsn-i.md) | pattern | A total inverse into the subtype HypSn is written with a classical dite falling back on a  |
| [0772](entries/0772-a-chart-e-of-adscoverstructure-s-atlas-i.md) | pattern | A chart e' of adsCoverStructure's atlas is read through maximalAtlas_adsCover after a chan |
| [0773](entries/0773-on-hypplanecone-2-a-sector-chart-equals.md) | pattern | On HypPlaneCone (2π) a sector chart equals hypPlaneEmb off the apex (GX.hypSectorChart_two |
| [0774](entries/0774-for-product-charts-refl-prod-e-an-eventu.md) | pattern | For product charts (refl ℝ).prod e, an eventual identity on S lifts to ℝ × S by (continuou |
| [0775](entries/0775-the-cone-lines-of-m-s-are-particle-lines.md) | pattern | The cone lines of M(S) are particle lines |
| [0776](entries/0776-to-read-a-point-of-e-l-far-from-the-vert.md) | pattern | To read a point of e(𝔢(L)) far from the vertex in the line static chart, compose with GX.s |
| [0777](entries/0777-to-check-an-isiso-into-e-l-at-a-regular.md) | pattern | To check an IsIso into e(𝔢(L)) at a regular point, compose with regChart about the point's |
| [0778](entries/0778-issingularadsspacetime-s-of-m-s-holds-if.md) | pattern | IsSingularAdSSpacetime (ℝ × S) of M(S) holds iff T2Space S (GX.UnorientedHypConeStructure.isSingular |
| [0779](entries/0779-the-cone-angle-of-a-cone-point-of-a-hypc.md) | pattern | The cone angle of a cone point of a HypConeStructure is unique (GX.UnorientedHypConeStructure.coneAn |
| [0780](entries/0780-on-the-lower-sheet-of-s-n-the-normal-n-i.md) | pattern | On the lower sheet of S_n the normal n is past-directed (kTime p n = x0), so a HypConeStru |
| [0781](entries/0781-to-prove-two-causalities-equal-it-suffic.md) | pattern | To prove two Causalities equal, it suffices to give near each point one chart E and one mo |
| [0782](entries/0782-chartiso-staticcausality-of-dist-gx-lore.md) | pattern | chartIso_staticCausality_of_dist (GX/Lorentz/FuchsianChart.lean) makes any chart of static |
| [0783](entries/0783-at-a-cone-line-use-the-explicit-chart-id.md) | pattern | At a cone line, use the explicit chart (id x phi) >> fuchsLineChart >> lineStaticChart |
| [0784](entries/0784-every-level-t-c-of-causal-staticcausalit.md) | pattern | Every level {t = c} of Causal.staticCausality X over a complete geodesic metric space X is |
| [0785](entries/0785-for-a-hypconestructure-with-isconemetric.md) | pattern | For a HypConeStructure with IsConeMetric, (Causal.staticCausality S).toPrecausality = A.fu |
| [0786](entries/0786-m-s-is-globally-hyperbolic-in-the-bbs-re.md) | pattern | M(S) is globally hyperbolic in the BBS record sense (IsGloballyHyperbolic) for complete ge |
| [0787](entries/0787-the-c-space-like-clause-of-a-level-of-m.md) | pattern | The C¹ space-like clause of a level of M(S) needs no time orientation |
| [0788](entries/0788-sphhemicone-had-no-rotation-about-the-ap.md) | pattern | SphHemiCone α had no rotation about the apex; GX.SphHemiCone.rotate (scaffold Lorentz/Fuch |
| [0789](entries/0789-the-marked-assembly-of-bbslem-spacetime.md) | pattern | The marked assembly of bbslem:spacetime_particle_corresponding_singular is a single conjun |
| [0790](entries/0790-a-cited-theorem-under-a-delegated-ruling.md) | pattern | A cited theorem under a delegated ruling (DEC-289) is a def of type Prop quantifying over  |
| [0791](entries/0791-hasapproxmidpoints-and-hopfrinowcohnvoss.md) | pattern | HasApproxMidpoints and HopfRinowCohnVossen are model-free and candidates for lean-causal b |
| [0792](entries/0792-hypplanecone-is-gx-hypplanecone-polarhom.md) | pattern | HypPlaneCone α ≃ₜ ℂ is GX.HypPlaneCone.polarHomeo (α > 0), built as a continuous proper bi |
| [0793](entries/0793-a-ball-of-a-normed-space-onto-the-space.md) | pattern | A ball of a normed space onto the space itself |
| [0794](entries/0794-a-cone-point-of-a-hyperbolic-cone-surfac.md) | pattern | A cone point of a hyperbolic cone surface with IsConeMetric has a cone-ball chart (GX.Unor |
| [0795](entries/0795-mathlib-at-this-pin-has-no-topological-r.md) | pattern | Mathlib at this pin has no topological retract |
| [0796](entries/0796-the-static-cylinder-s0-d-s0-d-x-b-x-d-is.md) | pattern | The static cylinder (s0-d, s0+d) x B(x,d) is the max-metric ball of R x X (GX.staticCyl_eq |
| [0797](entries/0797-every-clause-about-the-causality-of-reco.md) | pattern | Every clause about the Causality of record of M(S) reduces to Causal.staticCausality S by  |
| [0798](entries/0798-g-n-is-transitive-on-the-upper-sheet-of.md) | pattern | G_n is transitive on the upper sheet of S_n |
| [0799](entries/0799-for-a-local-statement-at-any-point-of-a.md) | pattern | For a local statement at any point of a hyperbolic cone surface of record with IsConeMetri |
| [0800](entries/0800-a-local-isometry-that-is-an-open-partial.md) | pattern | A local isometry that is an open partial homeomorphism carries small balls onto balls of t |
| [0801](entries/0801-the-definition-of-record-of-a-cylindrica.md) | pattern | The definition of record of a cylindrical neighbourhood is GX.SingularChartStructure.IsCyl |
| [0802](entries/0802-a-weak-deformation-retract-hatcher-ch-0.md) | pattern | A weak deformation retract (Hatcher Ch. 0) is GX.IsWeakDeformationRetract; the open slab ( |
| [0803](entries/0803-is-gx-realprodcomplexhomeor3-continuousl.md) | pattern | ℝ × ℂ ≃ₜ ℝ³ is GX.realProdComplexHomeoR3 (ContinuousLinearEquiv.ofFinrankEq with Complex.f |
| [0804](entries/0804-do-not-project-an-existential-with-2-2-i.md) | pattern | Do not project an existential with .2.2 in a term proof of a Prop conjunction |
| [0805](entries/0805-the-every-point-form-of-the-cylindrical.md) | pattern | The every-point form of the cylindrical neighbourhoods of M(S) needs no disc hypothesis |
| [0806](entries/0806-a-point-of-selfconestructure-off-the-ape.md) | pattern | A point of selfConeStructure θ off the apex is shown off the cone line by rad_eq_zero and  |
| [0807](entries/0807-sphhemicone-is-gx-sphhemicone-polarhomeo.md) | pattern | SphHemiCone α ≃ₜ ℂ is GX.SphHemiCone.polarHomeo (the gnomonic radius tan (rad x)); every b |
| [0808](entries/0808-balls-about-the-pole-adshemi-of-0-of-ads.md) | pattern | Balls about the pole AdSHemi.of 0 of AdSHemi 2 are discs by GX.AdSHemi.ballPoleHomeoComple |
| [0809](entries/0809-the-static-window-lemma-gx-staticcausali.md) | pattern | The static window lemma GX.staticCausality_lt_iff_of_ball_subset (and _past) is model-free |
| [0810](entries/0810-balls-about-every-point-of-adshemi-2-are.md) | pattern | Balls about every point of AdSHemi 2 are discs for small radius (GX.AdSHemi.exists_ball_ho |
| [0811](entries/0811-at-a-line-point-of-a-particle-structure.md) | pattern | At a line point of a particle structure, GX.SingularChartStructure.exists_staticChartIso_a |
| [0812](entries/0812-local-cylinders-relative-to-a-chart-sour.md) | pattern | Local cylinders relative to a chart source are GX.IsLocalCylinder C V x U; through any sta |
| [0813](entries/0813-the-frontier-of-a-chart-preimage-inside.md) | pattern | The frontier of a chart preimage inside the source needs no Hausdorff hypothesis |
| [0814](entries/0814-at-this-mathlib-pin-strictantion-has-lt.md) | pattern | At this mathlib pin StrictAntiOn has lt_iff_gt, not lt_iff_lt (Real.strictAntiOn_cos.lt_if |
| [0815](entries/0815-so-1-2-enters-g-n-in-one-step.md) | pattern | SO₀(1,2) enters G_n in one step |
| [0816](entries/0816-an-orthonormal-frame-a-e-e-of-minkowski.md) | pattern | An orthonormal frame (a, e₁, e₂) of Minkowski 2 with a future and vol3 a e₁ e₂ > 0 is an e |
| [0817](entries/0817-the-hyperbolic-triangle-gx-hyptriangle-m.md) | pattern | The hyperbolic triangle GX.HypTriangle mirrors GX.SphTriangle |
| [0818](entries/0818-inside-namespace-gx-a-bare-minkq-resolve.md) | pattern | Inside namespace GX, a bare minkQ resolves to GX.minkQ on ℝ × ℂ (Singular/Quotient), not C |
| [0819](entries/0819-a-gamma-p-fixed-direction-sigma-is-read.md) | pattern | A Gamma_p-fixed direction sigma is read on a (Gamma_p, l(p))-circle as GX.GammaLinkCircle |
| [0820](entries/0820-tpmk-is-an-abbrev-for-submodule-quotient.md) | pattern | tpMk is an abbrev for Submodule.Quotient.mk but rw with Submodule.Quotient.mk_smul does no |
| [0821](entries/0821-gx-arcpt-p-w-t-depends-on-the-lift-w-not.md) | pattern | GX.arcPt p w t depends on the lift w, not only on dirOf p w |
| [0822](entries/0822-the-double-of-a-hyperbolic-triangle-is-g.md) | pattern | The double of a hyperbolic triangle is GX.HypTriangle.coneStructure t  |
| [0823](entries/0823-polar-coordinates-of-about-e-t-are-gx-hy.md) | pattern | Polar coordinates of ℍ² about e_t are GX.HypTriangle.ex v, hypPlaneEmb ∘ polarHomeo⁻¹ of H |
| [0824](entries/0824-a-sector-chart-of-hypplanecone-is-snemb.md) | pattern | A sector chart of HypPlaneCone α is snEmb (ex (rad x · e^{iψ x})) with ψ the angRep lift ( |
| [0825](entries/0825-the-distance-of-the-double-of-a-hyperbol.md) | pattern | The distance of the double of a hyperbolic triangle is GX.HypTriangle.doubleDist (scaffold |
| [0826](entries/0826-to-show-a-metric-induces-a-given-compact.md) | pattern | To show a metric induces a given compact topology, prove the distance continuous on X x X  |
| [0827](entries/0827-two-geodesics-through-a-point-m-with-d-x.md) | pattern | Two geodesics through a point m with d(x,m) + d(m,y) = d(x,y) concatenate into a Causal.Ge |
| [0828](entries/0828-the-hyperbolic-arc-sinh-1-s-d-z-sinh-sd.md) | pattern | The hyperbolic arc (sinh((1-s)D) z + sinh(sD) w)/sinh D in R^{1,2} is GX.HypTriangle.hArc, |
| [0829](entries/0829-t-continuous-hdist-fold-comp-hf-prodmk-h.md) | pattern | t.continuous_hDist_fold.comp (hf.prodMk hg) as a term times out at whnf; write it as have  |
| [0830](entries/0830-g-n-is-so0-1-2.md) | pattern | G_n is SO0(1,2) |
| [0831](entries/0831-the-bridge-s-n-hs-2-is-gx-sntohs-an-open.md) | pattern | The bridge S_n -> HS^2 is GX.snToHS (an open partial homeomorphism GX.snToHSOPH with sourc |
| [0832](entries/0832-any-singular-g-n-s-n-structure-becomes-a.md) | pattern | Any singular (G_n, S_n)-structure becomes a singular HS-structure by GX.SingularChartStruc |
| [0833](entries/0833-gx-singularchartstructure-isiso-tohs-iff.md) | pattern | GX.SingularChartStructure.isIso_toHS_iff already contains the transfer of every cone chart |
| [0834](entries/0834-on-bisusp-l-the-base-point-of-a-regular.md) | pattern | On BiSusp L, the base point of a regular point is constant along an arc of one cone chart  |
| [0835](entries/0835-the-segment-cos-t-p-sin-t-b-n-a-p-lies-o.md) | pattern | The segment [cos t p + sin t (b n + a p)] lies on the eps-leaf of p exactly for cos t + a  |
| [0836](entries/0836-gx-gammalinkcircle-apexnorth-is-bisusp-n.md) | pattern | GX.GammaLinkCircle.apexNorth is BiSusp.north without a Nonempty instance argument (it uses |
| [0837](entries/0837-the-cone-metric-of-record-of-the-double.md) | pattern | The cone metric of record of the double of a hyperbolic triangle is GX.HypTriangle.isConeM |
| [0838](entries/0838-the-cross-distance-of-the-double-is-boun.md) | pattern | The cross distance of the double is bounded below by an unfolding, GX.HypTriangle.exists_h |
| [0839](entries/0839-at-a-vertex-v-i-with-i-2-the-reflection.md) | pattern | At a vertex v_i with α_i > π/2 the reflection σ_{i+2} f y' can leave the half-plane of e_{ |
| [0840](entries/0840-to-get-a-neighbourhood-v-of-x-with-a-pai.md) | pattern | To get a neighbourhood V of x with a pair condition on V × V, prove it eventually at (x, x |
| [0841](entries/0841-the-distance-of-hypplanecone-in-polar-co.md) | pattern | The distance of HypPlaneCone β in polar coordinates, the apex included, is GX.HypTriangle |
| [0842](entries/0842-the-polar-formulas-of-the-cone-charts-of.md) | pattern | The polar formulas of the cone charts of the double for every radius, the apex included, a |
| [0843](entries/0843-a-cone-point-of-angle-theta-is-the-apex.md) | pattern | A cone point of angle theta is the apex of e(L) for the explicit circle GX.coneApexCircle  |
| [0844](entries/0844-an-hs-isomorphism-needs-only-one-pair-of.md) | pattern | An HS-isomorphism needs only one pair of charts per regular point |
| [0845](entries/0845-istopologicalsurface-follows-from-t2spac.md) | pattern | IsTopologicalSurface follows from T2Space and, at each point, an open partial homeomorphis |
| [0846](entries/0846-a-singular-hs-structure-with-empty-regde.md) | pattern | A singular HS-structure with empty regDeSitter has no CCC (GX.SingularHSStructure.not_hasC |
| [0847](entries/0847-mathlib-at-this-pin-has-no-continuity-or.md) | pattern | Mathlib at this pin has no continuity or monotonicity lemma for Real.tanh; GX.continuous_t |
| [0848](entries/0848-the-cone-angle-of-an-explicit-circle-at.md) | pattern | The cone angle of an explicit circle at the pole is computed with the oriented GX.coneApex |
| [0849](entries/0849-to-get-a-degree-0-circle-of-a-prescribed.md) | pattern | To get a degree-0 circle of a prescribed type at p in dS2, run Misner's construction throu |
| [0850](entries/0850-a-circle-built-by-exists-gammalinkcircle.md) | pattern | A circle built by exists_gammaLinkCircle_quotient_of_lt_apply should be stated as GammaLin |
| [0851](entries/0851-bisusp-north-takes-s-nonempty-s-only.md) | pattern | BiSusp.north takes (S) [Nonempty S] only |
| [0852](entries/0852-the-regions-of-section-5-of-bbs-for-a-si.md) | pattern | The regions of section 5 of BBS for a singular HS-structure A are GX.SingularHSStructure.h |
| [0853](entries/0853-near-the-apex-p-bar-of-e-l-the-regular-p.md) | pattern | Near the apex p-bar of e(L), the regular points read in the piece of p when that piece is  |
| [0854](entries/0854-two-links-at-p-bar-of-one-time-like-poin.md) | pattern | Two links at p-bar of one time-like point lie in the same piece |
| [0855](entries/0855-a-topological-surface-gx-istopologicalsu.md) | pattern | A topological surface (GX.IsTopologicalSurface) is locally connected |
| [0856](entries/0856-sigma-minus-s-of-a-singularhsstructure-i.md) | pattern | Sigma minus S of a SingularHSStructure is an HS-structure without T2 |
| [0857](entries/0857-the-cases-of-bbsthm-thierry-are-gx-singu.md) | pattern | The cases of bbsthm:thierry are GX.SingularHSStructure.ThierryRegular, ThierryHoles (DEC-2 |
| [0858](entries/0858-the-boundary-circles-of-h-2-lie-in-the-c.md) | pattern | The boundary circles of H^2_+- lie in the closure of dS^2 |
| [0859](entries/0859-h-2-and-ds-2-as-plane-and-annulus.md) | pattern | H^2_+- and dS^2 as plane and annulus |
| [0860](entries/0860-the-de-sitter-hyperbolic-parts-of-a-susp.md) | pattern | The de Sitter / hyperbolic parts of a suspension e(L) are computed by reading every cone c |
| [0861](entries/0861-a-set-of-bisusp-s-cut-out-by-a-height-co.md) | pattern | A set of BiSusp S cut out by a height condition is a disc through BiSusp.homeomorphSph2 an |
| [0862](entries/0862-the-regions-of-a-part-p-u-v-with-u-v-ope.md) | pattern | The regions of a part P = U ∪ V with U, V open, disjoint and connected are {U, V} (GX.thie |
| [0863](entries/0863-at-a-light-like-p-a-degree-0-circle-thro.md) | pattern | At a light-like p, a degree-0 circle through any non-tangent direction is exists_isLiftedD |
| [0864](entries/0864-the-light-like-degree-0-types-are-read-o.md) | pattern | The light-like degree-0 types are read off IsLiftedDev.null_degree_zero (image {B(p,·) < 0 |
| [0865](entries/0865-two-links-at-p-bar-of-one-point-are-isom.md) | pattern | Two links at p-bar of one point are isomorphic through a move and have the same piece and  |
| [0866](entries/0866-an-element-of-so0-1-2-fixing-two-linearl.md) | pattern | An element of SO0(1,2) fixing two linearly independent vectors is 1 |
| [0867](entries/0867-a-circle-of-degree-0-at-a-non-time-like.md) | pattern | A circle of degree 0 at a non-time-like point has Delta.hol != 1 for every developing data |
| [0868](entries/0868-a-de-sitter-triangle-with-time-like-side.md) | pattern | A de Sitter triangle with time-like sides is GX.DSTriangle (scaffold Lorentz/DSTriangle, t |
| [0869](entries/0869-in-a-structure-instance-over-fin-3-fin-c.md) | pattern | In a structure instance over Fin 3, fin_cases leaves ⟨2, _⟩ and (1 + 1) in the goal that n |
| [0870](entries/0870-the-ray-of-a-nonzero-v-with-q-v-1-has-ds.md) | pattern | The ray of a nonzero v with Q v = 1 has dsHat equal to v (GX.DSTriangle.dsHat_vRay), so DS |
| [0871](entries/0871-isobasept-is-gx-singularhsstructure-isob.md) | pattern | isoBasePt is GX.SingularHSStructure.isoBasePt (namespace of HSIsotropicFoliation); a bare  |
| [0872](entries/0872-the-antipodal-singular-hs-structure-is-g.md) | pattern | The antipodal singular HS-structure is GX.SingularHSStructure.neg (Lorentz/ThierryCrunch) |
| [0873](entries/0873-the-link-at-p-of-a-is-gx-gammalinkcircle.md) | pattern | The link at p̄ of A⁻ is GX.GammaLinkCircle.neg C (point −p, charts followed by GX.linkOpp, |
| [0874](entries/0874-the-lifted-developing-pair-of-c-neg-is-e.md) | pattern | The lifted developing pair of C.neg is (E(−·), −D(−·) + 1, mirror f⁻¹) through tangentNeg  |
| [0875](entries/0875-passing-h-neg-a-c-neg-islifteddev-by-dot.md) | pattern | Passing h.neg (a C.neg.IsLiftedDev) by dot notation into IsLiftedDev.linkType_degree or ex |
| [0876](entries/0876-gx-linktype-ishighdegree-iff-ishighdegre.md) | pattern | GX.LinkType.isHighDegree_iff (IsHighDegree ↔ 4 ≤ degree) already exists in GX.BBS.HSCausal |
| [0877](entries/0877-the-double-of-a-de-sitter-triangle-is-gx.md) | pattern | The double of a de Sitter triangle is GX.DSTriangle.DSDouble t = Sph2 with fold foldV y =  |
| [0878](entries/0878-a-side-chart-of-a-double-is-cheapest-bui.md) | pattern | A side chart of a double is cheapest built backwards |
| [0879](entries/0879-two-distinct-side-charts-of-the-double-n.md) | pattern | Two distinct side charts of the double never meet on the circle s = 0 (height_ne_zero_of_m |
| [0880](entries/0880-the-vertex-links-of-a-de-sitter-triangle.md) | pattern | The vertex links of a de Sitter triangle double are GX.DSTriangle.exists_vertexCircle_same |
| [0881](entries/0881-on-an-interval-where-the-fixed-point-lif.md) | pattern | On an interval where the fixed-point lift F of A ≠ 1 has no fixed point, every lifted dire |
| [0882](entries/0882-a-lift-f-with-a-fixed-point-and-linkcove.md) | pattern | A lift F with a fixed point and linkCover (F x) = linkCover x has F x = x (GX.DSCircles.fi |
| [0883](entries/0883-inside-a-proof-whose-goal-mentions-a-set.md) | pattern | Inside a proof whose goal mentions a set K  |
| [0884](entries/0884-to-pass-through-a-direction-known-only-b.md) | pattern | To pass through a direction known only by one linear condition, use the IVT on s ↦ ⟨n, dsP |
| [0885](entries/0885-at-a-light-like-p-the-orthonormal-lift-t.md) | pattern | At a light-like p the orthonormal lift thierryU (B/Q(p)) degenerates; the null lift extrem |
| [0886](entries/0886-a-property-of-the-developed-image-that-i.md) | pattern | A property of the developed image that is Γ_p-invariant (for instance {B(p,·) > 0} for the |
| [0887](entries/0887-a-point-with-a-link-at-p-at-a-light-like.md) | pattern | A point with a link at p̄ at a light-like point is a photon |
| [0888](entries/0888-a-vertex-of-the-de-sitter-double-is-an-a.md) | pattern | A vertex of the de Sitter double is an apex through GX.DSApex.VertexPeriod.isApexLink |
| [0889](entries/0889-the-doubled-wedge-at-v-i-is-fv-0-for-fv.md) | pattern | The doubled wedge at v_i is {Fv ≥ 0} for Fv u = ⟨n_{i+2}, rfold_{i+1} (dsProj u)⟩ |
| [0890](entries/0890-developing-data-with-a-prescribed-coveri.md) | pattern | Developing data with a prescribed covering, developing map and holonomy |
| [0891](entries/0891-to-build-an-hs-chart-at-a-singular-point.md) | pattern | To build an HS-chart at a singular point onto a tube of 𝔢(L), define the inverse map on ℝ  |
| [0892](entries/0892-devray-k-y-is-defined-at-every-point-of.md) | pattern | devRay k y is defined at every point of the double and chartMap k (devRay k y) = y everywh |
| [0893](entries/0893-the-kite-double-is-ispositiveglue-but-no.md) | pattern | The kite double is IsPositiveGlue but not IsPositive (GX.dsKiteDouble_isSingularHSSurface) |
| [0894](entries/0894-to-exclude-closed-causal-curves-on-a-fol.md) | pattern | To exclude closed causal curves on a fold-built double whose side charts read fold on one  |
| [0895](entries/0895-inside-namespace-gx-a-bare-isfuturetimel.md) | pattern | Inside namespace GX, a bare isFutureTimelike_of_minkB_neg resolves to GX.isFutureTimelike_ |
| [0896](entries/0896-every-de-sitter-triangle-with-time-like.md) | pattern | Every de Sitter triangle with time-like sides has a top, a bottom and a middle vertex in t |
| [0897](entries/0897-the-pair-of-isotropic-labels-of-hs-is-gx.md) | pattern | The pair of isotropic labels of HS² is GX.dsLabelHomeo  |
| [0898](entries/0898-to-identify-a-null-direction-orthogonal.md) | pattern | To identify a null direction orthogonal to a de Sitter point, use eq_smul_nullDir with the |
| [0899](entries/0899-isoleaf-fixes-the-label-isofield-iota-gx.md) | pattern | isoLeaf ε fixes the (−ε)-label (isoField ε = iota (−ε)); GX.mem_isoLeaf_iff_dsLabel states |
| [0900](entries/0900-the-btz-like-gauge-of-l-is-gx-gammalinkc.md) | pattern | The BTZ-like gauge of 𝔢(L) is GX.GammaLinkCircle.DevData.btzGauge (β_p read in any chart,  |
| [0901](entries/0901-to-read-a-point-e-s-t-of-l-in-a-given-ch.md) | pattern | To read a point [E s, t] of 𝔢(L) in a given chart, apply eventually_chart_lift' with X = U |
| [0902](entries/0902-q-and-b-of-the-arc-vector-cos-t-p-sin-t.md) | pattern | Q and B of the arc vector cos t p + sin t w in closed form |
| [0903](entries/0903-a-single-long-estimate-proof-can-exceed.md) | pattern | A single long estimate proof can exceed the per-declaration heartbeat budget; split it int |
| [0904](entries/0904-lies-in-the-closure-of-leafover-1-u-iff.md) | pattern | σ lies in the closure of leafOver 1 u iff σ ∈ HS.closedDS and ι₁ σ = u (GX.mem_closure_lea |
| [0905](entries/0905-to-prove-a-quotient-compact-when-the-equ.md) | pattern | To prove a quotient compact when the equivariant function F blows up at the boundary of th |
| [0906](entries/0906-a-region-of-an-hs-quotient-is-the-image.md) | pattern | A region of an HS-quotient is the image of the corresponding piece upstairs (GX.orbitMk_me |
| [0907](entries/0907-ds-is-parametrised-by-t-leafpt-1-1-cos-s.md) | pattern | dS² is parametrised by (θ, t) ↦ leafPt 1 (1, cos θ, sin θ) t (GX.hsTorusPhi). An ι₁-arc of |
| [0908](entries/0908-for-a-btz-like-circle-the-developing-map.md) | pattern | For a BTZ-like circle the developing map Delta.d is injective and an open embedding (GX.Ga |
| [0909](entries/0909-height-tending-to-0-in-bisusp-l-is-conve.md) | pattern | Height tending to 0 in BiSusp L is convergence to the apex |
| [0910](entries/0910-a-curve-read-in-one-chart-as-g-isocurve.md) | pattern | A curve read in one chart as g * isoCurve eps sigma (phi t) with phi monotone is an IsoFut |
| [0911](entries/0911-composing-continuousat-arcpt-tendsto-com.md) | pattern | Composing (continuousAt_arcPt ...).tendsto.comp with an expected type spelled as arcPt p w |
| [0912](entries/0912-the-null-frame-p-isodir-p-isodir-p-at-p.md) | pattern | The null frame (p, isoDir ε p, isoDir (−ε) p) at p ∈ dS² is GX.eq_frame_decomp, with the G |
| [0913](entries/0913-near-p-ds-the-end-of-the-leaf-of-y-lies.md) | pattern | Near p ∈ dS² the end of the ε-leaf of y lies on the side of B(·, p) opposite to the side o |
| [0914](entries/0914-a-function-on-l-read-over-a-period-s-s-1.md) | pattern | A function on 𝔢(L) read over a period [s₀, s₀ + 1) is continuous on all of BiSusp L when i |
| [0915](entries/0915-in-degree-2-a-period-starting-at-a-p-fix.md) | pattern | In degree 2 a period starting at a Γ_p-fixed direction develops bijectively onto ℓ(p) |
| [0916](entries/0916-a-homeomorphism-onto-an-open-set-at-an-a.md) | pattern | A homeomorphism onto an open set at an apex needs no invariance of domain |
| [0917](entries/0917-so-1-2-acts-on-by-increasing-maps-in-the.md) | pattern | SO₀(1,2) acts on ∂ℍ²₊ by increasing maps in the angle chart GX.bdAngle (a G̃ lift) |
| [0918](entries/0918-exact-hf-comp-hin-against-a-goal-continu.md) | pattern | `exact hF.comp hin` against a goal `Continuous fun z => f z.1 ↑z.2` over a subtype can tim |
| [0919](entries/0919-the-s-of-exists-cone-lift-satisfies-d-s.md) | pattern | The S of exists_cone_lift satisfies Δ.d (S r) = dirOf p (γ r) by dirOf_arcPt and Δ.dirOf_v |
| [0920](entries/0920-to-place-a-point-y-of-ds-on-a-leaf-of-p.md) | pattern | To place a point y of dS² on a leaf of p from ŷ = p̂ + a·isoDir e p, use eq_isoCurve_of_ds |
| [0921](entries/0921-a-continuous-s-with-s-and-f-s-l-gives-f.md) | pattern | A continuous S with S → ±∞ and f ∘ S → l gives f → l at ±∞ (tendsto_atTop_of_tendsto_comp_ |
| [0922](entries/0922-a-continuous-f-on-a-b-that-near-each-poi.md) | pattern | A continuous f on [a, b] that near each point lies on one of finitely many strictly increa |
| [0923](entries/0923-gx-exists-strictmono-bdangle-smul-and-gx.md) | pattern | GX.exists_strictMono_bdAngle_smul and GX.exists_bdAngle_isoCurve do not export continuity |
| [0924](entries/0924-a-local-lift-through-the-angle-chart-bda.md) | pattern | A local lift through the angle chart bdAngle |
| [0925](entries/0925-isofutarc-hides-its-curve-to-argue-along.md) | pattern | IsoFutArc hides its curve. To argue along a radial segment [sigma, t] of the apex leaf, re |
| [0926](entries/0926-at-a-light-like-p-q-arcvec-p-w-t-sin-t-2.md) | pattern | At a light-like p, Q(arcVec p w t) = sin t (2 cos t B(p,w) + sin t Q(w)) is GX.minkQ_arcVe |
| [0927](entries/0927-a-ray-is-light-like-iff-it-lies-in-h-h.md) | pattern | A ray is light-like iff it lies in ∂H²₊ ∪ ∂H²₋ |
| [0928](entries/0928-a-bound-near-both-apices-of-a-suspension.md) | pattern | A bound near both apices of a suspension at once |
| [0929](entries/0929-transferring-a-property-of-the-regular-p.md) | pattern | Transferring a property of the regular points near p̄ in 𝔢(L) to a point x with IsApexLink |
| [0930](entries/0930-the-image-orbitmk-s-of-an-open-invariant.md) | pattern | The image orbitMk '' S of an open invariant set S of a Multiplicative Z-space with a homeo |
| [0931](entries/0931-a-boost-invariant-transverse-coordinate.md) | pattern | A boost-invariant transverse coordinate on HS^2 \ boundary is GX.hsTorusTau sigma = x1/sqr |
| [0932](entries/0932-to-invert-log-1-u-1-u-use-tanh-of-half-o.md) | pattern | To invert log((1+u)/(1-u)) use tanh of half of it (GX.hsTorus_tanh_log) and cosh^2 (1 - ta |
| [0933](entries/0933-at-a-light-like-p-a-vector-w-with-b-p-w.md) | pattern | At a light-like p, a vector w with B(p,w) = 0 and tpMk p w ≠ 0 has Q(w) = (x₀w₂ − x₁w₁)² > |
| [0934](entries/0934-b-p-along-a-lift-d-of-the-developing-map.md) | pattern | B(p, ·) along a lift D of the developing map through linkCover is a positive multiple of t |
| [0935](entries/0935-a-regular-point-e-s-t-of-l-is-a-photon-i.md) | pattern | A regular point [E s, t] of 𝔢(L) is a photon iff Q(arcVec p (w s) t) = 0 (GX.GammaLinkCirc |
| [0936](entries/0936-to-show-a-continuous-injective-arc-into.md) | pattern | To show a continuous injective arc into BiSusp L is an embedding, define it on Icc 0 1 and |
| [0937](entries/0937-uniform-windows-around-the-zeros-of-a-pe.md) | pattern | Uniform windows around the zeros of a periodic function |
| [0938](entries/0938-a-regular-photon-has-a-line-chart-in-eve.md) | pattern | A regular photon has a line chart in every SingularHSStructure |
| [0939](entries/0939-rp1-proj-composed-with-any-open-embeddin.md) | pattern | RP1.proj composed with any open embedding ℝ → ℝ valued in an interval of length ≤ 1 is an  |
| [0940](entries/0940-compact-p-with-every-point-isolated-or-o.md) | pattern | Compact P with every point isolated or on an embedded line |
| [0941](entries/0941-gx-isclosed-connectedcomponentin-of-iscl.md) | pattern | GX.isClosed_connectedComponentIn_of_isClosed lives in GX.BTZ.LocalModel (imports Causal);  |
| [0942](entries/0942-a-point-with-a-link-at-p-bar-is-a-photon.md) | pattern | A point with a link at p-bar is a photon iff Q(C.pt) = 0 |
| [0943](entries/0943-to-transfer-any-photon-part-statement-th.md) | pattern | To transfer any photon-part statement through the chart phi of a link, use GX.SingularHSSt |
| [0944](entries/0944-to-shrink-an-embedded-open-interval-psi.md) | pattern | To shrink an embedded open interval psi  |
| [0945](entries/0945-the-count-of-zeros-of-b-p-w-for-a-trivia.md) | pattern | The count of zeros of B(p, w) for a trivial holonomy delta^k is ncard_zeros_of_lightlike r |
| [0946](entries/0946-two-nonzero-vectors-give-the-same-point.md) | pattern | Two nonzero vectors give the same point of RP1 iff their cross product vanishes (GX.Pospos |
| [0947](entries/0947-to-prove-that-a-hyperbolic-element-pushe.md) | pattern | To prove that a hyperbolic element pushes every point of an arc into a set, linearise it |
| [0948](entries/0948-tanh-zeta-4-1-q-1-q-with-q-e-zeta-2-gx-p.md) | pattern | tanh(zeta/4) = (1 - q)/(1 + q) with q = e^(-zeta/2) (GX.Pospos.tanh_quarter) |
| [0949](entries/0949-a-component-k-of-a-set-locally-a-line-is.md) | pattern | A component K of a set locally a line is locally homeomorphic to R as a subspace |
| [0950](entries/0950-a-named-cited-input-over-all-types-gx-co.md) | pattern | A named cited input over all types (GX.CompactOneManifoldInput) is stated universe-polymor |
| [0951](entries/0951-set-mem-diff-and-set-diff-empty-are-depr.md) | pattern | Set.mem_diff and Set.diff_empty are deprecated at this pin |
| [0952](entries/0952-to-show-that-an-element-of-so0-1-2-fixin.md) | pattern | To show that an element of SO0(1,2) fixing a photon keeps the side of it on ∂ℍ²₊, go to ℝP |
| [0953](entries/0953-on-ds-the-torus-coordinates-read-off-the.md) | pattern | On dS² ∪ ∂ℍ²± the torus coordinates read off the ℝP¹ label |
| [0954](entries/0954-a-map-w-hstorus-given-piecewise-by-group.md) | pattern | A map W → HSTorus ζ given piecewise by group elements on open pieces is best handled throu |
| [0955](entries/0955-for-the-hausdorff-clause-of-t2space-glue.md) | pattern | For the Hausdorff clause of t2Space_glue_iff when the second piece lives in HS 2 and the f |
| [0956](entries/0956-to-show-that-every-orbit-of-an-element-o.md) | pattern | To show that every orbit of an element of SL(2,R) outside an arc of RP1 enters the arc, us |
| [0957](entries/0957-the-affine-point-pt-z-of-gx-pospos-lifts.md) | pattern | The affine point pt z of GX.Pospos lifts to the universal cover RP1.proj at GX.Pospos.ptLi |
| [0958](entries/0958-the-flag-of-a-light-like-link-of-degree.md) | pattern | The flag of a light-like link of degree 2 is the sign of vol3 x T (gamma T) with T the tim |
| [0959](entries/0959-a-chart-of-the-maximal-atlas-of-a-gamma.md) | pattern | A chart of the maximal atlas of a (Gamma_p, l(p))-circle cut open at E s0 is GX.PosposLink |
| [0960](entries/0960-posposglue-parab-l-fixes-the-vector-of-b.md) | pattern | PosposGlue.parab l fixes the vector of -baseU and equals nullBoost (2 l) there (GX.PosposL |
| [0961](entries/0961-the-closed-leaf-over-u-in-the-future-bou.md) | pattern | The closed leaf over u in the future boundary is the cone segment at -u in the direction o |
| [0962](entries/0962-to-add-the-two-apices-of-l-to-a-surface.md) | pattern | To add the two apices of 𝔢(L) to a surface cut along a closed leaf, glue the surface minus |
| [0963](entries/0963-for-an-open-partial-homeomorphism-into-t.md) | pattern | For an open partial homeomorphism χ into the compact HS 2 with T2 source, χ.symm '' F is c |
| [0964](entries/0964-a-chart-of-a-p-p-circle-over-any-interva.md) | pattern | A chart of a (Γ_p, ℓ(p))-circle over any interval ]a, b[ with b ≤ a + 1 and D b ≤ D a + 2  |
| [0965](entries/0965-the-side-of-a-cone-point-in-an-oriented.md) | pattern | The side of a cone point in an oriented frame |
| [0966](entries/0966-on-ds-with-v-0-y-v-v-1-v-v-0-iff-v-v-thr.md) | pattern | On dS² with v₂ > 0, Y = v₀ v₂ − √(1 − v₀²) v₁ < 0 iff v₀ < v₁, through t/√(1 − t²) = tan ( |
| [0967](entries/0967-after-obtain-rfl-from-membership-in-a-su.md) | pattern | After obtain ⟨⟨σ, τ⟩, …, rfl⟩ from membership in a suspChart source, the point is BiSusp.m |
| [0968](entries/0968-along-a-future-1-isotropic-leaf-of-ds2-t.md) | pattern | Along a future 1-isotropic leaf of dS2 the moving label iota_1 turns positively |
| [0969](entries/0969-index-the-points-of-a-1-leaf-of-ds2-by-t.md) | pattern | Index the points of a 1-leaf of dS2 by the lifted angle of their moving label |
| [0970](entries/0970-to-put-a-leaf-segment-of-hs2-into-a-glue.md) | pattern | To put a leaf segment of HS2 into a glued or quotient surface, make it a future arc of (of |
| [0971](entries/0971-inside-namespace-gx-a-bare-parab-resolve.md) | pattern | Inside namespace GX a bare parab resolves to GX.parab (Singular/Quotient, a LinearEquiv of |
| [0972](entries/0972-hs-boost-1-zeta-spinlorentz-boostsl1-zet.md) | pattern | HS.boost 1 zeta = spinLorentz (boostSL1 zeta), boostSL1 = [[cosh(zeta/2), sinh(zeta/2)], [ |
| [0973](entries/0973-the-label-arc-of-sigma-in-ds-2-is-gx-dsl.md) | pattern | The label arc of sigma in dS^2 is GX.dsLabelArc sigma = {n in bdPlus / 0 <= minkB (dsHat s |
| [0974](entries/0974-a-point-of-ds-2-with-lifted-labels-iota.md) | pattern | A point of dS^2 with lifted labels iota_1 = bdPt a, iota_-1 = bdPt b (a < b < a + 1) has c |
| [0975](entries/0975-a-continuous-strictly-increasing-h.md) | pattern | A continuous strictly increasing h  |
| [0976](entries/0976-to-pass-from-a-non-surjective-h-above-th.md) | pattern | To pass from a non-surjective h above the identity to a homeomorphism, replace h on (-inf, |
| [0977](entries/0977-for-a-lift-f-of-g-in-sl-2-r-with-f-a-b-a.md) | pattern | For a lift f of g in SL(2,R) with f a = b, a < b |
| [0978](entries/0978-the-normalised-lift-of-the-pospos-return.md) | pattern | The normalised lift of the pospos return map is GX.Pospos.exists_isSLLift_R_end; its conju |
| [0979](entries/0979-to-prove-a-map-out-of-a-gluing-an-open-e.md) | pattern | To prove a map out of a gluing an open embedding, show map f (nhds x) = nhds (f x) at ever |
| [0980](entries/0980-isiso-is-local-in-the-eventual-equality.md) | pattern | IsIso is local in the eventual-equality form |
| [0981](entries/0981-a-chart-chi-of-delta-suspatlas-is-an-hs.md) | pattern | A chart chi of Delta.suspAtlas is an HS-isomorphism suspStructure -> ofHSSurface (HS 2) (G |
| [0982](entries/0982-dec-296-s-posposglue-space-and-hsposposc.md) | pattern | DEC-296's PosposGlue.Space and HSPosposComplete's CutChart.Space minus {xBar, yBar} are HS |
| [0983](entries/0983-a-local-time-function-on-an-open-region.md) | pattern | A local time function on an open region D that is closed in the de Sitter part excludes ev |
| [0984](entries/0984-over-x-0-the-lifted-1-label-of-sigma-is.md) | pattern | Over X > 0 the lifted 1-label of sigma is arg(lab sigma)/(2 pi) in ]-1/4, 1/4[ (GX.PosposC |
| [0985](entries/0985-to-define-a-function-on-a-causal-gluing.md) | pattern | To define a function on a Causal.Gluing use Causal.Gluing.desc with the agreement on W; GX |
| [0986](entries/0986-charts-of-posposglue-surgered-read-as-g.md) | pattern | Charts of PosposGlue.surgered read as g • val near every point |
| [0987](entries/0987-an-hs-isomorphism-defined-everywhere-pul.md) | pattern | An HS-isomorphism defined everywhere pulls CCCs back (GX.PosposCausal.isClosedCausalCurve_ |
| [0988](entries/0988-the-lift-of-b-zeta-1-u0-lies-over-wpt-ze.md) | pattern | The lift of B_zeta^-1 u0 lies over wPt zeta = [cosh(zeta/2)  |
| [0989](entries/0989-a-map-of-a-quotient-orbits-g-x-induced-b.md) | pattern | A map of a quotient Orbits G X induced by a twisted-equivariant map f (f (g • x) = phi g • |
| [0990](entries/0990-hs-rot-of-linearisometryequiv-neg-acts-o.md) | pattern | HS.rot of LinearIsometryEquiv.neg acts on HS2 without rescaling |
| [0991](entries/0991-the-closed-1-leaves-are-so0-1-2-equivari.md) | pattern | The closed 1-leaves are SO0(1,2)-equivariant |
| [0992](entries/0992-an-hs-isomorphism-with-source-univ-pushe.md) | pattern | An HS-isomorphism with source univ pushes closed causal curves forward |
| [0993](entries/0993-in-the-frame-of-gx-pospos-framec-conjuga.md) | pattern | In the frame of GX.Pospos, frameC conjugates the torus boost lift boostSL1 ζ to Pospos.S ζ |
| [0994](entries/0994-to-get-a-ccc-with-a-prescribed-base-poin.md) | pattern | To get a CCC with a prescribed base point use GX.PosposSurvival.exists_ccc_of_isoFutLeafRe |
| [0995](entries/0995-an-hs-isomorphism-with-source-univ-pushe.md) | pattern | An HS-isomorphism with source univ pushes CCCs forward (GX.PosposSurvival.isClosedCausalCu |
| [0996](entries/0996-rerunning-hsposposleafreturn-leafreturn.md) | pattern | Rerunning HSPosposLeafReturn.leafReturn's proof with an existential conclusion exceeds the |
| [0997](entries/0997-to-show-a-union-r-a-b-connected-when-b-l.md) | pattern | To show a union R = A ∪ B connected when B lies in the closure of a connected A, use IsPre |
| [0998](entries/0998-the-f-coordinates-of-w-i-and-w-j-hstorus.md) | pattern | The (F, τ) coordinates of W_I and W_J (hsTorusDSHomeo b, inverse hsDSPt b) give connectedn |
| [0999](entries/0999-in-the-surgered-surface-the-piece-of-a-p.md) | pattern | In the surgered surface, the piece of a point is read off its representative: i₁_mem_regPi |
| [1000](entries/1000-in-a-rintro-obtain-on-a-set-membership-h.md) | pattern | In a rintro/obtain on a set-membership hypothesis you still need later, destructure `id h` |
| [1001](entries/1001-to-glue-an-open-set-to-itself-along-an-e.md) | pattern | To glue an open set to itself along an embedded open set by an involution, use GX.TauDoubl |
| [1002](entries/1002-dec-297-s-surface-is-gx-posposboth-s-the.md) | pattern | DEC-297's surface is GX.PosposBoth.S₂, the τ-double of PosposCausal.Sp minus i₁ '' τK over |
| [1003](entries/1003-the-sign-bookkeeping-of-the-double-is-gx.md) | pattern | The sign bookkeeping of the τ-double is GX.PosposBoth.OverPos / OverNeg (a class with a re |
| [1004](entries/1004-in-a-theorem-whose-statement-does-not-me.md) | pattern | In a theorem whose statement does not mention a section variable such as hζ, a term-mode p |
| [1005](entries/1005-to-get-a-limit-at-the-diagonal-for-the-i.md) | pattern | To get a limit at the diagonal for the inverse of the label pair, write labelPairVec (bdPt |
| [1006](entries/1006-to-reuse-leafreturn-s-first-arc-without.md) | pattern | To reuse leafReturn's first arc without its exit hypothesis, apply the side lemma a second |
| [1007](entries/1007-confine-a-ccc-to-one-of-two-disjoint-ope.md) | pattern | Confine a CCC to one of two disjoint open sets with ccc_mem_or_of_cover |
| [1008](entries/1008-for-the-past-end-of-a-1-leaf-over-bdpt-u.md) | pattern | For the past end of a 1-leaf over bdPt α, use the constant label bdPt (α + 1) |
| [1009](entries/1009-the-cone-point-of-a-quotient-by-an-ellip.md) | pattern | The cone point of a quotient by an elliptic element comes from isApexLink_of_fold |
| [1010](entries/1010-declare-fixed-points-singular-before-a-q.md) | pattern | Declare fixed points singular before a quotient with declareSing |
| [1011](entries/1011-a-local-name-equal-to-a-gx-one-can-time.md) | pattern | A local name equal to a GX one can time out isDefEq |
| [1012](entries/1012-a-map-of-doubles-that-embeds-each-copy-i.md) | pattern | A map of τ-doubles that embeds each copy is an embedding: isIsoEmbedding_doubleMap |
| [1013](entries/1013-separate-and-cover-a-double-with-one-ope.md) | pattern | Separate and cover a τ-double with one open U ⊇ K such that U ∩ τU = ∅ |
| [1014](entries/1014-read-a-chart-structure-embedding-as-an-h.md) | pattern | Read a chart-structure embedding as an HS one by naming the implicit structures |
| [1015](entries/1015-place-a-band-point-relative-to-the-cut-l.md) | pattern | Place a band point relative to the cut leaf by comparing its fixed label with the exit arc |
| [1016](entries/1016-posposleafcover-dsband-is-posposcausal-r.md) | pattern | PosposLeafCover.dsBand is PosposCausal.region for any u₀ and P |
| [1017](entries/1017-a-map-out-of-a-glued-chart-structure-is.md) | pattern | A map out of a glued chart structure is an IsIso by isIso_of_eventually_eq |
| [1018](entries/1018-adsbtzdomain-is-a-def-coe-rewrites-fail.md) | pattern | AdSBTZDomain ζ is a def: coe rewrites fail after a composition typed on adsGeodOpens |
| [1019](entries/1019-identify-a-compact-quotient-by-one-map-u.md) | pattern | Identify a compact quotient by one map upstairs whose fibres are the orbits |
| [1020](entries/1020-on-the-pair-sqa-sqb-is-a-boost-invariant.md) | pattern | On Ω the pair (sqA, sqB) is a boost-invariant coordinate continuous across the photons |
| [1021](entries/1021-on-region-h-l-with-l-tanh-4-the-1-leaf-r.md) | pattern | On region hζ l with l < −tanh(ζ/4) the 1-leaf relation is an order with compact intervals |
| [1022](entries/1022-for-a-limit-at-an-apex-of-cutchart-space.md) | pattern | For a limit at an apex of CutChart.Space along one direction use tendsto_symm_of_dir |
| [1023](entries/1023-identify-a-glued-space-with-a-model-by-a.md) | pattern | Identify a glued space with a model by a proper map with the fibres of the class map |
| [1024](entries/1024-a-type-proved-at-one-apex-link-holds-at.md) | pattern | A type proved at one apex link holds at every link by IsApexLink.linkType_eq |
| [1025](entries/1025-an-embedded-open-interval-plus-one-point.md) | pattern | An embedded open interval plus one point, compact, is a circle: circle_of_arc |
| [1026](entries/1026-bdpiece-and-band-each-exist-twice-in-the.md) | pattern | bdPiece and band each exist twice in the pospos files: open the namespaces with hiding |
| [1027](entries/1027-to-map-into-adsbtzspace-go-through-adsbt.md) | pattern | To map into AdSBTZSpace go through adsBTZClass, not a representative in W̄ |
| [1028](entries/1028-a-map-from-a-a-1-0-is-a-quotient-map-by.md) | pattern | A map from [a, a+1] × [0, π] × ℝ₊ is a quotient map by composing with r • v(s, t), v ≠ 0 |
| [1029](entries/1029-for-the-structure-on-combine-linehomeo-r.md) | pattern | For the structure on ℬ combine lineHomeo_reads_kConeChart, exists_isIso_adsBTZ and isIso_adsBTZRegularHomeo |
| [1030](entries/1030-an-annulus-is-not-a-disc-by-lifting-thro.md) | pattern | An annulus is not a disc by lifting through Circle.exp: AnnulusDisk.no_circle_retraction |
| [1031](entries/1031-bisusp-s-off-its-apices-is-the-open-embe.md) | pattern | BiSusp S off its apices is the open embedding regMap of S × ]0, π[ |
| [1032](entries/1032-the-suspension-of-a-btz-like-circle-is-t.md) | pattern | The suspension of a BTZ-like circle is the cheapest positive test surface for bbsprop:hyphyp |
| [1033](entries/1033-to-show-a-set-is-a-whole-isotropic-leaf.md) | pattern | To show a set is a whole isotropic leaf prove it closed and stable under short plaque steps |
| [1034](entries/1034-singularhsstructure-isiso-image-isofolle.md) | pattern | SingularHSStructure.IsIso.image_isoFolLeaf asks for target = univ |
| [1035](entries/1035-the-largest-label-of-a-compact-leaf-on-a.md) | pattern | The largest label of a compact leaf on a section with an increasing return map is fixed |
| [1036](entries/1036-put-a-singular-structure-on-a-completed.md) | pattern | Put a singular structure on a completed space with SingularChartStructure.carry |
| [1037](entries/1037-a-directed-intersection-of-compact-conne.md) | pattern | A directed intersection of compact connected sets of a Hausdorff space is connected |
| [1038](entries/1038-annulusends-u-a-b-does-not-depend-on-the.md) | pattern | annulusEnds U = {A, B} does not depend on the homeomorphism, but A and B may be equal |
| [1039](entries/1039-treat-a-regular-and-a-singular-photon-at.md) | pattern | Treat a regular and a singular photon at once with LightChart |
| [1040](entries/1040-all-of-s-near-x-lies-in-one-component-of.md) | pattern | « All of S near x lies in one component of S » is OneGerm S x |
| [1041](entries/1041-to-fill-an-end-of-y-show-it-is-the-germ.md) | pattern | To fill an end of Y × ℝ show it is the germ of U at x (IsGermEnd) |
| [1042](entries/1042-count-the-regions-of-an-hs-surface-with.md) | pattern | Count the regions of an HS-surface with a family closed under sides |
| [1043](entries/1043-recurrence-without-poincar-bendixson-lea.md) | pattern | Recurrence without Poincaré–Bendixson: LeafNotTrapped.exists_recurrent |
| [1044](entries/1044-get-an-1-example-from-an-1-one-with-the.md) | pattern | Get an ε = −1 example from an ε = 1 one with the antipodal structure |
| [1045](entries/1045-localise-a-ccc-in-an-open-u-by-applying.md) | pattern | Localise a CCC in an open U by applying the theorem to A.restrictTo U |
| [1046](entries/1046-bound-a-future-half-leaf-from-above-with.md) | pattern | Bound a future half-leaf from above with RightOpen.stable |
| [1047](entries/1047-near-a-point-y-of-the-future-arc-of-a-de.md) | pattern | Near a point y of ∂ℍ²₊ the future arc of a de Sitter point stays near y |
| [1048](entries/1048-antipodal-a-with-exchanges-and-and-also.md) | pattern | antipodal A with −ε exchanges ∂ℍ²₊ and ∂ℍ²₋ and also future and past half-leaves |
| [1049](entries/1049-a-leaf-ray-that-converges-to-a-photon-is.md) | pattern | A leaf ray that converges to a photon is injective without any causality hypothesis |
| [1050](entries/1050-pass-from-baseu-parab-l-to-a-photon-u-an.md) | pattern | Pass from baseU, parab l to a photon u and a parabolic P fixing it with PosposNormalisation.Theta |
| [1051](entries/1051-build-an-isomorphism-between-two-posposg.md) | pattern | Build an isomorphism between two PosposGlue.Space from homeomorphisms of the two pieces |
| [1052](entries/1052-the-frontier-of-a-region-bounded-by-circ.md) | pattern | The frontier of a region bounded by circles of photons needs no local connectedness: TorusAdjacent.frontier_eq |
| [1053](entries/1053-read-the-completed-pospos-surface-throug.md) | pattern | Read the completed pospos surface through the torus off the closed leaf: PosposSingleAssembly.tor |
| [1054](entries/1054-a-whole-leaf-that-is-not-closed-run-the.md) | pattern | A whole leaf that is not closed: run the plaque-step argument on its closure, then remove the photons |
| [1055](entries/1055-the-four-photon-circles-of-hstorusquotie.md) | pattern | The four photon circles of hsTorusQuotient: circMap winds AddCircle (2ζ) by photonPt, the X < 0 ones come from TorusSwap.swap |
| [1056](entries/1056-a-compact-leaf-of-a-boost-quotient-maxim.md) | pattern | A compact leaf of a boost quotient: maximise the invariant function τ, affine along each leaf |
| [1057](entries/1057-exact-absurd-a-b-h-inside-first-a-mismat.md) | pattern | `exact absurd ⟨a, b⟩ h` inside `first`: a mismatch is an error, not a failure |
| [1058](entries/1058-parametrise-a-whole-leaf-by-its-time-fun.md) | pattern | Parametrise a whole leaf by its time function: PosposLeafClosure.exists_arc |
| [1059](entries/1059-from-a-limit-along-one-ray-to-the-limit.md) | pattern | From a limit along one ray to the limit of the whole half-leaf: tail_of_ray, or futureEnd_of_mem_closure at a regular photon |
| [1060](entries/1060-isiso-isofutleafrel-map-goes-one-way-on.md) | pattern | IsIso.isoFutLeafRel_map goes one way; on a leaf without closed causal curve, totality gives the converse |
| [1061](entries/1061-an-isometry-of-ads-commutes-with-adsnegl.md) | pattern | An isometry of ũAdS₃ commutes with adsNegLift, by uniqueness of the first conjugate point |
| [1062](entries/1062-state-a-bbs-3-7-result-for-a-general-c-a.md) | pattern | State a BBS § 3.7 result for a general c and γ₀: AdSBTZData, exists_normal, then rewrite with the image lemmas |
| [1063](entries/1063-the-end-of-a-half-leaf-that-accumulates.md) | pattern | The end of a half-leaf that accumulates at x: prove the sink property at x, then LeafSink.futureEnd_of_sink |
| [1064](entries/1064-a-leaf-ray-with-an-arbitrary-parameter-i.md) | pattern | A leaf ray with an arbitrary parameter is the half-leaf of its origin: LeafSink.IsLeafRay.futureEnd |
| [1065](entries/1065-isofutarc-hides-its-curve-to-compute-a-h.md) | pattern | IsoFutArc hides its curve: to compute a half-leaf, keep the chart reading of the ray |
| [1066](entries/1066-the-gauge-at-a-light-like-apex-is-leafsi.md) | pattern | The gauge at a light-like apex is LeafSinkExtreme.lightGauge p y = B(ŷ, p), not dsGauge |
| [1067](entries/1067-injectivity-of-the-developing-map-of-a-l.md) | pattern | Injectivity of the developing map of a link from « no opposite direction is developed » |
| [1068](entries/1068-a-curve-read-in-the-charts-as-g-isocurve.md) | pattern | A curve read in the charts as g · isoCurve ε σ r is a whole future half-leaf: LeafSinkLight.ReadsLeaf.futureEnd |
| [1069](entries/1069-at-a-light-like-p-the-direction-along-a.md) | pattern | At a light-like p the direction along a future half-leaf of dS² never becomes opposite to the initial one, so the half-leaf lifts to 𝔢(L) |
| [1070](entries/1070-read-a-path-e-s-r-t-r-of-l-in-the-charts.md) | pattern | Read a path [E (S r), T r] of 𝔢(L) in the charts of M with LeafSinkLight.exists_chart_path |
| [1071](entries/1071-the-flow-box-at-a-space-like-point-of-de.md) | pattern | The flow box at a space-like point of degree 2 is ApexFlowBox.exists_isFlowBox; work with the predicate IsFlowBox, not with apex_flowBox |
| [1072](entries/1072-joining-the-points-of-a-plaque-by-leaf-a.md) | pattern | Joining the points of a plaque by leaf arcs needs only that arcs keep one coordinate and move the other: IsFlowBox.exists_local |
| [1073](entries/1073-a-chain-of-arcs-between-two-points-of-a.md) | pattern | A chain of arcs between two points of a convergent half-leaf stays in a set that contains the interval of the leaf: ApexFlowBox.chain_of_interval |
| [1074](entries/1074-the-ends-of-the-half-leaves-of-a-de-sitt.md) | pattern | The ends of the half-leaves of a de Sitter region: LeafEndsNoTachyon.leaf_ends, or futureEnd_of_leaf when only the singular points near that half-leaf are BTZ-like |
| [1075](entries/1075-at-any-photon-in-the-closure-of-a-de-sit.md) | pattern | At any photon in the closure of a de Sitter region: LeafEndsNoTachyon.future_at_photon and past_at_photon, no case on the type of the link |
| [1076](entries/1076-a-half-leaf-that-ends-at-a-space-like-ap.md) | pattern | A half-leaf that ends at a space-like apex of degree ≥ 1: go along the constant direction −n, LeafEndsNoTachyon.exists_futureEnd_of_degree |
| [1077](entries/1077-an-oriented-foliation-by-lines-over-a-me.md) | pattern | An oriented foliation by lines over a metrizable leaf space is a product: GX.LineFoliation.exists_homeomorph, connected fibres required |
| [1078](entries/1078-the-order-of-the-leaves-is-open-in-the-f.md) | pattern | The order of the leaves is open in the fibre product when the fibres are connected and Hausdorff: GX.LineFoliation.isOpenOrder_of_t2 |
| [1079](entries/1079-ds-in-the-coordinates-end-of-the-future.md) | pattern | dS² in the coordinates (end of the future ε-leaf, time): GX.LineFoliation.DS.chart |
| [1080](entries/1080-outside-e-c-c-use-gx-adsboost-not-adsbtz.md) | pattern | Outside E ∪ c̃ ∪ c̃₊ use GX.adsBoost ζ, not adsBTZMap ζ, for the gluing isometry of ũAdS₃ |
| [1081](entries/1081-hausdorff-and-locally-compact-quotients.md) | pattern | Hausdorff and locally compact quotients: prove the class map proper |
| [1082](entries/1082-change-of-in-the-glued-d-at-one-gx-isiso.md) | pattern | Change of (φ₁, δ) in the glued D, at one ζ: GX.isIso_adsTachyonRegularChange |
| [1083](entries/1083-passing-beside-a-space-like-point-of-deg.md) | pattern | Passing beside a space-like point of degree 2: carry « J is a neighbourhood » backwards along the leaf, LeafExtended.mem_nhds_of_extRelOn |
| [1084](entries/1084-a-regular-de-sitter-point-declared-singu.md) | pattern | A regular de Sitter point declared singular is in S₂: LeafExtended.declareAt; HasCCC depends on the declared points |
| [1085](entries/1085-no-closed-causal-curve-on-a-quotient-who.md) | pattern | No closed causal curve on a quotient whose time function is multi-valued: lift locally, then monotone_of_local (LeafExtended.Parabolic) |
| [1086](entries/1086-nearby-leaves-do-not-cross-a-small-box-t.md) | pattern | Nearby leaves do not cross a small box twice when the half-leaf ends at a sink: RegionAnnulus.label_local, then exists_lineBox_of_label |
| [1087](entries/1087-a-de-sitter-region-whose-closure-meets-a.md) | pattern | A de Sitter region whose closure meets a component Z of the non-isolated photons is Z × ℝ off its BTZ-like point: RegionAnnulus.regionOver_of_adjacent |
| [1088](entries/1088-how-many-leaves-end-at-a-light-like-poin.md) | pattern | How many leaves end at a light-like point: the direction of the leaf is fixed by Γ_p, so GammaLinkCircle.IsLiftedDev.ncard_chartFiber counts them |
| [1089](entries/1089-no-de-sitter-region-lies-between-two-iso.md) | pattern | No de Sitter region lies between two isolated ends: RegionShapes.exists_regionOver gives the component of photons |
| [1090](entries/1090-continue-a-function-that-is-locally-b-v.md) | pattern | Continue a function that is locally B(σ̂, v) along the leaves: RegionShapes.exists_gauge, with uniqueness gauge_congr |
| [1091](entries/1091-around-an-apex-of-degree-0-a-local-gauge.md) | pattern | Around an apex of degree 0 a local gauge has one vector, a multiple of p: RegionShapes.not_down_near |
| [1092](entries/1092-of-degree-0-for-a-circle-of-photons-is-a.md) | pattern | « Of degree 0 » for a circle of photons is AnnulusFullTurn.CircleOfDegreeZero, for circles without singular point only |
| [1093](entries/1093-a-developing-pair-of-a-circle-of-photons.md) | pattern | A developing pair of a circle of photons of a singular HS-surface is checked chart by chart: AnnulusFullTurn.isDev_iff |
| [1094](entries/1094-to-develop-along-a-leaf-without-a-univer.md) | pattern | To develop along a leaf without a universal cover of T: one group element at each point, locally constant (AnnulusFullTurn.Reads) |
| [1095](entries/1095-the-cone-chart-of-ads-at-a-point-of-c-or.md) | pattern | The cone chart of ũAdS₃ at a point of c̃ or c̃₊, all directions: GX.adsConeHomeo |
| [1096](entries/1096-the-two-edges-of-one-removed-wedge-have.md) | pattern | The two edges of one removed wedge have the same sign: rapidity decreases along the oriented circle at p = isoBasePt, in the future and in the past arc alike |
| [1097](entries/1097-suspension-of-a-circle-onto-a-cut-and-gl.md) | pattern | Suspension of a circle onto a cut and glued cone: injectivity of the developing map on one period is enough |
| [1098](entries/1098-a-hyperbolic-region-without-cone-point-w.md) | pattern | A hyperbolic region without cone point whose circle develops onto ℝP̃¹ is a disc: HypExpDisc.exp_disc |
| [1099](entries/1099-two-hs-maps-from-a-connected-open-set-of.md) | pattern | Two HS-maps from a connected open set of HS² that agree near one point agree: HypExpDisc.IsHSMap.eqOn |
| [1100](entries/1100-every-element-of-so-1-2-fixes-a-point-of.md) | pattern | Every element of SO₀(1,2) fixes a point of the closed disc: HypExpDisc.exists_fixed |
| [1101](entries/1101-read-by-the-charts-as-g-c-near-every-t-d.md) | pattern | « Read by the charts as G • c near every t » does not determine a path where c stops: HypComplete.IsCoherentReading |
| [1102](entries/1102-from-limits-along-paths-to-a-limit-withi.md) | pattern | From limits along paths to a limit within an open set, and at the points of a horocycle: HypComplete.exists_limit_within, exists_limit_horoball |
| [1103](entries/1103-a-path-of-near-an-apex-without-metric-an.md) | pattern | A path of ℍ² near an apex, without metric and without link type: HypComplete.ConeChart.exists_lift, gaugeSq_le, photonB_cases |
| [1104](entries/1104-polar-coordinates-of-hs-at-a-time-like-p.md) | pattern | Polar coordinates of HS² at a time-like point and of a singular HS-surface at a cone point: ConeRecut.pol, ConeRecut.ConePolar |
| [1105](entries/1105-an-hs-map-near-a-cone-point-is-radial-as.md) | pattern | An HS-map near a cone point is radial as soon as it tends to it along one path: ConeRecut.radial |
| [1106](entries/1106-to-change-the-charts-of-a-singular-hs-su.md) | pattern | To change the charts of a singular HS-surface on a set, put the arc to remove in the singular set, then restrict: ConeRecut.exists_recut |
| [1107](entries/1107-to-continue-a-chart-over-b-from-a-photon.md) | pattern | To continue a chart over ℍ²_b from a photon, take the largest star-shaped continuation: HypFirstCone.Continues, exists_maximal, exists_first, Continues.extend |
| [1108](entries/1108-an-hs-map-injective-on-a-geodesic-from-a.md) | pattern | An HS-map injective on a geodesic from a cone point is injective on a thin sector: three ranges of height in polar parameters (HypFirstCone.exists_thin) |
| [1109](entries/1109-after-gxscaffold-gx-a-name-brought-by-op.md) | pattern | After GXScaffold → GX a name brought by `open GX.Foo (bar)` loses against an existing GX.bar |
| [1110](entries/1110-a-hyperbolic-side-pair-is-unique-up-to-g.md) | pattern | A hyperbolic-side pair is unique up to G̃, light-like points allowed: ConeRecutCircle.exists_eq_comp |
| [1111](entries/1111-the-angle-at-x-b-is-the-parameter-of-p-u.md) | pattern | The angle at X ∈ ℍ²_b is the parameter of ℝP̃¹ up to G̃, always increasing: ConeRecutCircle.exists_angle |
| [1112](entries/1112-to-change-a-development-on-one-period-gi.md) | pattern | To change a development on one period, give it near [ω − 1, ω] and extend: ConeRecutCircle.exists_equivariant |
| [1113](entries/1113-the-p-structure-of-a-circle-of-photons-f.md) | pattern | The ℝP¹-structure of a circle of photons from the de Sitter side, light-like points allowed: DeSitterSide.IsSidePair, sideChartedSpace |
| [1114](entries/1114-read-the-de-sitter-side-of-a-light-like.md) | pattern | Read the de Sitter side of a light-like apex with one map: slit the cone along a direction with B(p, w) < 0, DeSitterSide.exists_isSideDev_apex |
| [1115](entries/1115-the-component-of-the-photons-through-p-i.md) | pattern | The component of the photons through p̄ is a circle, for the suspension of a circle over a point of ∂ℍ²± of degree 2: DeSitterSide.isCircle_component_north |
| [1116](entries/1116-a-hyperbolic-region-whose-circle-of-phot.md) | pattern | A hyperbolic region whose circle of photons is not of degree 0 is a disc, cone points allowed: HypDegreeZero.isOpenDisk_of_surjective, isOpenDisk_of_not_degreeZero, isOpenDisk_of_adjacent |
| [1117](entries/1117-for-a-circle-of-photons-without-singular.md) | pattern | For a circle of photons without singular point, IsDev and IsHypSidePair are the same pairs: HypDegreeZero.isDev_iff_isHypSidePair |
| [1118](entries/1118-to-test-a-statement-of-bbs-5-with-every.md) | pattern | To test a statement of BBS § 5 with every printed hypothesis, use the suspension of a BTZ-like circle: HyphypNonPositive.btz_hyphyp; the regular HS-torus is not causal |
| [1119](entries/1119-the-developing-map-from-the-de-sitter-si.md) | pattern | The developing map from the de Sitter side is onto when T has no singular point and frontier T no isolated photon: DeSitterSideFullTurn.full_turn |
| [1120](entries/1120-at-a-light-like-far-end-read-the-leaf-by.md) | pattern | At a light-like far end read the leaf by minus a development of the antipodal structure, not by a chart: DeSitterSideFullTurn.Between.tendsto_bdAngle |
| [1121](entries/1121-a-neg-neg-a-is-an-equality-of-structures.md) | pattern | A.neg.neg = A is an equality of structures: DeSitterSideFullTurn.neg_neg_eq |
| [1122](entries/1122-a-circle-of-photons-through-light-like-p.md) | pattern | A circle of photons through light-like points has a developing pair from the side of H: LightlikeSides.TwoSides.exists_isHypSidePair |
| [1123](entries/1123-onto-passes-from-the-de-sitter-side-to-t.md) | pattern | « Onto » passes from the de Sitter side to the hyperbolic side of a circle for IsPositiveGlue, the other way for IsPositive: LightlikeSides.lightlike_two_sides, TwoSides.surjective_of_positive |
| [1124](entries/1124-to-compare-how-an-element-of-p-moves-dir.md) | pattern | To compare how an element of Γ_p moves directions at p and points of ∂ℍ², use the slope B(v, m)/−B(v, p): LightlikeSides.slope |
| [1125](entries/1125-bbsprop-hyphyp-for-a-circle-c-without-si.md) | pattern | bbsprop:hyphyp for a circle C without singular point: HyphypRegular.disc_or_concl; do not ask that the other components of the photons be circles: HyphypRegular.shape_of_adjacent |
| [1126](entries/1126-from-the-pairs-t-h-to-the-conclusion-of.md) | pattern | From the pairs (T, H) to the conclusion of bbsthm:thierry, with the discs H in case (1): HyphypRegular.thierry_of_disc_or_concl |
| [1127](entries/1127-to-test-a-hypothesis-on-the-circles-of-p.md) | pattern | To test a hypothesis on the circles of photons, use HyphypRegular.Example (HS², elliptic, BTZ-like, extreme suspensions), and HyphypRegular.instance_declared for a singular photon |
| [1128](entries/1128-to-show-a-chart-is-an-isomorphism-onto-a.md) | pattern | To show a chart is an isomorphism onto a glued (G,X)-structure, factor it near each regular point through an embedding of one piece |
| [1129](entries/1129-the-type-of-a-space-like-link-fixes-its.md) | pattern | The type of a space-like link fixes its sign in both conventions: read the signs of every local model from linkType |
| [1130](entries/1130-to-compare-two-structures-through-a-comm.md) | pattern | To compare two structures through a common local isomorphism, use exists_isIso_eventually_eq_of_comp |
| [1131](entries/1131-a-statement-on-for-the-general-bbs-data.md) | pattern | A statement on ℬ for the general BBS data: take N : D.Normal and N.isIso_spaceHomeo_record, then the IsIso.*_homeo lemmas |
| [1132](entries/1132-for-the-general-bbs-data-is-the-power-d.md) | pattern | γ₀ⁿ for the general BBS data is the power D.γ₀ ^ n in the group AdSCover 2 ≃ₜ AdSCover 2 |
| [1133](entries/1133-bbsprop-hyphyp-with-light-like-points-on.md) | pattern | bbsprop:hyphyp with light-like points on C, for IsPositiveGlue and a T with BTZ-like points only: HyphypNoTachyon.disc_or_concl; for the surface, hyphypHolds_of_isPositiveGlue and thierry_of_circles |
| [1134](entries/1134-the-non-isolated-photons-of-the-suspensi.md) | pattern | The non-isolated photons of the suspension of a circle of degree 2 over a light-like point, positive of record, are exactly two circles, one through each apex: HyphypNoTachyon.instance_degree_two, isCircle_component_south |
| [1135](entries/1135-to-test-whether-an-argument-uses-the-sig.md) | pattern | To test whether an argument uses the sign of the light-like points, use S̄₂ in the form HyphypNoTachyon.isPositiveGlue_needed |
| [1136](entries/1136-a-circle-of-photons-beside-an-h-whose-co.md) | pattern | A circle of photons beside an H whose completion is not a disc is hyperbolic of degree 0: HypDegreeHyperbolic.circleHyperbolicOfDegreeZero, isHyperbolic_of_pair, isHyperbolic_of_twoSides |
| [1137](entries/1137-horocyclic-coordinates-for-a-parabolic-e.md) | pattern | Horocyclic coordinates for a parabolic element of SO₀(1,2) on ℍ²_b: HypDegreeHyperbolic.exists_horo |
| [1138](entries/1138-to-show-that-a-point-at-the-end-of-a-hyp.md) | pattern | To show that a point at the end of a hyperbolic region is cuspidal, find a punctured neighbourhood in the region: HypDegreeHyperbolic.isCuspidalAt_of_punctured |
| [1139](entries/1139-every-circle-of-photons-has-a-hyperbolic.md) | pattern | Every circle of photons has a hyperbolic-side pair, whatever is on the de Sitter side: HypDegreeLightlike.exists_isHypSidePair; bbsprop:hypdegree0 is hyperbolicOfDegreeZero_of_photonCircle |
| [1140](entries/1140-a-circle-contained-in-the-photons-is-a-c.md) | pattern | A circle contained in the photons is a component of the photons: HypDegreeLightlike.photonCircle_eq_component, eq_component_of_circle |
| [1141](entries/1141-f-p-f-q-f-does-not-say-that-every-f-with.md) | pattern | ∃! f, P f ∧ Q f does not say that every f with P has Q: write (∃! f, P f) ∧ ∀ f, P f → Q f |
| [1142](entries/1142-the-end-of-an-extended-half-leaf-go-afte.md) | pattern | The end of an extended half-leaf: go after the last point of S₂ (LeafEndsGeneral.exists_last), then the lemmas on IsoFutLeafRel apply |
| [1143](entries/1143-to-show-that-no-extended-leaf-closes-up.md) | pattern | To show that no extended leaf closes up through x ∈ S₂: a continuous time function (LeafEndsGeneral.no_self_of_time), or one leaf from x that ends outside S₂ (no_end_of_closed) |
| [1144](entries/1144-openness-along-the-extended-leaves-leafe.md) | pattern | Openness along the extended leaves: LeafEndsGeneral.eventually_extRelOn, from the closure of a stable set |
| [1145](entries/1145-the-leaves-beside-a-space-like-point-of.md) | pattern | The leaves beside a space-like point of degree 2: TachyonPassage.tachyon_passage; for chains of passages use PassBy, exists_passBy_leaf, exists_passBy and PassBy.trans |
| [1146](entries/1146-the-side-of-an-leaf-is-the-sign-of-b-e-q.md) | pattern | The side of an ε-leaf is the sign of B(e q, isoField ε (e y)): 1 in the past, −1 in the future along the (−ε)-arcs; eventually_side_iff translates it into arcs |
| [1147](entries/1147-an-arc-isofutarcin-u-with-u-e-source-can.md) | pattern | An arc IsoFutArcIn ε U with U ⊆ e.source can be read in the chart e, whatever chart it was given with: TachyonPassage.read_in_chart |
| [1148](entries/1148-signs-between-the-two-null-lines-at-p-ds.md) | pattern | Signs between the two null lines at p ∈ dS² without choosing an orientation: TachyonPassage.exists_products, one constant K whose sign cancels |
| [1149](entries/1149-near-a-line-point-the-developed-values-a.md) | pattern | Near a line point the developed values are near lineVal up to an element of Γ_p |
| [1150](entries/1150-at-an-interaction-the-constant-curve-is.md) | pattern | At an interaction the constant curve is time-like for IsCurve |
| [1151](entries/1151-transport-along-a-leaf-continued-through.md) | pattern | Transport along a leaf continued through several points of S₂: CycleReturn.exists_transport; the two elements belong to a Chain, which carries the list of the points met, and not to the pair (y, y′) |
| [1152](entries/1152-a-return-along-a-closed-leaf-end-the-cha.md) | pattern | A return along a closed leaf: end the chain a little before its origin, then slide the returned point forward to the transversal; it is not strictly earlier there, and this is enough |
| [1153](entries/1153-to-find-an-element-of-so-1-2-known-only.md) | pattern | To find an element of SO₀(1,2) known only through its action up to an integer depending on the point: uncountably many labels, two with the same integer, then three null directions (CycleReturn.parabolic_factor) |
| [1154](entries/1154-the-product-of-a-region-beside-a-circle.md) | pattern | The product of a region beside a circle of photons, with tachyons: ExtLeafProduct.extRegionOver; for both ε use Hypotheses.over |
| [1155](entries/1155-to-show-that-nearby-leaves-do-not-cross.md) | pattern | To show that nearby leaves do not cross a box twice, carry « no return » along the leaf by rectangles: ExtLeafProduct.Rect.transport, Ordered.noReturn |
| [1156](entries/1156-in-the-suspension-of-a-circle-of-degree.md) | pattern | In the suspension of a circle of degree 2 over a point of dS², both apices are in one de Sitter region T (ExtLeafProduct.apices_one_region), and the photons beside T form circles: develop the null vectors (±1, cos u, sin u) |
| [1157](entries/1157-no-closed-leaf-continued-through-tachyon.md) | pattern | No closed leaf continued through tachyons in a region positive of record: TachyonCycle.noClosedExtLeafIn_surface, with leaf_ends_of_positive, hyps_of_positive, hypotheses_of_positive, extRegionOver_of_positive |
| [1158](entries/1158-the-sign-that-excludes-a-closed-continue.md) | pattern | The sign that excludes a closed continued leaf is positivity of record, not « all of one sign »: without closed causal curve the multipliers satisfy p ≤ 1 ≤ m, and only m < p contradicts it |
| [1159](entries/1159-to-compare-a-return-map-with-the-identit.md) | pattern | To compare a return map with the identity through its labels: along the (−ε)-line through σ the product of the ε-label with the null vector of σ is −t² times a positive function (TachyonCycle.label_parabola, factor_of_later); make the closed causal curve start at the returned point |
| [1160](entries/1160-the-p-structure-of-a-circle-of-photons-f.md) | pattern | The ℝP¹-structure of a circle of photons from the de Sitter side needs nothing of the inside of T: SideLocal.Hyps |
| [1161](entries/1161-a-transversal-parametrised-by-the-ends-o.md) | pattern | A transversal parametrised by the ends of the leaves, without a product: SideLocal.exists_transversal_near |
| [1162](entries/1162-to-develop-along-a-circle-from-local-lab.md) | pattern | To develop along a circle from local labels no atlas is needed: LightlikeSides.exists_development, then ConeRecutCircle.exists_forall_germ for uniqueness |
| [1163](entries/1163-the-metric-of-a-quotient-structure-state.md) | pattern | The metric of a quotient κ-structure: state it in every chart, prove it through GX.exists_chart_orbitMk_eq |
| [1164](entries/1164-coordinates-on-e-as-an-openpartialhomeom.md) | pattern | Coordinates on E/⟨γ₀⟩ as an OpenPartialHomeomorph: adsBTZOrbitsHomeo with AddCircle.homeomorphAddCircle |
| [1165](entries/1165-a-predicate-n-is-the-model-x-made-of-coo.md) | pattern | A predicate « N is the model X » made of coordinate systems with dense union does not characterise X: test it on an open part of N before naming it |
| [1166](entries/1166-every-neighbourhood-of-a-misner-point-co.md) | pattern | Every neighbourhood of a Misner point contains a closed time-like curve: MisnerNear.exists_ctc_near, exists_ccc_near; to move the curve, isClosedTimelikeCurve_comp |
| [1167](entries/1167-to-discharge-every-point-of-t-a-sing-is.md) | pattern | To discharge « every point of T ∩ A.sing is BTZ-like or in S₂ », use MisnerNear.sing_of_region or sing_of_isCausal |
| [1168](entries/1168-the-shape-of-a-de-sitter-region-with-tac.md) | pattern | The shape of a de Sitter region with tachyons: RegionShapesTachyon.dsShape; for the input (I1) of bbsthm:thierry use dsShapes with region_hyps |
| [1169](entries/1169-a-circle-that-every-leaf-ending-at-an-is.md) | pattern | A circle that every leaf ending at an isolated end crosses once, close to the end, and the continuity of the crossing point: RegionShapesTachyon.exists_trap, Trap.eventually_cross |
| [1170](entries/1170-the-product-of-a-region-from-any-continu.md) | pattern | The product of a region from any continuous label that separates the extended leaves, RegionShapesTachyon.product_of_label, and the ends put back from punctured neighbourhoods, isOpenDisk_of_diff_singleton and sphere_of_two_near |
| [1171](entries/1171-with-tachyons-positive-of-record-in-t-th.md) | pattern | With tachyons positive of record in T the developing map from the de Sitter side is onto: TurnTachyon.turn_tachyon; the hypotheses in one structure, TurnTachyon.Hyps |
| [1172](entries/1172-to-compare-two-labels-along-a-line-throu.md) | pattern | To compare two labels along a line through jumps, write the unknown one as an element of G̃ applied to the known one and take the supremum of the bad points, not a list: TurnTachyon.le_of_jumps, label_le_of_past |
| [1173](entries/1173-the-antipodal-structure-a-neg-keeps-s-po.md) | pattern | The antipodal structure A.neg keeps S₂, positivity of record at its points, and the absence of closed extended leaves: TurnTachyon.sTwo_neg, isPositiveGlueAt_neg, hasClosedExtLeafIn_neg, no_ccc_neg |
| [1174](entries/1174-a-local-property-of-m-s-needs-no-metric.md) | pattern | A local property of M(S) needs no metric on S: transport it to the model cones, HypConeStructure.fst_le_of_isCurve; for the time along a causal curve use UnorientedHypConeStructure.exists_time_monotone |
| [1175](entries/1175-invariance-under-the-rotations-does-not.md) | pattern | Invariance under the rotations does not say that a surface is orthogonal to a singular line: ask also derivative 0 at the line, UnorientedHypConeStructure.IsLevelOrthogonalAt |
| [1176](entries/1176-bbsprop-hyphyp-with-tachyons-in-t-for-is.md) | pattern | bbsprop:hyphyp with tachyons in T, for IsPositiveGlue: HyphypTachyon.hyphypConcl_of_hyps; all the pairs with the disc H itself, forall_disc_or_concl; (I2), hyphypHolds |
| [1177](entries/1177-declaring-a-regular-photon-singular-keep.md) | pattern | Declaring a regular photon singular keeps the hypotheses of the closed causal surfaces, other singular points or not: HyphypTachyon.surface_declareAt, regions_declareAt |
| [1178](entries/1178-the-future-and-the-past-of-a-light-like.md) | pattern | The future and the past of a light-like geodesic of ũAdS₃ are the two sides of one graph θ = α(y): GX.mem_iplus_adsPhotonGeod and three others |
| [1179](entries/1179-the-data-of-any-light-like-geodesic-of-a.md) | pattern | The data of any light-like geodesic of ũAdS₃: GX.IsAdsPhotonData, proved at the geodesic of record, then .image |
| [1180](entries/1180-connectedness-of-a-region-that-contains.md) | pattern | Connectedness of a region that contains pieces of null surfaces: add to each open piece its adherent points (IsPreconnected.subset_closure), then IsPreconnected.union |
| [1181](entries/1181-the-link-of-a-surgery-line-in-ads-withou.md) | pattern | The link of a surgery line in ũAdS₃ without building the glued space: GX.GammaLinkCircle.IsPhotonLineLink |
| [1182](entries/1182-gx-adsconelift-is-a-chart-along-the-ligh.md) | pattern | GX.adsConeLift is a chart along the light-like line of record too: adsConeLift_mem_between_iff, _mem_leaf_iff, _mem_wedge_iff, _mem_edge_iff, adsPhotonU_adsConeLift |
| [1183](entries/1183-compactonemanifoldinput-is-a-theorem-pas.md) | pattern | CompactOneManifoldInput is a theorem: pass GX.CompactOneManifold.compactOneManifoldInput; for the circles of photons use nonisolatedComponents_circle |
| [1184](entries/1184-to-glue-lines-in-a-1-manifold-build-a-co.md) | pattern | To glue lines in a 1-manifold, build a continuous injective map from ℝ: CompactOneManifold.isOpenEmbedding_of_injective makes it an open embedding |
| [1185](entries/1185-bbsthm-thierry-for-ispositiveglue-thierr.md) | pattern | bbsthm:thierry for IsPositiveGlue: Thierry.thierry_of_input, thierry_of_circles; on a sphere with the printed case (3), thierry_printed_of_input; to use a situation, descriptions |
| [1186](entries/1186-two-regions-whose-closures-meet-are-the.md) | pattern | Two regions whose closures meet are the two sides of one component of the non-isolated photons: Thierry.exists_sides_of_closures |
| [1187](entries/1187-at-a-light-like-p-p-is-simply-transitive.md) | pattern | At a light-like p, Γ_p is simply transitive on each side of the tangent directions: GammaP.existsUnique_smul_eq_of_null; for a wedge, photon_wedge_moved_iff |
| [1188](entries/1188-from-a-wedge-link-of-the-printed-planes.md) | pattern | From a wedge link of the printed planes to the wedge turning k times: IsPhotonLineLink.exists_wedge, then exists_isWedgeLinkTurns |
| [1189](entries/1189-the-two-circles-of-photons-of-a-de-sitte.md) | pattern | The two circles of photons of a de Sitter region are projectively isomorphic by the leaves: EndsProjective.existsUnique_projectiveEnds; for a causally regular sphere, projective_isomorphism |
| [1190](entries/1190-the-suspension-of-an-elliptic-circle-is.md) | pattern | The suspension of an elliptic circle is causally regular for every cone angle: EndsProjective.hypotheses_of_timelike, with exists_timelike_parts |
| [1191](entries/1191-to-show-that-a-homeomorphism-of-p-circle.md) | pattern | To show that a homeomorphism of ℝP¹-circles is projective, give one covering E and one D that develops along E and along h ∘ E: EndsProjective.isGXMorphism_both |
| [1192](entries/1192-to-trap-a-causal-curve-at-a-ray-over-com.md) | pattern | To trap a causal curve at a ray over 𝒮, compare the ray parameter with its neighbours only: ReadAt and IsReadCurve (VertexOwnFutures) |
| [1193](entries/1193-vclause-compares-neither-the-pairs-verte.md) | pattern | VClause compares neither the pairs (vertex, ray point) nor the pairs on the two sides of the vertex; what is still true of an own curve of e(Σ) |
| [1194](entries/1194-the-past-half-of-a-theorem-on-the-causal.md) | pattern | The past half of a theorem on the causal curves of e(Σ): reverse the read curve, not the own curve |
| [1195](entries/1195-has-no-future-at-a-point-is-a-germ-prope.md) | pattern | « Has no future » at a point is a germ property, and the same as I⁺(x) = ∅: SingularChartStructure.HasNoFuture, hasNoFuture_iff_chronFuture; on a singular line read it on the type, HasLineType.hasNoFuture_iff |
| [1196](entries/1196-a-continuous-open-and-closed-map-with-fi.md) | pattern | A continuous, open and closed map with finite fibres is a complete spread; for branch points count preimages: isSpread_isCompleteSpread_of_finite, notMem_ordY_of_card |
| [1197](entries/1197-a-local-model-e-l-may-be-taken-with-any.md) | pattern | A local model e(𝔢(L)) may be taken with any developing data of L: IsSingLinePointVia.of_devData, from DevData.exists_kSusp_isIso; the kind of a point is HasLinkSign |
| [1198](entries/1198-to-move-a-causal-curve-of-e-towards-the.md) | pattern | To move a causal curve of e(Σ) towards the vertex through the rays over 𝒮, dilate the curve (tanh(ρ/2) ↦ c tanh(ρ/2)): GX.kle_dil and GX.LiftedSingularHSStructure.dil (CTCOwn) |
| [1199](entries/1199-q-of-the-developed-value-is-a-continuous.md) | pattern | Q of the developed value is a continuous function on e(Σ) off the vertex, the rays over 𝒮 included: GX.LiftedSingularHSStructure.continuousAt_valQ |
| [1200](entries/1200-a-lorentzian-length-for-continuous-causa.md) | pattern | A Lorentzian length for continuous causal curves of e(Σ), κ = −1: IsChord, IsPolygon, ownLength (CTCOwn) |
| [1201](entries/1201-a-de-sitter-annulus-is-the-strip-x-1-y-x.md) | pattern | A de Sitter annulus is the strip x − 1 < y < x modulo its holonomy: AnnulusNormalForm.annulus_normal_form, exists_form |
| [1202](entries/1202-to-choose-the-end-of-the-other-leaf-cont.md) | pattern | To choose the end of the other leaf continuously for all the leaves at once, lift on the plane of parameters, then fix the branch by a locally constant property: AnnulusNormalForm.exists_param |
| [1203](entries/1203-to-extend-a-reading-by-one-element-to-th.md) | pattern | To extend a reading by one element to the boundary of a set, take a convex neighbourhood in the parameters: AnnulusNormalForm.reads_closedStrip |
| [1204](entries/1204-lean-causal-s-inextensible-curves-on-a-s.md) | pattern | lean-causal's inextensible curves on a singular κ-structure are the maximal causal curves of record: GX.InextensibleCurves.inextensible_iff |
| [1205](entries/1205-to-pass-a-relation-along-a-curve-when-on.md) | pattern | To pass a relation along a curve when only the pairs with the parameter t are known near t, use GX.InextensibleCurves.propagate |
| [1206](entries/1206-on-a-surface-without-de-sitter-part-ever.md) | pattern | On a surface without de Sitter part every photon is cuspidal, so « no photon of degree ≥ 4 » need not be assumed: BigBangFuture.hasType_cuspidal_of_dsPart_eq_empty, noHighDegree_of_dsPart_eq_empty |
| [1207](entries/1207-to-show-that-the-vertex-of-e-is-not-on-a.md) | pattern | To show that the vertex of e(Σ) is not on a singular line, compare the direction of the rays: a singular line through a vertex has a half run towards it (BigBangFuture.isInteraction_vertex, exists_pole_curves, r_le_of_curve) |
| [1208](entries/1208-a-singular-hs-surface-with-one-cuspidal.md) | pattern | A singular HS-surface with one cuspidal point and one hyperbolic region: the region next to p̄ in 𝔢(L), with p̄ added (BigBangFuture.exists_cuspidal_instance) |
| [1209](entries/1209-two-de-sitter-annuli-with-conjugate-holo.md) | pattern | Two de Sitter annuli with conjugate holonomies are isomorphic up to the circles: AnnulusIso.exists_iso, exists_iso_of_conj, exists_iso_of_angle |
| [1210](entries/1210-the-circles-of-photons-of-the-suspension.md) | pattern | The circles of photons of the suspension of a circle of cone angle θ over a time-like point have the holonomy x ↦ x + θ/2π: AnnulusIso.hasSideHolonomy_susp |
| [1211](entries/1211-the-model-p-of-a-massive-particle-as-a-s.md) | pattern | The model P_θ of a massive particle, as a singular AdS spacetime: SurgeryKey.particleStructure, with e(e(L)) an open part of it |
| [1212](entries/1212-to-embed-a-subset-that-is-not-open-in-a.md) | pattern | To embed a subset that is not open in a singular κ-spacetime: SurgeryKey.IsEmbeddingOn |
| [1213](entries/1213-to-extend-a-rescaled-suspension-to-the-v.md) | pattern | To extend a rescaled suspension to the vertex over a subset C of the surface, write {p₀} ∪ suspCone C as the range of Susp.map of the inclusion |
| [1214](entries/1214-bbsthm-thierry-with-ispositive-in-place.md) | pattern | bbsthm:thierry with IsPositive in place of IsPositiveGlue fails on a sphere: LiteralSphere.literal_reading_fails; the surface with all its clauses, IsLiteralSphere |
| [1215](entries/1215-to-compute-the-holonomy-of-a-de-sitter-a.md) | pattern | To compute the holonomy of a de Sitter annulus from an explicit model, compare two maps of the strip that read labelPt: LiteralSphere.holonomy_conj, exists_match, eqOn_of_reads |
| [1216](entries/1216-to-replace-one-side-of-several-circles-o.md) | pattern | To replace one side of several circles of a surface and to recognise the result as a sphere: LiteralSphere.exists_capped, Capped, sphere_of_three |
| [1217](entries/1217-a-smooth-lorentzian-metric-in-lean-gx-me.md) | pattern | A smooth Lorentzian metric in lean-gx: MetricDomination.LorentzMetric; build one as a pull-back with contMDiff_pullback |
| [1218](entries/1218-to-show-that-a-lorentzian-metric-has-no.md) | pattern | To show that a Lorentzian metric has no periodic time-like curve, give a function with nonzero differential on time-like vectors: LorentzMetric.isChronological_of_mfderiv_ne_zero |
| [1219](entries/1219-a-hausdorff-gluing-of-two-singular-space.md) | pattern | A Hausdorff gluing of two singular κ-spacetimes is one: SurgeryExample.isSingularKSpacetime_glue |
| [1220](entries/1220-to-make-the-vertex-of-e-an-interaction-h.md) | pattern | To make the vertex of e(Σ) an interaction, have three singular points: SurgeryExample.isInteraction_vertex_of_three |
| [1221](entries/1221-to-push-a-space-like-surface-of-record-v.md) | pattern | To push a space-like surface of record vertically at a point: SlicePush.exists_isSlicePush, fields IsSlicePush |
| [1222](entries/1222-a-c-space-like-set-is-locally-the-graph.md) | pattern | A C¹ space-like set is locally the graph of a C¹ function of slope < 1, and conversely: SlicePush.exists_graph_of_isSpacelikeC1, isSpacelikeC1_graph |
| [1223](entries/1223-to-prove-that-a-set-is-locally-acausal-a.md) | pattern | To prove that a set is locally acausal and edgeless at a point, line points included, show that it is a strict graph in a static chart: SlicePush.acausal_edge_of_graph |
| [1224](entries/1224-to-extend-an-isomorphism-of-g-x-structur.md) | pattern | To extend an isomorphism of (G, X)-structures from a closed set to a neighbourhood: AnnulusCollar.exists_extension |
| [1225](entries/1225-to-suspend-an-isomorphism-of-record-betw.md) | pattern | To suspend an isomorphism of record between open sets of two HS-surfaces: AnnulusCollar.exists_cone_embedding |
| [1226](entries/1226-to-compose-vertical-pushes-of-a-slice-fi.md) | pattern | To compose vertical pushes of a slice, fix the boxes first: SlicePush.exists_isPushBox, the bundled PushBox, then SlicePushOff.Admissible.exists_amplitude and exists_amplitudes |
| [1227](entries/1227-the-two-sides-of-a-surface-in-a-causalit.md) | pattern | The two sides of a surface in a Causality: SlicePushOff.IsSided C S P F, stated by the causal relation, not by charts |
| [1228](entries/1228-a-slab-between-a-surface-and-its-push-of.md) | pattern | A slab between a surface and its push-off, by accumulated displacement: SlicePushOff.IsPushChain.exists_tracks, exists_slabMap, slab_homeomorph |
| [1229](entries/1229-to-compose-infinitely-many-homeomorphism.md) | pattern | To compose infinitely many homeomorphisms with locally finite compact supports, fix one exhaustion function first: SlicePushOffSeq.exists_exhaustion |
| [1230](entries/1230-a-space-like-surface-of-record-with-coun.md) | pattern | A space-like surface of record with countably many components is second countable: SlicePushOffSeq.secondCountableTopology_of_countable_components |
| [1231](entries/1231-exists-tracks-and-exists-slabmap-of-slic.md) | pattern | exists_tracks and exists_slabMap of SlicePushOff hide their formulas; to pass to a limit use SlicePushOffSeq.tracks_chain, with trackLen and trackPos |
| [1232](entries/1232-a-past-statement-from-a-future-one-in-a.md) | pattern | A past statement from a future one in a static chart: CylindricalCaps.flipChart, the chart with its time reversed |
| [1233](entries/1233-polar-coordinates-about-a-point-of-a-met.md) | pattern | Polar coordinates about a point of a metric space: CylindricalCaps.IsPolarAt, and a push box whose chart has them, exists_pushBox_isPolarAt |
| [1234](entries/1234-a-causal-curve-from-p-that-stays-below-a.md) | pattern | A causal curve from p that stays below a push-off of a slice does not leave the chart: CylindricalCaps.mem_chart_of_le |
| [1235](entries/1235-small-cylindrical-neighbourhoods-of-a-po.md) | pattern | Small cylindrical neighbourhoods of a point of a slice, compact or not, with the slab between their slices: CylindricalBasis.exists_isCylindrical_slab |
| [1236](entries/1236-to-retract-a-spacetime-on-the-slab-betwe.md) | pattern | To retract a spacetime on the slab between two surfaces, stop causal tracks at the surfaces: CylindricalRetract.slab_retracts |
| [1237](entries/1237-causal-tracks-without-limit-through-ever.md) | pattern | Causal tracks without limit through every point: countably many pushes, one per unit of time, each returning for ever: CylindricalRetract.exists_flow |
| [1238](entries/1238-from-the-sides-of-a-surface-in-an-open-s.md) | pattern | From the sides of a surface in an open set to its sides in M, without push-up in M: CylindricalRetract.isSided_of_local, isSided_extend |
| [1239](entries/1239-a-theorem-on-particle-structures-applies.md) | pattern | A theorem on particle structures applies near any slice whose points are regular or on particles: CylindricalRetract.particleLocus |
| [1240](entries/1240-a-causality-with-a-cauchy-surface-throug.md) | pattern | A Causality with a Cauchy surface through which no causal loop passes is causal: CylindricalRetract.isCausal_of_isCauchySurface |
| [1241](entries/1241-to-replace-the-graph-of-a-sided-surface.md) | pattern | To replace the graph of a sided surface by another one in a static chart: GraphReplace.exists_graph_replace, data GraphReplace.IsReplacement |
| [1242](entries/1242-gluing-a-graph-ask-the-clauses-of-record.md) | pattern | Gluing a graph: ask the clauses of record over the closure of the changed set, not over the set |
| [1243](entries/1243-to-compose-replacements-of-graphs-upward.md) | pattern | To compose replacements of graphs upwards, finitely or infinitely many: GraphReplace.IsRaising, isPushChain, isPushRoom |
| [1244](entries/1244-the-global-static-chart-of-the-universal.md) | pattern | The global static chart of the universal cover of AdS₃: GraphReplace.adsChart, isStaticChart_adsChart, isSector_adsChart |
| [1245](entries/1245-two-functions-of-slope-1-in-a-static-cha.md) | pattern | Two functions of slope < 1 in a static chart: read both in one sector, RadialGraph.HasSlopeLT.read; prove HasSlopeLT at one point, RadialGraph.hasSlopeLT_of_sector |
| [1246](entries/1246-a-radial-graph-g-d-x-a-in-a-static-chart.md) | pattern | A radial graph G(d(x, a)) in a static chart has slope < 1 where |G′| < 1: RadialGraph.exists_ball_hasSlopeLT_radial_regular, hasSlopeLT_radial_singular |
| [1247](entries/1247-the-c-maximum-and-minimum-radialgraph-cm.md) | pattern | The C¹ maximum and minimum: RadialGraph.cmax, cmin; a flat-topped cap is h − c · softPos η (σ − R) |
| [1248](entries/1248-the-profile-of-a-cap-a-level-of-the-lore.md) | pattern | The profile of a cap, a level of the Lorentzian distance near the axis then t = δ: RadialGraph.eventually_exists_isCapProfile |
| [1249](entries/1249-conical-embeddings-of-e-v-in-that-keep-t.md) | pattern | Conical embeddings of e(V) in 𝒫_α that keep the Lorentzian distance to the vertex: ConeValue.IsConeMap |
| [1250](entries/1250-a-chart-of-m-into-at-a-point-of-a-partic.md) | pattern | A chart of M into 𝒫_θ at a point of a particle: prove IsIso only |
| [1251](entries/1251-to-prove-that-a-surface-near-a-cauchy-su.md) | pattern | To prove that a surface near a Cauchy surface is Cauchy: CauchyTrap.exists_nhds_isCauchySurface |
| [1252](entries/1252-a-causal-curve-with-a-limit-is-extensibl.md) | pattern | A causal curve with a limit is extensible without strong causality: CauchyTrap.extensible_of_le_future |
| [1253](entries/1253-to-refute-space-like-of-record-at-a-cone.md) | pattern | To refute « space-like of record » at a cone point of a graph over a level: CauchyTrap.rough_graph |
| [1254](entries/1254-to-keep-a-closed-set-on-one-side-of-all.md) | pattern | To keep a closed set on one side of all the surfaces of a push sequence: one Urysohn function |
| [1255](entries/1255-to-flatten-a-strict-graph-at-a-point-and.md) | pattern | To flatten a strict graph at a point, and get cylinders in the chart into 𝒫_θ: SliceFlat |
| [1256](entries/1256-star-shaped-sets-of-e-and-surfaces-descr.md) | pattern | Star-shaped sets of e(Σ), and surfaces described by two open sets of directions: ConeSlice |
| [1257](entries/1257-a-recursion-whose-steps-live-in-charts-w.md) | pattern | A recursion whose steps live in charts with different base spaces: CauchySmoothing.Box and exists_steps |
| [1258](entries/1258-to-keep-infinitely-many-open-conditions.md) | pattern | To keep infinitely many open conditions along an infinite composition: functions 1 on what must stay, 0 off where it must stay |
| [1259](entries/1259-c-space-like-surfaces-and-graphs-of-slop.md) | pattern | C^∞ space-like surfaces and graphs of slope < 1: GX.SmoothGraph, beside the C¹ notions of record |
| [1260](entries/1260-contdiffat-at-a-point-does-not-give-it-n.md) | pattern | ContDiffAt ℝ ∞ at a point does not give it near the point |
| [1261](entries/1261-c-slices-about-the-vertex-of-e-and-radia.md) | pattern | C^∞ slices about the vertex of e(Σ), and radial graphs without a Causality: ConeSliceSmooth |
| [1262](entries/1262-c-slices-through-a-given-point-and-a-cha.md) | pattern | C^∞ slices through a given point, and a change in a compact ball keeps a Cauchy surface: SmoothSlices |
| [1263](entries/1263-cylindrical-neighbourhoods-for-any-class.md) | pattern | Cylindrical neighbourhoods for any class of slices and any relation, and the corollary of BBS § 7.2 from two cylinders of one size: SurgeryCorollary |
| [1264](entries/1264-one-cauchy-surface-smooth-or-not-gives-g.md) | pattern | One Cauchy surface, smooth or not, gives global hyperbolicity of a particle structure at κ = −1: CauchyGloballyHyperbolic |
| [1265](entries/1265-to-work-with-singular-ads-spacetimes-as.md) | pattern | To work with singular AdS spacetimes as printed, drop « second countable » and « causal »: they follow from a second countable Cauchy surface |
| [1266](entries/1266-a-cauchy-extension-of-a-massive-spacetim.md) | pattern | A Cauchy extension of a massive spacetime is massive: IsMassiveParticleStructure.of_isCauchyEmbeddingFor |
| [1267](entries/1267-a-lowest-point-of-a-closed-set-in-the-fu.md) | pattern | A lowest point of a closed set in the future of a Cauchy surface: GX.CauchyReach.exists_local_min |
| [1268](entries/1268-a-causality-of-record-is-a-hypothesis-on.md) | pattern | A Causality of record is a hypothesis on the singular lines |
| [1269](entries/1269-c-functions-off-the-lines-and-step-funct.md) | pattern | C^∞ functions off the lines, and step functions under a rough Cauchy surface: TimeStep |
| [1270](entries/1270-a-countable-sum-of-functions-c-off-the-l.md) | pattern | A countable sum of functions C^∞ off the lines, with no local finiteness: SmoothTimeFunction.exists_smooth_sum |
| [1271](entries/1271-a-cauchy-surface-that-is-c-off-the-lines.md) | pattern | A Cauchy surface that is C¹ off the lines is of record: nothing to check on the lines |
| [1272](entries/1272-to-state-a-6-theorem-in-the-printed-word.md) | pattern | To state a § 6 theorem in the printed words, with no Causality |
| [1273](entries/1273-a-closed-set-with-an-open-collar-is-a-st.md) | pattern | A closed set with an open collar is a strong deformation retract iff its inclusion is a homotopy equivalence: SliceHomotopy |
| [1274](entries/1274-m-homeomorphic-to-s-with-a-closed-acausa.md) | pattern | M homeomorphic to S × ℝ with a closed acausal slice homeomorphic to S: the slice need not be a homotopy equivalence |
| [1275](entries/1275-smooth-dependence-of-a-flow-on-the-initi.md) | pattern | Smooth dependence of a flow on the initial point: ParticleSplitting.IsLocFlow.contDiffAt |
| [1276](entries/1276-to-make-a-flow-complete-parametrise-it-b.md) | pattern | To make a flow complete, parametrise it by a Cauchy time function |
| [1277](entries/1277-the-static-vertical-field-near-a-particl.md) | pattern | The static vertical field near a particle does not depend on the static chart |
| [1278](entries/1278-the-coordinates-t-of-bbs-6-1-are-not-all.md) | pattern | The coordinates (ζ, t) of BBS § 6.1 are not, all together, a C² atlas along a particle |
| [1279](entries/1279-a-time-function-defined-off-a-closed-set.md) | pattern | A time function defined off a closed set is carried across it by its two-sided values, not by extension |
| [1280](entries/1280-a-space-like-slice-at-an-interaction-use.md) | pattern | A space-like slice at an interaction: use the own curves of e(Σ) there, and carry it by the surgery |
| [1281](entries/1281-is-an-open-disc-in-the-library-that-its.md) | pattern | ℍ²±(Σ) is an open disc in the library; that its closure is a closed disc is not there |
| [1282](entries/1282-to-treat-every-variant-of-a-cut-and-past.md) | pattern | To treat every variant of a cut and paste at once, state it as a property of the glued surface and prove uniqueness |
| [1283](entries/1283-a-family-that-glues-by-h-or-h-hides-a-po.md) | pattern | A family that glues by « h or h⁻¹ » hides a possible jump: decide the orientation of the wedge |
| [1284](entries/1284-to-round-a-corner-of-a-c-curve-in-a-norm.md) | pattern | To round a corner of a C¹ curve in a normed space without extending the two arcs |
| [1285](entries/1285-chronological-for-a-lorentzmetric-which.md) | pattern | Chronological, for a LorentzMetric: which form to use |
| [1286](entries/1286-to-glue-closed-curves-index-the-arcs-by.md) | pattern | To glue closed curves: index the arcs by ℤ modulo n |
| [1287](entries/1287-a-time-function-must-be-strict-along-the.md) | pattern | A time function must be strict along the causal curves, not only the time-like ones |
| [1288](entries/1288-causal-curves-that-are-only-continuous-f.md) | pattern | Causal curves that are only continuous, for a smooth metric |
| [1289](entries/1289-to-compare-the-relation-of-g-and-of-a-wi.md) | pattern | To compare the relation ≪ of g and of a wider g′ near a point |
| [1290](entries/1290-the-causality-of-a-smooth-time-oriented.md) | pattern | The Causality of a smooth time-oriented Lorentzian metric |
| [1291](entries/1291-an-open-star-shaped-set-of-a-finite-dime.md) | pattern | An open star-shaped set of a finite-dimensional normed space is homeomorphic to the space, by z ↦ z / δ(z) |
| [1292](entries/1292-to-show-that-a-glued-quotient-is-an-open.md) | pattern | To show that a glued quotient is an open subset of a known space, parametrize both by one compact strip |
| [1293](entries/1293-a-time-function-for-a-stably-causal-lore.md) | pattern | A time function for a stably causal LorentzMetric: HawkingTime |
| [1294](entries/1294-an-average-over-a-monotone-parameter-is.md) | pattern | An average over a monotone parameter is continuous by dominated convergence |
| [1295](entries/1295-the-target-of-extchartat-is-open-only-wi.md) | pattern | The target of extChartAt is open only with I.Boundaryless |
| [1296](entries/1296-the-change-of-two-particle-charts-at-a-p.md) | pattern | The change of two particle charts at a point of the line is a translation of the time and a rotation |
| [1297](entries/1297-the-smooth-structure-on-a-spacetime-with.md) | pattern | The smooth structure on a spacetime with particles is a reducible def, not an instance |
| [1298](entries/1298-inside-namespace-gx-bare-dirof-is-gx-dir.md) | pattern | Inside namespace GX.*, bare dirOf is GX.dirOf |
| [1299](entries/1299-a-smooth-space-like-cap-for-a-metric-wit.md) | pattern | A smooth space-like cap for a metric with variable cones: MetricCaps |
| [1300](entries/1300-to-smooth-the-boundary-of-a-future-set-f.md) | pattern | To smooth the boundary of a future set for variable cones, take the future for a slightly wider metric |
| [1301](entries/1301-a-limit-of-equi-lipschitz-curves-without.md) | pattern | A limit of equi-Lipschitz curves without Arzelà–Ascoli |
| [1302](entries/1302-stably-causal-iff-time-function-with-a-s.md) | pattern | Stably causal iff time function, with a smooth one: MetricTimeSmooth |
| [1303](entries/1303-to-check-a-time-function-the-c-causal-ar.md) | pattern | To check a time function, the C¹ causal arcs are enough: MetricArcs |
| [1304](entries/1304-regularity-of-achronal-causal-curves-wit.md) | pattern | Regularity of achronal causal curves without geodesics: the parallelogram law |
| [1305](entries/1305-to-prove-that-a-function-with-a-corner-i.md) | pattern | To prove that a function with a corner is a time function when the cones vary |
| [1306](entries/1306-to-make-a-time-function-smooth-or-of-a-g.md) | pattern | To make a time function smooth or of a given form near a locus, take the smooth maximum with a second one that wins there and loses at the edge |
| [1307](entries/1307-a-flow-along-a-singular-locus-compute-it.md) | pattern | A flow along a singular locus: compute it in the chart, and propagate C^∞ from the diagonal |
| [1308](entries/1308-to-move-a-statement-on-a-double-to-a-glu.md) | pattern | To move a statement on a double to a glued surface, prove one HS-isomorphism that is a homeomorphism; situation (4) of the classification then comes in one step |
| [1309](entries/1309-at-a-point-p-of-ds-use-two-null-forms-an.md) | pattern | At a point p of dS² use two null forms and B(p, ·): the group Γ_p multiplies them by e^a and e^{−a}, and no orientation is needed |
| [1310](entries/1310-a-smooth-metric-that-dominates-the-singu.md) | pattern | A smooth metric that dominates the singular g₀, and the converse: SingularDomination |
| [1311](entries/1311-the-c-structures-of-a-spacetime-with-par.md) | pattern | The C^∞ structures of a spacetime with particles have an exponent: ExponentAtlas |
| [1312](entries/1312-to-state-a-lemma-on-tangent-vectors-of-a.md) | pattern | To state a lemma on tangent vectors of a spacetime with particles, take any ChartedSpace with atlas = smoothAtlasB β A |
| [1313](entries/1313-to-change-the-modulus-of-a-chart-coordin.md) | pattern | To change the modulus of a chart coordinate, compose with ζ ↦ |ζ|^{s−1} ζ |
| [1314](entries/1314-to-compile-a-graduated-copy-of-a-scaffol.md) | pattern | To compile a graduated copy of a scaffold file outside the package |
| [1315](entries/1315-the-metric-g-of-a-spacetime-without-line.md) | pattern | The metric g₀ of a spacetime without line, and on M*, as a LorentzMetric: RegularMetric |
| [1316](entries/1316-to-compare-causal-curves-of-record-with.md) | pattern | To compare causal curves of record with C¹ arcs of a metric, work with adsSphDist in a small box |
| [1317](entries/1317-to-pull-back-a-metric-by-charts-whose-ch.md) | pattern | To pull back a metric by charts whose changes are linear in an ambient space, define the form in the ambient space |
| [1318](entries/1318-a-metric-g-that-dominates-the-singular-g.md) | pattern | A metric g′ that dominates the singular g₀ on M* need not dominate any smooth metric across the lines |
| [1319](entries/1319-a-compact-hausdorff-space-with-a-collare.md) | pattern | A compact Hausdorff space with a collared circle, the rest of which is homeomorphic to ℂ, is a closed disc |
| [1320](entries/1320-to-collapse-a-cellular-compact-iterate-c.md) | pattern | To collapse a cellular compact, iterate collars, not maps D → D |
| [1321](entries/1321-to-extend-a-homeomorphism-of-an-open-pie.md) | pattern | To extend a homeomorphism of an open piece, the identity off a compact set, by the identity |
| [1322](entries/1322-to-lift-a-curve-of-ds-to-e-use-the-radiu.md) | pattern | To lift a curve of dS²(Σ) to e(Σ), use the radius 1/√liftQ |
| [1323](entries/1323-a-lifted-local-model-with-the-singular-p.md) | pattern | A lifted local model with the singular point at p̄ |
| [1324](entries/1324-in-l-the-two-notions-of-closed-causal-cu.md) | pattern | In 𝔢(L) the two notions of closed causal curve agree; in general a closed curve through a tachyon is one more thing |
| [1325](entries/1325-a-closed-leaf-through-a-tachyon-and-no-c.md) | pattern | A closed leaf through a tachyon and no closed causal curve beside it: test the return map on both sides |
| [1326](entries/1326-to-adjoin-singular-points-or-lines-to-a.md) | pattern | To adjoin singular points or lines to a spacetime, use GX.Adjoin, or GX.AdjoinLinesData for lines of ℬ |
| [1327](entries/1327-the-sphere-of-bbs-l-2844-2848-one-future.md) | pattern | The sphere Σ of BBS l.2844–2848, one future and two past particles, is GX.HSTri.HSTriangle |
| [1328](entries/1328-the-double-of-any-triangle-of-hs-with-si.md) | pattern | The double of any triangle of HS² with sides on time-like planes: GX.HSTri.SideTriangle.double, on one fixed 𝕊² |
| [1329](entries/1329-to-get-thierryregular-for-a-causal-posit.md) | pattern | To get ThierryRegular for a causal positive sphere with hyperbolic regions of both signs, use GX.Thierry.thierry |
| [1330](entries/1330-the-shape-of-an-open-surface-with-a-caus.md) | pattern | The shape of an open surface with a causal structure: a maximal future set, no flow and no index formula |
| [1331](entries/1331-the-surgery-of-bbs-7-2-with-cylindrical.md) | pattern | The surgery of BBS § 7.2 with cylindrical neighbourhoods: GX.SurgeryCylindrical.exists_cylindrical_surgery |
| [1332](entries/1332-in-the-spacetime-that-a-surgery-gives-th.md) | pattern | In the spacetime that a surgery gives, the exchanged neighbourhood has no caps, so it is not cylindrical there |
| [1333](entries/1333-to-put-a-collision-in-the-place-of-a-poi.md) | pattern | To put a collision in the place of a point of a particle, use GX.CollisionGlue.exists_collision_of_globallyHyperbolic |
| [1334](entries/1334-to-show-that-a-function-increases-along.md) | pattern | To show that a function increases along causal curves that cross walls, lines or a vertex, use GX.CollisionGlue.step_of_loc and step_of_exception |
| [1335](entries/1335-the-lifts-of-the-double-of-an-hstriangle.md) | pattern | The lifts of the double of an HSTriangle are ρ times the side charts: GX.CollisionGlue.exists_factor |
| [1336](entries/1336-for-a-slab-that-is-i-s-i-s-use-gx-acausa.md) | pattern | For a slab that is I⁺(S₋) ∩ I⁻(S₊), use GX.AcausalSlice.exists_flat_slab_of_isSided or GX.CollisionGlue.exists_flat_slab |
| [1337](entries/1337-a-closed-causal-hs-surface-with-a-closed.md) | pattern | A closed causal HS-surface with a closed leaf through a tachyon: GX.LclosedCycle.surf |
| [1338](entries/1338-a-closed-hs-surface-from-an-explicit-dev.md) | pattern | A closed HS-surface from an explicit development: take all the charts that read as the given map |
| [1339](entries/1339-to-show-that-a-singular-point-has-the-li.md) | pattern | To show that a singular point has the link of GX.CutDatum, build the isomorphism with CutDatum.Glued |
| [1340](entries/1340-to-compare-the-two-ends-of-an-isofutarc.md) | pattern | To compare the two ends of an IsoFutArc by a relation, use rel_of_local_Icc |
| [1341](entries/1341-to-speak-of-cauchy-surfaces-or-inextendi.md) | pattern | To speak of Cauchy surfaces or inextendible curves in a spacetime with an interaction, use GX.CollisionCauchy.IsCauchySurfaceV and leCausality |
| [1342](entries/1342-no-imprisonment-in-a-compact-set-from-a.md) | pattern | No imprisonment in a compact set from a time function: GX.CollisionCauchy.extensible_of_compact |
| [1343](entries/1343-to-carry-a-cauchy-surface-of-m-to-a-spac.md) | pattern | To carry a Cauchy surface of M₁ to a spacetime that contains only a future part of M₁, use GX.CollisionCauchy.IsFuturePart |
| [1344](entries/1344-a-causal-curve-that-ends-at-an-interacti.md) | pattern | A causal curve that ends at an interaction is extended with GX.CollisionCauchy.le_of_tendsto_interaction |
| [1345](entries/1345-the-surgery-of-bbs-7-2-backwards-with-it.md) | pattern | The surgery of BBS § 7.2 backwards, with its slab: GX.SurgerySlab.example_slab |
| [1346](entries/1346-to-extend-a-homeomorphism-from-the-side.md) | pattern | To extend a homeomorphism from the side of a solid cone or of a cylinder to the inside, extend along the segments from the centre of the top |
| [1347](entries/1347-in-which-spacetime-is-the-slab-a-deforma.md) | pattern | In which spacetime is the slab a deformation retract? In one that is itself a slab, nothing is to be assumed |
| [1348](entries/1348-to-say-that-the-cones-cut-out-by-a-surge.md) | pattern | To say that the cones cut out by a surgery are the future and the past of record, use GX.SurgerySlab.isSurgery_cones_eq |
| [1349](entries/1349-a-group-acts-properly-discontinuously-on.md) | pattern | A group acts properly discontinuously on {x : B(x, λ) > 0 on Λ}: finitely many returns first, compact sets next |
| [1350](entries/1350-the-domain-dual-to-a-limit-set-need-not.md) | pattern | The domain dual to a limit set need not be convex, and may be empty |
| [1351](entries/1351-the-type-of-the-bound-variable-in-q-for.md) | pattern | The type of the bound variable in {q | …} for a set of points of kModel |
| [1352](entries/1352-to-embed-a-neighbourhood-of-a-ray-of-les.md) | pattern | To embed a neighbourhood of a ray of ℬ, less the line, in a quotient of a domain of AdS₃, use GX.existsUnique_isIsometricEmbedding_of_wedge |
| [1353](entries/1353-time-orientation-of-ads-in-2-2-matrices.md) | pattern | Time orientation of AdS in 2 × 2 matrices: v at p is future iff det(p z, v z) ≥ 0 for every z |
| [1354](entries/1354-the-cyclic-order-of-p-without-projective.md) | pattern | The cyclic order of ℝP¹ without projective points: the sign of det(x, y) det(y, z) det(z, x) |
| [1355](entries/1355-discreteness-and-hyperbolicity-of-a-conc.md) | pattern | Discreteness and hyperbolicity of a concrete free group in SL(2, ℝ): generators in an order of a division quaternion algebra |
| [1356](entries/1356-a-structure-of-facts-about-two-homomorph.md) | pattern | A structure of facts about two homomorphisms is not a named cited input |
| [1357](entries/1357-unions-of-time-like-segments-from-space.md) | pattern | Unions of time-like segments from space-like lines to their dual lines are disjoint once B(a, a′) > 1 between the lines |
| [1358](entries/1358-an-open-ray-cut-out-by-a-compact-set-of.md) | pattern | An open ray cut out by a compact set of null vectors: take its end as the sInf of the ratios |
| [1359](entries/1359-to-compile-a-graduation-copy-of-scaffold.md) | pattern | To compile a graduation copy of scaffold files that import each other |
| [1360](entries/1360-one-cyclic-order-of-attracting-points-fo.md) | pattern | One cyclic order of attracting points for two representations: join them by a connected family |
| [1361](entries/1361-a-matrix-of-sl-2-that-takes-a-closed-int.md) | pattern | A matrix of SL(2, ℝ) that takes a closed interval of the circle in its interior is hyperbolic: read the signs in the basis of the ends |
| [1362](entries/1362-ping-pong-with-reduced-words-of-a-free-g.md) | pattern | Ping-pong with reduced words of a free group: ask that L ++ [z] is reduced |
| [1363](entries/1363-one-holed-tori-with-two-parameters-in-sl.md) | pattern | One-holed tori with two parameters in SL(2, ℝ): generators with perpendicular axes |
| [1364](entries/1364-developing-maps-of-a-space-with-boundary.md) | pattern | Developing maps of a space with boundary: GX.LocalMaps asks for rigid local maps, not for open ones |
| [1365](entries/1365-psl-2-acts-on-upperhalfplane-by-an-insta.md) | pattern | PSL(2, ℝ) acts on UpperHalfPlane by an instance of GX/BBS/SurfacePair.lean |
| [1366](entries/1366-a-hyperbolic-surface-without-a-quotient.md) | pattern | A hyperbolic surface without a quotient by a group: glue two copies of a right-angled polygon in the coordinates (Re z, |z|²) |
| [1367](entries/1367-a-cited-theorem-on-the-objects-of-the-te.md) | pattern | A cited theorem on the objects of the text: one Prop that quantifies over all of them, with what can be proved left out of it |
| [1368](entries/1368-a-compact-surface-with-geodesic-boundary.md) | pattern | A compact surface with geodesic boundary: do not double it |
| [1369](entries/1369-two-flat-particles-of-cone-angle-take-th.md) | pattern | Two flat particles of cone angle π: take the quotient of ℝ^{1,2} by two half-turns, do not glue |
| [1370](entries/1370-no-closed-causal-curve-through-singular.md) | pattern | No closed causal curve through singular lines at κ = 0: compare each parameter with its neighbours only |
| [1371](entries/1371-three-disjoint-arcs-of-the-disc-from-one.md) | pattern | Three disjoint arcs of the disc from one point: the cyclic order of their ends, and the turn of a path without subtypes |
| [1372](entries/1372-geodesic-segments-and-convexity-in-the-h.md) | pattern | Geodesic segments and convexity in the hyperbolic plane: GX.HypSeg, the coordinates (Re z, |z|²) |
| [1373](entries/1373-a-local-homeomorphism-with-half-ball-pie.md) | pattern | A local homeomorphism with half-ball pieces: prove that « the segment from D x to D y lifts from x to y » is open and closed in the pair (x, y) |
| [1374](entries/1374-an-element-of-psl-2-that-keeps-a-closed.md) | pattern | An element of PSL(2, ℝ) that keeps a closed convex set of ℍ and moves its points by at least ε > 0 is hyperbolic |
| [1375](entries/1375-the-boundary-values-of-an-equivariant-ma.md) | pattern | The boundary values of an equivariant map between two convex sets of ℍ, at attracting points: compactness along the ray, no quasi-geodesic |
| [1376](entries/1376-a-germ-read-through-an-embedding-a-deriv.md) | pattern | A germ read through an embedding: a derivative at f x from map f (𝓝 x) = 𝓝 (f x); smooth maps with positive Jacobian, GX.PosDeriv |
| [1377](entries/1377-lift-of-geodesic-segments-by-a-local-hom.md) | pattern | Lift of geodesic segments by a local homeomorphism whose half-ball pieces have no uniform radius: one open and closed argument along the segment, and « a geodesic of finite length has an end » |
| [1378](entries/1378-a-complete-hyperbolic-metric-with-geodes.md) | pattern | A complete hyperbolic metric with geodesic boundary without a length metric: every unit speed geodesic [0, a[ → S has a limit; how to verify it on an example |
| [1379](entries/1379-balls-of-one-radius-in-the-charts-of-an.md) | pattern | Balls of one radius in the charts of an explicit hyperbolic surface, also at infinity: a side is a form a|z|² + b Re z + c, and form / Im z is a multiple of sinh of the distance to it |
| [1380](entries/1380-degree-0-from-the-hyperbolic-side-for-a.md) | pattern | « Degree 0 from the hyperbolic side » for a circle of photons: one developing pair or all, on D or on its lifted holonomy, or on the charts |
| [1381](entries/1381-the-outcome-of-a-de-sitter-region-beside.md) | pattern | The outcome of a de Sitter region beside a circle of photons of degree 0: conclude with GX.Thierry.HolePicture, not with HyphypConcl |
| [1382](entries/1382-a-causal-curve-of-x-on-which-b-l-0-l-a-n.md) | pattern | A causal curve of X₋₁ on which B₋₁(·, l) > 0, l a null vector, has B₋₁ ≤ 1 between its ends: the explicit section GX.DualCausal.nullLift to ũAdS₃, no path lifting |
| [1383](entries/1383-strong-causality-of-a-quotient-m-of-a-du.md) | pattern | Strong causality of a quotient M = Ω/Γ of a dual domain: causal curves lift by GX.DualCausal.exists_lift_curve, then finitely many γ with B₋₁(a, γ b) ≤ 1 are enough |
| [1384](entries/1384-convex-for-a-subset-of-ads-3-given-in-th.md) | pattern | « Convex » for a subset of AdS_{3,+} given in the quadric X₋₁: GX.IsProjConvex; a dual domain is convex iff B₋₁ > −1 between its points |
| [1385](entries/1385-an-hs-sphere-with-particles-in-the-situa.md) | pattern | An HS-sphere with particles in the situation (2) of bbsthm:thierry, or two particles that make a black hole: GX.GottHole.HoleTriangle, the double of a triangle with one vertex in dS² and two in ℍ²₋ |
| [1386](entries/1386-the-link-of-a-vertex-of-a-doubled-triang.md) | pattern | The link of a vertex of a doubled triangle depends only on the vertex and on the two sides through it: GX.GottHole.exists_germ |
| [1387](entries/1387-no-closed-causal-curve-on-the-double-of.md) | pattern | No closed causal curve on the double of a triangle of HS² with its sides on time-like planes: GX.GottHole.no_ccc_double, for every SideTriangle |
| [1388](entries/1388-the-type-of-a-point-of-an-0-manifold-for.md) | pattern | The type of a point of an 𝔼_{≥0}-manifold for papers/btz: GX.BTZType.HasType, GX.BTZType.IsEManifold; GX.IsXAManifold is narrower |
| [1389](entries/1389-causal-theorems-in-the-two-directions-of.md) | pattern | Causal theorems in the two directions of time where there is no Causality of record (interactions): GX.InteractionExtension.dir b on the class of curves |
| [1390](entries/1390-j-s-and-j-s-closed-for-a-cauchy-surface.md) | pattern | J⁺(S) and J⁻(S) closed for a Cauchy surface S of a spacetime with interactions, with no static chart at the interaction; « not before S » as the open substitute of U ∪ I⁺(S) |
| [1391](entries/1391-a-cauchy-surface-after-all-the-interacti.md) | pattern | A Cauchy surface after all the interactions has a neighbourhood with particles only that no future causal curve leaves, S compact or not: GX.InteractionMaximal.exists_part; a curve that starts just before S meets it or stays in a compact set: exists_box |
| [1392](entries/1392-the-clause-of-record-at-the-interactions.md) | pattern | The clause of record at the interactions, HasClause, passes to every extension whose interactions are in M (GX.InteractionMaximal.hasClause_extension); so convexity and « the choice of S does not matter » are free for such extensions |
| [1393](entries/1393-two-maximal-extensions-with-no-interacti.md) | pattern | Two maximal extensions with « no interaction but its own » that are not isometric do not show that uniqueness fails when interactions are allowed: one can be a part of the other |
| [1394](entries/1394-an-explicit-spacetime-with-one-interacti.md) | pattern | An explicit spacetime with one interaction and Cauchy surfaces before and after it: a neighbourhood of the vertex of e(Σ), Σ the double of a triangle, GX.InteractionMaximal.instance_maximal |
| [1395](entries/1395-hasclause-is-free-in-a-singular-ads-spac.md) | pattern | HasClause is free in a singular AdS spacetime with a Cauchy surface whose singular lines near the interactions are particles: GX.InteractionClauseCauchy.hasClause_of_near, hasClause_of_cauchy |
| [1396](entries/1396-no-imprisonment-in-a-spacetime-with-a-ca.md) | pattern | No imprisonment in a spacetime with a Cauchy surface, interactions allowed, with no limit curve theorem and no second countability: GX.InteractionClauseCauchy.exists_limit_of_cauchy, exists_limit_of_isCompact |
| [1397](entries/1397-the-central-projection-v-1-q-v-of-e-1-se.md) | pattern | The central projection v / √(1 + Q v) of e(Σ), κ = −1, sends KLe into the causal order of ℝ^{1,2} between space-like values, and not conversely: GX.InteractionClauseCauchy.rel_gnomon |
| [1398](entries/1398-the-massive-cones-and-under-one-index-th.md) | pattern | The massive cones and 𝔼₀ under one index, their isometries, and the smooth structure of an 𝔼_{≥0}-manifold: GX.IsomFamily.EMod, isomGroup, isMetricIsometry_iff, eChartedSpace |
| [1399](entries/1399-a-discontinuous-function-strictly-increa.md) | pattern | A discontinuous function strictly increasing along every causal curve on a spacetime that is not stably causal: two opposite slits, GX.ContinuousNeeded.slitCylinder_continuous_needed, slitAdS_singstable_continuous_needed |
| [1400](entries/1400-a-cauchy-surface-before-a-point-where-no.md) | pattern | A Cauchy surface before a point where no time function is common to the pieces: the frontier of a closed set F such that what follows a point of F is in its interior, then GX.CauchySmoothing.exists_isSmoothCauchySurfaceFor; GX.InteractionMaximalInstance.IsWholeChart.exists_before |
| [1401](entries/1401-to-put-an-interaction-at-a-point-p-of-a.md) | pattern | To put an interaction at a point p of a globally hyperbolic M₁, keep all of M₁ ∖ J⁻(p) and not only I⁺(S₋): GX.InteractionMaximalInstance.exists_two_extensions_before |
| [1402](entries/1402-a-chain-of-extensions-interactions-allow.md) | pattern | A chain of extensions, interactions allowed, is covered by countably many of them, and every (M, S) has a maximal extension when new interactions are allowed: GX.InteractionExists.IsSystem.exists_countable, exists_maximal_extension |
| [1403](entries/1403-an-extension-can-have-a-new-point-and-no.md) | pattern | An extension can have a new point and no new regular point: the vertex of e(Σ), Σ hyperbolic everywhere, has nothing before it |
| [1404](entries/1404-the-surgery-of-bbs-7-2-backwards-for-eve.md) | pattern | The surgery of BBS § 7.2 backwards for every M̂, slab included, no slice given: GX.SurgeryEvery.example_every |
| [1405](entries/1405-a-theorem-on-a-surgery-proved-for-m-appl.md) | pattern | A theorem on a surgery proved for M̂ applies to an open W ⊆ M̂, and is read back in M̂ by GX.SurgeryEvery.isSurgery_up and isSlabPairIn_up |
| [1406](entries/1406-a-definition-that-rests-on-a-word-under.md) | pattern | A definition that rests on a word under an open question: take the word as a parameter, GX.SignConvention, and prove that both readings are its values |
| [1407](entries/1407-a-property-of-links-invariant-under-isis.md) | pattern | A property of links invariant under IsIsoMoved and the antipode passes along a singular line, and between two HS-surfaces of one interaction |
| [1408](entries/1408-a-lift-of-an-injective-local-isometry-ab.md) | pattern | A lift of an injective local isometry about a cone axis: use the injectivity on turns, not the type of the holonomy; GX.IsomStrong.local_form asks nothing at the axis |
| [1409](entries/1409-curves-in-a-3-manifold-modelled-on-gx-si.md) | pattern | Curves in a 3-manifold modelled on ℝ × ℂ: GX.SingSubmanifold.IsOneSubmanifold, a smooth embedding of mathlib, is the slice definition; sing_α(M) and a manifold with two types |
| [1410](entries/1410-to-count-disjoint-curves-that-each-have.md) | pattern | To count disjoint curves that each have a compact piece K of a second countable M beside them: maps in C(K, M) and tubes, GX.BTZLine.countable_of_tubes; every connected Hausdorff 𝔼₀-manifold is second countable |
| [1411](entries/1411-to-extend-a-singular-ads-spacetime-beyon.md) | pattern | To extend a singular AdS spacetime beyond a future BTZ-like line: take away a closed part of the line and glue near one of its points, GX.BTZExtension.exists_extension; the closed time-like curve comes from the line alone |
| [1412](entries/1412-no-cylindrical-neighbourhood-at-a-btz-li.md) | pattern | No cylindrical neighbourhood at a BTZ-like line: GX.BTZSlice.isCylindrical_false_of_btzLike; the black-hole region of ℬ with its line has a Causality, and acausal discs through every point of the line |
| [1413](entries/1413-to-carry-a-theorem-on-e-0-manifolds-from.md) | pattern | To carry a theorem on E_{≥0}-manifolds from lean-causal to lean-gx: GX.EGeZeroBridge.isSpacetime_iff, isBTZEmbedding_iff, isBTZMaximal_iff; and SingularFlatAxioms for every E_{≥0}-manifold makes the abstract lemmas of GX/BTZ/AbsMax.lean apply to it |
| [1414](entries/1414-for-the-causality-of-an-e-0-manifold-in.md) | pattern | For the causality of an E_{≥0}-manifold in lean-gx, massive lines included: GX.EGeZeroCausality.singularFlatAxioms (h : IsSpacetime C), then the abstract lemmas; reg_{>0}(M) is the complement of sing_0(M) |
| [1415](entries/1415-a-causal-curve-and-a-spacelike-graph-in.md) | pattern | A causal curve and a spacelike graph in a spear of E₀, from the printed hypotheses: GX.E0SpearCurves; « inextendible in an open set W » is « no end point in W » (inextensible_iff_no_end); state sup(c) as a point (IsSup), not as a last parameter |
| [1416](entries/1416-completeness-of-a-graph-over-the-punctur.md) | pattern | Completeness of a graph Σ* over the punctured disc of E₀: work on the strip, its universal cover, with GX.E0Surgery.D_complete_iff; and « C¹ by pieces » is IsPiecewiseC1, with exists_slope for the derivative along a curve |
| [1417](entries/1417-to-replace-a-spacelike-graph-over-a-spea.md) | pattern | To replace a spacelike graph over a spear of E₀ by a cusp or by a cap with no crease: GX.BTZCuspCap.cusp_in_spear (τ + g(r)) and cap_in_spear (φ ∘ τ₀); no smoothing and no condition on the rim |
| [1418](entries/1418-an-a-e-morphism-between-e-0-manifolds-th.md) | pattern | An a.e. morphism between E_{≥0}-manifolds that is injective on reg(M) is an open embedding: GX.EGeZeroExtensions.isOpenEmbedding_of_injOn_reg; BTZ-embeddings, common sub- and over-extensions of record |
| [1419](entries/1419-singular-isomorphisms-on-a-subset-that-i.md) | pattern | Singular isomorphisms on a subset that is not open (GX.EGeZeroSpears.IsSingIso, inducedAtlas), and how to build or use a spear neighbourhood in an E_{≥0}-manifold |
| [1420](entries/1420-to-state-a-theorem-of-gx-btz-on-charted.md) | pattern | To state a theorem of GX/BTZ on charted E₀-manifolds for the E₀-manifolds of btz l.261–273: GX.E0Class.e0ChartedSpace, isSame_e0ChartedSpace, then the iffs of IsSame |
| [1421](entries/1421-the-holonomy-of-a-quotient-convex-and-of.md) | pattern | The holonomy of a quotient Γ∖Ω, Ω convex, and of a globally hyperbolic E₀-manifold with a BTZ line: GX.BTZHolInj.exists_devPair_proj_of_isQuotientOf, hol_injective, isDevelopingPair_conj |
| [1422](entries/1422-to-give-the-field-glues-to-a-causality-b.md) | pattern | To give the field `glues` to a Causality built in lean-gx: GX/BTZ/CausalityGlues.lean, SingularChartStructure.precausality_glues, curvePrecausality_absolutelyMinimalOn |
| [1423](entries/1423-a-relation-x-y-in-u-and-r-x-y-is-not-a-c.md) | pattern | A relation « x, y in U and R x y » is not a Causality since the gluing field: ask that a path between them stay in U |
| [1424](entries/1424-to-bump-the-causal-pin-of-lean-gx-withou.md) | pattern | To bump the Causal pin of lean-gx without touching its .lake |
| [1425](entries/1425-a-causal-flow-has-no-orbit-in-a-compact.md) | pattern | A causal flow has no orbit in a compact subset of a strongly causal open set, the ambient manifold not being known causal: GX.EGeZeroExtensionCausality.false_of_orbit_subset; and to carry a causal statement along ι : M₀ → M₁ |
| [1426](entries/1426-global-hyperbolicity-of-an-egezeromfd-it.md) | pattern | Global hyperbolicity of an EGeZeroMfd, its copies in every universe, common sub- and over-extensions: GX.EGeZeroExtensions.PgcdPpcm (IsGH, isGH_iff, mem_range_of_le, isGH_of_cover, exists_commonOver, exists_copy) |
| [1427](entries/1427-cauchy-compact-and-cauchy-maximal-e-0-ma.md) | pattern | Cauchy-compact and Cauchy-maximal E_{≥0}-manifolds: every embedding is onto the components that it meets (GX.EGeZeroAbsMax), and a compact instance with massive lines |
| [1428](entries/1428-to-glue-two-e-0-manifolds-along-a-third.md) | pattern | To glue two E_{≥0}-manifolds along a third, one side a BTZ-extension: GX.EGeZeroGluing.exists_glued; and the structure on any gluing of two E_{≥0}-manifolds, each in its universe: exists_structure, structure_unique |
| [1429](entries/1429-a-cusp-in-each-spear-of-a-smooth-space-l.md) | pattern | A cusp in each spear of a smooth space-like Cauchy surface, for every E_{≥0}-manifold and infinitely many spears: GX.CuspCauchy.exists_star; and the metric completeness of a surface with singular points |
| [1430](entries/1430-the-trace-of-a-cauchy-surface-on-a-small.md) | pattern | The trace of a Cauchy surface on a small spear is a graph, smooth where the surface is, and one spear on a BTZ line gives one at each of its points: GX.EGeZeroAddParam; and to glue charts of an E_{≥0}-manifold along an axis |
| [1431](entries/1431-in-a-blunt-spear-neighbourhood-of-an-e-0.md) | pattern | In a blunt spear neighbourhood of an E_{>0}-manifold a Cauchy surface is a graph that goes to +∞ at the axis: GX.EGeZeroBluntSpear; null rays have no end at a massive point, with no holonomy; and a real analytic Cauchy surface that is not a differentiable graph |
| [1432](entries/1432-the-regular-part-determines-a-btz-maxima.md) | pattern | The regular part determines a BTZ-maximal E_{≥0}-manifold, massive lines included: GX.EGeZeroExtensions.CommonReg; and a C² map with differentials in SO₀(1,d) is locally affine |
| [1433](entries/1433-the-holonomy-and-the-of-the-regular-part.md) | pattern | The holonomy and the π₁ of the regular part through a Cauchy extension, and loops around a BTZ line with no atlas: GX.HolonomyPrinted |
| [1434](entries/1434-cauchy-maximality-is-local-along-a-cauch.md) | pattern | Cauchy-maximality is local along a Cauchy surface, and small spears are disjoint: use the domain of dependence D(S ∩ U), GX.EGeZeroTube.dom |
| [1435](entries/1435-from-connected-e-0-manifolds-to-all-of-t.md) | pattern | From connected E_{≥0}-manifolds to all of them: the components as pieces, GX.AbsMaxPrinted.pieces_cpt; and a flat torus as a Cauchy-compact E₀-manifold |
| [1436](entries/1436-the-push-out-of-a-cauchy-maximal-m-and-o.md) | pattern | The push-out of a Cauchy-maximal M and of an extension of reg_{>0}(M) is globally hyperbolic: GX.EGeZeroRegMax.exists_pushout, and how to cut a spear at a lid |
| [1437](entries/1437-a-causal-curve-in-a-spear-neighbourhood.md) | pattern | A causal curve in a spear neighbourhood, and « inextendible » without causality: GX.EGeZeroCurveSpear |
| [1438](entries/1438-a-cauchy-surface-of-m-is-one-of-the-push.md) | pattern | A Cauchy surface of M is one of the push-out M ∪ N: prove that M is causally convex, no surgery (GX.EGeZeroRegComplete.exists_isCauchyEmb); and Cauchy-complete and Cauchy-maximal pass through an isomorphism |
| [1439](entries/1439-m-m-and-a-spear-inside-m-compactness-of.md) | pattern | M₂ = M₁, and a spear inside M₀: compactness of J⁺(Σ) ∩ J⁻(y) in the small manifold, GX.EGeZeroBluntInside |
| [1440](entries/1440-the-quotient-of-the-domain-of-dependence.md) | pattern | The quotient of the domain of dependence of an invariant (CC′) surface, with no loxodromic element: GX.DomainQuotient |
| [1441](entries/1441-filling-the-cusps-of-a-flat-globally-hyp.md) | pattern | Filling the cusps of a flat globally hyperbolic manifold by BTZ lines: GX.CuspFill |
| [1442](entries/1442-the-surfaces-x-f-x-over-the-hyperboloid.md) | pattern | The surfaces κx + f(x) over the hyperboloid: GX.KappaSurface |
| [1443](entries/1443-the-tube-of-a-cusp-of-an-invariant-surfa.md) | pattern | The tube of a cusp of an invariant surface, in the domain of dependence and in the quotient: GX.CuspTube |
| [1444](entries/1444-the-marked-surface-group-with-punctures.md) | pattern | The marked surface group with punctures and the sense of its peripheral elements: GX.BTZAdm.SurfaceGroup, GX.BTZAdm.TurnsDirect |
| [1445](entries/1445-a-cusp-of-a-smooth-cauchy-surface-replac.md) | pattern | A cusp of a smooth Cauchy surface replaced by a cap in each of infinitely many spears: GX.EGeZeroCaps; and M₂ = M₁, GX.EGeZeroConservation |
| [1446](entries/1446-the-filled-manifold-of-d-s-is-cauchy-com.md) | pattern | The filled manifold of Γ∖D(S) is Cauchy-compact, GX.CuspFillCauchy; a Cauchy-compact E₀-manifold with six BTZ lines, GX.LevelFour |
| [1447](entries/1447-finitely-many-triangles-cover-modulo-a-g.md) | pattern | Finitely many triangles cover ℋ modulo a group: count them with signs (GX.SignedCount) |
| [1448](entries/1448-the-cusps-of-an-admissible-representatio.md) | pattern | The cusps of an admissible representation: stabilizers, orbits of null vectors, horoballs, covering (GX.CuspOrbits, GX.CuspCover) |
| [1449](entries/1449-markings-of-up-to-conjugation-carried-by.md) | pattern | Markings of π₁ up to conjugation, carried by paths; from « realized » to a point of the deformation space (GX.DeformationSpace) |
| [1450](entries/1450-from-an-admissible-representation-to-a-m.md) | pattern | From an admissible representation to a marked 𝔼₀-manifold: the potential, the filling, the marking, the maximal extension (GX.CuspPotential, GX.SurjConstruct) |
| [1451](entries/1451-a-spacetime-with-a-static-causality-is-c.md) | pattern | A spacetime with a static Causality is Cauchy-maximal, compact Cauchy surface or not |
| [1452](entries/1452-quotient-of-an-open-set-of-ads-by-one-el.md) | pattern | Quotient of an open set of ũAdS₃ by one element of a one-parameter group of isometries that shifts a function |
| [1453](entries/1453-the-polar-chart-at-a-light-like-vertex-o.md) | pattern | The polar chart at a light-like vertex of a doubled triangle, and what the hole theorem does not cover: GX.PhotonPair |
| [1454](entries/1454-gluing-a-closed-set-to-itself-along-a-fa.md) | pattern | Gluing a closed set to itself along a face: GX.AdSPhotonSpace.IsLeafGlue, IsSlopeGlue, coverStructure |
| [1455](entries/1455-a-whole-in-the-double-of-a-triangle-a-ho.md) | pattern | A whole ℍ² in the double of a triangle, a hole without the hypothesis « not onto », and the past of the vertex as a chart: GX.PhotonPair.PhotonTriangle |
| [1456](entries/1456-causal-for-a-singular-line-is-a-conditio.md) | pattern | « Causal » for a singular line is a condition on its link, not its direction: GX.GammaLinkCircle.IsCausalLine |
| [1457](entries/1457-a-closed-hyperbolic-surface-without-cone.md) | pattern | A closed hyperbolic surface without cone point in Lean: GX.CocompactFuchsian.isCocompactFuchsian, an arithmetic group modulo 3, and Γ∖ℋ as a closed surface |
| [1458](entries/1458-the-cone-chart-of-a-space-glued-along-a.md) | pattern | The cone chart of a space glued along a face: give Φ, the axis, one period and σ read in Φ; GX.GammaLinkCircle.DevData.IsGlueLine |
| [1459](entries/1459-to-prove-that-a-declared-singular-point.md) | pattern | To prove that a declared singular point is singular in fact: a link of holonomy ≠ 1, GX.SingularChartStructure.IsSingLinePointVia.no_regular_extension |
| [1460](entries/1460-the-type-of-the-total-momentum-without-t.md) | pattern | The type of the total momentum without the relation (N): close the cone points of a pair that is onto (GX.lt_delta_aux, GX.types_of_pair) |
| [1461](entries/1461-the-marked-e-manifolds-of-the-torus-with.md) | pattern | The marked E₀-manifolds of the torus with one puncture over one linear part: GX.TorusInstance, a plane of translation parts with explicit matrices |
| [1462](entries/1462-a-closed-slab-of-a-gx-shiftquotient-datu.md) | pattern | A closed slab of a GX.ShiftQuotient.Datum glued along its two faces is the quotient: fill GX.WedgeGlue.IsSlabGlue |
| [1463](entries/1463-the-sign-of-a-wedge-removed-at-a-point-o.md) | pattern | The sign of a wedge removed at a point of dS²: a time-like end gives .spacelike false 2, a space-like end .spacelike true 2; GX.GammaLinkCircle.IsWedgeLink.of_spacelike_end |
| [1464](entries/1464-the-holonomy-at-a-puncture-of-a-de-sitte.md) | pattern | The holonomy at a puncture of a de Sitter region, compared with that of its circle of photons by the ends of the leaves (GX.HoleHolonomy.conj_of_deck, exists_level, hol_conj_of_pair) |
| [1465](entries/1465-a-glued-slab-with-its-lines-is-a-singula.md) | pattern | A glued slab with its lines is a singular AdS spacetime: cone charts by IsGlueLine and IsLeafGlue, then GX.WedgeGlue.IsSlabGlue.singular_of_lines |
| [1466](entries/1466-the-type-of-a-light-like-line-of-degree.md) | pattern | The type of a light-like line of degree 0: one link is cuspidal, the antipodal one extreme BTZ-like; state HasLineType, and get « no past » from it |
| [1467](entries/1467-cutting-or-gluing-ads-along-a-set-of-hal.md) | pattern | Cutting or gluing ũAdS₃ along a set of half-planes with a common boundary line: GX.CutGlueAdS.IsConeGlue gives the space, its structure and coneGlue_singular |
| [1468](entries/1468-an-isomorphism-of-singular-structures-fr.md) | pattern | An isomorphism of singular structures from an open set, given by a formula: GX.CutGlueAdS.exists_isIso_of_local, no subtype needed |
| [1469](entries/1469-from-c-to-every-space-like-geodesic-c-fo.md) | pattern | From c̃ to every space-like geodesic c, for a closed set of ũAdS₃ glued along a face: GX.GeneralLine.Carries and IsGluedStr; for half-planes, HalfPlanes.exists_normal |
| [1470](entries/1470-a-light-like-geodesic-c-bounds-two-light.md) | pattern | A light-like geodesic c bounds two light-like half-planes, space-like to c; the cut along either: GX.PhotonCut.light_halfPlanes, cut_every |
| [1471](entries/1471-inserting-a-wedge-in-ads-with-gx-cutglue.md) | pattern | Inserting a wedge in ũAdS₃ with GX.CutGlueAdS.IsConeGlue when s₁ < s₀ + 1: GX.WedgeInsert.IsInsertLine |
| [1472](entries/1472-the-two-notions-of-singular-manifold-fro.md) | pattern | The two notions of singular manifold: from a marked set with charts (SingularChartStructure, bbs) to the maximal atlas (SingularGXStructure, gx) |
| [1473](entries/1473-is-a-declared-singular-point-singular-fo.md) | pattern | Is a declared singular point singular for the maximal atlas? IsRemovable, not IsRegularInFact; on a line read the link |
| [1474](entries/1474-a-structure-given-by-one-formula-d-and-o.md) | pattern | A structure given by one formula D and one element ρ on ℂ × Z: is the axis regular? GX.cylinder_regular_iff |
| [1475](entries/1475-from-a-flat-singular-point-of-btz-or-gx.md) | pattern | From a flat singular point of btz or gx to a line of bbs: GX.FlatCones.hasType_zero_iff_hasLineType, hasType_iff_hasLineClass |
| [1476](entries/1476-simply-connected-spaces-beyond-mathlib-s.md) | pattern | Simply connected spaces beyond mathlib: spheres, balls without a leaf of codimension ≥ 3, unions, retracts; a proper local homeomorphism onto one is a homeomorphism (GX.Singular.LeafCodim) |
| [1477](entries/1477-to-extend-a-local-homeomorphism-or-a-cha.md) | pattern | To extend a local homeomorphism, or a chart, across a set of codimension ≥ 3: GX.exists_openPartialHomeomorph_of_leaf, GX.mem_support_of_leaf |
| [1478](entries/1478-a-product-n-e-of-a-singular-manifold-one.md) | pattern | A product N × E of a singular manifold: one structure, and Sing(N × E) = Sing(N) × E (GX.Leaf.ProdModel.sing_prod); a chart of N × E compatible with the products φ × id descends to N |
| [1479](entries/1479-linear-algebra-of-1-k-m-1-k-gx-leaf-fram.md) | pattern | Linear algebra of ℝ^{1,k+m} = ℝ^{1,k} × ℝᵐ: GX.Leaf.Frame, the normal form of a positive definite subspace (GX.Leaf.exists_frame), and two splittings of one subspace (GX.Leaf.exists_isometry_of_splittings) |
| [1480](entries/1480-rigidity-of-a-germ-along-a-sheet-lift-it.md) | pattern | Rigidity of a germ along a sheet: lift it to ]0,ε[ × ℝ × V, read it by one isometry g, then g P ⊂ P′ (GX.Leaf.exists_lift_germ, GX.Leaf.isom_smul_mem_of_germ) |
| [1481](entries/1481-a-slow-file-typeclass-inference-in-the-p.md) | pattern | A slow file: « typeclass inference » in the profile. State LocallyConnectedSpace (ℂ × P), P a subspace, once as a theorem and use it as a local instance |
| [1482](entries/1482-gx-minkq-hides-causal-flat-minkq-inside.md) | pattern | GX.minkQ hides Causal.Flat.minkQ inside namespace GX; and a lemma stated for L : Type, used with L : Type*, gives a timeout and not a universe error |
| [1483](entries/1483-the-matrix-in-sl-2-of-an-element-of-g-wi.md) | pattern | The matrix in SL(2,ℝ) of an element of G̃, with its sign: GX.Scatter.IsMat; the real angle is read on the trace |
| [1484](entries/1484-one-formula-for-the-turns-the-boosts-and.md) | pattern | One formula for the turns, the boosts and the null turns of axis u in ℝ^{1,2}: GX.Scatter.axial |
| [1485](entries/1485-a-chart-of-a-quotient-by-so-1-2-give-the.md) | pattern | A chart of a quotient by SO₀(1,2): give the normal form by a formula in the invariants, not by the element of the group |
| [1486](entries/1486-near-1-the-equation-x-1-in-so-1-2-is-the.md) | pattern | Near 1, the equation X = 1 in SO(1,2) is « the antisymmetric part of X is 0 »: GX.Scatter.eq_one_of_axisOf |
| [1487](entries/1487-causal-minkowski-2-l-causal-minkowski-2.md) | pattern | Causal.Minkowski 2 →L[ℝ] Causal.Minkowski 2: IsScalarTower and SMulCommClass are not found by instance search at this pin |
| [1488](entries/1488-to-change-a-structure-on-a-part-of-a-sur.md) | pattern | To change a structure on a part of a surface without a quotient: keep the space, and carry the new structure by a homeomorphism (GX.ScatterGlue.splice) |
| [1489](entries/1489-a-projective-map-of-two-circles-of-light.md) | pattern | A projective map of two circles of light is the restriction of an isomorphism of neighbourhoods: GX.ScatterGlue.exists_collarIso |
| [1490](entries/1490-the-map-of-the-two-circles-given-by-the.md) | pattern | The map of the two circles given by the light rays depends on the family: say which one |
| [1491](entries/1491-the-centraliser-of-a-turn-in-gx-gtilde-i.md) | pattern | The centraliser of a turn in GX.GTilde is the group of the turns: GX.ScatterGlue.eq_rot_of_commute |
| [1492](entries/1492-to-show-that-an-isometry-of-a-doubled-tr.md) | pattern | To show that an isometry of a doubled triangle is the identity: fold, which does not increase distances (GX.ScatterGlue.minkB_rfold_le, path_eq_seg) |
| [1493](entries/1493-an-isomorphism-of-hs-structures-keeps-th.md) | pattern | An isomorphism of HS-structures keeps the orientation, the past and the future |
| [1494](entries/1494-when-is-the-sheet-of-a-model-regular-gx.md) | pattern | When is the sheet of a model regular? GX.Leaf.SheetDev.regular_iff: iff the circle is that of all the directions; iff A = 1 and the developing map is injective on one turn |
| [1495](entries/1495-one-property-along-a-whole-particle-writ.md) | pattern | One property along a whole particle: write « has the model Δ » as a Prop-valued function and use GX.Leaf.eq_of_locally_const on a preconnected set |
| [1496](entries/1496-the-holonomy-of-a-loop-in-a-singular-hs.md) | pattern | The holonomy of a loop in a singular HS-surface, without developing map: GX.ScatterGlue.IsFrame, IsCarried, IsHol |
| [1497](entries/1497-to-compare-the-holonomies-of-two-surface.md) | pattern | To compare the holonomies of two surfaces made of the same pieces: a correspondence of frames, piece by piece, which agrees on the seams (GX.ScatterGlue.IsPair.exists_frame_isHol) |
| [1498](entries/1498-open-unitinterval-makes-a-token.md) | pattern | `open unitInterval` makes σ a token |
| [1499](entries/1499-two-past-vertices-of-a-triangle-of-hs-wi.md) | pattern | Two past vertices of a triangle of HS² with their angles: the whole triangle in the frame (v₂, e, n₀), and the third vertex without normalisation (GX.PairTable.IsPairTriangle.coordinates, vertex, table) |
| [1500](entries/1500-two-singular-g-x-structures-are-equal-if.md) | pattern | Two singular (G, X)-structures are equal if the same maps, which cover the space, are embeddings of the same structures for both: GX.SingularChartStructure.eq_of_isIsoEmbedding |
| [1501](entries/1501-gluing-the-faces-of-a-closed-set-gx-sect.md) | pattern | Gluing the faces of a closed set: GX.SectorData, and the image of a proper map (GX.secondCountableTopology_of_isProperMap) |
| [1502](entries/1502-for-a-family-of-wedges-prove-the-hypothe.md) | pattern | For a family of wedges prove the hypotheses once: GX.Leaf.sectorData_wedges; then each example is a proof that closed wedges are disjoint |
| [1503](entries/1503-an-isomorphism-given-by-composed-homeomo.md) | pattern | An isomorphism given by composed homeomorphisms and one given by composed OpenPartialHomeomorphs are equal as functions, not by rfl: GX.Leaf.isIso_of_eq_homeo |
| [1504](entries/1504-vertex-germ-rigidity-for-every-compact-e.md) | pattern | Vertex germ rigidity for every compact Σ, every κ: the chart changes of an isomorphism of germs at the vertices of two cones fix p₀, a parabolic holonomy included (GX.SphereOfCollision.Germ.base_eq) |
| [1505](entries/1505-to-follow-a-path-near-a-point-of-a-compa.md) | pattern | To follow a path near a point of a compact singular HS-surface, singular points included: GX.SphereOfCollision.exists_good |
| [1506](entries/1506-a-change-of-local-model-at-an-interactio.md) | pattern | A change of local model at an interaction keeps p₀ only if the surface is compact |
| [1507](entries/1507-a-curve-through-an-interaction-of-any-m.md) | pattern | A curve through an interaction of any M: pass to e(Σ) with GX.mem_futInSurf_iff |
| [1508](entries/1508-to-prove-that-two-surfaces-with-cone-poi.md) | pattern | To prove that two surfaces with cone points are isomorphic, cut both in the same way until no cone point is left (GX.ScatterPair.exists_cuts, IsSame.up) |
| [1509](entries/1509-a-canonical-ray-in-a-disc-with-cone-poin.md) | pattern | A canonical ray in a disc with cone points: the photon whose free horodisc is the smallest (GX.ScatterPair.exists_outward) |
| [1510](entries/1510-to-compute-a-holonomy-of-a-disc-with-con.md) | pattern | To compute a holonomy of a disc with cone points, cut at the first cone point and use GX.ScatterProduct.holonomy_eq_delta at the end; no fundamental group |
| [1511](entries/1511-in-gx-hs-2-a-point-of-b-has-first-coordi.md) | pattern | In GX.HS 2 a point of ℍ²_b has first coordinate ±1, so its space part is its point in the disc of Klein (GX.ScatterPair.fst_of_hyp); horodiscs are explicit (gaugeSq_eq) |
| [1512](entries/1512-the-lifted-holonomy-of-a-circle-seen-fro.md) | pattern | The lifted holonomy of a circle seen from its disc: split on « it has a fixed point », not on the type of the element of PSL(2, ℝ) |
| [1513](entries/1513-two-spaces-over-a-third-one-have-the-sam.md) | pattern | Two spaces over a third one have the same components if the maps are open, with the same image, and each fibre is in one component (GX.Leaf.components_equiv_of_open) |
| [1514](entries/1514-a-theorem-on-curves-proved-at-1-look-for.md) | pattern | A theorem on curves proved at κ = −1: look for (-1) in the lemmas it uses, not in its statement |
| [1515](entries/1515-a-causal-curve-of-through-its-singular-p.md) | pattern | A causal curve of Σ through its singular points is, in Lean, a curve with a radius (IsExtClosedCausalCurve, DEC-272 (c)), not a curve whose unit vectors are in causal relation |
| [1516](entries/1516-to-add-a-collision-to-a-spacetime-give-a.md) | pattern | To add a collision to a spacetime: give a place for it in the part which is not after it (GX.SurgeryAnyCollision.IsPlace), then exists_attached; the Cauchy surface is kept |
| [1517](entries/1517-a-time-function-of-e-near-the-vertex-for.md) | pattern | A time function of e(Σ) near the vertex, for every Σ: GX.SurgeryAnyCollision.IsModel, exists_model |
| [1518](entries/1518-the-initial-surface-stays-a-cauchy-surfa.md) | pattern | « The initial surface stays a Cauchy surface » after a surgery at p: only if the cone on the side of the surface is not changed |
| [1519](entries/1519-to-show-that-a-surface-is-crossed-in-one.md) | pattern | To show that a surface is crossed in one direction only: two sets, « not before » and « after », and the relation « the point does not move, or from the first set it goes into the second » (GX.SurgerySeveral.CrossStep, cross_of_loc) |
| [1520](entries/1520-to-show-that-a-causal-curve-which-misses.md) | pattern | To show that a causal curve which misses a surface made of two pieces goes on: a curve which never passes a Cauchy surface of the old spacetime has an end there (GX.SurgerySeveral.exists_end, exists_start), and a curve with an end goes on (extensible_of_end) |
| [1521](entries/1521-one-place-for-all-the-collisions-with-th.md) | pattern | One place for all the collisions with the same past disc: GX.SurgerySeveral.IsTransfer.exists_place |
