# Dossier 1. The general theory: singular (G,X)-manifolds, branched coverings, developing maps

Sources: `lean-gx/GX` (strict; `Topology`, `Structure`, `Singular`, `Spread`, `Branched`, `SingularII`, `Suspension`, `Hyperbolic`), `papers/gx/ledger/LEDGER.md`, `papers/gx/certificate/curation.toml` and
`RESTATED.md`, `registers/DECISIONS.md`. Two files of `lean-causal` are cited where they say more (`Causal/GXSingularGlue.lean`, `Causal/GXSingularDEC25.lean`).
Names are given without the prefix `GX.`, except `Causal.…`. State of the ledger: 162 statements, 149 in scope, 143 closed, 6 partial (corrected statements).
Sections 1 to 5 are raw: no particle, no Lorentzian word. The comparison with BBS and BTZ, which needs them, is Section 8 and the end of Section 6.

**Standing conventions of the region.**
* *Analytic structure* (G,X): X is locally connected and Hausdorff, G acts by homeomorphisms, and two elements of G which agree on a non-empty open set agree everywhere (*rigid*, `IsRigidAction`); *faithful* is added
  only where an element of G has to be unique (`IsAnalyticAction`). The paper also asks X connected: **never used**.
* *Base assumptions* for coverings: connected, Hausdorff, locally path-connected, first countable. Second countability is used once (Point 9, one direction).
* *Covering* means a surjective covering map (DEC-40). « Semi-locally simply connected » (SLSC): each point has a neighbourhood whose loops are null-homotopic in the space (DEC-41).

---

## 1. Structural points

### P1. Portly and skeletal sets (definition) — the notion of « almost everywhere »
**Statement.** A set U ⊂ M is *portly* if it is open, dense, and W ∩ U is connected for every open connected W ⊂ M. A set S is *skeletal* if its complement is portly; so S is closed with empty interior, and **it does not separate locally**.
**Lean.** `IsLocallyConnectedIn`, `IsPortly`, `IsSkeletal`, `isLocallyConnectedIn_iff_isConnected`, `IsSkeletal.isClosed`.
**The calculus which everything uses.** Finite intersections (`IsPortly.inter`, `isPortly_iInter`), open supersets (`IsPortly.mono`), unions of a non-empty family (`isPortly_iUnion`), transitivity (`IsPortly.trans`),
locality (`isPortly_iUnion_of_local`), inverse image by a local homeomorphism (`IsPortly.preimage_of_isLocalHomeomorph`), image by a continuous open surjection (`IsPortly.image_of_isOpenMap`); a connected space has connected portly sets
(`IsPortly.isPreconnected`). No separation axiom is needed.
**Needs** nothing. **On it rest** all the other points: « dense » gives the passage to the limit, « connected in small open sets » gives one element g ∈ G on both sides of S.

### P2. Singular (G,X)-manifold, and its maximal atlas (definition and theorem)
**Statement.** Let (G,X) be analytic. (1) An *almost everywhere atlas* on M is a (G,X)-atlas whose domains have a portly union (its *support*). (2) Each a.e. atlas is contained in exactly one maximal a.e. atlas, the largest element of the
a.e. atlases above it. (3) A chart which differs from the charts of a maximal atlas by elements of G, near each common point, belongs to it. A *singular (G,X)-manifold* is a space with a maximal a.e. atlas; `Reg(M)` is its support (portly) and `Sing(M)` the complement (skeletal).
**So the singular set is not a datum**: it is the set of points which no compatible chart reaches.
**Lean.** `IsAEAtlas`, `isAEAtlas_iff_exists_isPortly`, `isAEAtlas_iUnion`, `maximal_atlas`, `IsAEAtlas.isMaximalAEAtlas_maximalAEAtlas`, `IsMaximalAEAtlas.mem_of_compatible`, `SingularGXStructure`, `Reg`, `Sing`, `isPortly_reg`, `isSkeletal_sing`;
a (G,X)-manifold is the case Sing = ∅ (`isMaximalAEAtlas_maximalAtlas`). Two atlases with the same maximal one define the same structure (`SameAEStructure`, DEC-42).
**Needs** P1, rigidity, X Hausdorff. **On it rest** P3, P4, P5, P10.

### P3. Morphisms: regular locus, rigidity, pullback (definition and theorem)
**Statement.** An *a.e. morphism* f : M → N is a continuous map which, on some portly set contained in Reg(M) and sent into Reg(N), reads in charts as an element of G near each point.
1. (*Regular locus*) The largest open set on which f is such is Reg(M) ∩ f⁻¹(Reg(N)). If moreover f is a local homeomorphism, then f⁻¹(Reg N) = Reg M and f⁻¹(Sing N) = Sing M.
2. (*Rigidity*) If M is connected and N Hausdorff, two a.e. morphisms which agree on a non-empty open set are equal.
3. (*Pullback*) Let f : M → N be continuous, N with an a.e. atlas B, and f a local homeomorphism from a portly set of M into a portly set of Reg(N). Then there is one and only one maximal a.e. atlas f*B on M for which f is an a.e. morphism; and (g∘f)*B = f*g*B.
4. Composites are a.e. morphisms (sources locally connected), and singular (G,X)-manifolds form a category.

**Lean.** `IsAEMorphismOf`, `IsAEMorphism`, `regLocusOf`, `IsAEMorphismOf.regLocusOf_eq`, `IsAEMorphismOf.preimage_support_eq`, `IsAEMorphism.preimage_reg_sing`, `IsAEMorphismOf.eq_of_eqOn`, `IsAEMorphism.eq_of_eqOn`, `existsUnique_aePullback`, `aepullback`,
`aePullback`, `aePullback_comp`, `IsAEMorphismOf.comp`, `SingGXCat`; the notion is local: `isAEMorphismOf_tfae`.
**Needs** P1, P2. **On it rest** P4 (uniqueness), P5, P10, and the structure of each open set (`opensSingularGXStructure`) and of each branched covering.
**Warning on the notion.** An a.e. morphism may branch, and may send a regular point to a singular one: z ↦ class of z, from ℂ to the quotient of ℂ by a finite group of rotations. *Isometry* is the smaller notion « a.e. morphism and local homeomorphism ».

### P4. Singular models come from quotients (theorem)
**Statement.** (A) Let Γ act on a locally connected singular (G,X)-manifold M by a.e. morphisms, each point having a neighbourhood which meets only its translates by the elements fixing the point, and let Γ act freely on some portly set. Then Γ\M has one and only one
maximal a.e. atlas for which M → Γ\M is an a.e. morphism. If moreover points of different orbits have neighbourhoods U, V with γU ∩ V = ∅ for all γ, the quotient is Hausdorff.
(B) Let Z be a locally connected space, 𝔻_∞ = {(r,θ): r > 0, θ ∈ ℝ} ∪ {apex} with the neighbourhoods {r < ε} of the apex. Let D : {r>0} ⊂ 𝔻_∞ × Z → X be a local homeomorphism, α ≠ 0 and ρ ∈ G with D(r,θ+α,z) = ρ·D(r,θ,z). Then
M = ℤ\(𝔻_∞ × Z), for θ ↦ θ+α, is homeomorphic to ℂ × Z, has one and only one maximal a.e. atlas for which D is a developing map, and Sing(M) ⊂ {r=0}.
**Lean.** (A) `existsUnique_aeGXQuotient`, `aeGXQuotient`, `quotientSingularGXStructure`, `isAEMorphism_orbitMk`, `IsProperlyDiscontinuous.t2Space`; regular case `gxQuotient`; finite groups `finiteQuotient_of_t2`, `quotient_finite_model_analytical`.
(B) `quotientBase_of_holonomy`, `quotientBase`, `quotientBase_sing_subset`, `quotientBase_topology`, `cylHomeomorph`, `DInfty.isPortly_pos`, `devStructure`.
**Needs** P1 to P3. **On it rest** all the models of the course: one formula D and one ρ ∈ G give a singular line (Z = ℝ), for every X. Part (B) is stated for no particular X in Lean: it is the best entry to the three curvatures at once.

### P5. Manifolds modelled on a family of singular models (definition and theorem)
**Statement.** Let (X_α)_{α∈A} be singular (G,X)-manifolds, each with a non-empty S_α ⊂ Sing(X_α). A point x ∈ M *has type α* if an open neighbourhood of x is a.e. isomorphic to an open connected set of X_α, x being sent into S_α. M is an *X_A-manifold* if each singular point has a type. The family is
*analytic* if every a.e. isomorphism between connected open sets of X_α and X_β, whose source meets S_α, has α = β and is the restriction of an automorphism of X_α. Then
1. each singular point of an X_A-manifold has exactly one type (M locally connected; only « α = β » is used), and two charts at a point differ by an automorphism of the model (analytic family);
2. (*gluing*) charts σ_i of a space N, covering it, with values in locally connected singular (G,X)-manifolds F_i which may differ, whose changes are a.e. isomorphisms, define one and only one singular (G,X)-structure on N for which the σ_i are a.e. isomorphisms onto open sets.

**Lean.** (1) `IsAnalyticModelFamily`, `XAChart`, `HasXAType`, `IsXAManifold`, `existsUnique_hasXAType`, `hasType_unique`, `XAChart.exists_aut_eq`. (2) `Causal.isPortly_of_charts`, `Causal.exists_singularGXStructure_of_charts_family`, `Causal.singularGXStructure_ext_of_charts`
(any analytic (G,X); the structure there is the verbatim copy of `SingularGXStructure`, Section 8).
**Needs** P2, P3. **On it rests** every theorem of geometry: P2 alone allows a singular set as wild as Antoine's necklace.

### P6. Spreads and their completion (definition and theorem; Fox)
**Statement.** A *spread* is a continuous map p : X → Y such that the connected components of the inverse images of the open sets of Y generate the topology of X. An *end* of p at y ∈ Y is a choice of a component χ(U) of p⁻¹(U) for each open connected U ∋ y, increasing in U. The spread is *complete*
if each end is the end of a point. Let X be T₀, Y Hausdorff and locally connected, and X̂ the set of ends, with its natural topology.
1. X̂ → Y is a complete spread, and X → X̂ is an embedding whose image is dense and locally connected in X̂: a *weak completion*. It is the only one, up to a unique homeomorphism over Y and under X.
2. The image of X is open (hence portly) in X̂ if and only if X has a completion in the strong sense. It is, for instance, if p is a covering of a portly set of Y.
3. A commutative square between two spreads extends in exactly one way, continuously, to their completions; the extension is functorial, and determines the map.

**Lean.** `IsSpread`, `isSpread_iff`, `SpreadEnd`, `IsCompleteSpread`, `SpreadEnd.isFoxCompletion_base`, `IsFoxCompletion.existsUnique_homeomorph`, `exists_isSpreadCompletion_iff`, `SpreadEnd.isSpreadCompletion_base_of_subset_ordY`, `IsFoxCompletion.existsUnique_extend`,
`SpreadEnd.map_id`, `SpreadEnd.map_comp`, `SpreadEnd.map_injective`, `foxCompletionEndofunctor`, `SpreadEnd.locPathConnectedSpace`. **Needs** only point-set topology. **On it rest** P7, P8.

### P7. Branched coverings, and what makes one (definition and theorem)
**Statement.** Let p : X → Y. A point y is *ordinary* if it has an open neighbourhood U with p⁻¹(U) non-empty, each component of which is sent homeomorphically onto U. A *branched covering* is a complete surjective spread between connected spaces whose ordinary loci, in X and in Y, are portly; its *branching locus* is the set of the y which are not
ordinary. Let p be a spread, X connected, which induces a covering X₁ → Y₁ with X₁ ⊂ X and Y₁ ⊂ Y portly (base assumptions). The following are equivalent: p is a branched covering; p is complete; each path of Y whose lift exists on [0,1[ in X₁ has a lift on [0,1]; the same for homotopies parametrised by a locally connected space.
Consequences: a branched covering is open, sends each component of p⁻¹(U) onto U for U open connected, and its restriction to such a component is a branched covering; inverse images of portly sets are portly.
**Lean.** `ordY`, `ordX`, `IsBranchedCovering`, `branchingLocus`, `IsPossiblyBranchedOver`, `complete_path_carac`, `spread_connected_image`, `branched_covering_restriction`, `IsBranchedCovering.isPortly_preimage`, `subcovering_general`, `spread_partial_covering`.
**Needs** P1, P6. **On it rest** P8, P10.

### P8. The universal branched covering (theorem)
**Statement.** Let Y satisfy the base assumptions, S ⊂ Y skeletal, Y∖S SLSC, y₀ ∈ Y∖S. Let Ỹ^S be the completion of the universal covering of Y∖S, over Y. Then Ỹ^S → Y is a branched covering, possibly branched over S; each branched covering X → Y possibly branched over S (X with the base assumptions) receives a branched covering Ỹ^S → X over Y;
and a branched covering of this kind which maps to Ỹ^S over Y is isomorphic to it. **In words**: a point of Ỹ^S over a point of S is an end of the universal covering of Y∖S.
**Lean.** `MaxBranchedCover`, `maxBranched_isBranchedCovering`, `maxBranched_universal`, `maxBranched_unique`, `maxBranched_isMaximal`, `IsMaximalPossiblyBranched.nonempty_homeomorph`, `isBranchedCovering_of_isSpreadCompletion`.
**Needs** P6, P7. **On it rest** P9, P10. For (G,X) with X *locally unloopable* (locally path-connected, each point having small SLSC open neighbourhoods; all manifolds), M∖S is SLSC for every closed S ⊃ Sing(M): `IsLocallyUnloopable`, `analytical_structure_locally_unloopable`.

### P9. Galois theory (theorem)
**Statement.** With the hypotheses of P8, let Γ = Aut(Ỹ^S/Y).
1. Γ acts transitively on the fibres over Y∖S, and with dense orbits on each fibre.
2. If Y∖S is SLSC *in Y* (each y ∈ Y, **also y ∈ S**, has a connected open neighbourhood V such that each loop at y which stays in V∖S except at its ends is *almost trivial*: in the space of the loops at y which stay in Y∖S except at their ends, its connected component meets the loops contained in any given neighbourhood of y), then Γ is transitive on all the fibres, which are discrete, and Y = Γ\Ỹ^S.
   Conversely, if Y has a countable basis and Γ is transitive on the fibres, then Y∖S is SLSC in Y.
3. Under (2), each branched covering possibly branched over S is H\Ỹ^S for a subgroup H of Γ, and H is normal if and only if the covering is Galoisian.

**Lean.** `maxBranched_transitive`, `dense_orbits`, `galoisian_semilocal_cc`, `maxBranched_isGaloisian_cc`, `discreteTopology_fiber_maxBranched_of_isSLSCIn`, `galois_correspondence_cc`, `galois_cor_quotient`, `galois_cor_normal`, `galois_quotient`, `branched_covering_group_automorphisms`.
**Needs** P8, and paths (Section 2). **On it rests** the sentence « M is the quotient of its developed image by its holonomy » (`tamely_singular_manifold_admits`), true when M̃ → M is Galoisian. *If a chapter must be shortened, it is this one*: for a singular set modelled on lines, (2) is a cone argument.

### P10. The developing map of a singular manifold; tame is local (theorem)
**Statement.** Let (G,X) be analytic and faithful, X locally unloopable, M a connected singular (G,X)-manifold (base assumptions), and M̃ the universal covering of M possibly branched over Sing(M). Each branched covering of M has one singular (G,X)-structure for which the projection is an a.e. morphism, and its automorphisms are a.e. morphisms. A *developing
map* of M is an a.e. morphism M̃ → X; M is *tame* if there is one.
1. Two a.e. morphisms from a connected M into X differ by one g ∈ G. So a developing map D has a unique holonomy ρ : Aut(M̃/M) → G, D∘γ = ρ(γ)D, and the pair (D,ρ) is unique up to (gD, gρg⁻¹).
2. M is tame if and only if *some* branched covering of M, branched anywhere, has an a.e. morphism into X.
3. M is tame if and only if each point has a tame open neighbourhood. In particular, if the models X_α are connected and are themselves X_A-manifolds, all X_A-manifolds are tame if and only if all the X_α are.
4. If M → N is an a.e. morphism and N is tame, then M is tame.

**Lean.** Classical: `developing_theorem`, `developing_unique`, `developing_descends`. Structure: `singular_manifold_branched_covering`, `singular_manifold_skeletal_subset`. (1) `aeMorphism_model_unique`, `existsUnique_holonomy`, `existsUnique_holonomyOf`, `developing_pair_unique`.
(2) `singular_developing_theorem`. (3) `isTame_iff_isLocallyTame`, `forall_isTame_iff` (`forall_isTame_iff_printed` if the charts of the models cover M). (4) `isTame_of_isAEMorphism`. Definitions `IsDevelopingMapOf`, `IsTame`, `isTame_iff`.
**Needs** P3, P5, P8. **On it rests** every uniformization. A point of Sing(M̃) is sent to a fixed point of the holonomy of its stabiliser (`IsHolonomyOf.mem_fixedPoints`): this is why the axis of a rotation is where it is.

---

## 2. Tools, and the shortest proof of each structural point

**T1 (paths in portly sets).** X connected, locally path-connected, first countable, U portly, a ∈ U, b ∈ X: there is a path from a to b which is in U before time 1. `path_covering`; in an open connected set: `exists_path_of_isPortly_of_isOpen`. *Idea*: infinite concatenation, in a decreasing basis of connected neighbourhoods of b (`Path.exists_infConcat`).
**T2 (local test of connectedness).** A dense subset S of a connected W is connected if each point of W has an open neighbourhood N with N∩S connected. `isPreconnected_of_local`. It proves that a set is portly from its models.
**T3 (one g on a connected set).** If F is, near each point of a connected set in the domain of a chart e, a translate g·e, then one g serves everywhere. `exists_smul_eq_on_of_isPreconnected`.
**T4 (fibres of a spread).** Each fibre is an embedded subspace of the projective limit of the sets of components of p⁻¹(U), U ∋ b; so it is totally disconnected. `isEmbedding_fiberMap`, `isTotallyDisconnected_fiber`; p is complete iff these maps are onto for every b (`isCompleteSpread_iff_forall_surjective_fiberMap`).
**T5 (ends are almost homotopic paths).** Two paths of Y∖S with the same origin and the same end y ∈ Y (in Y∖S before time 1) have lifts to Ỹ^S with the same end iff they are almost homotopic; so Ỹ^S is the space of these paths up to almost homotopy. `almost_homotopic_carac2_cc`, `ramified_covering_path`, `maxBranched_existsUnique_lift`.
**T6.** Two maps over Y between branched coverings which agree at one ordinary point are equal: `eq_of_comp_eq_of_mem_portly`. Restriction to a portly set does not change the group of automorphisms: `deckRestrictEquiv`.
**T7.** A composite of branched coverings p then q is one iff the closure of q(branching locus of p) is skeletal, if q has finite fibres or the remaining base is SLSC: `branched_covering_composition`.

**Proof of P2.** *Idea: a transition map is seen on a dense connected set.* Let B be the union of the a.e. atlases above A. Take e, e′ ∈ B and a component C of the intersection of their domains. Two atlases above A have a common thinner one, A, whose support U is portly. So C ∩ U is connected and dense in C. Near each point of C ∩ U, e′ is a translate of e, through a chart
of A. By T3, one g serves on C ∩ U; by continuity (X Hausdorff), on C. So B is an atlas, and it is the largest. (3): the same argument says that A ∪ {φ} is an atlas.

**Proof of P3.** (2) Let U be portly and regular for both maps. The interior of {f₁=f₂} in U is closed in U: at a limit point y, f₁(y)=f₂(y) as N is Hausdorff, and in one chart of N the two maps are g₁e and g₂e; they agree on an open set, so g₁ and g₂ agree on X. As U is connected and dense, f₁=f₂. (1) Near x ∈ Reg M ∩ f⁻¹(Reg N), take a connected chart domain W sent into a chart; by P1 and T3
one g serves on W ∩ U, hence on W. (3) *Existence*: the maps c∘f, for c a chart of N, restricted to open sets of the portly set where f is injective. *Uniqueness*: two maximal atlases are compatible on the intersection of their supports, which is portly, and each absorbs the other (P2 (3)).

**Proof of P4.** (A) The projection π is open. On the portly set where Γ acts freely and M is regular, it is a local homeomorphism, and two sections differ by an element of Γ, which reads as an element of G. So the charts of the quotient in which π reads in G are compatible, and cover the image of a portly set, which is portly (P1). Uniqueness as in P3 (3).
(B) The structure of 𝔻_∞ × Z is the pullback by D (P3 (3)); {r>0} is portly because small punctured sectors {0<r<ε} × V are connected (**this is where the topology of the apex is used**); the relation D(θ+α)=ρD says that the translation is an a.e. morphism. Apply (A).

**Proof of P5.** (1) Restrict two charts at x to a connected W: φ₂∘φ₁⁻¹ is an a.e. isomorphism between connected open sets, and its source meets S_α at φ₁(x). (2) The points sent by some σ_i into Reg(F_i) form a portly set by T2; the charts c∘σ_i, c a chart of F_i, form an a.e. atlas; take the maximal one. Uniqueness: P2 (3).

**Proof of P6.** *Idea: the completion is a set of choices, so maps on it are free.* The sets {χ : χ(U) = C} are a basis. X → X̂ is injective since X is T₀ and p a spread. An end of X̂ → Y at y gives, by intersecting with X, an end of p at y, which is the point required. *Uniqueness and extension at once*: for a square (f,g), a component of p₁⁻¹(f⁻¹(U)) is sent by g into one component of p₂⁻¹(U); so g acts on
ends, and it is the only continuous extension since X is dense. For (f,g) = (id, id), two completions are homeomorphic in one way.

**Proof of P7.** Complete ⟹ path property: the component of p⁻¹(U) which contains the end of the lift, for U ∋ γ(1), is an end of p; it has a point, which is the limit (`exists_extend_of_isCompleteSpread`). Path property ⟹ complete: let χ be an end at y. In X̂, locally path-connected, T1 gives a path to χ which is in X₁ before time 1. Its projection has a lift in X on [0,1],
whose end is χ. The ordinary loci contain X₁ and Y₁ (`spread_partial_covering`), so they are portly. Onto: a path to y by T1, and its lift.

**Proof of P8.** Ỹ^S is a branched covering by P7, as homotopy lifting holds in the universal covering and ends are realised. Let X → Y be another one. Over Y∖S it is a connected covering, so the universal covering of Y∖S maps to it; the map extends to the completions by P6 (3), since X is the completion of its part over Y∖S (`completion_covering`).

**Proof of P9.** *Idea: discrete fibres and dense orbits give transitivity.* Dense orbits: Γ is transitive over Y∖S, so it is transitive on the components of p⁻¹(U), U open connected; these components give the topology. If Y∖S is SLSC in Y at y, two points of the fibre in the same small component are the ends of lifts which differ by an almost trivial loop, so they are equal
(T5): the fibre is discrete, and an orbit which is dense in it is the fibre. Conversely, with a countable basis, Γ is countable; the fibre is then countable, and a closed subspace of a countable product of discrete sets; by Baire it has an isolated point, hence it is discrete. (3): H is the group of the universal map Ỹ^S → X; its orbits are dense in discrete fibres.

**Proof of P10.** (1) On the intersection of the regular loci, connected, two morphisms differ by one g: compare them near one point, and use rigidity. (2) Let p : N → M have a developing map D, with branching locus S. Let M̂ be the universal covering possibly branched over S ∪ Sing(M); it dominates N by Φ and M̃ by Ψ. On M̂ off the singular part, connected, D∘Φ and F∘Ψ, where F is the
classical developing map of the simply connected part of M̃ over Reg(M), differ by one g. So D∘Φ is constant on the fibres of Ψ over a dense set, hence on all since Ψ is open, and it descends to M̃. (3) The classical F is defined on the dense part of M̃. Near a point over a tame V, F is gD_V by (2), so it extends by continuity; the extensions agree on a dense set, and glue.
(4) Lift f to the coverings and compose with D_N; then (2). The lift goes from the universal covering branched also over the regular points sent into Sing(N).

---

## 3. Examples and counter-examples (raw)

| example | what it shows | Lean |
|---|---|---|
| Two triangles with a common vertex; the vertex | P1: « codimension 2 » is not enough, the set must not separate locally | `bowtie_counterexample`; positive: `isSkeletal_skeletonSpace` |
| No non-empty set is skeletal in ℝ; in a manifold of dimension ≥ 2, every closed totally disconnected set is | P1: the notion is about separation, not size | `eq_empty_of_isSkeletal_real`, `isSkeletal_of_isTotallyDisconnected` |
| Two a.e. atlases on ℝ with the identity as morphism | P3: uniqueness is for the maximal atlas | `aePullback_counterexample_nonmaximal` |
| ℝ ⊔ ℝ, one copy translated | P3: M connected in the rigidity | `analytic_counterexample_disconnected` |
| ℤ/2 on ℝ ⊔ ℝ by x ↦ 2x, x ↦ x/2, for the translations of ℝ | P4: Γ must act by morphisms, « free and properly discontinuous » does not suffice | `gxQuotient_counterexample` |
| **The cone of angle α**: D(r,θ,z) = (re^{iαθ}, z), θ ↦ θ+1. Regular iff α = 2π; if not the whole axis is singular. Metric: the flat cone | the cheap family, to be given just after P2 and tried on every notion | `conical`, `conical_metric`, `conicalDev` |
| The same with α = 4π | P4: **trivial holonomy, and singular** | `conical_holonomy_eq_one_iff` with `conical` |
| D(r,θ) = re^{iθ}, α = 2π | P4: {r=0} may be regular; only Sing(M) ⊂ {r=0} | `quotientBase_counterexample` |
| ℂ × Z by the rotations of order p = the cone of angle 2π/p; the same on spheres and hyperbolic spaces of each dimension | P4 for a finite group: an a.e. morphism sends regular points to singular ones | `conical_quotient_rotations`, `quotient_rotations_sphere`, `quotient_rotations_hyperbolic` |
| The suspension of ℝ with the quotient topology | why the apex of 𝔻_∞ has the neighbourhoods {r<ε}: otherwise no countable basis there | `SuspQ.not_firstCountableTopology_real`, `Susp.eq_quotTop_of_compactSpace` |
| exp : ℝ → ℝ | P6: a spread, an embedding, not complete (the end at 0 has no point); over the point 1, the fibre does not see it | `fiberMap_exp_bijective_not_complete` |
| ℂ∖{1/(n+1)} → ℂ | P6: no completion in the strong sense, 0 being a limit of holes | `not_exists_isSpreadCompletion_foxSeq` |
| ℂ∖{0} and ℂ∖{1}, both completed to ℂ | P6: the completion is faithful and not full | `not_full_foxCompletionFunctor` |
| A comb over ℝ | T4: the fibre is embedded in the limit, not open in it | `not_isOpenMap_fiberMap_comb` |
| The line in the plane; the projection ℝ² → ℝ and a line | P7: Y₁ open, X₁ open and dense are needed | `cex_openess`, `cex_portlyness_fst`, `cex_portlyness_paper` |
| Two branched coverings whose composite is not one: branch 𝔻_∞ over the apex and one point in each sheet, with a dense projection to the disc | T7: the closure must be skeletal | `cex_branched_covering_composition` |
| The sphere and a point v | P8: nothing branches over v, which a loop goes around trivially: « possibly branched » | `sphere2_maxBranched_trivial` |
| {1/n} ∪ {0} ⊂ ℂ: the fibre over 0 is ℤ^ℕ, not locally compact | P9: without SLSC in Y, Γ is not transitive; « discrete fibres » is a theorem with a hypothesis | `fiber_above_homeomorphic`; a Cantor fibre: `absolute_galois_corrected` |
| The sine curve with its limit segment in ℝ³: each loop based at a point of it is almost trivial, some are not null-homotopic there | T5: why « almost » | `carthesian_S₂_almostTrivial`, `carthesian_S₂_not_trivial` |
| Antoine's necklace in S³ | P9: a closed, totally disconnected S such that S³∖S is not SLSC in S³ | `antoineNecklace_wild_not_isSLSCInCC` |
| Harmonic archipelago; Griffiths' double cone (compact) | SLSC in itself does not give SLSC | `harmonicArchipelago_counterexample`, `griffiths_counterexample` |
| **The sphere with one stereographic chart**, for the plane. Sing = {N}, the universal covering is the sphere, and the chart has no limit at N | P10: **wild**, with no topology at all in cause. In Lean: no continuous extension; « not tame » follows by P10 (1), by hand | `eucl_sphere`, `eucl_sphere_isomPlus` |
| **A cusp**: X the closed disc, G the isometries of the hyperbolic plane, M a complete hyperbolic surface with finitely many cusps, one point added in each. Tame, D injective, the image of a small neighbourhood is a horodisc with its centre, which is not open | P10: one makes a manifold tame by adding an ideal boundary to X; and a tame D is not open | `take_closed_unit_disc`, `take_closed_unit_disc_metric` |
| ℂ with the structure pulled back by z + 1/z, G trivial: Sing = {0,1,−1} | P5: at ±1 the flip z ↦ 1/z is a local isomorphism which extends to no automorphism, so {Sing} is not an analytic model, {0} is | `joukowskiStructure`, `sing_joukowskiStructure`, `exists_suspensionCexFacts` |
| A solid torus with its boundary collapsed to a point | the converse of P10 (3) for *virtually* tame (below) is false | `ThinCex.local_virt_tame_counterexample`, `not_localVirtTameStatement` |

Good positive cases for P9 (each has SLSC in Y): finite sets in manifolds (`following_situations_finite_euclidean`), closed locally polygonal sets in dimension ≥ 2 (`following_situations_tame`), skeleta of codimension 2 (`following_situations_simplicial`). One idea: contract on the point, the set being a cone near it (`isSLSCAt_of_radial_contraction`).

---

## 4. The story

**The question.** A space has a geometry outside a thin set, and no chart reaches this set: what does the geometry still determine there? Does the classical picture, « a manifold is a quotient of its developed image », survive?

**What surprises.**
1. *The singular set is not a datum.* One gives an atlas on a large open set; what resists is the singular set.
2. *One has to choose points, and topology does it alone.* The points above S in the universal covering are ends: consistent choices of components. No metric completion, no geometry.
3. *The developing map exists iff it exists near each point* (P10 (3)), although it is a global object. So one only looks at the models.
4. *Wild is not about topology.* On the sphere with a point, all is simply connected, and there is no developing map. The cusp says what to do: add points to X (the ideal boundary), or change the topology of M̃.

**What a naive reader believes wrongly.**
* The holonomy detects the singularity. No: angle 4π.
* A singular manifold is a manifold with a closed set removed. No: an open disc of ℂ minus a segment is not enough, one must not be able to go to two sides of S; and a removed point may be regular.
* Each automorphism of the regular part is allowed in a quotient; no: it must read in G.
* The universal branched covering branches over all S (no: sphere), and M is always its quotient by the group (no: the fibre ℤ^ℕ).
* A developing map is open, or a local homeomorphism at the singular points (no: cusp); a branched covering is locally z ↦ z^k (no: 𝔻_∞ → 𝔻 is not locally finite).
* An a.e. morphism respects the singular set (no: ℂ → ℂ/rotations).

---

## 5. Generality: what the course can state

* P2, P3: no hypothesis on M (not locally connected, not Hausdorff) for the maximal atlas and the pullback; second countability never used. X need not be connected, nor G faithful.
* P4 (A): free on *some* portly set, not assumed invariant; the quotient structure exists even if the quotient is not Hausdorff. (B): every analytic (G,X), every Z, every α ≠ 0, every ρ ∈ G (the paper: affine structures on ℝⁿ).
* A general **change of model**: for an equivariant continuous map π : Y → X between G-spaces and a (G,X)-manifold M, the pieces π⁻¹(φ(O)) glue into a (G,Y)-manifold over M, Hausdorff if M and Y are, functorial in M: `GXGlue.hasGroupoid`, `GXGlue.t2Space`, `GXGlue.isGXMorphism_map`, `GXGlue.proj`
  (in `GX/BBS/KappaSuspension.lean`, but proved for any G, X, Y with an analytic action on X). With Y = ℝⁿ⁺¹∖{0} → X = Sⁿ it is the cone over a manifold: **this one raw construction gives the suspensions of a link for all curvatures**, and belongs to this part.
  With the apex, and for a group which preserves the radius: `ConicStructure.celestialStructure`, `ConicStructure.mk_mem_reg_iff` (a ray is regular iff its direction is), `ConicStructure.apex_mem_reg_model` (the apex is regular if the link is the model sphere).
* P5 (2): the pieces may be modelled on different manifolds F_i; neither Hausdorff nor connected is asked of the glued space.
* P7: first countability of X is not used; the composition theorem T7 is an equivalence under its alternative.
* P9 (2) ⟹: no countability (the paper asks it). Normality ⟺ Galoisian for each H which gives X.
* P10 (1): for every branched covering, not only quasi-Galoisian ones. (2): branched anywhere, not only over Sing(M). (4): the paper's lift may not exist; the theorem holds.

---

## 6. What is missing, by hand, or wrong in the paper

**Wrong as printed, with a Lean refutation** (corrected above):
1. Every spread has a completion, and the completion functor is fully faithful (l.915): `not_exists_isSpreadCompletion_foxSeq`, `not_full_foxCompletionEndofunctor`.
2. « Injective and open » into the limit, and « homeomorphism iff complete » at one point (l.924): `not_isOpenMap_fiberMap_comb`, `fiberMap_exp_bijective_not_complete`.
3. Composition of branched coverings, with the image instead of its closure, and « a composite of coverings is a covering » (l.1091): `not_isSkeletal_of_isBranchedCovering_comp`; the counter-example l.1181 itself needs the apex in S: `cexS_not_isSkeletal`.
4. SLSC in itself ⟺ SLSC (l.1455): only ⟸ holds.
5. The quotient of a (G,X)-manifold without « by (G,X)-morphisms » (l.639); the union of an empty family of atlases (l.412); rigidity without « connected » (l.491); uniqueness of the pullback without « maximal » (l.541); skeleta without local strong connectivity (l.367).
6. Sing(M) = {r=0} (l.667); the printed metric has cone angle √α (l.347); a disconnected ordinary locus is no obstruction to being a covering (l.843: `abs_ordX_not_isPreconnected_covering`).
7. The Galois correspondence omits that Y∖S is SLSC (l.1550); SLSC in Y does not imply it (`harmonicArchipelago_compl_empty`).
8. `theo:local_virt_tame` (l.1974): a family of virtually tame models can have an X_A-manifold which is not (`not_localVirtTameStatement`). True if the charts at singular points descend from the universal coverings of the models: `isVirtuallyTame_of_descending`, `local_virt_tame_descending`. Its lemma `lem:spread_top` is false as printed (`not_spreadTopPrinted`), and corrected (`spread_top_of_local`).

**Virtually tame.** A *tamifying topology* on M̃ is a finer topology, first countable and locally path-connected, with the same quotient M, for which the group acts continuously, the regular part is portly, and the developing map has a continuous extension: `IsTamifyingTopology`, `IsVirtuallyTame`, `isTame_iff_isTamifyingTopology_natural`, `IsTamifyingTopology.induced_reg_eq` (it changes nothing over Reg(M)).
If the extended map is injective and the covering Galoisian, it gives back M as the quotient of the developed image: `quotient_virtually_tame_galoisian`. This is the published way to treat a wild singular point without changing X. It is a *tool for one family of models*; I would not make it structural in the general part. It may be stated in the chapter on that family, with its definition and the descending-chart theorem.

**Weak morphisms.** There is **nothing in Lean**, and nothing in the published paper: def. l.2567 and its consequences are after `\end{document}` (13 rows, bucket T). A weak morphism is a map, perhaps discontinuous, which is an a.e. morphism on a portly set and whose values elsewhere are cluster values. Two remarks by hand: the definition prints N → X for a map between M and N; and the « maximal domain
Tame(f) » is taken to be the set of continuity points, whose openness is not proved there. Tamifying topologies replaced this idea. Do not use it.

**Only by hand, or not at all:**
* **No theorem compares the two Lean notions of singular structure used by gx/btz and by bbs** (Section 8). This is the one gap the course meets at once.
* `IsAnalyticModelFamily` is proved for flat models only (`isAnalyticModelFamily_btzFam`, `isAnalyticModelFamily_eFam`; false with the angle 2π in the family, `not_isAnalyticModelFamily_two_pi`). For the other curvatures, bbs proves germ rigidity directly, not in this vocabulary (`GammaLinkCircle.DevData.vertex_germ_rigidity_all`).
* That X is locally unloopable is proved for normed spaces (`isLocallyUnloopable_of_normedSpace`) and the closed disc (`isLocallyUnloopable_closedDisc`), not for `kModel κ 2` (by hand: a manifold). Local connectedness of `kModel κ 2` is in Lean for κ = −1 only (`locPathConnectedSpace_kModel_neg_one`).
* The geometric suspension with a group which does *not* preserve the radius (a boost contracts a ray) is impossible in the form `ConicStructure` (`isEmpty_conicStructure_nullIsom0_stabilizer`); bbs bypasses it by lifts, and `GXGlue` needs no radius.
* Quotient of a singular manifold as an X_A-manifold: that the models of Γ\M are quotients of the models by stabilisers is not stated anywhere.
* `cex:start_singular_manifold_homeomorphic` (a suspension of a spherical surface with generic angles is an analytic model for its centre only) is partial; the general form is proved from named inputs.

---

## 7. Order of sections, and pictures

**Chapter A. Singular (G,X)-manifolds** (20 pages at most; P1 to P5)
A.1 Sets which do not separate (P1, T1, T2; bow-tie). A.2 Almost everywhere atlases, the maximal one (P2); **the cone of angle α at once**, and the sphere with one chart. A.3 Morphisms: one small open set determines all (P3); ℂ → ℂ/rotations. A.4 Quotients, and the cylinder 𝔻_∞ × Z (P4): a model is a pair (D,ρ); angle 4π.
A.5 A family of models, types, gluing (P5); change of model and cones over a link (`GXGlue`).
*Spine*: a geometry off a thin set; the thin set is what resists; an isomorphism is known on a small open set; a model is one formula and one element of the group; the manifolds of the course are glued from models.

**Chapter B. Coverings which branch** (P6 to P9)
B.1 Spreads; an end is a choice of components (P6). B.2 Branched coverings; completeness is a property of paths (P7). B.3 The universal one (P8); 𝔻_∞ over the disc, the sphere. B.4 (may be cut, or read later) The fibre over a singular point, and Galois (P9); ℤ^ℕ.

**Chapter C. Developing a singular manifold** (P10)
C.1 The classical theorem, and the structure of a branched covering. C.2 The theorem; holonomy; singular points go to fixed points. C.3 Tame is local; the models decide. C.4 Wild: the sphere, then the cusp, where one adds points to X. C.5 M as a quotient of its image (needs P9).

What the geometry of Parts II and III uses, as the Lean shows: bbs uses P5 in its own form, `GXGlue`, suspensions, gluing and quotients, and P7 in four files only; btz uses P3 (pullback), P4, P8 and the tamifying topologies. So Chapter A is indispensable, B.1 to B.3 and C serve the uniformization and the remarks on covers, B.4 serves C.5.
**Overlap with the first course**: Definition `def:gx` and Corollary `cor:gx` (Chapter 10) need no singular point; `def:singular` (Chapter 12) is P5 for the flat models; `def:branched` (Chapter 13) is a branched morphism. The new course should state P5 once and say « this is Definition 12.1 when the models are flat ».

**Pictures worth drawing.** (1) A set which separates locally and one which does not: bow-tie, a segment, a Cantor set. (2) A component C of an overlap crossed by S, with one g on both sides. (3) 𝔻_∞ as a spiral staircase over the disc, the apex in all the floors; the neighbourhood {r<ε}. (4) The cone of angle α by its sector, D and ρ; the same picture with 4π.
(5) An end: nested discs around y and the chosen components above. (6) The holes 1/n near 0, and a path which goes around them, for ℤ^ℕ. (7) M̂ over N and over M̃ for P10 (2). (8) The cusp: strip, horodisc, ideal point; beside it, the sphere with the plane chart. (9) For A.5, a link and the cone over it.

---

## 8. Which definition for flat, AdS and dS lines at once (this section is not raw)

### The definitions of the library
| name | data | singular set | used by |
|---|---|---|---|
| D1. `SingularGXStructure G X M` | one maximal a.e. atlas | **determined** (the complement of the support); skeletal | gx, btz |
| D1′. `Causal.SingularGXStructure G X M` | the same, copied in lean-causal | the same | the first course |
| D2. `SingularChartStructure G X M` (and `SingularHSStructure`, its case of HS-surfaces; `SingularKStructure κ M`, its case `(kGroup κ 2, kModel κ 2)`) | a set `sing` **and** an atlas whose domains cover exactly its complement | **declared**; closed, otherwise free: it may contain removable points, have an interior, or separate; the atlas is not maximal | bbs, lean-gx/Lorentz |
| D3. `IsXAManifold`; `BTZType.IsEManifold M A` | D1, and each singular point has a type in A | determined | btz § 2 |
| D4. `IsSingularKSpacetime κ M A` (variants `…Centred`, `…Literal`) | D2 on a 3-manifold, each declared singular point having a neighbourhood isomorphic to an open set of a cone e(Σ) | declared | bbs § 3 to 6 |
| D5. `ChartedSpace E0Y M` with `HasGroupoid M e0Groupoid`, E0Y = flat space ⊔ the model 𝔼₀ | an atlas with values in the disjoint union of the models | determined by the charts | btz, strict files on 𝔼₀ |
| D6. `Causal.GXSingular` (abstracted atlas) | lists of charts with three kinds of transition | not defined | superseded by D1′ (DEC-25) |

**Morphisms.** D1: a.e. morphisms, which may branch. D2: `SingularChartStructure.IsIso` (a homeomorphism between open sets which **matches the declared sets** and reads in G near each regular point), and `SingularChartStructure.IsMorphism` (F⁻¹(sing′) = sing), which may branch along `sing`. D5: `E0Spear.IsE0Mor`, local isomorphisms. D1′: `Causal.SingularRigid.IsMorOn`, near each point an a.e. isomorphism chart.

### What is proved between them
* D1 ⟷ D1′: `EGeZeroBridge.strEquiv`, a bijection for every (G,X) and every M, both round trips being definitional; morphisms, regular loci and atlases agree.
* D3 ⟷ the types of D1: `BTZType.embedsIn_iff_hasXAType`; D3 for A = [0,∞[ ⟷ the class of the first course: `EGeZeroBridge.isEManifold_nonneg_iff`, `EGeZeroBridge.isEManifold_iff`.
* D5 ⟷ D3 for A = {0}: `E0Class.e0ChartedSpace`, `E0Class.IsSame.sing_eq`, `E0Class.e0SingularGXStructure_e0ChartedSpace`, `E0Class.exists_maximalAtlas_e0ChartedSpace`; morphisms `E0Class.isE0Mor_iff`: an 𝔼₀-morphism is an a.e. morphism which is a local homeomorphism.
* Variants of D4: `IsSingularKSpacetimeCentred.isSingularKSpacetime`, `IsSingularKSpacetimeLiteral.isSingularKSpacetime`; on a line the centred and the open readings agree, `SingularChartStructure.isSingLinePoint_iff_open`.
* **D1 ⟷ D2: no theorem.** No strict file of lean-gx contains both notions (only `ClassisingPrinted` and `HSDegree` use D2 with portly sets, for branched coverings). Also no theorem identifies the flat models of D3 (`MassModel α`, `BTZE0`) with the cones e(𝔢(L)) of D4 at κ = 0. So a statement of btz and one of bbs on « a flat singular line » are not formally about the same object.

### What the comparison should say (by hand; short; to be put in Lean before the course cites both libraries)
Let (G,X) be rigid, X locally connected and Hausdorff.
1. *From D2 to D1.* If M∖sing is portly, the atlas of (sing, 𝒜) is an a.e. atlas (`isGXAtlas_of_symm_trans_mem`); let it generate its maximal atlas. Then Sing ⊂ sing, and a point x of sing is outside Sing iff it is *removable*: there is a homeomorphism from a neighbourhood of x to an open set of X which is compatible with 𝒜 (P2 (3)).
2. *From D1 to D2.* (Sing(M), maximal atlas) is a D2 structure (`IsGXAtlas.symm_trans_mem`). D1 → D2 → D1 is the identity; D2 → D1 → D2 forgets the marks on the removable points and completes the atlas. So **D1 is D2 without removable marks, up to compatible charts**.
3. *Morphisms.* An `IsIso` of D2 is an a.e. isomorphism of D1 (`IsRegularOn.of_exists`); the converse holds iff the map respects the marks, in particular if there are no removable marks, by P3 (1).
4. *Hypothesis of (1) for D4.* Density and « small connected regular parts » give portly by T2. In Lean: every point read on a line, each κ, `SingularChartStructure.IsSingLinePointVia.exists_isConnected_reg_subset`; collisions included, κ = −1 and particles only, `InteractionExists.exists_connected_reg`, `InteractionExists.dense_reg`. In general (any link Σ with a discrete 𝒮, any κ): by hand, as Σ∖𝒮 is connected and dense.

Two differences which are not cosmetic. (a) *Marks.* `isSingularKSpacetimeCentred_hs2` is the regular cone e(HS²) with its vertex declared singular. With D4 a regular point can be an « interaction », and isometries must respect it. bbs therefore has the separate notion `SingularChartStructure.IsRegularInFact`, and the test
`SingularChartStructure.IsSingLinePointVia.no_regular_extension` (holonomy ≠ 1 ⟹ not removable; the converse fails at the angle 4π). (b) *Quotients.* `SingularChartStructure.IsQuotientAction` asks freeness on the whole declared regular part, so a fixed point must be marked first; the quotient theorem of D1 asks it on a portly set, and finds the new singular points itself.

### Recommendation
1. **Define a singular manifold by D1** (maximal atlas on the complement of a skeletal set): the singular set is then a theorem, morphisms are rigid, and pullback, branched coverings and developing maps apply. It is the paper's definition, ruled by DEC-25, and the one the first course rests on.
2. **Use D2 as a presentation, never as the definition**: « a singular (G,X)-manifold is given by a skeletal set S and an atlas of M∖S; the points of S which a compatible chart reaches are regular ». It is the convenient form to glue (`SingularChartStructure.glue`, `SingularChartStructure.t2Space_glue_iff`; families: `SingularChartStructure.familyGlue`), to restrict (`SingularChartStructure.restrictOpens`) and to take quotients (`SingularChartStructure.quotient`).
3. **Take the three curvatures by one (G_κ, X_κ)**, κ ∈ ℝ: X_κ = {(x₀,w) ∈ ℝ × ℝ^{1,2} : x₀² + κQ(w) = 1}, flat at κ = 0, AdS at κ < 0, dS at κ > 0 (`kModel`, `kGroup`). The action is analytic for every κ (`isAnalyticAction_kGroup_kModel`), so this whole part applies with no new proof. At κ = 0 the Lean model has two sheets x₀ = ±1: take one.
   The stabiliser of the base point is SO₀(1,2) for all κ (`kLorentz`): the link of a point, and the list of singular lines, do not depend on κ. This is the reason to define lines by their link.
4. **Then the spacetimes of the course are P5 for the family 𝓜_κ** of the models e(𝔢(L)), one for each link L of a line (and e(Σ) when collisions are allowed), κ fixed. « Spacetime with singular lines » = D1 + each singular point has a chart in 𝓜_κ. With κ = 0 and time-like or BTZ links it is Definition `def:singular` of the first course. This is D4 without removable marks.
   Two warnings on P5 for this family (by hand). *Two names*: a line read from the other side has the antipodal link (`GammaLinkCircle.DevData.linkType_eq_or_antipode_of_vertex_all`), so « exactly one type » is up to this. *Not analytic*: for κ ≠ 0, e(𝔢(L)) stops at the conjugate points, and the translations along
   the line are only partial isomorphisms (`GammaLinkCircle.DevData.isIso_trPH`); they extend to no automorphism of e(𝔢(L)), as P5 asks. So either the course states P5 in two degrees: « the type is unique » needs only the first half of the definition (an isomorphism meeting S_α exists only for α = β: this is all that the proof of `hasType_unique` uses), and the extension is asked only
   where it serves (the theorem on virtually tame models); or it takes as models the complete ones of P4 (B), 𝔻_∞ × ℝ modulo ρ, in which the line is whole. I advise the first; the analogue of the second half is germ rigidity (`GammaLinkCircle.DevData.vertex_germ_rigidity_all`).
5. **Before writing**, two Lean targets: the comparison D1 ⟷ D2 above (general, only P2 and P3 are needed), and e(𝔢(L)) at κ = 0 ≅ the flat models for elliptic and parabolic L. Without the first, a `\lean{}` tag from bbs does not prove a statement written with D1.
