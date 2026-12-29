# lean-gx — the Lean library of *On branched coverings of singular (G,X)-manifolds*

The formalization of `papers/gx` (L. Brunswic; arXiv 2010.10610; Geom. Dedicata 2024; the story
source is the accepted version, DEC-24), **together with the classical developing theorem** for
(G,X)-manifolds (DEC-23). A strict library `GX` and a scaffold library `GXScaffold`, Lean
`v4.31.0`, mathlib `fabf563a` (the hub's pin, `hub.toml`).

    python3 ../tools/dropbox_ignore.py   # once, BEFORE any build: .lake must never sync
    lake build GXScaffold.Topology.Portly  # one module — the iteration loop
    make check                           # strict build, scaffold build, sorry count, axiom sweep

A package of its own (DEC-23): `lean/` is the read-only GFNBoundsLean submodule (OQ-1). Sections
1–3 do not depend on `lean-causal` — the (G,X)-groupoid of `lean-causal/Causal/GXStructure.lean`
is ported, with its origin cited; Section 4 (`GX/BTZ/`, `GX/Lorentz/`) imports `Causal.*` (DEC-33,
pinned in `lakefile.toml`, enforced by `scripts/causal_import_gate.py`). Graduation into `lean/` is two `git mv`s.

## The two libraries

| library | where | rule |
|---|---|---|
| `GX` | `GX/` | strict: `warningAsError`, so a `sorry`, an unused variable or a deprecation fails the build |
| `GXScaffold` | `scaffold/GXScaffold/` | `sorry` permitted and tagged `SORRY(<label>): <obstruction>`; never imported by `GX`. The campaign writes here (`docs/CAMPAIGN.md`); a file graduates by `git mv` |

## Conventions

- Namespace `GX`. Hypotheses are the weakest the proof uses; a hypothesis the paper omits but
  the proof needs is added and recorded as a finding (DEC-27).
- A (G,X)-manifold is `[ChartedSpace X M] [HasGroupoid M (gxGroupoid G X)]` over the maximal atlas
  (DEC-16); the rigidity ("analyticity") of the action is a separate class, `IsRigidAction`.
- A singular (G,X)-manifold carries a maximal almost-everywhere atlas (DEC-25).
- The knowledge base of `lean-causal/kb/` applies where it is not about causality (the docstring
  contract 0006, never outrun the paper 0011, names at this pin 0004, charts 0018); gx-specific
  entries are in `kb/INDEX.md`.

## Modules

| module | certifies | note |
|---|---|---|
| `GX.Topology.Portly` | `def:portly_skeletal_subset`, `lem:path_covering`, `lem:portly_first_countable` | the closure properties of l.383–390; infinite concatenation of paths |
| `GX.Topology.UniversalCover` | — (infrastructure, cited at l.1156) | `SemilocallySimplyConnected`; the universal cover constructed, simply connected, `IsCoveringMap`, universal property; `Deck ≃* π₁`; composition of coverings; π₁ countable |
| `GX.Structure.Basic` | — (l.293, l.341–343) | `ClosedUnderRestriction (gxGroupoid G X)` and open subsets as (G,X)-manifolds (WP-26d); analytic actions, the paper's (G,X)-atlases ⇔ `HasGroupoid (gxGroupoid G X)` (ported from `lean-causal/Causal/GXStructure.lean`), (G,X)-morphisms, pullback along local homeomorphisms |
| `GX.Structure.Developing` | — (the classical developing theorem, l.293/344; DEC-23) | `GX.developing_theorem`, `GX.developing_unique`, `GX.developing_descends`, `GX.developing_theorem_of_simplyConnected`; the literal l.344 statement refuted for bare maps |
| `GX.Spread.Basic` | `def:category_spreads`, `rem:spread_open_respectively_co`, `def:continuous_map_ordinary_locus`, `rem:ordinary_locii_open_but`, `rem:singular_on_singular`, `lem:spread_partial_covering`, `cex:openess`, `cex:portlyness`, `lem:ord_iso` | the ordinary locus as ruled by DEC-40; `cex:portlyness` on the paper's own space (its coarsest spread topology exists) |
| `GX.Singular.Atlas` | `def:almost_everywhere_atlas_topological`, `cor:maximal_atlas`, the category of singular (G,X)-manifolds, `lem:regf1`, `lem:GX_sing_homeo_reg`, … | `lem:GX_atlas_union`, `rem:morphisms_analytical_two_equal`, `lem:aepullback` and three more partial (corrected or read; findings in the ledger) |
| `GX.Spread.Completion` | `def:complete_spread_spread_completion`, `cor:totdiscont` | Fox's completion built from ends; `theo:Fox_completion_functor` and `prop:spread_fiber` partial (domain of the functor; "injective open") |
| `GX.Branched.Basic` | `def:branched_covering` … `lem:subcovering_general` (9 rows) | `lem:complete_path_carac` with Fox's extension property |
| `GX.Branched.Universality` | `prop:universality`, `rem:completion_covering`, `rem:considering_maximal_covering_possibly` | the maximal covering branched over a skeletal S; `prop:branched_covering_composition` corrected (finite fibres or slsc), its counterexample on `D_∞` |
| `GX.Singular.Quotient` | `prop:aeGXquotient` | quotients; conical models `E^n_α` by a cone distance; five example rows partial (readings) |
| `GX.Singular.Suspension` | `def:topological_suspension` … `rem:proof_above_works_quotient` (8 rows) | suspensions; `prop:susp_portly`, `lem:connected_union` |
| `GX.Topology.PortlyExamples` | — | `ex:following_example_skeletal_itemize` partial: item 3 false as written (bow-tie), its corrected form proved; dimension theory for closed totally disconnected sets and the local structure of simplicial complexes built (WP-26g, 0 `sorry`) |
| `GX.Branched.Paths` | §3.3 (all 12 rows closed) | almost trivial loops in the literal compact-open reading (DEC-55), almost homotopy, `theo:ramified_covering_path`, the fibres ℤ^ℕ |
| `GX.Branched.Galois` | §3.4 (12 of 13 rows closed; `theo:Galois_cor` under DEC-70) | Galoisian and quasi-Galoisian coverings, `prop:Galoisian_semilocal`, `theo:Galois_cor` |
| `GX.SingularII.Unloopable` | §2.5 opening | locally unloopable models, branched coverings of singular manifolds |
| `GX.SingularII.Developing` | §2.5.1 | **the singular developing theorem** `GX.singular_developing_theorem` (`prop:branched_devmap`), holonomy, descent |
| `GX.SingularII.Tame` | §2.5.2 | tame singularities, `theo:local_tame` |
| `GX.Hyperbolic.Plane` | — | ℍ², Isom⁺(ℍ²) analytic, complete hyperbolic structures, cusps (DEC-71); `ex:take_closed_unit_disc` partial (reading of 'finite volume complete hyperbolic metric') |
| `GX.SingularII.Models` | §2.5.3–4 | analytic families, X_A-atlases, virtually tame models; `theo:local_virt_tame` in its descending-chart form (false as printed: `GX.ThinCex`, DEC-109) |
| `GX.SingularII.SpreadTop` | §2.5 close | `lem:spread_top`, the spread topology |
| `GX.Branched.GaloisExamples` | — | the closing examples; Antoine's necklace explicit (DEC-58/68), its wildness and Antoine's lemma proved (DEC-82/85) |
| `GX.Topology.VanKampen` | — | the van Kampen / covering argument behind Antoine's lemma (DEC-85) |
| `GX.Lorentz.Bridge` | — | gx ↔ lean-causal: (ℝ³, nullQ) ≃ Minkowski 2, NullIsom0 ≃* isom 2, analytic actions, groupoids, universal covers, developing pairs |
| `GX.BTZ.Model`, `.Rigid`, `.Causality`, `.Topology`, `.VirtTame` | §4.4 | the BTZ model E₀, its rigidity, causal structure (J^±(V) open at BTZ points), the BTZ topology, the analytic family (E_θ), θ ≠ 2π (DEC-74) |
| `GX.BTZ.LocalModel`, `.CBG` | — | the CBG local model on 𝕄 ⊕ E₀ (timeFunction by Levin) and **Choquet-Bruhat–Geroch for E₀-manifolds** (DEC-29) |
| `GX.BTZ.Holonomy`, `.Manifolds` | §4.5 | holonomy (a loxodromic element proved in 2+1, DEC-75), the l.2317–2359 lemmas |
| `GX.BTZ.TildeStructure` | `prop:manifold_admits_galoisian_maximal` | a full singular (Isom(𝐌³), 𝐌³)-structure on M̃ with T_BTZ (DEC-130) |
| `GX.BTZ.{Spear,Surgery,MixedDiamond,AbsMax,LiftGH,HeadlineBridge,FutureRay,Uniformization}` | §4.5 | brunswic2021cauchy Lemmas 2.3–2.18 (spears, the C¹ surgery, mixed diamonds, absolute maximality of Reg M); M̃ GH in the natural topology; **the headline `GX.btz_uniformization`** (DEC-28 form), standard axioms only |
| `GX.BTZ.{Embeddings,SectorAtlas,BluntSpear,ExtChart}` | btz § 2–3 | BTZ-embeddings and extensions, the sector atlas of E₀, blunt spears and the blunt-spear lemma, extension charts (paper `btz`) |
| `GX.BTZ.{Pgcd,PpcmHausdorff,Ppcm,IsomE0}` | `btzprop:pgcd`, `btzprop:ppcm`, `btzprop:isom` | the greatest common BTZ-extension, the Hausdorff push-out and the least common BTZ-extension; isom(E₀) is the isometry group (E₀ only; for every E_{≥0}-manifold: `GX.BTZ.EGeZeroPgcdPpcm`, `GX.BTZ.IsomFamily`) |
| `GX.BTZ.{PointTypes,IsomFamily,IsomStrong,SingSubmanifold}` | `btzcor:manifold_exists_exactly_one`, `btzprop:isom`, `btzcor:morphism_two_manifolds_local`, `btzprop:isom_strong`, `btzcor:manifold_smooth_manifold_singular` | btz § 1.3.1 for every E_α, α ≥ 0, and every E_{≥0}-manifold: the type of a singular point, the local isometries of the E_α, also from the regular part alone, the smooth structure, and the singular loci as closed 1-submanifolds |
| `GX.BTZ.{CompleteCauchy,SpearFamily,RegCompleteCauchy,LengthCompare,RegCompleteTail,RegCompleteLength,RegComplete}` | none marked: the earlier form of `btzprop:reg_complete`, for charted E₀-manifolds | Reg M of a Cauchy-complete E₀-manifold is GH, Cauchy-complete and Cauchy-maximal: a locally finite family of spears (`E0Surgery.LFSpears`), Σ* a Cauchy surface, its completeness with infinitely many spears (summable radii) |
| `GX.BTZ.{MaxExtension,LineStructure,RichardsSplit,CountableLines,CommonReg,CommonRegIso}` | `btzthm:BTZ_ext`, `btzthm:maximal_btz_extension`, `btzcor:common_reg`, `btzcor:manifold_smooth_manifold_singular` | the maximal BTZ-extension (an instance of `Causal.AbstractDev`), with no cited input: the BTZ lines are countably many; sing₀ an (ℝ,ℝ)-manifold with second countable lines; common regular part, for charted connected E₀-manifolds (as printed: `GX.BTZ.CommonRegPrinted`) |
| `GX.BTZ.E0Class` | none marked, a tool for `btzcor:abs_max`, `btzprop:holonomy_globally_hyperbolic_cauchy_compact`, `btzlem:tube` | the E₀-manifolds of btz l.261–273 and the charted ones of `GX/BTZ` are the same: structure, morphisms, causality, Cauchy-maximality, the flat structure of reg(M), developing pairs; `btzcor:abs_max` with no chart in its statement |
| `GX.BTZ.MaxExtensionGeZero` | `btzthm:BTZ_ext`, `btzthm:maximal_btz_extension`, `btzthm:globally_hyperbolic_manifolds_exists` | the maximal BTZ-extension of every globally hyperbolic E_{≥0}-manifold, M not asked connected, by lean-causal's theorem (DEC-362) |
| `GX.BTZ.EGeZeroPgcdPpcm` | `btzprop:pgcd`, `btzprop:ppcm`; « globally hyperbolic » as in DEC-358 | the maximal common sub-BTZ-extension and the minimal common over-BTZ-extension of two globally hyperbolic BTZ-extensions, for every E_{≥0}-manifold, connected or not; all the senses of « maximal » and « minimal » are the same; the printed union and the printed gluing are these |
| `GX.BTZ.EGeZeroAbsMax` | `btzprop:cauchy_abs_max`, the targets of l.1044 corrected (DEC-364) | btz l.1048 for every E_A-manifold, massive particles and BTZ lines included: Cauchy-compact, it is Cauchy-maximal iff it is E_A-maximal, and then BTZ-maximal; a compact instance with four massive lines |
| `GX.BTZ.EGeZeroAddParam` | `btzlem:add_BTZ_param`, « smooth » corrected (DEC-366) | btz l.685 for every globally hyperbolic E_{≥0}-manifold: around a BTZ line, from any point before Σ, a small spear on which the Cauchy surface Σ is the graph of a function over the disc, continuous, and C^n where Σ is; one spear on a line gives one at each of its points |
| `GX.BTZ.EGeZeroBridge` | — | the singular structures, the models E_α, the types, the natural causality and the BTZ-embeddings of lean-gx are those of lean-causal, for every α ≥ 0: the dictionary to state lean-causal's theorems on E_{≥0}-manifolds here |
| `GX.BTZ.EGeZeroExtensions` | `btzdef:btz_extension_btz_embedding`, `btzdef:common_sub_btz_extension`, `btzdef:morphism_common_sub_extension`, `btzdef:maximal_common_sub_btz_extension`, `btzdef:common_over_btz_extension`, `btzdef:morphism_common_over_btz_extension` | BTZ-embeddings and BTZ-extensions, common sub- and over-extensions, their morphisms, « maximal », as printed, for every E_{≥0}-manifold; an injective a.e. morphism is an open embedding (l.1264); the same as the charted E₀ definitions of `GX.BTZ.Embeddings` |
| `GX.BTZ.EGeZeroExtensionCausality` | `btzrem:embedding_manifold_globally_hyperbolic`, `btzlem:BTZext_caus_conv`, `btzlem:btz_extension_manifolds_strongly_causal`, `btzcor:GH_causal`; « globally hyperbolic » as in DEC-358 | for every E_{≥0}-manifold and a BTZ-extension ι : M₀ → M₁: ι(M₀) causally convex iff it contains the BTZ points above its own, and so if M₀ is globally hyperbolic; M₁ causal if M₀ is strongly causal; a causally convex embedded part of a globally hyperbolic manifold is globally hyperbolic |
| `GX.BTZ.EGeZeroGluing` | `btzlem:extension_hausdorff`; « globally hyperbolic » as in DEC-358 | for every E_{≥0}-manifold: M₁ and M₂ glued along M₀, i : M₀ → M₁ a BTZ-extension, M₂ globally hyperbolic with sing₀(M₂) = j(sing₀(M₀)), is an E_{≥0}-manifold; its structure exists and is unique; M₂ → M₃ is a BTZ-extension |
| `GX.BTZ.EGeZeroSpears` | `btzdef:spear_neighborhood`, head and shaft corrected (DEC-116 (c)); `btzdef:blunt_spear_neighborhood` | btz § 2.1 for every E_{≥0}-manifold: singular isomorphisms between subsets, spear and blunt spear neighbourhoods, their interior, boundary, head and shaft; a spear given by a chart in a globally hyperbolic manifold |
| `GX.BTZ.EGeZeroTube` | `btzlem:tube`; « globally hyperbolic » as in DEC-358 | btz l.635 for every globally hyperbolic Cauchy-maximal E_{≥0}-manifold: each point of a BTZ line is the vertex of a spear neighbourhood, with a chart around the whole spear; the domain of dependence of a part of a Cauchy surface; Cauchy-maximality is local along a Cauchy surface |
| `GX.BTZ.EGeZeroRegMax` | `btzprop:abs_max`, the targets of l.1044 corrected (DEC-364) | btz l.1078 for every E_A-manifold M, globally hyperbolic, Cauchy-compact and Cauchy-maximal: reg_{>0}(M) is globally hyperbolic, E_{A*}-maximal (DEC-364) and Cauchy-complete; the push-out of M and of an extension of reg_{>0}(M) is globally hyperbolic, M not asked Cauchy-compact |
| `GX.BTZ.EGeZeroRegComplete` | `btzprop:reg_complete`; « globally hyperbolic » as in DEC-358 | btz l.1566 for every globally hyperbolic, Cauchy-complete, Cauchy-maximal E_{≥0}-manifold: reg_{>0}(M) is globally hyperbolic, Cauchy-maximal and Cauchy-complete, finitely many BTZ lines or not; a Cauchy surface of M is one of the push-out of M and of a Cauchy-extension of reg_{>0}(M) |
| `GX.BTZ.EGeZeroBluntInside` | none marked: Step 1 of `btzthm:BTZ_Cauchy-completness` (l.1595–1604) | M₀ = reg_{>0}(M) Cauchy-complete and Cauchy-maximal, M₁ its maximal BTZ-extension: every point of a BTZ line of M₁ is the vertex of a spear whose regular part is in M₀, for every E_{≥0}-manifold; a disjoint, locally finite family of them, with the cusps of a smooth Cauchy surface of M₀ |
| `GX.BTZ.EGeZeroSpearFamily` | none marked: a tool for `btzprop:abs_max` and `btzprop:reg_complete` | the BTZ points of a Cauchy surface of a Cauchy-maximal E_{≥0}-manifold have disjoint spears, a locally finite family; reg_{>0}(M) is Cauchy-complete if M is, by a surface that is that of M near each massive point |
| `GX.BTZ.CausalityGlues` | — | the field `glues` of lean-causal's `Causality`, for the causalities built here (DEC-167, DEC-308): curves, homeomorphisms, chains carried by a map |
| `GX.BTZ.EGeZeroBluntSpear` | `btzlem:blunt_spear_neighborhood`, « smooth » corrected (DEC-366) | btz l.693 for every globally hyperbolic E_{>0}-manifold: in a blunt spear neighbourhood, one of the same vertex on which a Cauchy surface is the graph of a function over the punctured disc, continuous, → +∞ at the axis, C^n if the surface is C^n and spacelike; a real analytic Cauchy surface of reg(E₀) for which it is not differentiable |
| `GX.BTZ.EGeZeroCurveSpear` | none marked: `btzrem:curve_spear` waits on OQ-222 | btz l.913 for every E_{≥0}-manifold: a component of the trace on a spear or a blunt spear of a causal curve without end satisfies the hypotheses of l.886, l.898 if and only if it meets the interior; false as printed; the singular isomorphism of a spear neighbourhood is near each point, out of the rim of the head, the restriction of a chart of M |
| `GX.BTZ.EGeZeroCurveArcs` | none marked: the same row | the same for every inextendible causal curve, M causal or not; a causal curve does not fill an open set; an inextendible one has no end point but BTZ points at its past end |
| `GX.BTZ.EGeZeroCausality` | `btzprop:FZenon_injectif`; `btzrem:reg_GH`, « globally hyperbolic » as l.597; `btzlem:past_BTZ` with « reg(c) » read as reg_{>0}(c) (OQ-221) | causal curves, I^± and the complement of the BTZ lines in every E_{≥0}-manifold |
| `GX.BTZ.CuspCauchy` | none marked: a tool for `btzprop:abs_max`, `btzcor:abs_max` and `btzprop:reg_complete` | btz l.227, « Cauchy-compact » and « Cauchy-complete » for E_{≥0}-manifolds; a smooth space-like Cauchy surface with a cusp in each spear of a locally finite family is a smooth space-like Cauchy surface of reg_{>0}(M), complete if the first is; for E₀ the spears are found |
| `GX.BTZ.SmoothCauchy` | none marked | the same with « smooth » at the singular points too (l.395) |
| `GX.BTZ.CuspCap` | none marked: a tool for `btzprop:abs_max` and `btzthm:BTZ_Cauchy-completness` | in one spear of E₀, a smooth spacelike graph changed into a cusp, τ + g(r), or into a cap, φ ∘ τ₀: as smooth as the graph, equal to it near the rim, no smoothing; the cusp is complete and its paths are not shorter |
| `GX.BTZ.GraphComplete` | `btzlem:surface_complete`, `btzlem:curve_extension` | the graphs over the punctured disc of E₀, smooth by pieces: δ ≥ C²/r² gives spacelike and complete, complete gives τ → +∞ at the axis, for the length of the graph itself; the extension of a curve on the rim to a compact or to a complete graph |
| `GX.BTZ.{CauchyEasy,SurfaceCompleteLip}` | `btzthm:BTZ_Cauchy-completness` (iii)⇒(ii)⇒(i), `btzlem:surface_complete` (ii) | the flat isometry Reg M ≅ Reg N of a BTZ-embedding and the transport of GH/MGH/Cauchy-completeness; the surface lemma for spacelike-Lipschitz graphs, no C¹ |
| `GX.BTZ.{Admissible,AdmissibleLinear,SurfaceGroupNonMetabelian}` | `btzdef:tangent_translation_part`, `btzdef:admissible_representation`, `btzprop:holonomy_globally_hyperbolic_cauchy_compact` | tangent translation parts, admissible representations of the marked surface group; the holonomy of Reg M is admissible (linear part faithful and discrete from lean-causal's Barbot, DEC-34); the surface group is non-metabelian iff 2g−2+s > 0 |
| `GX.BTZ.CommonRegPrinted` | `btzcor:common_reg`; « globally hyperbolic » as in DEC-358 | for every E_{≥0}-manifold, connected or not: an isomorphism reg(M) → reg(N) extends in one way to M → N, M and N globally hyperbolic, Cauchy-compact and Cauchy-maximal, or only BTZ-maximal; the senses of « isomorphic » for the regular parts agree |
| `GX.BTZ.AbsMaxPrinted` | `btzcor:abs_max`; « globally hyperbolic » as in DEC-358, « absolutely maximal » as in DEC-368 | the regular part of a globally hyperbolic, Cauchy-compact, Cauchy-maximal E₀-manifold, connected or not, is globally hyperbolic, Cauchy-complete by a smooth surface, and absolutely maximal in the sense of Barbot; the components of an E_{≥0}-manifold as pieces of it |
| `GX.BTZ.HolonomyPrinted` | none marked: for `btzprop:holonomy_globally_hyperbolic_cauchy_compact` | loops around a BTZ line, one conjugacy class of π₁(reg(M)), no atlas; a marking of reg(M); the holonomy is admissible as soon as reg(M) is Cauchy-complete |
| `GX.BTZ.HolonomyPrintedCor` | `btzprop:holonomy_globally_hyperbolic_cauchy_compact`, « globally hyperbolic » as in DEC-358, the marking as in DEC-367 | the same for M Cauchy-compact in the sense of l.227, Cauchy-maximal or not; a Cauchy extension is injective on the π₁ of the regular parts and keeps the holonomy |
| `GX.BTZ.HolInjective` | none marked: the injectivity in the proof of `btzthm:princ` | two globally hyperbolic Cauchy-compact Cauchy-maximal E₀-manifolds with a BTZ line and conjugate holonomies are isomorphic, by a map that carries the marking, with no cited input; with no line this fails, the quotients of I⁺(0) and I⁻(0) by a cocompact group (OQ-223) |
| `GX.Suspension.Conic`, `.Celestial`, `.Affine` | — (author's ruling via the BBS session: the general theory of suspensions, L0/L1) | conic structures and the celestial (G,X)-suspension as a singular (G,X)-manifold (radius-preserving `ConicStructure`; compact links for the singular rays), links in locally affine spaces; built from draft material commented out in these.tex l.3560–3677 (not part of the thesis), whose counterexamples are kept as design notes; authored by the BBS session, audited twice |


**State (2026-11-29, after T-bbs-hcausal-apex-degree):** the strict library has 95 modules, 0 `sorry`, standard axioms only (`make check`). The scaffold carries 4 tagged `sorry`s in 18 files: btz's `BTZ.CauchySpear` (one; deleted on 2026-12-29, the strict `GX.BTZ.EGeZeroBluntInside` replaces it) and the Troyanov and Thurston-suspension statements under `Spherical`; the rest of it, BBS's HS chain (`HSCausal` and `HSApexDegree` included) among it, is sorry-free research or BBS work waiting to graduate.
