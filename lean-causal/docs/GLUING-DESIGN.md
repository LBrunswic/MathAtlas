# The gluing refactor of `Causal.Causality` (DEC-167)

The design of T-abs-gluing-design (2026-12-23). It binds T-abs-gluing-retype, T-abs-gluing-field,
T-lad-gluing-reading and T-bind-gluing. Done so far (2026-12-23): the base of step 1 (T-abs-gluing-defs), its first group, the 11 constructors
on one space or along one map (T-abs-gluing-pre-constructors; its Probe.lean fills the future fields), its
second, the 11 gluings of causalities (T-abs-gluing-pre-pushouts; the same), its third, the 15 lines and
small spaces (T-abs-gluing-pre-lines; the same), its fourth, the 12 planes, arcs and fans
(T-abs-gluing-pre-planes; the same), its fifth, the 9 static spacetimes and metrics on ℝ^{1+n}
(T-abs-gluing-pre-static; the same), its sixth and last, the 9 flat, singular and E₀ models
(T-abs-gluing-pre-flat; the same), and the whole of step 2
(`Causal.NoGluing.*`; T-abs-gluing-retype and its parts -chains, -constructions, -dens). Before step 3 read
their four REPORTs: `step3_keep`, `step3_delete`, `step3_moves`, `citations_to_repoint`, and the renamings of
the two refutations of `CauchyPgcdAbstract`. New construction sites since the inventory:
`connectedLinearCausality`, `allRelatedCausality`, `twoWayFibres`, `pathRelated`, `arcCausality γ hγ`,
`galileoPoint`, `longCausality`, `pointCausality`, `puncturedChronology`, `twoWayLine`, `puncturedPlaneCurve`; each has its gluing proof on its
precausality. Two results changed what gluing means for the library: on a Hausdorff second countable space a
globally hyperbolic open set that glues realises `≤` by causal curves (`Causal.GluedArcs`), and
`CauchyPgcdAbstract` holds for causalities that glue, under second countability (`Causal.GluedPgcd`).

## 1. What is ruled

- **DEC-167.** Every ETT causality glues. A precausality without gluing stays the underlying notion.
- **DEC-308.** The field is hereditary: the sheaf gluing on every open set,
  `∀ W, AbsolutelyMinimalOn W`. `Causal.Precausality.glues_iff_coverGluing` proves it equivalent to
  the gluing axiom for every open set and every cover of it.
- **DEC-309.** The objects that do not glue are restated as statements about precausalities. Their
  findings are kept as history and none is retired.
- **DEC-172.** The question of rem:minimalite_non_hereditaire is about precausalities.
- **DEC-313.** The first sentence of ex:open_subset is read with the inclusion a local isomorphism.
- **Open: OQ-108 and OQ-155**, whether ETT's Galileo item means another causality, for which
  `Causal.galileoCurve` is a candidate that glues. It concerns the ETT rows
  only. The Lean object `galileoOn` follows DEC-309 whatever the answer.

## 2. The definitions

`Causality` keeps its name, its parent `Precausality` and its fields. It gains one field:

```lean
structure Causality (M) [TopologicalSpace M] extends Precausality M where
  le_of_lt : …          -- unchanged
  isOpen_lt_right : …   -- unchanged
  isOpen_lt_left : …    -- unchanged
  glues : toPrecausality.Glues
```

- `Precausality.AbsolutelyMinimalOn`, `Precausality.Glues` and `dual_absolutelyMinimalOn` move above
  the structure, into `Causal/Causality.lean`. They use only `Q.le`, `Q.lt` and
  `Relation.TransGen`, so there is no import cycle. Their full names do not change.
  `Precausality.AbsolutelyMinimal` stays in `Causal/Generated.lean`, since it needs `generated`.
- The rejected alternative was to rename today's structure and extend it. It would move every
  `Causal.Causality.*` name cited by the ladder, the binders, the ledgers and lean-gx.

**A non-gluing object is a term of `Precausality M`.** That it satisfies the rest of
defi:causalite is one proposition about it:

```lean
structure Precausality.OpenChronology (P : Precausality M) : Prop where
  le_of_lt : …          -- axiom (c)
  isOpen_lt_right : …
  isOpen_lt_left : …
```

So today's `Causality` is a precausality with `OpenChronology`, and the new one also has `Glues`.
No second structure is introduced. A restated theorem says `P.OpenChronology ∧ ¬ P.Glues ∧ …`.

**The predicates.** They are defined on `Causality`, but `PushUp`, `CausallyOpen` and
`CausallyPlain` use only `J±` and `I±`, which are `Precausality`'s. `Tarentin` goes through
`openDiamond`, which is copied with it. A predicate that a restated theorem needs is stated at `Precausality`, in the same words, with a
bridge proved by `Iff.rfl`:

```lean
theorem Causality.pushUp_iff_toPrecausality (C : Causality M) : C.PushUp ↔ C.toPrecausality.PushUp := Iff.rfl
```

- The suffix is needed: `Causality.pushUp_iff` exists already.
- The bridge is compulsory: it fails to compile if the two definitions drift apart.
- **Structures** (`IsCauchyEmbedding`, `IsEMorphismOn`, `CommonSubExtension`, `StrongMorphism`,
  `CausalCurveIn`): a copied structure is not definitionally the original, so its bridge is proved
  by the two constructors, field by field, and is still compulsory.
- Copied predicates are named `Causal.Precausality.X` from the start, structures included, so that
  they never collide with the originals `Causal.X` or `Causal.Causality.X`.
- Only the predicates the restated theorems use are copied, not the 183 definitions of the
  `Causality` namespace. Existing definitions are not redefined through the copies, because
  `unfold` and `rintro` in the present proofs would then see one more layer.

The two forms above (`OpenChronology` with `Causality.openChronology`, and `PushUp` with its
bridge), and a causality with the field and its `dual`, were typechecked against the library
while this note was written.

## 3. The objects that do not glue

`lean-causal/campaign/T-abs-gluing-models/REPORT.json` is the inventory, taken at
`b107106` (2026-11-22): 75 objects, 47 of which glue and 28 do not. Ten sites came later, none known
not to glue: `symmRationalLine`, `scaledFan`, `rayCircle`, `galileoCurve`, `cau82`, `cauSep`,
`InextensibleNestedBasics.diag`, `ErsEtaleMghd.gluedCausality`, `spaceCylinder` and
`LipschitzMetric.causality`. The last had gluing proved on M only; it has it on every open set since
T-abs-gluing-pre-static (`LipschitzMetric.precausality_glues`). The 28, by module:

| module | objects |
|---|---|
| `CBG/CausalConvex`, `GateLineLocal` | `gateLine` |
| `PushUpNotOpen` | `jumpLine` |
| `ChronalNeighbourBridge`, `ChronalTarentin` | `globalLine` |
| `DeuxPushup` | `deuxPushup` |
| `Morphism` | `timelikeLineTop`, `orderLine` |
| `TransparentLine` | `transparentLine` (glues on ℝ, not on ℝ ∖ {0}) |
| `LinesReachable`, `MeasureRemarks` | `pointedLine`, `pointedLineMR`, `puncturedPlane` |
| `Galileo` | `galileoOn X` when X retracts onto a compact interval (the circle included), `galileo n` for n ≥ 1 |
| `Chains` | `linearCausality` of ℕ and ℚ, `totalLine`, `bowtie`, `fan` |
| `CausalIsoInvariance`, `LineDevelopment` | `doubledLine`, `allRelated` |
| `CBG/SubExtensionAbstract` | `DensWitness.{densCausality, bigCausality, wideCausality, far2Causality}` |
| `GXStructure`, `SFATransfer` | the generic `topEnlarge`, `topTotal` |
| `GHWithoutTarentin` | `arcCausality` of a discontinuous arc |
| `Remarks/Tarentin` | `sourceLine`, `radialLine` |

Constructors that do not always glue:

- `Causality.ofRelation` becomes `Precausality.ofRelation`. On a
  Hausdorff space it glues only on the diagonal (`ofRelation_absolutelyMinimalOn_all_iff`). The
  closer reads each use; one that glues stays a `Causality` through its own gluing proof. The two uses
  that glue, `diagonalCausality` and `pointSpace`, no longer go through it (T-abs-gluing-pre-lines).
- `arcCausality` takes `∀ i, Continuous (γ i)`; its precausality form takes any arc. Since
  T-abs-gluing-pre-planes that form is `arcPre`, with `arcPre_glues`, in `Causal/GHWithoutTarentin.lean`; it
  equals `NoGluing.arcPrecausality` by `rfl`. Step 3 keeps one: the definition and its gluing proof where they
  are, above the site, under the name `arcPrecausality`, which some twelve restated theorems carry; the copy
  in `Causal/NoGluing/Arcs.lean` goes and those theorems stay there. `GHWithoutTarentin` then needs no import
  of the restated modules, contrary to `step3_moves` of T-abs-gluing-retype-constructions.
- `spokesCausality A` (`Causal/KBorelien.lean`) takes any set A; `spokesPrecausality A` glues when A contains
  c • z for z ∈ A, 0 < c ≤ 1, so for a cone (`spokesPrecausality_glues`), and not for A = {1} ⊆ ℝ
  (`Probe.spokes_singleton_not_glues`, `campaign/T-abs-gluing-pre-static/Probe.lean`). In step 3 the
  definition takes that hypothesis; the general form stays as `spokesPrecausality`.
- `Causality.pullback` glues for an open map only; its general form is conditional too.
- `Causal/DiamondConfinement.lean` built inside a proof a causality that does not glue
  (`Probe.oldWitness_not_glues`, `campaign/T-abs-gluing-pre-planes/Probe.lean`). The theorem now rests on
  `twoWayLine`, which glues (T-abs-gluing-pre-planes); its statement is unchanged.
- `linearCausality X` becomes a precausality; it is a causality where a gluing proof is supplied.
- `topEnlarge` and `topTotal` become precausality constructors.
- `Causality.generated` asks for hereditary pieces, as lem:precausalite_engendre_minimale reads.
- `LocalCausality W` gains `glues : toLocalPrecausality.Glues`, that is
  `∀ W' ≤ W, extend.AbsolutelyMinimalOn W'`, in step 3. Its sites are
  `Causality.restrict`, `LocalCausality.diagonal`, `pushLocal` and `chartLocal`; step 1 prepares them.

## 4. Four steps

The order is: the base of step 1 (T-abs-gluing-defs: its items 1 and 2), then step 2, which needs
`Glues` in `Causal/Causality.lean`, then the sites of step 1 by groups (T-abs-gluing-pre-*), then
steps 3 and 4.

Steps 1 and 2 keep the library building throughout and may go in either order, but not at the same
time, since step 1 is exclusive. Step 3 is atomic.

**Step 1: gluing at the level of precausalities (new; before the field).** The field is an input of
every `Causality`, so its proof cannot come from a theorem about a `Causality`, nor from a module
that imports the object. Today both happen: `CausallyArcConnected.absolutelyMinimalOn_all` takes a
`Causality`, and `Causal.GluingModels.*` and `Causal.GluingGeneric.*` import the modules whose objects
they treat. So, before the field exists:

1. `AbsolutelyMinimalOn`, `Glues` and `dual_absolutelyMinimalOn` move above the structure, into
   `Causal/Causality.lean`. `Causality.dual` is defined there, so its gluing lemma has no other place.
   This adds no field and changes no name.
2. `Causal/GluingCurves.lean`, importing `Causal.ArcConnected`:

   ```lean
   theorem Precausality.glues_of_curves (P : Precausality M)
       (hle : ∀ U p q, P.le U p q → ∃ c : ℝ → M, CurveOn P.le U c 0 1 ∧ c 0 = p ∧ c 1 = q)
       (hlt : ∀ U p q, P.lt U p q → ∃ c : ℝ → M, CurveOn P.lt U c 0 1 ∧ c 0 = p ∧ c 1 = q)
       (W : Opens M) : P.AbsolutelyMinimalOn W
   ```

   The auditor compiled it against the library (`CurveOn.transGen_link`, standard axioms).
3. At each construction site, the precausality is defined first (`fooPre`), the `Causality` is built
   on it with its present full name, and `fooPre`'s gluing proof is moved into the defining module or
   above it. The constructor lemmas of `GluingGeneric` (dual, transport, restriction, extension,
   pullback, generated, pushout, family gluing, charts) are restated on `Precausality` and placed
   where the constructor is.

This edits existing modules, so it is exclusive. It is done by groups of modules, one target per
group, each ending on a green `make check`.

The auditor compiled this for the timelike, lightlike and spacelike lines and for `staticCausality`,
the lowest modules, with no import cycle. The six groups are done: step 1 is complete.

*Acceptance per group:* every site in it has a theorem `fooPre_glues` in the site's own module or in
one it imports, no statement changes, and every full name resolves. Three kinds of site differ:

- the 28 objects of § 3 are exempt (step 2 treats them);
- a conditional constructor (`arcCausality`, `spokesCausality`, `pullback` for an open
  map) gets a conditional lemma; its new hypothesis enters its signature in step 3. `generated` and
  `chartedCausality` keep their signatures: their pieces bring their own gluing;
- a site obtained by choice inherits gluing from its constructor: `flatCausality`, `timeCylinder`,
  `spaceCylinder` (both `flatCausality`) and `natCausality`. Their existence proofs build
  `Causality.generated` on `Causality.chartTransport`s of `minkowski` and `E0.causality`, and nothing else
  (`campaign/T-abs-gluing-pre-flat/Probe.lean`), so step 3 changes neither the sites nor those proofs.

**Step 2: restate the 28 (T-abs-gluing-retype).** New modules `Causal/NoGluing/*.lean`, ETT layer, no
existing file edited, so this step is not exclusive. It splits into four targets; 2 to 4 import 1:

1. `NoGluing/Basic`: `OpenChronology`, the first copied predicates and their bridges, `ofRelation`;
   then the lines (gated, jump, global, pointed, transparent, order, `timelikeLineTop`,
   `deuxPushup`).
2. `NoGluing/Chains`: the chains, `linearCausality`, `totalLine`, `bowtie`, `fan`, `doubledLine`,
   `allRelated`, and the `Remarks/Tarentin` lines.
3. `NoGluing/Constructions`: `topEnlarge`, `topTotal`, the arcs, Galileo, the punctured plane.
4. `NoGluing/Dens`: the four Dens witnesses. `CauchyPgcdAbstract` quantifies over all causalities, so
   its refutation (`not_cauchyPgcdAbstract`) becomes the refutation of a statement about
   precausalities with `OpenChronology`, defined there under a name of its own. It then says nothing about causalities that
   glue. The target reports whether the abstract statement is open for them, and the ETT row that
   cites the refutation is re-read.

Each target lists the predicates it copies. The naming rule: insert `NoGluing` after `Causal` and
keep the rest, so `Causal.gateLine_separates_pushUp` is restated as
`Causal.NoGluing.gateLine_separates_pushUp`, and `Causal.GluingModels.pointedLine_not_minimal` as
`Causal.NoGluing.GluingModels.pointedLine_not_minimal`. A theorem that joins a gluing half and a
non-gluing half is split, and the gluing half is stated on `Causality` (`deux_pushup`,
`GX_maximal_not_unique`, `openSubset_not_unique`, `localIsomorphism_not_unique`,
`gateLine_cauchyInclusion_not_causallyConvex`).

*Acceptance:* a table old name → new name covers every declaration about the 28 objects, and each
restated theorem says no less than the old one. Until step 3 an `example` proves
`oldObject.toPrecausality = NoGluing.object`.

**Before step 3**, T-abs-gluing-witnesses gave witnesses that glue to three claims that would otherwise rest
on a precausality only: `Causal.puncturedPlaneCurve_hypothesis_a_needed` for `Causal.hypothesis_a_needed`,
`Causal.puncturedChronology_chronallySeparated_not_iff` for the ⇒ half of Sbierski's Def 2.14, and
`Causal.puncturedChronology_strongCausalityLift_of_le_realised` for the hypothesis `harc` of
`StrongCausalityLiftsCurves`. It adds one construction site, `puncturedPlaneCurve`, with
`puncturedPlaneCurvePre_glues`.

**Step 3: the field (T-abs-gluing-field).** Atomic and exclusive, after steps 1 and 2 and after
T-abs-hoist-cbg-geometry, which edits the CBG structures.

1. Add the field to `Causality` and the matching one to `LocalCausality`.
2. Fill each site with the `fooPre_glues` of step 1, and give the conditional constructors their
   hypothesis. `CBG.chartedCausality_absolutelyMinimalOn` loses `hGD`, which it never needed, and `hA`,
   which the field gives: its three uses here change, and nine in lean-gx at its bump. Two lemmas without
   a user are deleted: `Causality.pullback_le_lt_iff_of_injective` (its precausality form stays) and
   `GluingModels.Gluing.causality_hereditary`.
3. Delete the old non-gluing objects and their theorems, and drop the namespace `NoGluing`. Cited
   full names then resolve again, now to statements about precausalities. The four scaffold files
   `CausalScaffold/NoGluing/Agreement*.lean` go too: two private helpers there (`ofOpen`,
   `forall_precausality`) make a causality of any precausality with an open chronology, which the field
   forbids. Three theorems outside the tables of step 2 are restated on precausalities as well (DEC-309), in
   `Causal/Model/UnionTimelikeLineTop.lean` and `Causal/NoGluing/SierpinskiPullback.lean`; the old ones go:
   `timelikeLineTop_le_iff` and `timelikeLineTop_union_counterexample`
   (`Causal/Model/UnionGloballyHyperbolic.lean`, later than step 2), and
   `sierpinski_pullback_not_absolutelyMinimal` (`Causal/GluingGeneric/Pullback.lean`), whose map is not open.
4. Add `Causality.absolutelyMinimal` and `Causality.absolutelyMinimalOn`. Theorems with an
   `AbsolutelyMinimal` hypothesis keep their statements; forms without it are later targets.
5. Rewrite `Causal/GluingCausality.lean`: `GluedCausality` becomes an abbreviation of `Causality`.
6. Rewrite the SCOPE of `Causal/Causality.lean` and kb/0014.

*Names that do not survive*, and whose citations are edited in the same commit:
`Causality.ofRelation` and `Causality.topEnlarge` with their lemmas (they move to `Precausality`; the
audit found one citation, a comment of `programme/ladder.toml`), and `GluedCausality.toCausality` and
`.glues`.

*Acceptance:* `make -C lean-causal check`; `tools/ladder.py check` and `tools/binder.py check` with no
citation lost; and a list of the citations whose **meaning** moved from causalities to precausalities,
since a name that still resolves hides that change.

**Step 4: the records.** T-lad-gluing-reading, in the same commit as step 3. `absolutely_minimal`
becomes a premise-free fact. The `[[fails]]` entries witnessed only by objects that do not glue leave
the causality sort, because they refute nothing about causalities; their names and findings stay in
the ladder's comments (DEC-309). At 2026-12-23 there are 24: `jumpLine` 8, `gateLine` 7,
`globalLine` 3, `densCausality` 2, `deux_pushup` 2, `deuxPushup` 1, Galileo 1. Of the three
pairs they alone refuted, `globally_hyperbolic` → `causally_arc_connected` and `causally_compact` →
`causally_arc_connected` keep a refutation, `Causal.puncturedChronology_separates`, which glues
(`Causal/PuncturedChronology.lean`). Only `causally_plain` → `causally_arc_connected` reopens. The printed Galileo
entry goes earlier, with T-lad-record-punctured-chronology, so 23 are left for this step. Then T-bind-gluing.

## 5. What it moves elsewhere

- **Ledgers:** ett, barbot, sbierski-mghd, ers-predictability and sbierski-schwarzschild are rebuilt
  by the master. The ETT rows are curated by T-ett-gluing-curation (/atlas-team).
- **ETT.tex, for the author:** l.470 and l.478 (the transparent point) and l.273–275 with l.670–673
  (Galileo, OQ-108, OQ-155) are no longer true of causalities; rem:deux_pushup's "neither implies the
  other" is false, since plainness implies push-up on T1 spaces.
- **lean-gx** pins Causal and is untouched until its bump (T-gx-causal-gluing-bump), which fills
  about nine sites. **lean-lorentz** pins it too, and proves gluing for its precausality from the
  start (`lean-lorentz/docs/DESIGN.md` § 3).
- **The migration window** of ARCHITECTURE.md § 5 opens only after step 3.
