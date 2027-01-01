# CBG for flat spacetimes with singular lines — ETT generality, Sbierski's order (design)

Read-only design, 2026-11-01, requested by gx (gx DEC-29: full flat CBG with singular lines,
Sbierski 1309.7591, `papers/gx/sources/1309.7591/`). Home: `lean-causal/Causal/CBG/` (strict library since 2026-11-02; authored in
`scaffold/CausalScaffold/CBG/`).
It overlaps ETT §4 (`theo:CBG` and its lemmas, `scaffold/CausalScaffold/SubExtension.lean`): marking
ETT labels is the ETT campaign's; rows stay partial until the singular instance discharges the model.

**Amended 2027-01-01** (the author: the theory is rebuilt on `≤` alone). The A2 fields on `≪`, `K^±` and `sing_α` of §2–§3 are in
`KGeometry` (`Causal/CBG/KGeometry.lean`). `Geometry` asks `futureOpen` and `pastOpen` instead, and §3.4 is proved with the past with a
margin (`Causal/CorrespondingMargin.lean`) in place of `K⁻`.

## 1. Statement
A geometry 𝔊 (§2) gives admissible spacetimes (T2, connected, a structure and the causality it
generates) and structure morphisms (each an `IsEMorphism`). A **Cauchy development** of `M₀` is
`(N, φ)` with `IsCauchyEmbedding C₀ D φ` and φ a 𝔊-morphism (`S` irrelevant by
`IsEMorphism.isCauchySurface_image`); morphisms `f ∘ φ = φ'` are automatically Cauchy embeddings.
"Maximal" has two readings (ETT §4 never defines it): **ETT/Barbot** (every morphism out is bijective)
and **Sbierski Thm 2.8, universal** (every development maps into it; unique under rigidity).
```
theorem cbg (𝔊) (M₀) (hGH) (hS : C₀.IsCauchySurface S) :
  ∃ M̄ : Dev 𝔊 M₀, ∀ N : Dev 𝔊 M₀, ∃! f, Dev.IsMorphism N M̄ f
```
ETT's form follows (universal ⇒ ETT-maximal; ETT-maximal ⇒ universal; uniqueness up to unique
isomorphism). The universal form is strictly stronger and is what gx's B21 Lemma 2.3 uses.
`rem:CBG_manquant`: (ii) small skeleton → the bound of §3.6; (i) second countability of M̄ → a
geometry hypothesis (proved for regular flat, DEC-49; open with singular charts, R2).
ETT gaps filled: the "inductive limit" (l.2335) → Sbierski's gluing; ppcm's global hyperbolicity
(l.2319–2325) → proved (§3.5).

## 2. Hypotheses; why rigidity and a size bound are essential
**Without rigidity (timelike line):** M₀ = (−∞,0), `kinkIso` (x ↦ x for x ≤ 0, 2x for x > 0) is an
`IsEMorphism` fixing M₀ (`timelikeLine_not_isRigid`): (ℝ,id,id), (ℝ,id,kink) are over-extensions with
no morphism between them; no Hausdorff minimal over-extension exists (so `prop:ppcm_Cauchy` fails);
inequivalent maximal sub-extensions (uniqueness of `prop:Cauchy_pgcd` fails); x ↦ arctan x for x > 0
is a non-surjective Cauchy self-embedding (existence fails — the 1-D DEC-45 arctan finding). Without
T2 carriers the branching line (ETT l.1312) IS a minimal over-extension: `CommonSubExtension` /
`CommonOverExtension` must ask T2. **Without a size bound:** the long ray has no future-inextensible
curves, every set is Cauchy, developments of unbounded cardinality — no universal one; second
countability rules it out. The existing `SubExtension.IsRigid` (over all causal local isomorphisms) is
the WRONG hypothesis: CBG is false for those.

**Level A (what the proof consumes):**
```
structure Geometry where
  Str : (M : Type u) → [TopologicalSpace M] → Type u
  causality : Str M → Causality M                      -- absolutely minimal on every open
  IsMor : Str M → Str N → Opens M → (M → N) → Prop     -- sheaf: mono, local, id, comp, congr
  isEMorphismOn : IsMor s t W f → IsEMorphismOn (causality s) (causality t) W f
  inv : IsMor s t W f → InjOn f W → IsMor t s (f '' W) (invFunOn f W)
  restrict : Str M → (W : Opens M) → Str W
  transport : (e : M ≃ₜ M') → Str M → Str M'
  glue : FamilyGlueData → (compatible) → Str glued   -- Hausdorff, preconnected glued spaces only (2026-12-23)
  rigid : IsConnected V → IsMor s t V f → IsMor s t V g → O ≤ V → O.Nonempty → EqOn f g O → EqOn f g V   -- A1
  axioms : SingularFlatAxioms (causality s) (sing s); curvesExtend; sigmaCompact          -- A2
  restart : …  -- Sbierski Thm 3.6 at a corresponding boundary point with (3.10), both time directions
-- A3 (germExt, Lemma 3.8 / cor:ext_continue) and A4 (slice) are fields of GermGeometry, not of Geometry
```
**The restart since T-abs-cbg-restart-field (2026-12-23).** `Geometry` asked A3 (`germExt_*`) and A4 (`slice_*`);
it asks `restart_future` and `restart_past`: at `p ∈ ∂U` corresponding to some `q`, with `J⁻(p) ∩ ∂U ∩ J⁺(Σ) = {p}`
(resp. the past form), `ψ` extends to a morphism on an open `U' > U`, globally hyperbolic with `Σ` Cauchy.
`GermGeometry` extends `Geometry` with the four old fields and derives the restart, so a model with A3 and A4
(flat, E₀) is written as before. Over every `Geometry` A3 is a theorem (`CGHDData.exists_germ`, by a maximal
extension), and A4 is one where `sing₀ = ∅`. A smooth vacuum model proves the restart by local uniqueness on a
slice, and may not use A3 for it. Later mentions of A3 and A4 as fields of `Geometry` are history.

**A2 since T-abs-hoist-cbg-geometry (2026-12-23; DEC-197, DEC-311, DEC-190).** The line `axioms`
above, and every later mention of A2's `SingularFlatAxioms` or `curvesExtend`, is history. A2 is now
the facts the proofs consume: `causallyArcConnected`, `tarentin`, `pushUp`, `stronglyTarentinFuture`,
`stronglyTarentinPast`, `chronalPastEmpty`, `kPast`, `kPastDense` (`Causal.CBG.SingularPast`), beside
the older fields. A model derives them from `SingularFlatAxioms` (`Causal.CBG.FromModel`).

Hausdorffness of the glued space is a THEOREM (Sbierski Thm 3.13, from A1, A2 and the restart; topological half:
`Gluing.t2Space_iff_Cdist_eq_empty`, `C_eq_closure`). **Level B (local model, gx discharges):**
model Y (Minkowski ⊕ Σ_α E_α), `G : StructureGroupoid Y`, admissible = `ChartedSpace Y M`,
`HasGroupoid M G`, T2, connected; `IsMor` = `LiftProp (G.IsLocalStructomorphWithinAt)`; (B1) G rigid on
connected opens; (B2) local uniqueness (B21 `prop:isom` + `lem:liouville`); (B3) causal facts on Y;
(B4) slices on Y (cone-slice form since round 4, §6). `Geometry.ofLocalModel : Level B → Level A` (round 4: `ofLocalModelOfBTZ`). **No time reversal:** the time
reverse of an E₀-manifold is not one (gx D-12(e)): the restart, A3 and A4 are stated in both directions.

## 3. Sbierski's order on the API
1. Rigidity + connectedness (Cor 3.2, `lem:C_ext_connexe`), re-routed via `CurvesExtend` +
   `inextensible_ordConnectedComponent` (bypassing the possibly-false `exists_mem_image_inf`).
2. Injectivity (Lemma 3.3; ETT ledger gap 1) by lifting causal curves along a local homeomorphism.
3. MCGHD as the union (Thm 3.4, `prop:Cauchy_pgcd`): reuse `IsPgcdCandidate`, `pgcdOpens`, `pgcdMap`,
   with `IsRigidFor IsMor`; new: a Cauchy inclusion into a causal T2 spacetime with CurvesExtend is
   causally convex; union of Cauchy inclusions is a Cauchy inclusion (closes ETT gap 2).
4. No corresponding boundary points (Prop 3.7 = `lem:corresponding_K` with K⁻; Lemma 3.9 by a `≤`-minimal
   point of ∂U ∩ J(Σ, p₀); Thm 3.6 = Lemma 3.9 + the restart; Lemma 3.8 for the morphisms, A3, follows; T2 of
   the gluing).
5. Two developments embed in a common one (Thm 2.7, `prop:ppcm_Cauchy`): structure by `glue`,
   causality by `Gluing.causality`/`CompatibleAlong`, GH directly (causal convexity of each ιᵢ(Mᵢ)).
6. Size bound: SC + T0 ↪ `Set ℕ`; `SmallDev M₀ : Type`.
7. Maximal development (Thm 2.8): glue all small developments along pairwise MCGHDs; cocycle from
   maximality + rigidity; T2 from pairs; universality; `ULift` to `Type u`.
Labels this would certify (ETT, partial until the singular instance): `theo:CBG`, `prop:Cauchy_pgcd`,
`prop:ppcm_Cauchy`, `lem:C_ext_connexe`, `lem:corresponding_K`, `cor:ext_continue`,
`cor:model_corresponding`, `prop:C_connexe`, `prop:Cauchy_point_min`, `prop:Cauchy_non_max`,
`def:common_sub/over_extension` (with T2).

## 4. Flat instance; what gx discharges
(Isom, 𝐌)-manifolds: `Str` = ChartedSpace + HasGroupoid; `IsMor` = `IsLocalIsometry`; A1
`IsGXMorphism.eq_of_eqOn` + `isAnalyticAction_isom`; A3 trivial (one g on a connected V); A4
hyperboloid level sets of τ_q(r) = √(−Q(q−r)) in a chart; A2 Minkowski facts, CurvesExtend, DEC-49.
gx for E₀: (i) model + `SingularFlatAxioms`; (ii) B1 a.e. rigidity (`lem:liouville`); (iii) B2 at
BTZ points (`prop:isom`, α = 0); (iv) B4 both directions (spear graphs); (v) K± calculus at BTZ
points; (vi) second countability of E_{≥0}-manifolds; (vii) `sigmaCompact`.

## 5. Packages (`Causal/CBG/`, ~11–13k lines)
| # | file | content | deps | risk |
|---|---|---|---|---|
| 1 | Geometry | Level A/B, `IsRigidFor`, kink/arctan witnesses | — | interface — **gate: review before 4–10** |
| 2 | CausalConvex | Cauchy inclusion ⇒ convex; union; `c_ext_connexe` | — | low |
| 3 | Injective | Lemma 3.3 by curve lifting | — | medium |
| 4 | Pgcd | MCGHD, principal `cauchy_pgcd` | 1,2,3 | low |
| 5 | Corresponding | Prop 3.7 (K±), ext_continue, C open | 1 | BTZ points |
| 6 | NoCorresponding | Lemmas 3.9, 3.11, Thms 3.6, 3.13 | 4,5 | time function |
| 7 | Ppcm | Thm 2.7, GH of the gluing | 2,6 | GH without Geroch |
| 8 | FamilyGluing | family gluing with cocycle, T2 from pairs | — | low |
| 9 | Bound | SC T0 ↪ Set ℕ, SmallDev | 1 | universes |
| 10 | Maximal | Thm 2.8, `cbg`, ETT corollaries | 4,7,8,9 | medium |
| 11 | FromModel | Level B ⇒ Level A | 1 | A3/A4 connectedness |
| 12 | Flat/CBG | flat instance `flat_cbg` | 1,11,10 | A4 hyperboloid |
Parallel start: 1, 2, 3, 8; then 9, 11; then 4, 5; then 6, 7, 10, 12.
Risks: R1 `sigmaCompact` (compactness of J⁺(Σ) ∩ J⁻(p)); R2 SC with singular charts; R3 K⁻ at BTZ
points; R4 no duality; R5 the ruling on "maximal".

## 6. Rulings and review outcomes (2026-11-01)
- DEC-59 maximal = universal; DEC-60 the thesis framework (rigid morphisms of singular (G,X)-manifolds);
  DEC-61 start now; gx DEC-62 X_A-morphisms in the LOCAL form; gx DEC-63 these.tex:3176 quantifies over
  EVERY singular point; DEC-64 fix ETT's `BTZAxioms.Iplus_eq` (false in E₀) → `Iplus_of_lt`.
- gx review (`lean-gx/campaign/WP-28-scope/CBG-REVIEW.md`): C1 corrected BTZ bundle; C2 second
  countability carried (Dev, admissible-M fields, new `secondCountable_of_cauchy`); C3 `curvesExtend`
  for GH M only; C4 strong `localUnique_sing` (B21 `prop:isom_strong`); C5 export the charted-space
  gluing with package 11.
- **A3 at BTZ points stays as stated, without (B)** (gx, `A3-B-INVESTIGATION.md`): (B) = these.tex
  l.6634–6638, the hypothesis of `prop:Cauchy_non_max` ("J_{M₁}(Σ₁,p) ∖ {p} ⊂ j₁(N)"), named only at
  l.6693, is Sbierski Lemma 3.9's conclusion — A4's hypothesis, not A3's; adding it to A3 breaks
  Sbierski's order. Future side at BTZ points: (B) automatic (thesis `lem:passe_pgcd`, l.6541–6554);
  past side: (B) can fail (U = I⁺(0) ∪ {τ+r > 1/2}, Σ = {τ+r = 1}) while A3 still holds. gx owes for
  E₀: the two connectedness arguments, the past-side B2 step outside U, K⁺ injectivity.
- **Findings against the thesis** (author's): the stray "(B)" label (l.6693); the missing `∖{p}` at
  l.6658; the past side is never treated, which E₀'s time asymmetry requires.
- **Risk for package 10 (Maximal), from the Geometry re-audit:** after C2/C3, M̄'s global
  hyperbolicity must be proved before its second countability and without `curvesExtend` /
  `isCompact_*` (which now require GH + SC); §3 step 7 must say how (e.g. GH of each glued piece and
  the causal-convexity argument of step 5, then `secondCountable_of_cauchy`). Also §2's A2 sketch
  ("SingularFlatAxioms; … sigmaCompact") now reads `SingularFlatAxiomsCorr` (C1) — since DEC-64 (2026-11-02) the library's `SingularFlatAxioms` itself.
- **Interface round 2 (gx, 2026-11-01), queued until packages 7/10/12 land (they compile against
  Geometry):** (1) ACCEPTED: field `timeFunction` on Geometry (admissible M: T2, connected, SC; GH ⇒
  `HasTimeFunction`) and its LocalModel counterpart — discharged flat by `Flat/GerochFlat`
  (admissible measures → Geroch time), E₀ by SingularGeroch; replaces the disclosed `InjOn` /
  time-function hypothesis of Pgcd, NoCorresponding, Ppcm, Maximal. (2) Past-side B2 at a BTZ point:
  `localUnique_sing_adherent` with the **full wrap-around** largeness clause — U contains
  reg ∩ I⁻_O(r) for some r above y₀ on its line (`causalityY.le O y₀ r`); point contact (cone
  counterexample, WP-36k) and "closure contains a segment of the line" (a boost along Δ conjugates P
  to a non-integral power) are both rejected. gx's E₀ argument: a loop around Δ in reg ∩ I⁻_O(r)
  has holonomy P, f maps it to a loop winding the same way, so the lift normalises ⟨P⟩, and the
  normaliser is Isom(E₀). If FromModel's past-side pieces have another shape, gx adapts the clause.
- **Interface round 3 (gx, 2026-11-02): APPLIED.** (A) `localUnique_sing_adherent`'s largeness clause
  is the **diamond form with a regular tip**, `∃ O ∋ y₀, ∃ r ∈ O, r ∈ reg ∧ y₀ ≪_O r ∧
  reg ∩ I⁺_O(y₀) ∩ I⁻_O(r) ⊆ U` (round 2's form was vacuous by `r := y₀`); A3-past's piece meets it
  (`FromModel.diamond_clause_of_piece`, proved). (B) second countability of `M`, `N` in A3
  (`germExt_*`) and of `M` in A4 (`slice_*`); `CGHDData.ext_continue` and its A3-derived successors
  now ask SC of `N`. All CBG modules and `Flat.CBG` rebuild; `flat_cbg`, `cbg` axiom-clean. Then
  (C), FromModel's four generic sorries: **A3 at regular `p`, `q` is proved for any `Y`**
  (`germ_future_reg`, `germ_past_reg`; no chart geometry: piece `connectedComponentIn (I⁺(x₁) ∩
  I⁻(p)) a`, B2 via regular charts, B1 rigidity on a component of `O₀ ∩ U`) modulo `[T2Space Y]`;
  **A4 is proved from a cone-slice form of B4** (`slice_future_of_cone` off `sing₀`,
  `slice_past_of_cone` everywhere; fields proposed as `ConeSliceFuture`/`ConeSlicePast`). Seven
  tagged sorries remain in four declarations, each a named Level-B gap for gx: `T2Space Y`; the
  cone-slice B4; type agreement and same component at corresponding singular points; an open set
  of agreement inside `reg`; BTZ future (`lem:passe_pgcd`, a non-cone A4 slice); BTZ past (a
  regular tip, `I⁺(p)` regular). The model-free Prop 3.7 core (from `Flat/CBGGerm`) and A4 assembly
  (from `Flat/CBGSlice`) moved into `FromModel`, names unchanged.
- **Interface round 4 (gx, 2026-11-02): APPLIED.** `LocalModel` (Level B) fields, exact text:
  (1) `[t2Y : T2Space Y]`;
  (2) the level-set B4 `slice_future`/`slice_past` is **deleted** (no consumer) and replaced by
  `coneSliceFuture : ∀ y : Y, y ∉ singY 0 → ∀ O : Opens Y, y ∈ O → ∃ K : Set Y, K ⊆ O ∧
  (∀ z ∈ K, z ∉ singY 0 ∧ z ≠ y ∧ causalityY.le O z y) ∧ ∀ V : Set Y, IsOpen V → K ⊆ V →
  ∃ (N : Opens Y) (Γ : Set Y), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧ causalityY.IsCauchySurfaceOn N Γ`
  and `coneSlicePast : ∀ y : Y, ∀ O : Opens Y, y ∈ O → ∃ K : Set Y, K ⊆ O ∧ (∀ z ∈ K, z ≠ y ∧
  causalityY.le O y z) ∧ ∀ V : Set Y, IsOpen V → K ⊆ V → ∃ (N : Opens Y) (Γ : Set Y), y ∈ N ∧
  N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧ causalityY.IsCauchySurfaceOn N Γ`;
  (3) `typeAgreement : ∀ U : Set Y, IsOpen U → IsConnected U → ∀ y₀ : Y, y₀ ∉ singY 0 →
  (∃ O : Opens Y, y₀ ∈ O ∧ ∃ r ∈ O, (causalityY.lt O r y₀ ∧ causalityY.Iplus O {r} ∩
  causalityY.Iminus O {y₀} ⊆ U) ∨ (causalityY.lt O y₀ r ∧ causalityY.Iplus O {y₀} ∩
  causalityY.Iminus O {r} ⊆ U)) → ∀ z₀ : Y, ∀ f : Y → Y, (∀ y ∈ U,
  G.IsLocalStructomorphWithinAt f U y) → InjOn f U → MapClusterPt z₀ (𝓝[U] y₀) f →
  (∀ α : ℝ, 0 ≤ α → (y₀ ∈ singY α ↔ z₀ ∈ singY α)) ∧ ((∃ α : ℝ, 0 ≤ α ∧ y₀ ∈ singY α) →
  z₀ ∈ connectedComponent y₀)`;
  (4) `isOpen_regY : IsOpen {y | ∀ α : ℝ, 0 ≤ α → y ∉ singY α}`;
  **plus, NOT in the agreed list (for gx's confirmation):** `dense_regY : Dense {y | ∀ α : ℝ,
  0 ≤ α → y ∉ singY α}` — A3 at a massive point gets agreement from `localUnique_sing` on the
  regular part of the piece only, and nothing agreed makes that part accumulate (an open set can
  be foliated by uncountably many closed loci `sing_α`, each with empty interior, union closed).
  `CBG/FromModel` is now **sorry-free**: A3 at every non-BTZ boundary point, regular or massive
  (`germ_future_nonBTZ`, `germ_past_nonBTZ`, core `germ_ext_nonBTZ`), A4 off the BTZ locus /
  everywhere (`slice_future_of_cone`, `slice_past_of_cone`). The sorried `Geometry.ofLocalModel`
  is deleted; `Geometry.ofLocalModelOfGermSlice` stays; new `Geometry.ofLocalModelOfBTZ 𝔐 hA3f
  hA3p hA4f` whose only extra hypotheses are `𝔐.GermExtFutureBTZ`, `𝔐.GermExtPastBTZ`,
  `𝔐.SliceFutureBTZ` (the Level-A statements of A3 future / A3 past / A4 future with the extra
  last hypothesis `p ∈ sing s 0`; owed by gx for `E₀`: `lem:passe_pgcd`; a regular `a ∈ U ∩ I⁺(p)`
  and `I⁺(p)` regular near `p`; a slice off the cone), and `Geometry.ofLocalModelNoBTZ 𝔐
  (singY 0 = ∅)`. The flat model supplies every new field (`Flat/CBGSlice`'s
  `minkowski_coneSlice`; the rest trivial, `singY = ∅`); `flat_cbg`, `cbg` stay axiom-clean.
- **Round 4 confirmations (gx, 2026-11-02):** `dense_regY` ACCEPTED (each stratum closed with empty
  interior, countably many strata; in 𝕄 ⊕ E₀ the BTZ line). `coneSlicePast` at a BTZ point y: K =
  J⁺_O(y) ∩ {τ + r = c}, c slightly above τ(y) — the cap of the future cone (τ + r non-decreasing along
  future causal curves, strictly off the line; a thin V ⊇ K contains a perturbed local level set of
  τ + r, Cauchy in its domain of dependence N ∋ y). gx's BARBOT-INTERFACE note had the direction
  reversed and is corrected. gx's E₀ obligations: GermExtFutureBTZ, GermExtPastBTZ, SliceFutureBTZ of
  `Geometry.ofLocalModelOfBTZ`.
- **The restart (T-abs-cbg-restart-field, 2026-12-23): APPLIED.** §2's note. `Geometry.ofLocalModel*` keep names and
  types; `GermGeometry.ofLocalModel*` give the stronger structure. At the next bump lean-gx's
  `TGeometry.ofLocalModelOfGermSlice` returns a `GermGeometry`.
