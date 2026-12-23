import Causal.SubExtension
import Causal.CompactCauchy
import Causal.PushoutCausal
import Causal.CBG.SingularPast
import Causal.GXStructure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The geometry interface of the CBG campaign: Level A, developments

Package WP-36a-CBGGeometry, design `docs/CBG-DESIGN.md` §1–§2 (the interface, **gated**: reviewed by
the gx session before any package builds on it). **ETT layer**: Level B, the `LocalModel`, is in
`Causal.CBG.LocalModel` (T-abs-hoist-cbg-geometry). No paper label is marked. Cited, unmarked:
`theo:CBG` — `ETT.tex:1884`, `rem:CBG_analytique` — `ETT.tex:1903`, `rem:CBG_manquant` —
`ETT.tex:2343`, `def:common_sub_extension` — `ETT.tex:1914`; thesis `theo:Cauchy_ext`
(`these.tex:6287`), `prop:GX_liouville` (`these.tex:1476`), `prop:isom` (`these.tex:4332`);
Sbierski 1309.7591, Thm 2.8, Lemma 3.8, Thm 3.6.

Framework (DEC-60): Brunswic's thesis, **rigid morphisms of singular `(G,X)`-manifolds**:

> Un $X_A$-morphisme est une application $f:M\rightarrow N$ telle que pour tout $x\in \sing(M)$, il
> existe une carte $(\U_1,Y_1,\V_1,\phi_1)$ de $\A$ au voisinage de $x$, et une carte
> $(\U_2,Y_2,\V_2,\phi_2)$ au voisinage de $f(x)$ telles que pour tout ouvert connexe
> $\W\subset \U_1\cap f^{-1}(\U_2)$, on ait : (i) $Y_1=Y_2=Y$ ; (ii) il existe $g\in G_Y$ tel que
> $f_{|\W}= \phi_2^{-1}\circ g\circ \phi_{1|\W}$ (`these.tex:3173–3186`)

> Un $(G,X,X_A)$-atlas […] tel que $Y_i\in \{X_\alpha\}\cup\{X\}$ […] et
> $\phi_{j}\circ (\phi_{i|\U_i\cap\U_j})^{-1}$ est un $(G,X)$-morphisme presque partout.
> (`these.tex:3040–3053`)

> Soient $(M_1,\A), (M_2,\B)$ deux $(G,X)$-variétés […] Si $M_1$ est connexe et s'il existe un
> ouvert non vide $\U$ de $M_1$ tel que ${f_1}_{|\U}={f_2}_{|\U}$ alors $f_1=f_2$.
> (`prop:GX_liouville`, `these.tex:1476–1480`; a $(G,X)$-variété is « séparé à base dénombrable »,
> `these.tex:1357–1359`)

> La structure $(\isom(\mass{}),\mass{},\mass{\geq0})$ est analytique. (`prop:isom`,
> `these.tex:4332–4334`) — $Y$ analytique: « pour tout ouvert connexe $\U$ voisinage d'un point
> singulier, tout $(G,X)$-morphisme $f: \reg(\U)\rightarrow \reg(Y)$ est la restriction d'un
> automorphisme de $Y$ » (`these.tex:3335–3340`); « L'hypothèse d'injectivité est alors
> nécessaire » (`these.tex:4426`).

> Un Cauchy-plongement de $M$ dans $N$ est un $\mass{A}$-morphisme injectif tel que l'image d'une
> surface de Cauchy de $M$ est une surface de Cauchy de $N$. (`these.tex:6246–6248`)
> Il existe une extension de Cauchy de $M$ maximale, cette extension est de plus unique à
> isomorphisme près. (`theo:Cauchy_ext`, `these.tex:6287–6291`)

> Theorem 2.8 (Existence of MGHD). Given initial data there exists a GHD $\tilde M$ that is an
> extension of any other GHD of the same initial data. (Sbierski, p. 12)

> Definition 3.5. […] Two points $p\in\partial U\subseteq M$ and $p'\in\partial\psi(U)\subseteq M'$ are
> called corresponding boundary points of $U$ iff for all neighbourhoods $V$ of $p$ and for all
> neighbourhoods $V'$ of $p'$ one has $\psi^{-1}(V'\cap\psi(U))\cap V\neq\emptyset$. (Sbierski, p. 15)

## Hypothesis checklist

| thesis / Sbierski | here |
|---|---|
| `X_A`-morphism (`these.tex:3173–3186`) | Level A: `IsMor`, abstract, sheaf laws; Level B: `LocalModel.IsMor` = `LiftPropOn G.IsLocalStructomorphWithinAt` (local form, every `x ∈ M`) |
| « pour tout $x\in\sing(M)$ » (`these.tex:3176`) | ✓ **gx DEC-63** (2026-11-01): the condition holds **at every** singular point; here it is asked at every `x ∈ M`, the regular points adding nothing (`Y = X` there, `these.tex:3043`; the equivalence `these.tex:3398–3407`) |
| one `g ∈ G_Y` on every connected `W` (`these.tex:3177–3182`) | ✓ **gx DEC-62** (2026-11-01): `X_A`-morphisms are taken in the **local** form (locally isomorphisms onto open subsets of the models), matching gx's a.e. morphisms (DEC-25) and `def:atlas` (l.1905); the one-`g` form follows on injective maps by B1 + B2 (`localUnique_sing`, `localUnique_reg`) |
| `X_A`-atlas, transitions a.e. `(G,X)` (`these.tex:3040–3053`) | ⚠ reading: `HasGroupoid M G` (transitions in `G`); equivalent for an analytic family (`these.tex:3398–3407`) |
| analyticity of `(G,X)`, `prop:GX_liouville` (rigidity) | ✓ `Geometry.rigid` (A1), target `T2` (branching line), `LocalModel.rigid` (B1) + `locallyConnected` |
| analytic model `def:analytique` (`these.tex:3335–3340`), `prop:isom` (injective) | ✓ `LocalModel.localUnique_sing` (B2 at a singular point: `f : reg(U) → reg(Y)` into the **same** model, the component of `y₀`; one element of `G` on that component, « automorphisme de $Y$ »), injectivity carried |
| famille analytique (b), `def:incompatibles` (`these.tex:3328–3332`, `3346–3353`) | ⚠ reading: carried as the `MapsTo` hypotheses of B2 (same model / fully regular target); derived at the instance (package 11) |
| Liouville on the regular part (`prop:GX_liouville`) | ⚠ added: `LocalModel.localUnique_reg` (B2 on a fully regular component, values in a fully regular component) + `regularChart` — not a thesis definition; true for gx's `𝕄 ⊕ Σ_α 𝔼_α` and for `Minkowski d` |
| manifolds Hausdorff, connected (`these.tex:1357`, `5729`) | ✓ `Dev` carriers `T2Space`, `ConnectedSpace`; ⚠ weakened: `glue` asks a structure on a glued space that is `T2Space` and `PreconnectedSpace`, not on every one. Time orientations do not glue on a non-Hausdorff space: with one global continuous timelike field in the structure, and morphisms that keep the cones only, two Minkowski planes glued along small discs `D_k → 0` by boosts of rapidity `k` carry no such field. A Hausdorff connected glued manifold of finite dimension with a C² Lorentzian metric is second countable (Geroch), and there a partition of unity gives the field. The field asking less, `cbg` covers more geometries |
| second countable (`these.tex:1357`, `rem:CBG_manquant` (i)) | ✓ carried (gx review C2): `Dev` carriers `SecondCountableTopology`; the A2/B3 fields assume it, and so does the restart (`restart_*`: `M` and `N`); ⚠ added obligation `secondCountable_of_cauchy` (GH + SC Cauchy surface ⇒ SC), for `M̄` (package 10) |
| the causal facts of `𝔼≥0`-manifolds (`defi:causal_E0`, `ETT.tex:1344`; `prop:K_calcul`, `prop:K_densite_sing`) | ⚠ weakened (DEC-197, DEC-311): Level A asks **only the consequences the CBG proofs consume**, each its own A2 field (`causallyArcConnected`, `tarentin`, `pushUp`, `stronglyTarentinFuture`, `stronglyTarentinPast`, `chronalPastEmpty`, `kPast`, `kPastDense`), on globally hyperbolic `M`; the bundle `SingularFlatAxioms` (corrected, DEC-64: `Iplus_of_lt`) is not a hypothesis of CBG, it is Level B's field B3, from which `CBG/FromModel` derives them |
| curves extend | ✓ no field (DEC-190): a theorem on T1, second countable spaces, `Causality.curvesExtend_of_t1_secondCountable` (`Causal.CurvesExtendSecondCountable`), used directly by the CBG proofs; the A2 and B3 fields `curvesExtend` are removed |
| `M₀` globally hyperbolic (`theo:CBG`, `ETT.tex:1885`; `theo:Cauchy_ext`, `these.tex:6288`) | ⚠ strengthened: `cbg` (stated and proved in `CBG/Maximal`) also assumes a Cauchy surface `S` (the library's `GloballyHyperbolic`, `Causal/Properties.lean:144`, is causal + compact diamonds and gives none; without one no `Dev` exists); recoverable at the singular flat instance via `theo:geroch_sing` (`ETT.tex:1771`, DEC-18), never for an abstract `Geometry` |
| Sbierski Thm 3.6 (a strictly larger CGHD, from a corresponding point with (3.10); `prop:Cauchy_non_max`, `ETT.tex:2178`) | ⚠ asked: the fields `restart_future`/`restart_past`, at one point with (3.10); `MapClusterPt q (𝓝[U] p) ψ` is Def 3.5. Lemma 3.8 (the former A3, `germExt_*`) and the slice (the former A4, `slice_*`) are not asked: Lemma 3.8 for the structure morphisms is a theorem (`CGHDData.exists_germ`, `CBG/Corresponding`), the slice is one where `sing₀ = ∅` (`CBG/GermGeometry`) |
| "maximal" | DEC-59: `Dev.IsUniversal` (Sbierski); `Dev.IsETTMaximal` the ETT form, equivalent given `cbg` (`CBG/Maximal`) |
| Sbierski Lemma 3.3 (`ψ` injective; « time function » on each GHD) | ✓ round 2 (1): `Geometry.timeFunction` (A2), `LocalModel.timeFunction` (B3): every GH admissible spacetime has a continuous function strictly increasing along `≤` (the body of `Causality.HasTimeFunction`, `Causal.CurvesExtend`); discharges the `hT` of `Pgcd`, `NoCorresponding`, `Ppcm` and `Geometry.HasTimeFunctions` of `Maximal` |
| `cor:model_corresponding` (`ETT.tex:2158`), type of corresponding points | ⚠ added, read on `Y` (round 4 (3), gx-agreed): `LocalModel.typeAgreement`, at non-BTZ `y₀`, for pieces containing a chronological diamond with tip `y₀` |
| B4 slices (Sbierski (3.12), Lemma 3.11) | ⚠ replaced (round 4 (2), gx-agreed): cone-slice forms `coneSliceFuture` (off `sing₀`), `coneSlicePast` (everywhere); the level-set B4 is deleted |
| model Hausdorff; singular loci closed | ✓ round 4 (1), (4): `[t2Y : T2Space Y]`, `isOpen_regY`; `dense_regY` (added by the round-4 author, accepted by gx 2026-11-02) |
| past side at a BTZ point (gx, `A3-B-INVESTIGATION.md`; the thesis never treats it) | ⚠ added, gx's form: `LocalModel.localUnique_sing_adherent`, largeness clause in the **diamond form with a regular tip** (interface round 3, 2026-11-02; round 2's clause was vacuous at `α₀ = 0`, SCOPE) |

## SCOPE (disclosed)

* **`cbg` and its corollaries are not in this file.** The principal theorem `cbg` (universal
  form), `cbg_isETTMaximal` and `isETTMaximal_iff_isUniversal` are **stated and proved in
  `CBG/Maximal`** (which imports this file, so they cannot be proved here); their sorried
  placeholders were deleted on 2026-11-01 (interface round 2). This file keeps the definitions
  (`Dev`, `Dev.IsMorphism`, `Dev.IsUniversal`, `Dev.IsETTMaximal`, `Dev.self`) and the facts that
  need no `cbg`: `Dev.IsUniversal.unique`, `Dev.IsUniversal.isETTMaximal`,
  `Dev.IsETTMaximal.isUniversal`, proved outright. The file is sorry-free.
* **Interface round 2 (design §6, gx 2026-11-01), applied.** (1) `Geometry.timeFunction` and its
  Level-B counterpart `LocalModel.timeFunction`: GH admissible (T2, connected, SC) ⇒ a continuous
  `T` strictly increasing along `≤`. Stated with the body of `Causality.HasTimeFunction` written
  out, because that definition lived in `CBG/Pgcd`, downstream (it is in `Causal.CurvesExtend`, upstream,
  since T-abs-hoist-time-function); the two are definitionally equal,
  so `𝔊.timeFunction s hGH` is a `(𝔊.causality s).HasTimeFunction` and
  `fun s hGH => 𝔊.timeFunction s hGH` a `𝔊.HasTimeFunctions` (`CBG/Maximal`) as they stand.
  (2) `LocalModel.localUnique_sing_adherent`, the past-side B2 step in gx's form. **Finding
  (round 2; resolved by round 3, next bullet)
  (from `CBG/FromModel`'s `BTZAxioms.exists_le_inter_Iminus_subset`)**: at a BTZ point
  (`α₀ = 0`) of a model where BTZ points have empty chronological past (`E₀`), its largeness clause
  holds for every `U` (`r := y₀`), so there the field is the point-contact form, which the cone
  counterexample refutes in `E₀`; the wrap-around reading needs `r` regular (candidate repair: the
  conjunct `r ∈ regY`). Transcribed as agreed then; amended by gx in round 3.
  **Interface round 3 (design §6, agreed with gx 2026-11-02), applied.** (A) the largeness clause
  of `localUnique_sing_adherent` is now the **diamond form with a regular tip**,
  `∃ O ∋ y₀, ∃ r ∈ O, r ∈ reg ∧ y₀ ≪_O r ∧ reg ∩ I⁺_O(y₀) ∩ I⁻_O(r) ⊆ U` (the vacuity above is
  gone: `r ∈ reg` excludes `r := y₀` and the line); the piece A3-past produces meets it
  (`CBG/FromModel`, `diamond_clause_of_piece`). (B) Second countability on A3 and A4.
  Level B → Level A (`Geometry.ofLocalModelOfBTZ`, `CBG/FromModel`) is package 11.
* **The restart in place of A3 and A4** (T-abs-cbg-restart-field, 2026-12-23). The four fields `germExt_*`, `slice_*` are
  replaced by `restart_future`, `restart_past`, what the proof of `cbg` consumes (Sbierski Thm 3.6), in the CGHD setting,
  in both time directions (no duality, gx D-12(e)). As the thesis, they ask an extension only under `J(Σ,p) ∖ {p} ⊂ N`
  (`prop:Cauchy_non_max`, `these.tex:6634–6640`), which is (3.10) (`Causality.spacelike_iff`). `GermGeometry` has the
  four old fields and derives the restart. The restart is not weaker than A3, which follows from it by a maximal
  extension (`CGHDData.exists_germ`); what a model gains is the order of proof: local uniqueness on one slice, and no
  germ at every corresponding point.
* **Interface round 4 (design §6, gx-agreed 2026-11-02), applied to `LocalModel`.** (1)
  `[t2Y : T2Space Y]` (instance field). (2) The level-set B4 `slice_future`/`slice_past` of rounds
  1–3 is **deleted** and replaced by the cone-slice forms `coneSliceFuture` (off the BTZ locus) and
  `coneSlicePast` (everywhere), round 3's `ConeSliceFuture`/`ConeSlicePast` verbatim; the old B4
  had no consumer (`CBG/FromModel` derived A4 from the cone forms since round 3; its only
  inhabitants, `Flat/CBG`'s `minkowski_slice_future`/`_past`, stay as lemmas). (3)
  `typeAgreement`, on `Y`: for a connected open `U` containing a chronological diamond with tip
  `y₀ ∉ sing₀`, an injective local `G`-structomorphism on `U` clustering at `z₀` at `y₀` has
  `y₀ ∈ sing_α ↔ z₀ ∈ sing_α` (`α ≥ 0`) and, `y₀` singular, `z₀` in the component of `y₀`. (4)
  `isOpen_regY`. **Plus `dense_regY`, added by the round-4 author and accepted by gx (2026-11-02)**
  (the massive case of A3 needs regular points accumulating in the piece; see its docstring for
  why no agreed field gives it). With them `CBG/FromModel` derives A3 and A4 at every non-BTZ
  boundary point and is sorry-free; the BTZ-point cases are the explicit hypotheses of
  `Geometry.ofLocalModelOfBTZ`. The flat model (`Flat/CBG`'s `flatModelOf`) supplies all six.
* Witnesses, proved: in the causal pre-geometry (`causalPreGeometry`, morphisms `IsEMorphismOn`)
  the timelike half-line has **no universal development** (`kinkIso`), the line is not
  ETT-maximal (`arctanSelf`, a non-surjective Cauchy self-embedding) and rigidity fails
  (`timelikeLine_not_isRigid`); rigidity into the non-T2 branching line fails for every morphism
  predicate containing its two inclusions (`not_isRigidFor_branchingLine`). The branching line glues
  (`branchingPrecausality_glues`; `docs/GLUING-DESIGN.md`, § 4, step 1). **Not formalized**:
  design §2's T2 witness proper (without T2 carriers the branching line IS a minimal
  over-extension, so `CommonSubExtension` / `CommonOverExtension` must ask T2) — only the weaker
  rigidity failure into a non-T2 target is proved; and the long ray (size bound; no long line in
  mathlib). In the ETT reading, only "the candidate `ℝ` is not ETT-maximal" is proved; that no
  ETT-maximal development exists (or that uniqueness fails) is **not** proved.
* `Geometry` and `LocalModel` have **no inhabitant in this file** (kb/0011, kb/0012): their joint
  satisfiability is witnessed only by `CBG/FromModel` (package 11) and `Flat/CBG` (package 12).
  Before the gate closes, the flat `LocalModel` (`Y = Minkowski d`, `singY = ∅`, `G` the isometry
  groupoid, `regularChart := refl`) is to be checked field by field (gx or package 12).
* No field relates the causality of `restrict s W`, `transport e s` or the glued structure to the original
  one: `Geometry.causality_restrict` (`Pgcd`), `Geometry.le_transport_iff` and `lt_transport_iff` (`Bound`),
  and `pieceChart_of_isMor` (`Ppcm`) do.
* **`glue` is asked of Hausdorff, preconnected `Z` only** (T-abs-cbg-glue-hausdorff; checklist).
  Its two uses prove both facts before the structure: `exists_ppcmStr`, `exists_maxStr`.
* `Dev` carriers are types (open subsets as subtypes, `restrict`): a development is an object.
* **A2 since T-abs-hoist-cbg-geometry (DEC-197, DEC-311, DEC-190).** The former A2 fields
  `singularFlatAxioms` and `curvesExtend` are gone; the module imports no model. gx review, applied:
  C1 is Level B's (B3 asks the corrected bundle, DEC-64); C2: second countability a hypothesis, and
  the field `secondCountable_of_cauchy`; C4: `localUnique_sing` kept strong.
  Consumers: `CBG/Pgcd` (`causallyArcConnected`), `CBG/Corresponding` (all eight, through
  `kSide_future`/`kSide_past`), `CBG/NoCorresponding` (the monotony of `K^±`, Lemma 3.11),
  `CBG/Ppcm` (`tarentin`, density of `K^±`), `CBG/ETTSubExtension` (`causallyArcConnected`),
  `CBG/ETTSection4` (Geroch's Cauchy surface). The monotony of `K^±` and the density of `K⁺` are
  derived there (`Geometry.K_monotone`, `Geometry.K_dense`, `CBG/Corresponding`), not asked.
  The A2 fields are **not independent** (`CBG/SingularPast`): each of `tarentin` and `kPastDense`
  follows from the other and the remaining ones (`Causality.tarentin_of_KPastDenseOn`,
  `KPastDenseOn.of_tarentin`), and `timeFunction` from `tarentin`
  (`Causality.GloballyHyperbolic.hasTimeFunction`). They are kept, being what the proofs consume.
* **Size bound (§3.6) consistency**: every `Dev` carrier is SC and T2, hence T0 and of cardinality
  `≤ 𝔠`, so it embeds in `Set ℕ` as the design's `SmallDev` needs; the glued `M̄` re-enters `Dev`
  by `secondCountable_of_cauchy` (its Cauchy surface is the image of `M₀`'s, SC as a subspace of
  the SC `M₀`). `cbg` (`CBG/Maximal`) and `Dev.self` ask `[SecondCountableTopology M₀]`, necessary: `M₀`
  embeds openly in any development.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

namespace CBG

/-! ### Rigidity relative to a morphism predicate -/

section Rigid

variable {M : Type*} {N : Type*} [TopologicalSpace M]

/-- **Rigidity for a morphism predicate** `P` (`P V f`: `f` is a morphism on the open `V`): two
morphisms on a connected open `V` agreeing on a non-empty open `O ⊆ V` agree on `V`
(`prop:GX_liouville`, `these.tex:1476`; Sbierski Cor 3.2). -/
def IsRigidFor (P : Opens M → (M → N) → Prop) : Prop :=
  ∀ V : Opens M, IsConnected (V : Set M) → ∀ f g : M → N, P V f → P V g →
    ∀ O : Opens M, O ≤ V → (O : Set M).Nonempty → EqOn f g O → EqOn f g V

/-- `SubExtension.IsRigid` is `IsRigidFor` of the abstract morphisms. -/
theorem isRigid_iff_isRigidFor [TopologicalSpace N] {C : Causality M} {D : Causality N} :
    IsRigid C D ↔ IsRigidFor (IsEMorphismOn C D) :=
  Iff.rfl

end Rigid

/-! ### Level A -/

/-- **The data of a geometry**: a type of structures on every topological space, the causality a
structure generates, and the morphisms of structures defined on an open set. -/
structure PreGeometry where
  /-- The structures on `M` (Level B: a charted space with transitions in `G`). -/
  Str : ∀ (M : Type u) [TopologicalSpace M], Type u
  /-- The causality a structure generates (`these.tex:5729`). -/
  causality : ∀ {M : Type u} [TopologicalSpace M], Str M → Causality M
  /-- `IsMor s t W f`: `f` is a structure morphism on the open `W` (`these.tex:3173`). -/
  IsMor : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N],
    Str M → Str N → Opens M → (M → N) → Prop

/-- **Level A: what the CBG proof consumes** (design §2). Each field is justified, in its
docstring, by its use in the design's §3. -/
structure Geometry extends PreGeometry.{u} where
  /-- Sheaf law, restriction. §3.3 (candidates restricted to overlaps). -/
  isMor_mono : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W W' : Opens M} {f : M → N}, IsMor s t W f → W' ≤ W → IsMor s t W' f
  /-- Sheaf law, locality. §3.3 (`pgcdMap` on the union), §3.4 (`ψ ∪ φ` on `U ∪ O`). -/
  isMor_of_locally : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W : Opens M} {f : M → N},
    (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ IsMor s t V f) → IsMor s t W f
  /-- Identity. §1 (`Dev.self`), §3.7 (universality). -/
  isMor_id : ∀ {M : Type u} [TopologicalSpace M] (s : Str M) (W : Opens M), IsMor s s W id
  /-- Composition. §1 (`Dev.IsMorphism` composes), §3.7. -/
  isMor_comp : ∀ {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {s : Str M} {t : Str N} {r : Str P} {W : Opens M} {V : Opens N} {f : M → N} {g : N → P},
    IsMor t r V g → IsMor s t W f → MapsTo f W V → IsMor s r W (g ∘ f)
  /-- Congruence. §3.3, §3.4 (a map equal to a morphism on `W`). -/
  isMor_congr : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W : Opens M} {f g : M → N}, IsMor s t W f → EqOn f g W → IsMor s t W g
  /-- A structure morphism is an abstract `𝕄≥0`-morphism of the generated causalities
  (`ETT.tex:1849–1852`, DEC-17). Every causal argument of §3. -/
  isEMorphismOn_of_isMor : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {s : Str M} {t : Str N} {W : Opens M} {f : M → N},
    IsMor s t W f → IsEMorphismOn (causality s) (causality t) W f
  /-- The generated causality is absolutely minimal on every open set (kb/0014). §3.5 (the
  causality of the gluing is `Gluing.causality`, uniqueness by `LocalIsomorphism.unique`). -/
  absolutelyMinimalOn : ∀ {M : Type u} [TopologicalSpace M] (s : Str M) (W : Opens M),
    (causality s).AbsolutelyMinimalOn W
  /-- Inverse of an injective morphism, on the image. §3.3 (`c ∘ b⁻¹` in `prop:Cauchy_pgcd`),
  §3.7 (cocycle). -/
  isMor_inv : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [Nonempty M]
    {s : Str M} {t : Str N} {W : Opens M} {f : M → N} (h : IsMor s t W f), InjOn f W →
    IsMor t s ((isEMorphismOn_of_isMor h).imageOpens W le_rfl) (invFunOn f W)
  /-- The structure induced on an open subset. §3.3 (the MCGHD `pgcdOpens` as a development).
  Its causality is the restriction of `causality s` by `isMor_val`, `isEMorphismOn_of_isMor`,
  `absolutelyMinimalOn` and `LocalIsomorphism.unique`: `Geometry.causality_restrict` (`Pgcd`). -/
  restrict : ∀ {M : Type u} [TopologicalSpace M], Str M → (W : Opens M) → Str W
  /-- A map into `W` is a morphism into `restrict s W` iff it is one into `M`. §3.3 (the
  embedding of `M₀` into the MCGHD). -/
  isMor_corestrict_iff : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (s : Str M)
    (W : Opens M) (t : Str N) (V : Opens N) (g : N → W),
    IsMor t (restrict s W) V g ↔ IsMor t s V (Subtype.val ∘ g)
  /-- Transport along a homeomorphism. §3.6 (small skeleton, carriers in `Set ℕ`). -/
  transport : ∀ {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'],
    (M ≃ₜ M') → Str M → Str M'
  isMor_transport : ∀ {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M')
    (s : Str M), IsMor s (transport e s) ⊤ e
  /-- **Gluing**. Pieces `M i` open-embedded in a **Hausdorff, preconnected** `Z`, covering it,
  with transitions that are morphisms, glue to a structure on `Z` making every embedding a morphism.
  §3.5 (`ppcm`), §3.7 (`FamilyGlueData.Glued`). Not asked of a non-Hausdorff `Z`: time orientations
  do not glue there (checklist). `Z` may be empty, and is not known to be second countable: a
  model proves that from its own structure, if it needs it. The hypothesis `∃ φ : M i → M j` is unsatisfiable when `M j` is empty
  and `M i` is not; harmless, developments being non-empty. -/
  glue : ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] [PreconnectedSpace Z] {ι : Type u}
    (M : ι → Type u) [∀ i, TopologicalSpace (M i)] (s : ∀ i, Str (M i)) (e : ∀ i, M i → Z)
    (he : ∀ i, IsOpenEmbedding (e i)), (∀ z, ∃ i, z ∈ range (e i)) →
    (∀ i j, ∃ φ : M i → M j,
      IsMor (s i) (s j) ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) →
    ∃ t : Str Z, ∀ i, IsMor (s i) t ⊤ (e i)
  /-- **A1, rigidity** (`prop:GX_liouville`, `rem:CBG_analytique`), into Hausdorff targets
  (`not_isRigidFor_branchingLine`). §3.1 (Cor 3.2), §3.3, §3.7 (cocycle, uniqueness). -/
  rigid : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space N] (s : Str M)
    (t : Str N), IsRigidFor (IsMor s t)
  /-- The singular loci `sing_α`. §3.4 (`lem:corresponding_K`, BTZ points). -/
  sing : ∀ {M : Type u} [TopologicalSpace M], Str M → ℝ → Set M
  /-- Morphisms preserve the type of a point (`cor:model_corresponding`). §3.4. -/
  isMor_sing : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W : Opens M} {f : M → N}, IsMor s t W f → ∀ {x : M}, x ∈ W → ∀ {α : ℝ},
    0 ≤ α → (x ∈ sing s α ↔ f x ∈ sing t α)
  /-- **A2, causal arc-connectedness** (`cor:massA_cac`). Each A2 fact is asked of a **globally
  hyperbolic** admissible `M` (T2, connected, second countable), its only use. §3.1–§3.6. -/
  causallyArcConnected : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).CausallyArcConnected
  /-- **A2, tarentin** (`rem:sing_tarentin`): closed `≤` and `J^±(x)`. §3.4, §3.5. -/
  tarentin : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).Tarentin
  /-- **A2, push-up** (`cor:pushup_sing`). §3.4 (the `K^±`-calculus). -/
  pushUp : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).PushUp
  /-- **A2**, `Z⁺ = M` (`rem:btz_pas_tarentin`). §3.4 (`K⁺ = I⁺`; Lemma 3.11). -/
  stronglyTarentinFuture : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).StronglyTarentinFuture
  /-- **A2**, `Z⁻ ⊇ M ∖ sing₀` (`rem:btz_pas_tarentin`). §3.4 (`K⁻ = I⁻` off `sing₀`). -/
  stronglyTarentinPast : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).StronglyTarentinPastOff (sing s 0)
  /-- **A2**, `I⁻(p) = ∅` on `sing₀` (`defi:causal_E0`). §3.4 (`lem:corresponding_K`). -/
  chronalPastEmpty : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).ChronalPastEmptyOn (sing s 0)
  /-- **A2**, `K⁻(p) = J⁻(p) ∖ {p}` on `sing₀` (`prop:K_calcul` (c)). §3.4. -/
  kPast : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).KPastOn (sing s 0)
  /-- **A2**, `sing₀ ∩ J⁻(x) ⊆ closure K⁻(x)` (`prop:K_densite_sing`). §3.4, §3.5. -/
  kPastDense : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).KPastDenseOn (sing s 0)
  /-- **A2, a time function on every globally hyperbolic admissible spacetime** (design §6, round 2
  (1), gx 2026-11-01): a continuous `T : M → ℝ` strictly increasing along `≤`, the body of
  `Causality.HasTimeFunction` (`Causal.CurvesExtend`), definitionally: `𝔊.timeFunction s hGH` is a
  `(𝔊.causality s).HasTimeFunction`. Weaker than `Causality.IsTimeFunction`. §3.2 (Sbierski Lemma
  3.3, `IsCGHD.injOn`), hence §3.3, §3.5, §3.7. Derived from `LocalModel.timeFunction` at Level B.
  Implied by `tarentin` (`Causality.GloballyHyperbolic.hasTimeFunction`, `LevinTimeFunction`). -/
  timeFunction : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    ∃ T : M → ℝ, Continuous T ∧ ∀ x y, (causality s).le ⊤ x y → x ≠ y → T x < T y
  /-- **A2**: `J⁺(Σ) ∩ J⁻(p)` compact (R1). §3.4 (Lemmas 3.9, 3.11). -/
  isCompact_Jplus_inter_Jminus : ∀ {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] (s : Str M),
    (causality s).GloballyHyperbolic → ∀ S : Set M,
    (causality s).IsCauchySurface S → ∀ p : M,
      IsCompact ((causality s).Jplus ⊤ S ∩ (causality s).Jminus ⊤ {p})
  /-- **A2**, time-reversed form (no duality). §3.4. -/
  isCompact_Jminus_inter_Jplus : ∀ {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] (s : Str M),
    (causality s).GloballyHyperbolic → ∀ S : Set M,
    (causality s).IsCauchySurface S → ∀ p : M,
      IsCompact ((causality s).Jminus ⊤ S ∩ (causality s).Jplus ⊤ {p})
  /-- **A2, second countability from a Cauchy surface** (gx review C2): a globally hyperbolic
  admissible spacetime with a second-countable Cauchy surface is second countable (gx discharges
  it by the splitting `M ≅ S × ℝ`, `IsCausalFlow.exists_isCauchySplitting` / `geroch_sing_split`).
  §3.7 (package 10: the glued `M̄` is a `Dev`, its Cauchy surface the image of `M₀`'s); §3.6 (the
  size bound then applies to every development, carriers being SC and T2). -/
  secondCountable_of_cauchy : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (s : Str M), (causality s).GloballyHyperbolic → ∀ S : Set M, (causality s).IsCauchySurface S →
    SecondCountableTopology S → SecondCountableTopology M
  /-- **A3/A4, the restart at a future corresponding boundary point** (Sbierski Thm 3.6, `prop:Cauchy_non_max`):
  `U ⊆ M` is a common Cauchy sub-development of `M` and `N` with injective morphism `ψ`, `q` corresponds
  to `p ∈ ∂U`, and `J⁻(p) ∩ ∂U ∩ J⁺(Σ) = {p}` ((3.10), so `p ∈ J⁺(Σ)`). Then `ψ` extends to a morphism on
  an open `U' > U`, globally hyperbolic with `Σ` still Cauchy. A model proves it by local uniqueness on a
  slice inside `closure U`. `p ∈ U'` is not asked. §3.4 (`CGHDData.exists_extension`, its only use). -/
  restart_future : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : Str M) (t : Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : IsMor s t U ψ), InjOn ψ U →
    (causality s).GloballyHyperbolic → (causality t).GloballyHyperbolic →
    (causality s).GloballyHyperbolicOn U →
    (causality t).GloballyHyperbolicOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) →
    S ⊆ U → (causality s).IsCauchySurface S → (causality s).IsCauchySurfaceOn U S →
    (causality t).IsCauchySurface (ψ '' S) →
    (causality t).IsCauchySurfaceOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) →
      (causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (causality s).Jplus ⊤ S = {p} →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (causality s).GloballyHyperbolicOn U' ∧ (causality s).IsCauchySurfaceOn U' S
  /-- **A3/A4, the restart** at a past corresponding boundary point, `J⁺(p) ∩ ∂U ∩ J⁻(Σ) = {p}` (no time
  reversal). §3.4. -/
  restart_past : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : Str M) (t : Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : IsMor s t U ψ), InjOn ψ U →
    (causality s).GloballyHyperbolic → (causality t).GloballyHyperbolic →
    (causality s).GloballyHyperbolicOn U →
    (causality t).GloballyHyperbolicOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) →
    S ⊆ U → (causality s).IsCauchySurface S → (causality s).IsCauchySurfaceOn U S →
    (causality t).IsCauchySurface (ψ '' S) →
    (causality t).IsCauchySurfaceOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) →
      (causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (causality s).Jminus ⊤ S = {p} →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (causality s).GloballyHyperbolicOn U' ∧ (causality s).IsCauchySurfaceOn U' S

/-- **Gluing a germ**, from the sheaf laws of the morphisms alone (restriction, locality, congruence;
the form used before a `Geometry` exists, `CBG/GermGeometry`): a morphism `ψ` on `U` and a morphism `φ` on
`O` agreeing on `O ∩ U` give, on any open `U' ⊆ U ∪ O`, the morphism `ψ` on `U`, `φ` off `U`. -/
theorem PreGeometry.isMor_piecewise (𝔊 : PreGeometry.{u}) {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
    (hmono : ∀ {W W' : Opens M} {f : M → N}, 𝔊.IsMor s t W f → W' ≤ W → 𝔊.IsMor s t W' f)
    (hloc : ∀ {W : Opens M} {f : M → N},
      (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ 𝔊.IsMor s t V f) → 𝔊.IsMor s t W f)
    (hcongr : ∀ {W : Opens M} {f g : M → N}, 𝔊.IsMor s t W f → EqOn f g W → 𝔊.IsMor s t W g)
    {U O U' : Opens M} {ψ φ : M → N} [DecidablePred (· ∈ (U : Set M))] (hψ : 𝔊.IsMor s t U ψ)
    (hφ : 𝔊.IsMor s t O φ) (heq : EqOn φ ψ (O ⊓ U : Opens M)) (hU' : (U' : Set M) ⊆ U ∪ O) :
    𝔊.IsMor s t U' ((U : Set M).piecewise ψ φ) := by
  refine hloc fun x hx => ?_
  by_cases hxU : x ∈ (U : Set M)
  · exact ⟨U ⊓ U', inf_le_right, ⟨hxU, hx⟩, hcongr (hmono hψ inf_le_left)
      fun y hy => (piecewise_eq_of_mem _ _ _ hy.1).symm⟩
  · have hxO : x ∈ O := (hU' hx).resolve_left hxU
    refine ⟨O ⊓ U', inf_le_right, ⟨hxO, hx⟩, hcongr (hmono hφ inf_le_left)
      fun y hy => ?_⟩
    by_cases hyU : y ∈ (U : Set M)
    · rw [piecewise_eq_of_mem _ _ _ hyU]; exact heq ⟨hy.1, hyU⟩
    · rw [piecewise_eq_of_notMem _ _ _ hyU]

namespace Geometry

variable (𝔊 : Geometry.{u}) {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The inclusion of an open subset is a morphism. -/
theorem isMor_val (s : 𝔊.Str M) (W : Opens M) :
    𝔊.IsMor (𝔊.restrict s W) s ⊤ (Subtype.val : W → M) :=
  (𝔊.isMor_corestrict_iff s W (𝔊.restrict s W) ⊤ id).1 (𝔊.isMor_id _ ⊤)

/-- A morphism on `W` is a morphism on the open subset `W` seen as a space. -/
theorem IsMor.restrict {s : 𝔊.Str M} {t : 𝔊.Str N} {W : Opens M} {f : M → N}
    (hf : 𝔊.IsMor s t W f) : 𝔊.IsMor (𝔊.restrict s W) t ⊤ (f ∘ Subtype.val) :=
  𝔊.isMor_comp hf (𝔊.isMor_val s W) (fun x _ => x.2)

end Geometry

/-! ### Developments -/

section Dev

variable (𝔊 : PreGeometry.{u}) {M₀ : Type u} [TopologicalSpace M₀] (s₀ : 𝔊.Str M₀)

/-- **A Cauchy development of `M₀`** (design §1; `these.tex:6246`, Sbierski Def 2.1): an
admissible spacetime (Hausdorff, connected, a structure) with a Cauchy embedding of `M₀` which is
a structure morphism. -/
structure Dev where
  /-- The carrier. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [conn : ConnectedSpace carrier]
  /-- Second countable (gx review C2): a singular manifold is « séparé à base dénombrable »
  (`these.tex:1357`, gx `def:singular_manifold_locally_connected`), so `IsETTMaximal` quantifies
  over exactly gx's Cauchy-maximality competitors (B21 Lemma 2.3). Also the size bound (§3.6:
  SC + T0 ↪ `Set ℕ`) applies to every development. -/
  [sc : SecondCountableTopology carrier]
  /-- The structure. -/
  str : 𝔊.Str carrier
  /-- The embedding of `M₀`. -/
  emb : M₀ → carrier
  isCauchyEmbedding : IsCauchyEmbedding (𝔊.causality s₀) (𝔊.causality str) emb
  isMor : 𝔊.IsMor s₀ str ⊤ emb

attribute [instance] Dev.top Dev.t2 Dev.conn Dev.sc

variable {𝔊 s₀}

/-- A morphism of developments: a structure morphism commuting with the embeddings (Sbierski
Def 2.2; `these.tex:6363` for sub-extensions). -/
def Dev.IsMorphism (N N' : Dev 𝔊 s₀) (f : N.carrier → N'.carrier) : Prop :=
  𝔊.IsMor N.str N'.str ⊤ f ∧ f ∘ N.emb = N'.emb

/-- **Universality (DEC-59; Sbierski Thm 2.8)**: every development maps uniquely into `Mbar`. -/
def Dev.IsUniversal (Mbar : Dev 𝔊 s₀) : Prop :=
  ∀ N : Dev 𝔊 s₀, ∃! f : N.carrier → Mbar.carrier, N.IsMorphism Mbar f

/-- **The ETT/Barbot form of maximality**: every morphism out of `Mbar` is bijective. -/
def Dev.IsETTMaximal (Mbar : Dev 𝔊 s₀) : Prop :=
  ∀ (N : Dev 𝔊 s₀) (f : Mbar.carrier → N.carrier), Mbar.IsMorphism N f → Bijective f

end Dev

section DevGeometry

variable (𝔊 : Geometry.{u}) {M₀ : Type u} [TopologicalSpace M₀]

/-- `M₀` itself, as a development of itself. -/
def Dev.self [T2Space M₀] [ConnectedSpace M₀] [SecondCountableTopology M₀]
    (s₀ : 𝔊.Str M₀)
    (hGH : (𝔊.causality s₀).GloballyHyperbolic) {S : Set M₀}
    (hS : (𝔊.causality s₀).IsCauchySurface S) : Dev 𝔊.toPreGeometry s₀ where
  carrier := M₀
  str := s₀
  emb := id
  isCauchyEmbedding := ⟨hGH, hGH, IsEMorphism.id, injective_id, ⟨S, hS, by rwa [image_id]⟩⟩
  isMor := 𝔊.isMor_id s₀ ⊤

variable {𝔊}

/-- The identity is a morphism of developments. -/
theorem Dev.IsMorphism.id {s₀ : 𝔊.Str M₀} (N : Dev 𝔊.toPreGeometry s₀) :
    N.IsMorphism N id :=
  ⟨𝔊.isMor_id _ _, rfl⟩

/-- Morphisms of developments compose. -/
theorem Dev.IsMorphism.comp {s₀ : 𝔊.Str M₀} {N N' N'' : Dev 𝔊.toPreGeometry s₀}
    {f : N.carrier → N'.carrier} {g : N'.carrier → N''.carrier} (hg : N'.IsMorphism N'' g)
    (hf : N.IsMorphism N' f) : N.IsMorphism N'' (g ∘ f) :=
  ⟨𝔊.isMor_comp hg.1 hf.1 (fun _ _ => trivial), by rw [comp_assoc, hf.2, hg.2]⟩

/-- **Uniqueness up to unique isomorphism** (DEC-59; Sbierski Thm 2.8, « unique up to
isometry »; `theo:Cauchy_ext`, « unique à isomorphisme près »): two universal developments are
isomorphic by mutually inverse morphisms, each the unique morphism of its kind. No rigidity is
used. -/
theorem Dev.IsUniversal.unique {s₀ : 𝔊.Str M₀} {M₁ M₂ : Dev 𝔊.toPreGeometry s₀}
    (h₁ : M₁.IsUniversal) (h₂ : M₂.IsUniversal) :
    ∃ (f : M₁.carrier → M₂.carrier) (g : M₂.carrier → M₁.carrier),
      M₁.IsMorphism M₂ f ∧ M₂.IsMorphism M₁ g ∧ g ∘ f = id ∧ f ∘ g = id := by
  obtain ⟨f, hf, -⟩ := h₂ M₁
  obtain ⟨g, hg, -⟩ := h₁ M₂
  obtain ⟨i₁, -, hu₁⟩ := h₁ M₁
  obtain ⟨i₂, -, hu₂⟩ := h₂ M₂
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · rw [hu₁ _ (hg.comp hf), hu₁ _ (Dev.IsMorphism.id M₁)]
  · rw [hu₂ _ (hf.comp hg), hu₂ _ (Dev.IsMorphism.id M₂)]

/-- **Universal ⇒ ETT-maximal** (DEC-59, kb/0022): uses composition, identity and rigidity (A1)
on the connected Hausdorff target, `M₀` non-empty. -/
theorem Dev.IsUniversal.isETTMaximal [Nonempty M₀] {s₀ : 𝔊.Str M₀}
    {Mbar : Dev 𝔊.toPreGeometry s₀} (h : Mbar.IsUniversal) : Mbar.IsETTMaximal := by
  intro N f hf
  obtain ⟨g, hg, -⟩ := h N
  have hgf : g ∘ f = id := by
    obtain ⟨k, -, hk⟩ := h Mbar
    have h1 : Mbar.IsMorphism Mbar (g ∘ f) :=
      ⟨𝔊.isMor_comp hg.1 hf.1 (fun _ _ => trivial), by rw [comp_assoc, hf.2, hg.2]⟩
    have h2 : Mbar.IsMorphism Mbar id := ⟨𝔊.isMor_id _ _, rfl⟩
    rw [hk _ h1, hk _ h2]
  have hfg : f ∘ g = id := by
    have hV : IsConnected ((⊤ : Opens N.carrier) : Set N.carrier) := by
      rw [Opens.coe_top]; exact isConnected_univ
    let O := (𝔊.isEMorphismOn_of_isMor N.isMor).imageOpens ⊤ le_rfl
    have hO : (O : Set N.carrier).Nonempty :=
      ⟨N.emb (Classical.arbitrary M₀), Classical.arbitrary M₀, trivial, rfl⟩
    have heq : EqOn (f ∘ g) id O := by
      rintro _ ⟨x, -, rfl⟩
      show f (g (N.emb x)) = N.emb x
      rw [show g (N.emb x) = Mbar.emb x from congrFun hg.2 x]
      exact congrFun hf.2 x
    funext z
    exact 𝔊.rigid N.str N.str ⊤ hV (f ∘ g) id (𝔊.isMor_comp hf.1 hg.1 (fun _ _ => trivial))
      (𝔊.isMor_id _ _) O le_top hO heq (show z ∈ (⊤ : Opens N.carrier) from trivial)
  exact ⟨LeftInverse.injective (congrFun hgf), RightInverse.surjective (congrFun hfg)⟩

/-- **ETT-maximal ⇒ universal, given a universal development** (DEC-59: the ETT form is a
corollary): an ETT-maximal development receives a morphism from the universal one's universal
property, bijective by ETT-maximality, whose inverse is a morphism (`isMor_inv`). -/
theorem Dev.IsETTMaximal.isUniversal [Nonempty M₀] {s₀ : 𝔊.Str M₀}
    {M Mbar : Dev 𝔊.toPreGeometry s₀} (hM : M.IsETTMaximal) (hU : Mbar.IsUniversal) :
    M.IsUniversal := by
  obtain ⟨f, hf, -⟩ := hU M
  have hbij := hM Mbar f hf
  haveI : Nonempty M.carrier := ⟨M.emb (Classical.arbitrary M₀)⟩
  have hinv := 𝔊.isMor_inv hf.1 hbij.1.injOn
  have htop : (𝔊.isEMorphismOn_of_isMor hf.1).imageOpens ⊤ le_rfl = ⊤ := by
    apply SetLike.coe_injective
    rw [IsEMorphismOn.coe_imageOpens, Opens.coe_top, image_univ_of_surjective hbij.2,
      Opens.coe_top]
  rw [htop] at hinv
  set k := invFunOn f ((⊤ : Opens M.carrier) : Set M.carrier) with hk
  have hkf : k ∘ f = id := funext fun x =>
    hbij.1.injOn.leftInvOn_invFunOn (show x ∈ ((⊤ : Opens M.carrier) : Set M.carrier) from trivial)
  intro N
  obtain ⟨g, hg, hguniq⟩ := hU N
  refine ⟨k ∘ g, ⟨𝔊.isMor_comp hinv hg.1 (fun _ _ => trivial), ?_⟩, ?_⟩
  · rw [comp_assoc, hg.2, ← hf.2, ← comp_assoc, hkf, id_comp]
  · intro h' hh'
    have : f ∘ h' = g := hguniq _ ⟨𝔊.isMor_comp hf.1 hh'.1 (fun _ _ => trivial),
      by rw [comp_assoc, hh'.2, hf.2]⟩
    rw [← this, ← comp_assoc, hkf, id_comp]

end DevGeometry

/-! ### Why rigidity, Hausdorffness and a size bound: witnesses on the timelike line -/

section Witnesses

/-- **The causal pre-geometry**: structures are causalities, morphisms the abstract
`𝕄≥0`-morphisms `IsEMorphismOn` (DEC-17, ETT §4's reading). CBG fails for it (DEC-60):
`not_exists_isUniversal_halfLineDev`, `not_isETTMaximal_halfLineDev`. -/
def causalPreGeometry : PreGeometry.{u} where
  Str M _ := Causality M
  causality s := s
  IsMor s t W f := IsEMorphismOn s t W f

/-- A continuous strictly increasing map of `ℝ` is an abstract morphism of the timelike line
(generalises `OrderIso.isEMorphism_timelikeLine` of `SubExtension`). -/
theorem isEMorphism_timelikeLine_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (hc : Continuous f) : IsEMorphism timelikeLine timelikeLine f := by
  have hIcc : ∀ {x y : ℝ}, x ≤ y → f '' Icc x y = Icc (f x) (f y) := fun hxy =>
    hc.continuousOn.image_Icc_of_monotoneOn hxy (hf.monotone.monotoneOn _)
  have hopen : IsOpenMap f := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun z hz => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
    have hIoo : Ioo (f (x - ε / 2)) (f (x + ε / 2)) ⊆ f '' U := by
      intro w hw
      have : w ∈ f '' Icc (x - ε / 2) (x + ε / 2) := by
        rw [hIcc (by linarith)]; exact Ioo_subset_Icc_self hw
      obtain ⟨z, hz, rfl⟩ := this
      exact ⟨z, hsub hz, rfl⟩
    exact Filter.mem_of_superset (Ioo_mem_nhds (hf (by linarith)) (hf (by linarith))) hIoo
  refine
    { continuousOn := hc.continuousOn
      isOpen_image := fun V _ => hopen _ V.isOpen
      map_le := fun V U _ hmaps x y ⟨hxy, hsub⟩ => ⟨hf.monotone hxy, by
        rw [← hIcc hxy]; exact (image_mono hsub).trans (image_subset_iff.2 hmaps)⟩
      map_lt := fun V U _ hmaps x y ⟨hxy, hsub⟩ => ⟨hf hxy, by
        rw [← hIcc hxy.le]; exact (image_mono hsub).trans (image_subset_iff.2 hmaps)⟩
      locally := fun x _ => ⟨⊤, le_rfl, trivial, hf.injective.injOn,
        fun V' _ U hU y _ z _ => ?_⟩ }
  have key : ∀ {a b : ℝ}, a ≤ b → (Icc a b ⊆ (V' : Set ℝ) ↔ Icc (f a) (f b) ⊆ (U : Set ℝ)) :=
    fun hab => by rw [hU, ← hIcc hab, image_subset_image_iff hf.injective]
  constructor
  · show (y ≤ z ∧ Icc y z ⊆ (V' : Set ℝ)) ↔ (f y ≤ f z ∧ Icc (f y) (f z) ⊆ (U : Set ℝ))
    rw [hf.le_iff_le]; exact and_congr_right fun h => key h
  · show (y < z ∧ Icc y z ⊆ (V' : Set ℝ)) ↔ (f y < f z ∧ Icc (f y) (f z) ⊆ (U : Set ℝ))
    rw [hf.lt_iff_lt]; exact and_congr_right fun h => key h.le

/-- The embedding `x ↦ -e^{-x}` of the timelike line onto the half-line `]-∞, 0[`. -/
noncomputable def halfLineEmb (x : ℝ) : ℝ := -Real.exp (-x)

theorem halfLineEmb_strictMono : StrictMono halfLineEmb := fun a b hab => by
  simp only [halfLineEmb, neg_lt_neg_iff]; exact Real.exp_lt_exp.2 (by linarith)

theorem halfLineEmb_neg (x : ℝ) : halfLineEmb x < 0 := neg_neg_of_pos (Real.exp_pos _)

theorem halfLineEmb_isEMorphism : IsEMorphism timelikeLine timelikeLine halfLineEmb :=
  isEMorphism_timelikeLine_of_strictMono halfLineEmb_strictMono (by unfold halfLineEmb; fun_prop)

/-- **The half-line development**: the timelike line `M₀ = ℝ` Cauchy-embedded in `ℝ` onto
`]-∞, 0[`, a development for `causalPreGeometry`. -/
noncomputable def halfLineDev : Dev causalPreGeometry.{0} (M₀ := ℝ) timelikeLine where
  carrier := ℝ
  str := (timelikeLine : Causality ℝ)
  emb := halfLineEmb
  isCauchyEmbedding := ⟨timelikeLine_globallyHyperbolic, timelikeLine_globallyHyperbolic,
    halfLineEmb_isEMorphism, halfLineEmb_strictMono.injective,
    ⟨{0}, timelikeLine_isCauchySurface_zero, by
      rw [image_singleton]; exact timelikeLine_isCauchySurface_singleton _⟩⟩
  isMor := halfLineEmb_isEMorphism

theorem kinkIso_halfLineEmb (x : ℝ) : kinkIso (halfLineEmb x) = halfLineEmb x := by
  rw [kinkIso_apply, if_pos (halfLineEmb_neg x).le]

/-- **Without rigidity there is no universal development** (design §2; DEC-60): for
`causalPreGeometry`, the half-line development has no universal development. If `f` were the
unique morphism into one, `f ∘ kinkIso` would be another (`kinkIso` fixes `]-∞, 0[`), so
`f 1 = f 2`; then `f` is constant on `[1, 2]` (the target is causal), against its local
injectivity. -/
theorem not_exists_isUniversal_halfLineDev :
    ¬ ∃ Mbar : Dev causalPreGeometry.{0} (M₀ := ℝ) timelikeLine, Mbar.IsUniversal := by
  rintro ⟨Mbar, hM⟩
  obtain ⟨f, ⟨hfmor, hfemb⟩, huniq⟩ := hM halfLineDev
  change ℝ → Mbar.carrier at f
  have hf : IsEMorphism timelikeLine Mbar.str f := hfmor
  have hg : halfLineDev.IsMorphism Mbar (f ∘ kinkIso) := by
    refine ⟨IsEMorphism.comp hf (OrderIso.isEMorphism_timelikeLine kinkIso), ?_⟩
    rw [← hfemb]
    funext x
    show f (kinkIso (halfLineEmb x)) = f (halfLineEmb x)
    rw [kinkIso_halfLineEmb]
  have h21 : f 2 = f 1 := by
    have := congrFun (huniq _ hg) (1 : ℝ)
    have h1 : kinkIso 1 = 2 := by rw [kinkIso_apply, if_neg (by norm_num)]; norm_num
    simpa [h1] using this
  have hcaus : (Mbar.str : Causality Mbar.carrier).IsCausal :=
    Mbar.isCauchyEmbedding.globallyHyperbolic_target.1
  have hconst : ∀ t ∈ Icc (1 : ℝ) 2, f t = f 1 := by
    intro t ht
    have hle : ∀ a b : ℝ, a ≤ b → (Mbar.str : Causality Mbar.carrier).le ⊤ (f a) (f b) :=
      fun a b hab => hf.map_le ⊤ ⊤ le_rfl (fun _ _ => trivial)
        (show timelikeLine.le ⊤ a b from ⟨hab, fun _ _ => trivial⟩)
    exact hcaus (h21 ▸ hle t 2 ht.2) (hle 1 t ht.1)
  obtain ⟨V, -, hxV, hinj, -⟩ := hf.locally (3 / 2) trivial
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen (3 / 2) hxV
  set t : ℝ := 3 / 2 + min (ε / 2) (1 / 4) with ht
  have hmin : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hmin' : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hmin'' : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
  have htV : t ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have htI : t ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have h32 : (3 / 2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have := hinj htV hxV ((hconst t htI).trans (hconst _ h32).symm)
  linarith

/-- The map `x ↦ x` (`x ≤ 0`), `x ↦ arctan x` (`x > 0`): a non-surjective Cauchy self-embedding
of the line fixing `]-∞, 0]` (the 1-D form of the DEC-45 finding). -/
noncomputable def arctanSelf (x : ℝ) : ℝ := if x ≤ 0 then x else Real.arctan x

theorem arctanSelf_strictMono : StrictMono arctanSelf := by
  intro a b hab
  unfold arctanSelf
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · rw [if_pos ha, if_pos hb]; exact hab
  · rw [if_pos ha, if_neg hb]
    exact ha.trans_lt (Real.arctan_pos.2 (lt_of_not_ge hb))
  · exact absurd (hab.le.trans hb) ha
  · rw [if_neg ha, if_neg hb]; exact Real.arctan_strictMono hab

theorem arctanSelf_continuous : Continuous arctanSelf :=
  Continuous.if_le continuous_id Real.continuous_arctan continuous_id continuous_const
    (fun x hx => by simp [hx])

theorem arctanSelf_not_surjective : ¬ Surjective arctanSelf := by
  intro h
  obtain ⟨x, hx⟩ := h 2
  unfold arctanSelf at hx
  split_ifs at hx with h0
  · linarith
  · have := Real.arctan_lt_pi_div_two x
    linarith [Real.pi_le_four]

/-- `arctanSelf` is a morphism of the half-line development into itself. -/
theorem isMorphism_arctanSelf : halfLineDev.IsMorphism halfLineDev arctanSelf := by
  refine ⟨isEMorphism_timelikeLine_of_strictMono arctanSelf_strictMono arctanSelf_continuous, ?_⟩
  funext x
  show arctanSelf (halfLineEmb x) = halfLineEmb x
  rw [arctanSelf, if_pos (halfLineEmb_neg x).le]

/-- `arctanSelf` is a **non-surjective Cauchy self-embedding** of the timelike line
(`IsCauchyEmbedding`: `{0}` is sent to the Cauchy surface `{0}`). -/
theorem isCauchyEmbedding_arctanSelf :
    IsCauchyEmbedding timelikeLine timelikeLine arctanSelf :=
  ⟨timelikeLine_globallyHyperbolic, timelikeLine_globallyHyperbolic,
    isEMorphism_timelikeLine_of_strictMono arctanSelf_strictMono arctanSelf_continuous,
    arctanSelf_strictMono.injective,
    ⟨{0}, timelikeLine_isCauchySurface_zero, by
      rw [image_singleton]; exact timelikeLine_isCauchySurface_singleton _⟩⟩

/-- **Without rigidity the obvious candidate is not maximal** (the arctan self-embedding): the
half-line development `ℝ` is not ETT-maximal for `causalPreGeometry`. -/
theorem not_isETTMaximal_halfLineDev : ¬ halfLineDev.IsETTMaximal :=
  fun h => arctanSelf_not_surjective (h halfLineDev arctanSelf isMorphism_arctanSelf).2

/-- **Rigidity fails for `causalPreGeometry`** (`timelikeLine_not_isRigid`), though `ℝ` is
Hausdorff. -/
theorem not_isRigidFor_causalPreGeometry :
    ¬ IsRigidFor (causalPreGeometry.{0}.IsMor (M := ℝ) (N := ℝ) timelikeLine timelikeLine) :=
  timelikeLine_not_isRigid

/-! #### The branching line: rigidity needs a Hausdorff target -/

/-- The inclusion of `]-∞, 0[` in `ℝ`. -/
abbrev branchInc : ↥(Iio (0 : ℝ)) → ℝ := Subtype.val

/-- **The branching line** (`ETT.tex:1312–1314`): two copies of the timelike line glued along
`]-∞, 0[`. -/
abbrev BranchingLine : Type := Gluing branchInc branchInc

theorem isOpenEmbedding_branchInc : IsOpenEmbedding branchInc :=
  isOpen_Iio.isOpenEmbedding_subtypeVal

/-- The two zeros form a pair of `Cdist`: distinct, not separated. -/
theorem branchingLine_mem_Cdist : ((0 : ℝ), (0 : ℝ)) ∈ Gluing.Cdist branchInc branchInc := by
  rw [Gluing.Cdist_eq isOpenEmbedding_branchInc isOpenEmbedding_branchInc]
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by rw [closure_Iio]; exact self_mem_Iic
    refine map_mem_closure (f := fun t : ℝ => (t, t)) (by fun_prop) h0 ?_
    intro t ht
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    have : t = 0 := (Prod.mk.inj h).1
    exact (lt_irrefl (0 : ℝ)) (this ▸ ht)

/-- The branching line is not Hausdorff. -/
theorem branchingLine_not_t2Space : ¬ T2Space BranchingLine := by
  rw [Gluing.t2Space_iff_Cdist_eq_empty isOpenEmbedding_branchInc isOpenEmbedding_branchInc]
  exact (Set.nonempty_of_mem branchingLine_mem_Cdist).ne_empty

/-- The two timelike lines agree along `]-∞, 0[`. -/
theorem branchingLine_compatibleAlong :
    Gluing.CompatibleAlong branchInc branchInc timelikeLine timelikeLine := by
  intro V₁ V₂ h₁ h₂ hpre u u'
  have hV : V₁ = V₂ := by
    apply SetLike.coe_injective
    ext x
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := h₁ hx
      have : w ∈ branchInc ⁻¹' (V₂ : Set ℝ) := hpre ▸ hx
      exact this
    · intro hx
      obtain ⟨w, rfl⟩ := h₂ hx
      have : w ∈ branchInc ⁻¹' (V₁ : Set ℝ) := hpre.symm ▸ hx
      exact this
  subst hV
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The precausality of the branching line (`Gluing.precausality`). -/
noncomputable def branchingPrecausality : Precausality BranchingLine :=
  Gluing.precausality isOpenEmbedding_branchInc isOpenEmbedding_branchInc
    timelikeLine.toPrecausality timelikeLine.toPrecausality

/-- **The branching line glues**, though it is not Hausdorff: the gluing of `branchingCausality`. -/
theorem branchingPrecausality_glues : branchingPrecausality.Glues :=
  Gluing.precausality_glues _ _ timelikeLine_absolutelyMinimalOn timelikeLine_absolutelyMinimalOn

/-- The causality of the branching line (`Gluing.causality`). -/
noncomputable def branchingCausality : Causality BranchingLine :=
  Gluing.causality isOpenEmbedding_branchInc isOpenEmbedding_branchInc timelikeLine timelikeLine

theorem branchingCausality_toPrecausality :
    branchingCausality.toPrecausality = branchingPrecausality := rfl

/-- The two inclusions of `ℝ` in the branching line are abstract morphisms. -/
theorem isEMorphism_branching_ι₁ :
    IsEMorphism timelikeLine branchingCausality (Gluing.ι₁ branchInc branchInc) :=
  isEMorphism_iff.2 ⟨Gluing.strongMorphism_ι₁ branchingLine_compatibleAlong,
    Gluing.localIsomorphism_ι₁ branchingLine_compatibleAlong⟩

theorem isEMorphism_branching_ι₂ :
    IsEMorphism timelikeLine branchingCausality (Gluing.ι₂ branchInc branchInc) :=
  isEMorphism_iff.2 ⟨Gluing.strongMorphism_ι₂ branchingLine_compatibleAlong,
    Gluing.localIsomorphism_ι₂ branchingLine_compatibleAlong⟩

/-- **Rigidity needs a Hausdorff target** (why `Geometry.rigid` asks `[T2Space N]` and `Dev`
carriers are Hausdorff): any morphism predicate admitting the two inclusions `ι₁, ι₂ : ℝ →`
branching line — open embeddings, read as the identity in each other's charts, so local
isometries of any translation structure — fails rigidity: they agree on `]-∞, 0[` and differ at
`0`. -/
theorem not_isRigidFor_branchingLine (P : Opens ℝ → (ℝ → BranchingLine) → Prop)
    (h₁ : P ⊤ (Gluing.ι₁ branchInc branchInc)) (h₂ : P ⊤ (Gluing.ι₂ branchInc branchInc)) :
    ¬ IsRigidFor P := by
  intro h
  have := h ⊤ (by rw [Opens.coe_top]; exact isConnected_univ) _ _ h₁ h₂ ⟨Iio 0, isOpen_Iio⟩
    le_top ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩
    (fun x (hx : x < 0) => Gluing.ι₁_j₁ (j₁ := branchInc) (j₂ := branchInc) ⟨x, hx⟩)
    (show (0 : ℝ) ∈ ((⊤ : Opens ℝ) : Set ℝ) from trivial)
  exact branchingLine_mem_Cdist.2 this

/-- In particular for the abstract morphisms into the branching line. -/
theorem not_isRigidFor_branchingCausality :
    ¬ IsRigidFor (IsEMorphismOn timelikeLine branchingCausality) :=
  not_isRigidFor_branchingLine _ isEMorphism_branching_ι₁ isEMorphism_branching_ι₂

end Witnesses

end CBG

end Causal
