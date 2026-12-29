import GX.Topology.AnnulusDisk
import GX.BBS.HSPosposBothAssembly
import GX.Lorentz.ThierryExtreme

/-!
# A closed causal HS-surface with the hypotheses of `bbsprop:hyphyp`, « positive » left out, for which its conclusion fails

Research target `T-bbs-pospos-counterexample` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N62
§ 1), for `bbsprop:hyphyp` and the first sentence of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2063, l.2160–2172). **No label is marked**: this file
does not prove `bbsprop:hyphyp`, and which finding it gives on either label waits on OQ-179. 0
`sorry`, standard axioms only.

> Let $\Sigma$ be a positive, causal singular HS-surface. Let $T$ be a de Sitter component of
> $\Sigma$ adjacent to a hyperbolic region $H$ along a circle of photons $C$. If the completion
> $\bar{H}$ of $H$ is not homeomorphic to the disk, then either $T$ is a disk containing exactly one
> BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the disjoint union of $C$ and one
> extreme BTZ-like singularity. (l.2058–2062)

> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive
> causal HS-surface. (l.1862)

> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. (l.1941–1942)

> In Proposition~\ref{pro.hyphyp} the positivity hypothesis is necessary. (l.2162)

## The two readings of « positive » (OQ-179, open)

The two facts proved, on one surface, are `A.IsPositive` and `¬ A.IsPositiveGlue`. The author has
not said which convention is meant, and this file takes no side (evidence: SCOPE (g)).
* If « positive » is `IsPositiveGlue`, the convention of record (DEC-232, DEC-250 (b): holonomy =
  gluing map; l.1445–1447), the surface lacks that hypothesis alone: it would be an example of what
  l.2162 asserts.
* If « positive » is `IsPositive`, the literal reading of l.896 with l.919–921, the surface has every
  printed hypothesis: it would be a counterexample to l.2058–2062 as printed.

## Main declarations (namespace `GX.HyphypNonPositive`)

* **The proposition, clause by clause**, on any `A : GX.SingularHSStructure M`: `hypCompletion` (`H̄`),
  `IsClosedCausalHSSurface` (l.1862 without « positive »), `HyphypHyps A T H C` (the hypotheses
  without « positive »), `HyphypConcl A T C` (the conclusion).
* **Headline** `exists_conclusionFails` (every `ζ > 0`, `λ < −tanh(ζ/4)`): the completed double `S̄₂`
  of `GX.PosposBothAssembly.pospos_both_assembly` satisfies `ConclusionFails`, a structure whose
  fields say: `HyphypHyps` holds and `HyphypConcl` fails for **every** de Sitter region `T`, **every**
  hyperbolic region `H` and **every** `C` along which they are adjacent; each `T` is adjacent to each
  `H`; `H̄ = H` is an open annulus; `IsPositive` and not `IsPositiveGlue`. The conclusion fails with
  room: no point is BTZ-like or extreme BTZ-like (`not_isBTZLikeAt`), and `frontier T ≠ insert x C`
  for every point `x` whatever its type (`frontier_ne`). `conclusionFails_of_assembled` is the same
  for every cut chart `D` and every `Ψ` of `GX.PosposBothAssembly.Assembled`.
* `hyphyp_statement_of_record`: the same for one `(M, A)`, with the predicates written out.
* `not_isOpenDisk_of_isOpenAnnulus`: `GX.IsOpenAnnulus` and `GX.IsOpenDisk` exclude each other.
* **Instance** `exists_conclusionFails_one`: `ζ = 1`, `λ = −1`.
* **Sanity check of the predicates on surfaces positive in both readings**: `btz_hyphyp`
  (`exists_btz_hyphyp`): on the suspension of a BTZ-like circle the hypotheses and the conclusion
  hold together, by its first alternative; `extreme_hyphyp` (`exists_extreme_hyphyp`): on the
  suspension of an extreme BTZ-like circle the conclusion holds by its second alternative, and
  `H̄ = insert (−p̄) H ≠ H` is a disc.

## Hypothesis checklist

| BBS | here |
|---|---|
| « closed (compact without boundary) connected » (l.1862) | ✓ `IsClosedCausalHSSurface`; Hausdorff and without boundary through `IsSingularHSSurface` |
| « an oriented surface » (l.949, in the definition of a singular HS-surface) | ⚠ not a clause of `IsSingularHSSurface`, not formalized. Argument: off the singular set the chart changes are in `SO₀(1,2)`, connected, so they preserve an orientation of `HS²`; the singular set is discrete in a surface, so the orientation extends over it |
| « causal » (l.1862, l.2058) | ✓ `GX.SingularHSStructure.IsCausal` (`bbsdef:Hcausal`; SCOPE (c)) |
| « positive » (l.1862, l.2058) | ✗ left out of `HyphypHyps`; `IsPositive ∧ ¬ IsPositiveGlue` in the conclusion of the theorem |
| « a de Sitter component », « a hyperbolic region » | ✓ `T ∈ A.dsRegions`, `H ∈ A.hypRegions b`, either sign |
| « adjacent [...] along a circle of photons $C$ » | ✓ DEC-314 (a): `GX.PosposBothAssembly.IsAdjacentAlong` |
| « the completion $\bar{H}$ » (l.1941–1942) | ✓ DEC-314 (b): `hypCompletion`; that it is open is `GX.PhotonSides.isOpen_hypCompletion` (`GX.BBS.HSPhotonSides`) |
| « not homeomorphic to the disk » | ✓ `¬ Nonempty (H̄ ≃ₜ EuclideanSpace ℝ (Fin 2))` (DEC-314 (c)); it implies `¬ IsOpenDisk H̄` |
| « $T$ is a disk containing exactly one BTZ-like singularity » | ✓ `IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x` |
| « the boundary of $T$ in $\Sigma$ is the disjoint union of $C$ and one extreme BTZ-like singularity » | ✓ `∃ x ∉ C, A.IsExtremeBTZLikeAt x ∧ frontier T = insert x C`, either sign |
| « either ... or » | ✓ inclusive `∨`, the weaker conclusion |
| `ζ > 0`, `λ < −tanh(ζ/4)` | ✓ carried by the theorem |

## SCOPE (disclosed)

* **(a)** `bbsprop:hyphyp` is not proved here in any reading. With `IsPositiveGlue` and the points of
  `T` over `dS²` of degree `2` of non-trivial holonomy added to `HyphypHyps A T H C`, `HyphypConcl A T C`
  is `GX.HyphypTachyon.hyphypConcl_of_hyps`.
* **(b)** The remark's surface has the surgery in one de Sitter component (l.2165); `S̄₂` has it in both
  (DEC-297). Which sign of `λ` is the printed « negative way » (l.2169) is not decided.
* **(c)** Causality is the library's: a causal curve stays off the singular set by definition
  (`GX.BBS.HSPosposBothAssembly` SCOPE (c)).
* **(d)** The homeomorphism type of the de Sitter regions `T` of `S̄₂` is not determined. It is not
  needed: the first alternative fails because `T` contains no BTZ-like point.
* **(e)** In `btz_hyphyp` one pair `(T, H)` is treated, the de Sitter disc containing `p̄`.
* **(f)** On `S̄₂` the circles of adjacency given by `GX.PosposBothAssembly.Assembled.adjacent` each
  pass through one singular point, light-like of degree `2`. The paper allows it: a photon may be
  singular (l.1867–1868), « $C$ contains light-like singularities » (l.1896), « every light-like
  singularity in $C$ » (l.2074).
* **(g) Evidence on OQ-179, not a decision.** *Lean:* on `S̄₂`, `IsPositiveGlue` iff `0 < λ`,
  `IsPositive` iff `λ < 0`, causal iff `λ < −tanh(ζ/4)`
  (`GX.PosposBothAssembly.Assembled.isPositiveGlue_iff`, `.isPositive_iff`, `.isCausal_iff`). So the
  parameters that destroy the closed causal curves are all `IsPositive` and none is
  `IsPositiveGlue`. *Reading of the text:* the remark says that the positive way keeps two CCC and
  that the negative way, with a big enough parabolic element, destroys the closed leaves
  (l.2167–2171); this agrees with `IsPositiveGlue` and not with `IsPositive`. The proof uses the
  sign at l.2131–2146: the surgeries are positive by the rules of l.1299–1310, « the deviation of $f$
  with respect to $f'$ is in the past direction », and this traps the leaf. The surgeries of
  l.1286–1293 (space-like: a curve reaching the cut at `x` continues from `γx`; positive iff `γx`
  is in the past of `x`) and l.1445–1447 (light-like: the same criterion) have this sign, which is
  the one of record, `IsPositiveGlue`. The definition read literally goes the other way
  (l.896–901, l.915, l.919–921: `g x ≥ x`, `g` in the generator `δᵏ g` of the group of the
  quotient): it is `IsPositive`. The criterion of l.1290–1293 is proved in `GX.BBS.AdSCutGlue`
  at the geodesic of record, as printed for `IsPositiveGlue` and with « future » for `IsPositive`
  (`GX.CutGlueAdS.IsCutLine.criterion`), and that of l.1446–1447 in the same way, for every light-like
  geodesic (`GX.PhotonCut.cut_every`); none of the other identifications of the text is formalized, nor is the
  step l.2131–2146.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; the strict
`GX.BBS.HSPosposBothAssembly`, `GX.Lorentz.ThierryRealised`, `GX.Lorentz.ThierryExtreme`, and
`GX.Topology.AnnulusDisk`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace HyphypNonPositive

open GX.PosposBothAssembly

/-! ## 0. Open annuli and open discs -/

/-- **An open annulus is not an open disc** (DEC-293's `GX.IsOpenAnnulus`, `GX.IsOpenDisk`). -/
theorem not_isOpenDisk_of_isOpenAnnulus {M : Type*} [TopologicalSpace M] {U : Set M}
    (h : IsOpenAnnulus U) : ¬ IsOpenDisk U :=
  fun h' => AnnulusDisk.not_plane_of_annulus h.2 h'.2

/-- **Instance**: the de Sitter part `dS²` of `HS²`, an open annulus, is not an open disc. -/
theorem not_isOpenDisk_deSitter : ¬ IsOpenDisk (HS.piece 2 .deSitter) :=
  not_isOpenDisk_of_isOpenAnnulus ⟨HS.isOpen_deSitter, ⟨HS.deSitterHomeomorphAnnulus⟩⟩

/-! ## 1. The proposition's hypotheses and conclusion, clause by clause -/

section Predicates

variable {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)

/-- **The completion `H̄` of a hyperbolic region** (l.1941–1942, DEC-314 (b)): « $H$ and all
cuspidal singularities contained in the closure of $H$ », a cuspidal singularity (l.884–890) being a
point with a link at `p̄` of type `.cuspidal b`, of either sign `b`. -/
def hypCompletion (H : Set M) : Set M :=
  H ∪ {x | x ∈ closure H ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
    A.IsApexLink x C ∧ ∃ b : Bool, C.HasType (.cuspidal b)}

/-- **The hypotheses on `Σ` without « positive »** (l.1862 for the whole section, l.2058): « a closed
(compact without boundary) connected [...] causal HS-surface ». Hausdorff and without boundary are
part of `IsSingularHSSurface` (through `IsTopologicalSurface`). -/
structure IsClosedCausalHSSurface : Prop where
  /-- « singular HS-surface » (l.2058) -/
  isSingularHSSurface : IsSingularHSSurface M A
  /-- « closed (compact without boundary) » (l.1862) -/
  compactSpace : CompactSpace M
  /-- « connected » (l.1862) -/
  connectedSpace : ConnectedSpace M
  /-- « causal » (l.1862, l.2058), `bbsdef:Hcausal` -/
  isCausal : A.IsCausal

/-- **The hypotheses of `bbsprop:hyphyp` without « positive »** (l.2058–2060, with l.1862), for a de
Sitter region `T`, a hyperbolic region `H` and a circle of photons `C`. -/
structure HyphypHyps (T H C : Set M) : Prop where
  /-- « Let $\Sigma$ be a [...] causal singular HS-surface », closed and connected (l.1862) -/
  surface : IsClosedCausalHSSurface A
  /-- « Let $T$ be a de Sitter component of $\Sigma$ » -/
  mem_dsRegions : T ∈ A.dsRegions
  /-- « a hyperbolic region $H$ », future or past -/
  mem_hypRegions : ∃ b : Bool, H ∈ A.hypRegions b
  /-- « adjacent to a hyperbolic region $H$ along a circle of photons $C$ » (DEC-314 (a)) -/
  adjacent : IsAdjacentAlong A T H C
  /-- « the completion $\bar{H}$ of $H$ is not homeomorphic to the disk » (DEC-314 (b), (c)) -/
  completion_not_disk : ¬ Nonempty (hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- **The conclusion of `bbsprop:hyphyp`** (l.2061–2062): « either $T$ is a disk containing exactly
one BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the disjoint union of $C$ and one
extreme BTZ-like singularity ». « Either ... or » is the inclusive `∨`; the boundary is the
topological one, `frontier T`. -/
def HyphypConcl (T C : Set M) : Prop :=
  (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∨
    ∃ x, x ∉ C ∧ A.IsExtremeBTZLikeAt x ∧ frontier T = insert x C

variable {A}

theorem subset_hypCompletion (H : Set M) : H ⊆ hypCompletion A H := subset_union_left

/-- Without a cuspidal singularity in `closure H`, `H̄ = H`. -/
theorem hypCompletion_eq_self {H : Set M} (h : ∀ x ∈ closure H, ∀ (L : Type)
    (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C →
      ∀ b : Bool, ¬ C.HasType (.cuspidal b)) : hypCompletion A H = H := by
  refine union_eq_left.2 ?_
  rintro x ⟨hx, L, _, C, hC, b, hb⟩
  exact (h x hx L inferInstance C hC b hb).elim

/-- **The conclusion fails as soon as `Σ` has no BTZ-like and no extreme BTZ-like point**, whatever
`T` and `C` are. -/
theorem not_hyphypConcl (h : ∀ x, ¬ A.IsBTZLikeAt x ∧ ¬ A.IsExtremeBTZLikeAt x) (T C : Set M) :
    ¬ HyphypConcl A T C := by
  rintro (⟨-, x, ⟨-, hx⟩, -⟩ | ⟨x, -, hx, -⟩)
  · exact (h x).1 hx
  · exact (h x).2 hx

/-- Photons are not in a de Sitter region. -/
theorem disjoint_photonPart_of_mem_dsRegions {T : Set M} (hT : T ∈ A.dsRegions) :
    Disjoint T A.photonPart := by
  obtain ⟨x, hx, rfl⟩ := hT
  exact Set.disjoint_left.2 fun y hy hp =>
    hp (Or.inr (connectedComponentIn_subset _ _ hy))

/-- **A de Sitter region adjacent along two distinct circles of photons does not have a circle of
photons and one point as boundary**: for `Z₁ ≠ Z₂`, `frontier T ≠ insert x C` for every circle `C`
along which `T` is adjacent to something and **every** point `x`, of any type. -/
theorem frontier_ne_insert {T H₁ H₂ H Z₁ Z₂ C : Set M} (hT : T ∈ A.dsRegions)
    (h₁ : IsAdjacentAlong A T H₁ Z₁) (h₂ : IsAdjacentAlong A T H₂ Z₂) (hne : Z₁ ≠ Z₂)
    (hC : IsAdjacentAlong A T H C) (x : M) : frontier T ≠ insert x C := by
  have key : ∀ {H' Z : Set M}, IsAdjacentAlong A T H' Z → Z ≠ C → frontier T ≠ insert x C := by
    intro H' Z hZ hZC hf
    have hZf : Z ⊆ frontier T := fun z hz => by
      refine ⟨(hZ.subset hz).1, fun hi => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hZ.component
      exact Set.disjoint_left.1 (disjoint_photonPart_of_mem_dsRegions hT) (interior_subset hi)
        (connectedComponentIn_subset _ _ hz)
    have hd : Disjoint Z C := by
      refine Set.disjoint_left.2 fun z hz hz' => hZC ?_
      obtain ⟨y, hy, rfl⟩ := hZ.component
      obtain ⟨y', hy', rfl⟩ := hC.component
      rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']
    have hs : Z ⊆ {x} := fun z hz => by
      have := hZf hz
      rw [hf] at this
      exact this.resolve_right (Set.disjoint_left.1 hd hz)
    obtain ⟨e⟩ := hZ.circle
    have h1 : e.symm 1 = e.symm (-1) := Subtype.ext
      ((hs (e.symm 1).2).trans (hs (e.symm (-1)).2).symm)
    have h2 := congrArg (Subtype.val : Circle → ℂ) (e.symm.injective h1)
    norm_num at h2
  by_cases h : Z₁ = C
  · exact key h₂ fun h' => hne (h.trans h'.symm)
  · exact key h₁ h

end Predicates

/-! ## 2. The surface `S̄₂` for `λ < −tanh(ζ/4)` -/

section Example

/-- **What is proved of the surface**: it satisfies every hypothesis of `bbsprop:hyphyp` but «
positive », for every pair of regions, the conclusion fails for every pair, and « positive » holds
in one of the two readings of OQ-179 and fails in the other. -/
structure ConclusionFails {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) : Prop where
  /-- closed, connected, causal singular HS-surface -/
  surface : IsClosedCausalHSSurface A
  /-- there are de Sitter regions: exactly two -/
  dsRegions_ncard : A.dsRegions.ncard = 2
  /-- there are hyperbolic regions: exactly one of each sign -/
  hypRegions_eq : ∀ b : Bool, ∃ H, A.hypRegions b = {H}
  /-- every de Sitter region is adjacent to every hyperbolic region along some circle of photons -/
  exists_adjacent : ∀ T ∈ A.dsRegions, ∀ b : Bool, ∀ H ∈ A.hypRegions b,
    ∃ C, IsAdjacentAlong A T H C
  /-- the hypotheses hold for every adjacent pair and every circle of adjacency -/
  hyps : ∀ T ∈ A.dsRegions, ∀ b : Bool, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
    HyphypHyps A T H C
  /-- the conclusion fails for every adjacent pair and every circle of adjacency -/
  not_concl : ∀ T ∈ A.dsRegions, ∀ b : Bool, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
    ¬ HyphypConcl A T C
  /-- no cuspidal singularity: `H̄ = H`, an open annulus, hence not a disc -/
  completion : ∀ b : Bool, ∀ H ∈ A.hypRegions b, hypCompletion A H = H ∧ IsOpenAnnulus H
  /-- no point is BTZ-like, none is extreme BTZ-like -/
  not_isBTZLikeAt : ∀ x, ¬ A.IsBTZLikeAt x ∧ ¬ A.IsExtremeBTZLikeAt x
  /-- the boundary of `T` is not `C` and one point, whatever the type of the point -/
  frontier_ne : ∀ T ∈ A.dsRegions, ∀ b : Bool, ∀ H ∈ A.hypRegions b, ∀ C,
    IsAdjacentAlong A T H C → ∀ x, frontier T ≠ insert x C
  /-- positive with the holonomy read literally (l.896, l.919–921), the library's `IsPositive` -/
  isPositive : A.IsPositive
  /-- not positive in the convention of record (DEC-232, DEC-250 (b)) -/
  not_isPositiveGlue : ¬ A.IsPositiveGlue

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete PosposLink

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
  {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- On `S̄₂` every link at `p̄`, at any point, is light-like of degree `2`. -/
theorem linkType_of_assembled (h : Assembled D hζ l Ψ) {x : SbarSpace D hζ} {L' : Type}
    [TopologicalSpace L'] {C' : GammaLinkCircle L'} (hC' : (Sbar D hζ).IsApexLink x C') :
    ∃ b, C'.linkType = .lightlike b (decide (l < 0)) 2 :=
  ((h.not_isBTZLike x hC'.mem_sing L' inferInstance C').1 hC').1

/-- **`S̄₂` has no BTZ-like and no extreme BTZ-like point.** -/
theorem not_isBTZLikeAt_of_assembled (h : Assembled D hζ l Ψ) (x : SbarSpace D hζ) :
    ¬ (Sbar D hζ).IsBTZLikeAt x ∧ ¬ (Sbar D hζ).IsExtremeBTZLikeAt x := by
  constructor
  · rintro ⟨L', _, C', hC', ht⟩
    obtain ⟨b, hb⟩ := linkType_of_assembled h hC'
    rw [GammaLinkCircle.hasType_iff, GammaLinkCircle.hasType_iff, hb] at ht
    simp at ht
  · rintro ⟨L', _, C', hC', b', ht⟩
    obtain ⟨b, hb⟩ := linkType_of_assembled h hC'
    rw [GammaLinkCircle.hasType_iff, hb] at ht
    simp at ht

/-- **`H̄ = H` on `S̄₂`**: it has no cuspidal singularity. -/
theorem hypCompletion_of_assembled (h : Assembled D hζ l Ψ) (H : Set (SbarSpace D hζ)) :
    hypCompletion (Sbar D hζ) H = H :=
  hypCompletion_eq_self fun x _ L' _ C' hC' b' ht => by
    obtain ⟨b, hb⟩ := linkType_of_assembled h hC'
    rw [GammaLinkCircle.hasType_iff, hb] at ht
    simp at ht

/-- Each de Sitter region of `S̄₂` is adjacent to the hyperbolic regions of the two signs along two
distinct circles of photons. -/
theorem exists_two_circles (h : Assembled D hζ l Ψ) {T : Set (SbarSpace D hζ)}
    (hT : T ∈ (Sbar D hζ).dsRegions) : ∃ Z : Bool → Set (SbarSpace D hζ),
      (∀ b, IsAdjacentAlong (Sbar D hζ) T ((Sbar D hζ).hypPart b) (Z b)) ∧ Z true ≠ Z false := by
  obtain ⟨h1, -, -, -, -, h2⟩ := apices_distinct D hζ
  rw [h.dsRegions_eq] at hT
  rcases hT with rfl | rfl
  · refine ⟨circ D hζ Ψ, fun b => (h.adjacent b).1, fun e => h1 ?_⟩
    have e' := (h.adjacent true).2.1
    rw [e, (h.adjacent false).2.1] at e'
    exact singleton_injective e'
  · refine ⟨fun b => Tbar D hζ '' circ D hζ Ψ b, fun b => (h.adjacent b).2.2.1, fun e => h2 ?_⟩
    have e' := (h.adjacent true).2.2.2
    rw [show Tbar D hζ '' circ D hζ Ψ true = Tbar D hζ '' circ D hζ Ψ false from e,
      (h.adjacent false).2.2.2] at e'
    exact singleton_injective e'

/-- **`S̄₂` satisfies the hypotheses of `bbsprop:hyphyp` but « positive », and not its
conclusion**, for every cut chart `D` and every `Ψ` as in `Assembled`, for `λ < −tanh(ζ/4)`. -/
theorem conclusionFails_of_assembled (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) :
    ConclusionFails (Sbar D hζ) := by
  have hl0 : l < 0 := hl.trans (neg_neg_of_pos (Pospos.tanh_quarter_pos hζ))
  have hsurf : IsClosedCausalHSSurface (Sbar D hζ) :=
    ⟨h.isSingularHSSurface, h.compactSpace, h.connectedSpace, h.isCausal_iff.2 hl⟩
  have hB := not_isBTZLikeAt_of_assembled h
  have hH : ∀ b : Bool, ∀ H ∈ (Sbar D hζ).hypRegions b, H = (Sbar D hζ).hypPart b := fun b H hH => by
    rw [(h.hypRegions_eq b).1] at hH; exact hH
  have hann : ∀ b : Bool, ∀ H ∈ (Sbar D hζ).hypRegions b, IsOpenAnnulus H := fun b H hm => by
    rw [hH b H hm]
    exact ⟨SingularHSStructure.isOpen_hypPart b, (h.hypRegions_eq b).2.2.2⟩
  refine
    { surface := hsurf
      dsRegions_ncard := by rw [h.dsRegions_eq]; exact ncard_pair h.ds_ne
      hypRegions_eq := fun b => ⟨_, (h.hypRegions_eq b).1⟩
      exists_adjacent := fun T hT b H hm => ?_
      hyps := fun T hT b H hm Z hZ => ⟨hsurf, hT, ⟨b, hm⟩, hZ, ?_⟩
      not_concl := fun T _ _ _ _ Z _ => not_hyphypConcl hB T Z
      completion := fun b H hm => ⟨hypCompletion_of_assembled h H, hann b H hm⟩
      not_isBTZLikeAt := hB
      frontier_ne := fun T hT b H hm Z hZ x => ?_
      isPositive := h.isPositive_iff.2 hl0
      not_isPositiveGlue := fun hp => absurd (h.isPositiveGlue_iff.1 hp) hl0.not_gt }
  · obtain ⟨Z, hZ, -⟩ := exists_two_circles h hT
    rw [hH b H hm]
    exact ⟨Z b, hZ b⟩
  · rw [hypCompletion_of_assembled h H]
    exact AnnulusDisk.not_plane_of_annulus (hann b H hm).2
  · obtain ⟨Z', hZ', hne⟩ := exists_two_circles h hT
    exact frontier_ne_insert hT (hZ' true) (hZ' false) hne hZ x

/-- **The statement of record** (N62 § 1): for every `ζ > 0` and `λ < −tanh(ζ/4)`, one surface, the
completed double `S̄₂` of `GX.PosposBothAssembly.pospos_both_assembly`, with every clause of
`ConclusionFails`. -/
theorem exists_conclusionFails {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)),
      Assembled D hζ l Ψ ∧ ConclusionFails (Sbar D hζ) := by
  have hl0 : l < 0 := hl.trans (neg_neg_of_pos (Pospos.tanh_quarter_pos hζ))
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, -, Ψ, -, -, h⟩ :=
    pospos_both_assembly hζ hl0.ne
  exact ⟨L, inferInstance, _, D, Ψ, h, conclusionFails_of_assembled h hl⟩

/-- **The same, written out clause by clause** against l.1862 and l.2058–2062: one `(M, A)` with every
hypothesis but « positive », for which both alternatives of the conclusion fail for every `T`, `H`
and circle of adjacency `C`, and which is positive in one reading of OQ-179 and not in the other. -/
theorem hyphyp_statement_of_record {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
      (IsSingularHSSurface M A ∧ T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ A.IsCausal) ∧
      (A.dsRegions.Nonempty ∧ ∀ b : Bool, (A.hypRegions b).Nonempty) ∧
      (∀ T ∈ A.dsRegions, ∀ b : Bool, ∀ H ∈ A.hypRegions b,
        (∃ C, IsAdjacentAlong A T H C) ∧
        ¬ Nonempty (hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
        ∀ C, IsAdjacentAlong A T H C →
          ¬ (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∧
          ¬ ∃ x, x ∉ C ∧ A.IsExtremeBTZLikeAt x ∧ frontier T = insert x C) ∧
      (∀ x, ¬ A.IsBTZLikeAt x ∧ ¬ A.IsExtremeBTZLikeAt x) ∧
      A.IsPositive ∧ ¬ A.IsPositiveGlue := by
  obtain ⟨L, _, C, D, Ψ, -, h⟩ := exists_conclusionFails hζ hl
  refine ⟨_, _, Sbar D hζ, ⟨h.surface.isSingularHSSurface, h.surface.isSingularHSSurface.1.t2Space,
    h.surface.compactSpace, h.surface.connectedSpace, h.surface.isCausal⟩, ⟨?_, fun b => ?_⟩,
    fun T hT b H hH => ?_, h.not_isBTZLikeAt, h.isPositive, h.not_isPositiveGlue⟩
  · refine nonempty_of_ncard_ne_zero ?_
    rw [h.dsRegions_ncard]; exact two_ne_zero
  · obtain ⟨H, hH⟩ := h.hypRegions_eq b
    rw [hH]; exact singleton_nonempty H
  · obtain ⟨Z, hZ⟩ := h.exists_adjacent T hT b H hH
    exact ⟨⟨Z, hZ⟩, (h.hyps T hT b H hH Z hZ).completion_not_disk, fun Z' hZ' =>
      not_or.1 (h.not_concl T hT b H hH Z' hZ')⟩

/-- **Instance** `ζ = 1`, `λ = −1`: `−1 < −tanh(1/4)`. -/
theorem exists_conclusionFails_one :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph (S₂Space one_pos (-1)) (SbarSpace D one_pos)),
      Assembled D one_pos (-1) Ψ ∧ ConclusionFails (Sbar D one_pos) :=
  exists_conclusionFails one_pos (by linarith [Pospos.tanh_quarter_one_lt_one])

end Example

/-! ## 3. Bands and level circles of `BiSusp S` -/

section BiSuspBands

variable {S : Type*} [TopologicalSpace S]

open BiSusp

/-- The regular part of `BiSusp S`, parametrised by `S × ]0, π[`. -/
def regMap (q : S × Ioo (0 : ℝ) Real.pi) : BiSusp S :=
  BiSusp.mk q.1 (inclusion Ioo_subset_Icc_self q.2)

omit [TopologicalSpace S] in
theorem ht_regMap (q : S × Ioo (0 : ℝ) Real.pi) : BiSusp.ht (regMap q) = q.2 := rfl

theorem isOpenEmbedding_regMap :
    IsOpenEmbedding (regMap : S × Ioo (0 : ℝ) Real.pi → BiSusp S) := by
  have hj : IsOpenMap (inclusion Ioo_subset_Icc_self : Ioo (0 : ℝ) Real.pi → Icc 0 Real.pi) :=
    isOpen_Ioo.isOpenMap_inclusion _
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_mk'.comp (continuous_fst.prodMk
      ((continuous_inclusion Ioo_subset_Icc_self).comp continuous_snd))
  · rintro ⟨σ, t⟩ ⟨σ', t'⟩ h
    have := mk'_injOn_regSet (S := S) (x₁ := (σ, inclusion Ioo_subset_Icc_self t))
      ⟨trivial, t.2.1, t.2.2⟩ (x₂ := (σ', inclusion Ioo_subset_Icc_self t'))
      ⟨trivial, t'.2.1, t'.2.2⟩ h
    rw [Prod.mk.injEq] at this
    exact Prod.ext this.1 (inclusion_injective _ this.2)
  · intro U hU
    have h1 := (IsOpenMap.id (X := S)).prodMap hj U hU
    have h2 := isOpen_image_mk' h1 (by
      rintro _ ⟨q, -, rfl⟩
      exact ⟨trivial, q.2.2.1, q.2.2.2⟩)
    rwa [image_image] at h2

/-- **A level `{t = c}`, `0 < c < π`, is homeomorphic to `S`.** -/
theorem nonempty_level_homeomorph {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) Real.pi) :
    Nonempty ({y : BiSusp S | BiSusp.ht y = c} ≃ₜ S) := by
  have h1 : IsEmbedding fun σ : S => regMap (σ, (⟨c, hc⟩ : Ioo (0 : ℝ) Real.pi)) :=
    isOpenEmbedding_regMap.isEmbedding.comp (isEmbedding_prodMkLeft _)
  have h2 : range (fun σ : S => regMap (σ, (⟨c, hc⟩ : Ioo (0 : ℝ) Real.pi))) =
      {y : BiSusp S | BiSusp.ht y = c} := by
    ext y
    constructor
    · rintro ⟨σ, rfl⟩; rfl
    · intro hy
      obtain ⟨σ, t, rfl⟩ := mk_surjective y
      exact ⟨σ, congrArg (BiSusp.mk σ) (Subtype.ext (show c = (t : ℝ) from hy.symm))⟩
  exact ⟨(h1.toHomeomorph.trans (Homeomorph.setCongr h2)).symm⟩

/-- **A band `{a < t < b}`, `0 ≤ a`, `b ≤ π`, is homeomorphic to `S × ]a, b[`.** -/
theorem nonempty_band_homeomorph {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    Nonempty ({y : BiSusp S | a < BiSusp.ht y ∧ BiSusp.ht y < b} ≃ₜ S × Ioo a b) := by
  have hab : Ioo a b ⊆ Ioo (0 : ℝ) Real.pi := Ioo_subset_Ioo ha hb
  have h1 : IsEmbedding fun q : S × Ioo a b => regMap (q.1, inclusion hab q.2) :=
    isOpenEmbedding_regMap.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion hab))
  have h2 : range (fun q : S × Ioo a b => regMap (q.1, inclusion hab q.2)) =
      {y : BiSusp S | a < BiSusp.ht y ∧ BiSusp.ht y < b} := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩; exact q.2.2
    · intro hy
      obtain ⟨σ, t, rfl⟩ := mk_surjective y
      exact ⟨(σ, ⟨t, hy⟩), rfl⟩
  exact ⟨(h1.toHomeomorph.trans (Homeomorph.setCongr h2)).symm⟩

/-- `{a ≤ t ≤ b} ⊆ closure {a < t < b}`, `0 ≤ a < b ≤ π` (the apices included). -/
theorem level_subset_closure_band {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    {y : BiSusp S | a ≤ BiSusp.ht y ∧ BiSusp.ht y ≤ b} ⊆
      closure {y : BiSusp S | a < BiSusp.ht y ∧ BiSusp.ht y < b} := by
  rintro y ⟨h1, h2⟩
  obtain ⟨σ, t, rfl⟩ := mk_surjective y
  have hf : Continuous fun s : ℝ => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le s) :=
    continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have ht : (t : ℝ) ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]; exact ⟨h1, h2⟩
  have := map_mem_closure hf ht (t := {y : BiSusp S | a < BiSusp.ht y ∧ BiSusp.ht y < b})
    fun s hs => by
      have : ((projIcc 0 Real.pi Real.pi_pos.le s : Icc 0 Real.pi) : ℝ) = s := by
        rw [projIcc_of_mem _ ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩]
      show a < ((projIcc 0 Real.pi Real.pi_pos.le s : Icc 0 Real.pi) : ℝ) ∧
        ((projIcc 0 Real.pi Real.pi_pos.le s : Icc 0 Real.pi) : ℝ) < b
      rw [this]; exact hs
  rwa [projIcc_val] at this

/-- **A level is a component**: if the heights of the points of `P` are in a countable set and `P`
contains the level `{t = c}`, `0 < c < π`, of a connected `S`, that level is a component of `P`. The
heights are read after a homeomorphism `G`. -/
theorem component_level [ConnectedSpace S] (G : BiSusp S ≃ₜ BiSusp S) {P : Set (BiSusp S)}
    {F : Set ℝ} (hF : F.Countable) (hP : ∀ y ∈ P, BiSusp.ht (G y) ∈ F) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) Real.pi) (hcP : G ⁻¹' {y | BiSusp.ht y = c} ⊆ P) :
    ∃ x ∈ P, G ⁻¹' {y | BiSusp.ht y = c} = connectedComponentIn P x := by
  obtain ⟨e⟩ := nonempty_level_homeomorph (S := S) hc
  have hcon : IsConnected (G ⁻¹' {y : BiSusp S | BiSusp.ht y = c}) := by
    have := (isConnected_of_homeomorph e).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  obtain ⟨x, hx⟩ := hcon.nonempty
  refine ⟨x, hcP hx, Subset.antisymm (hcon.isPreconnected.subset_connectedComponentIn hx hcP)
    fun y hy => ?_⟩
  have hsub : (fun y => BiSusp.ht (G y)) '' connectedComponentIn P x ⊆ F := by
    rintro _ ⟨z, hz, rfl⟩
    exact hP z (connectedComponentIn_subset _ _ hz)
  have hpre := isPreconnected_connectedComponentIn (F := P) (x := x) |>.image
    (fun y => BiSusp.ht (G y)) (continuous_ht.comp G.continuous).continuousOn
  have := hF.isTotallyDisconnected _ hsub hpre ⟨y, hy, rfl⟩
    ⟨x, mem_connectedComponentIn (hcP hx), rfl⟩
  exact this.trans hx

/-- The level `{t = c}`, `0 < c < π`, read after a homeomorphism `G`, is homeomorphic to `Circle`. -/
theorem nonempty_level_circle (φ : S ≃ₜ Circle) (G : BiSusp S ≃ₜ BiSusp S) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) Real.pi) :
    Nonempty ((G ⁻¹' {y : BiSusp S | BiSusp.ht y = c} : Set (BiSusp S)) ≃ₜ Circle) :=
  ⟨((G.subtype (p := fun x => x ∈ G ⁻¹' {y : BiSusp S | BiSusp.ht y = c})
    (q := fun y => y ∈ {y : BiSusp S | BiSusp.ht y = c}) fun _ => Iff.rfl).trans
      (nonempty_level_homeomorph hc).some).trans φ⟩

theorem compactSpace_biSusp (φ : S ≃ₜ Circle) : CompactSpace (BiSusp S) := by
  haveI := φ.symm.compactSpace
  exact Quotient.compactSpace

theorem connectedSpace_biSusp (φ : S ≃ₜ Circle) : ConnectedSpace (BiSusp S) := by
  haveI := φ.symm.surjective.connectedSpace φ.symm.continuous
  haveI : ConnectedSpace (Icc (0 : ℝ) Real.pi) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc Real.pi_pos.le)
  exact (Quotient.mk_surjective).connectedSpace (continuous_mk' (S := S))

end BiSuspBands

/-! ## 4. Sanity check: positive causal surfaces on which the predicates hold -/

section Sanity

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Hypotheses and conclusion of `bbsprop:hyphyp`, first alternative, on a positive surface**: the
suspension `𝔢(L)` of every BTZ-like circle `L` (`GX.GammaLinkCircle.DevData.btz_thierryHoles`), for
a de Sitter region `T` containing `p̄` and its one hyperbolic region `H`, an open annulus. `𝔢(L)` is
positive in both readings of OQ-179, `HyphypHyps` holds (`H̄ = H`) and `HyphypConcl` holds (`T` is an
open disc whose one BTZ-like point is `p̄`). -/
theorem btz_hyphyp (Δ : C.DevData) {ε : Bool} (hC : C.HasType (GammaLinkCircle.btzType ε)) :
    haveI := C.nonempty
    Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      ∃ T H Z : Set (BiSusp L), HyphypHyps Δ.suspStructure T H Z ∧
        (Δ.suspStructure.hypRegions ε = {H} ∧ Δ.suspStructure.hypRegions (!ε) = ∅ ∧
          IsOpenAnnulus H ∧ hypCompletion Δ.suspStructure H = H) ∧
        (IsOpenDisk T ∧ BiSusp.north L ∈ T ∧
          ∀ x ∈ T, Δ.suspStructure.IsBTZLikeAt x ↔ x = BiSusp.north L) ∧
        HyphypConcl Δ.suspStructure T Z := by
  haveI := C.nonempty
  have hπ := Real.pi_pos
  obtain ⟨h1, -, h3, h4, h4', h5, -⟩ := Δ.btz_thierryHoles hC
  obtain ⟨G, hGN, hGS, hds, hhyp, hhypn⟩ := Δ.exists_thierry_parts hC
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φ.symm.surjective.connectedSpace φ.symm.continuous
  have hanti : C.antipode.HasType (GammaLinkCircle.btzType ε) := by
    have := hC.antipode
    cases ε <;> exact this
  set A := Δ.suspStructure
  set N := G ⁻¹' {y : BiSusp L | BiSusp.ht y < Real.pi / 4} with hNdef
  set S := G ⁻¹' {y : BiSusp L | 3 * Real.pi / 4 < BiSusp.ht y}
  set B := G ⁻¹' {y : BiSusp L | Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4}
    with hBdef
  set Z := G ⁻¹' {y : BiSusp L | BiSusp.ht y = Real.pi / 4}
  have hc : Real.pi / 4 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hN : IsOpenDisk N := (BiSusp.isOpenDisk_ht_lt φ).preimage_homeomorph G
  have hS : IsOpenDisk S := (BiSusp.isOpenDisk_ht_gt φ).preimage_homeomorph G
  have hNS : Disjoint N S := Set.disjoint_left.2 fun y h h' => by
    have a : BiSusp.ht (G y) < Real.pi / 4 := h
    have b : 3 * Real.pi / 4 < BiSusp.ht (G y) := h'
    linarith
  have hdsR : A.dsRegions = {N, S} := by
    show {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x} = _
    rw [hds, preimage_union]
    exact thierry_components_union hN.1 hS.1 hNS (isConnected_of_homeomorph hN.2.some)
      (isConnected_of_homeomorph hS.2.some)
  have hBc : IsConnected B := by
    have := (BiSusp.isConnected_band (S := L)).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hhR : A.hypRegions ε = {B} := by
    show {U | ∃ x ∈ A.hypPart ε, U = connectedComponentIn (A.hypPart ε) x} = _
    rw [hhyp]
    exact thierry_components_eq_singleton hBc
  have hNmem : BiSusp.north L ∈ N := by
    show BiSusp.ht (G (BiSusp.north L)) < Real.pi / 4
    rw [hGN]
    show (0 : ℝ) < Real.pi / 4
    linarith
  have hSN : BiSusp.south L ∉ N := fun h => by
    have h' : BiSusp.ht (G (BiSusp.south L)) < Real.pi / 4 := h
    rw [hGS] at h'
    have h'' : Real.pi < Real.pi / 4 := h'
    linarith
  -- every link at `p̄` of a point has the BTZ-like type of `C`
  have hty : ∀ x, ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'),
      A.IsApexLink x C' → C'.linkType = GammaLinkCircle.btzType ε := by
    intro x L' _ C' hC'
    have hx := hC'.mem_sing
    rw [show A.sing = {BiSusp.north L, BiSusp.south L} from h5] at hx
    rcases hx with rfl | rfl
    · rw [Δ.isApexLink_north.linkType_eq hC']; exact GammaLinkCircle.hasType_iff.1 hC
    · rw [Δ.isApexLink_south.linkType_eq hC']; exact GammaLinkCircle.hasType_iff.1 hanti
  have hbar : hypCompletion A B = B := hypCompletion_eq_self fun x _ L' _ C' hC' b ht => by
    rw [GammaLinkCircle.hasType_iff, hty x L' inferInstance C' hC'] at ht
    cases ε <;> simp at ht
  have hphot : A.photonPart = {y | BiSusp.ht (G y) = Real.pi / 4 ∨
      BiSusp.ht (G y) = 3 * Real.pi / 4} := by
    have hh : A.hypPart true ∪ A.hypPart false = B := by
      cases ε
      · rw [show A.hypPart true = ∅ from hhypn, show A.hypPart false = B from hhyp, empty_union]
      · rw [show A.hypPart false = ∅ from hhypn, show A.hypPart true = B from hhyp, union_empty]
    ext y
    rw [SingularHSStructure.photonPart, hh, hds]
    simp only [hBdef, mem_compl_iff, mem_union, mem_preimage, mem_setOf_eq, not_or, not_and,
      not_lt]
    constructor
    · rintro ⟨h, h', h''⟩
      rcases h'.eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr (le_antisymm h'' (h e))
    · rintro (h | h)
      · exact ⟨fun h' => absurd h'.ne' (by rw [h]; exact fun e => e rfl), h.ge, by linarith⟩
      · exact ⟨fun _ => h.ge, by linarith, h.le⟩
  have hadj : IsAdjacentAlong A N B Z := by
    refine ⟨component_level G (F := {Real.pi / 4, 3 * Real.pi / 4}) (Set.toFinite _).countable
      (fun y hy => ?_) hc fun y hy => ?_, nonempty_level_circle φ G hc, fun y hy => ⟨?_, ?_⟩⟩
    · rw [hphot] at hy; exact hy
    · rw [hphot]; exact Or.inl hy
    · have := level_subset_closure_band (S := L) (a := 0) (b := Real.pi / 4) le_rfl
        (by linarith) (by linarith) (show G y ∈ _ from ⟨(BiSusp.ht_mem _).1, hy.le⟩)
      have h' := closure_mono (t := {y : BiSusp L | BiSusp.ht y < Real.pi / 4})
        (fun z hz => hz.2) this
      rw [hNdef, ← G.preimage_closure]; exact h'
    · have := level_subset_closure_band (S := L) (a := Real.pi / 4) (b := 3 * Real.pi / 4)
        (by linarith) (by linarith) (by linarith) (show G y ∈ _ from ⟨hy.ge, by
          have : BiSusp.ht (G y) = Real.pi / 4 := hy
          linarith⟩)
      rw [hBdef, ← G.preimage_closure]; exact this
  have hNb : A.IsBTZLikeAt (BiSusp.north L) :=
    ⟨L, inferInstance, C, Δ.isApexLink_north, GammaLinkCircle.hasType_btzType_or hC⟩
  have hone : ∀ x ∈ N, A.IsBTZLikeAt x ↔ x = BiSusp.north L := by
    refine fun x hx => ⟨?_, fun h => h ▸ hNb⟩
    rintro ⟨L', _, C', hC', -⟩
    have hs := hC'.mem_sing
    rw [show A.sing = {BiSusp.north L, BiSusp.south L} from h5] at hs
    rcases hs with rfl | rfl
    · rfl
    · exact absurd hx hSN
  have hhRn : A.hypRegions (!ε) = ∅ := by
    show {U | ∃ x ∈ A.hypPart (!ε), U = connectedComponentIn (A.hypPart (!ε)) x} = _
    rw [hhypn]
    exact thierry_components_empty
  have hann : IsOpenAnnulus B := by
    refine ⟨by rw [← hhyp]; exact A.isOpen_hypPart ε, ?_⟩
    obtain ⟨f⟩ := nonempty_band_homeomorph (S := L) (a := Real.pi / 4) (b := 3 * Real.pi / 4)
      (by linarith) (by linarith)
    have hp4 : (Real.pi / 4) ≠ 0 := by positivity
    have k : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (Real.pi / 4) (3 * Real.pi / 4) :=
      ((Homeomorph.mulLeft₀ (Real.pi / 4) hp4).trans (Homeomorph.addRight (Real.pi / 2))).subtype
        fun x => by
          simp only [mem_Ioo, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀,
            Homeomorph.coe_addRight]
          constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> nlinarith
    exact ⟨((G.subtype (p := fun x => x ∈ B) (q := fun y => y ∈ {y : BiSusp L |
      Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4}) fun _ => Iff.rfl).trans
        f).trans (φ.prodCongr (k.symm.trans HS.iooNegOneOneHomeomorph))⟩
  refine ⟨h4, h4', N, B, Z, ⟨⟨h1, compactSpace_biSusp φ, connectedSpace_biSusp φ, h3⟩, ?_,
    ⟨ε, ?_⟩, hadj, ?_⟩, ⟨hhR, hhRn, hann, hbar⟩, ⟨hN, hNmem, hone⟩,
    Or.inl ⟨hN, _, ⟨hNmem, hNb⟩, fun x hx => (hone x hx.1).1 hx.2⟩⟩
  · rw [hdsR]; exact Or.inl rfl
  · rw [hhR]; rfl
  · rw [hbar]; exact AnnulusDisk.not_plane_of_annulus hann.2

/-- **The conclusion of `bbsprop:hyphyp`, second alternative, on a positive surface, and a completion
`H̄ ≠ H`**: on the suspension `𝔢(L)` of every extreme BTZ-like circle `L`
(`GX.GammaLinkCircle.DevData.extreme_thierryHoles`), the one de Sitter region `T` is adjacent to the
one hyperbolic region `H` along `Z`, and `frontier T = insert p̄ Z` with `p̄ ∉ Z` extreme BTZ-like.
Here `HyphypHyps A T H Z` fails, at its last clause only: `H̄ = insert (−p̄) H` is an open disc, `−p̄ ∉ H`
being cuspidal. -/
theorem extreme_hyphyp (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      IsClosedCausalHSSurface Δ.suspStructure ∧
      ∃ T H Z : Set (BiSusp L), Δ.suspStructure.dsRegions = {T} ∧
        (Δ.suspStructure.hypRegions (!b) = {H} ∧ Δ.suspStructure.hypRegions b = ∅) ∧
        IsAdjacentAlong Δ.suspStructure T H Z ∧
        (BiSusp.north L ∉ Z ∧ Δ.suspStructure.IsExtremeBTZLikeAt (BiSusp.north L) ∧
          frontier T = insert (BiSusp.north L) Z) ∧
        HyphypConcl Δ.suspStructure T Z ∧
        BiSusp.south L ∉ H ∧ (∃ C' : GammaLinkCircle L,
          Δ.suspStructure.IsApexLink (BiSusp.south L) C' ∧ C'.HasType (.cuspidal (!b))) ∧
        hypCompletion Δ.suspStructure H = insert (BiSusp.south L) H ∧
        IsOpenDisk (hypCompletion Δ.suspStructure H) := by
  haveI := C.nonempty
  have hπ := Real.pi_pos
  obtain ⟨h1, -, h3, h4, h4', h5, -⟩ := Δ.extreme_thierryHoles hC
  obtain ⟨G, hGN, hGS, hds, hhyp, hhypn⟩ := Δ.exists_extreme_parts hC
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φ.symm.surjective.connectedSpace φ.symm.continuous
  have hanti : C.antipode.HasType (.cuspidal (!b)) := by
    have := hC.antipode
    cases b <;> exact this
  set A := Δ.suspStructure
  set U := G ⁻¹' {y : BiSusp L | 0 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi / 2} with hUdef
  set V := G ⁻¹' {y : BiSusp L | Real.pi / 2 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi} with hVdef
  set Z := G ⁻¹' {y : BiSusp L | BiSusp.ht y = Real.pi / 2}
  have hc : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hUc : IsConnected U := by
    have := (BiSusp.isConnected_ht_Ioo (S := L) le_rfl (by linarith : (0 : ℝ) < Real.pi / 2)
      (by linarith)).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hVc : IsConnected V := by
    have := (BiSusp.isConnected_ht_Ioo (S := L) (by linarith : (0 : ℝ) ≤ Real.pi / 2)
      (by linarith : Real.pi / 2 < Real.pi) le_rfl).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hdsR : A.dsRegions = {U} := by
    show {W | ∃ x ∈ A.dsPart, W = connectedComponentIn A.dsPart x} = _
    rw [hds]
    exact thierry_components_eq_singleton hUc
  have hhR : A.hypRegions (!b) = {V} := by
    show {W | ∃ x ∈ A.hypPart (!b), W = connectedComponentIn (A.hypPart (!b)) x} = _
    rw [hhyp]
    exact thierry_components_eq_singleton hVc
  have hhRb : A.hypRegions b = ∅ := by
    show {W | ∃ x ∈ A.hypPart b, W = connectedComponentIn (A.hypPart b) x} = _
    rw [hhypn]
    exact thierry_components_empty
  have hNh : BiSusp.ht (G (BiSusp.north L)) = 0 := by rw [hGN]; rfl
  have hSh : BiSusp.ht (G (BiSusp.south L)) = Real.pi := by rw [hGS]; rfl
  have hN0 : ∀ y, BiSusp.ht (G y) = 0 → y = BiSusp.north L := fun y hy =>
    G.injective ((BiSusp.eq_north_of_ht hy).trans hGN.symm)
  have hSπ : ∀ y, BiSusp.ht (G y) = Real.pi → y = BiSusp.south L := fun y hy =>
    G.injective ((BiSusp.eq_south_of_ht hy).trans hGS.symm)
  have hcU : closure U = {y | BiSusp.ht (G y) ≤ Real.pi / 2} := by
    refine Subset.antisymm (closure_minimal (fun y hy => hy.2.le)
      (isClosed_le (BiSusp.continuous_ht.comp G.continuous) continuous_const)) fun y hy => ?_
    rw [hUdef, ← G.preimage_closure]
    exact level_subset_closure_band le_rfl (by linarith) (by linarith) ⟨(BiSusp.ht_mem _).1, hy⟩
  have hcV : closure V = {y | Real.pi / 2 ≤ BiSusp.ht (G y)} := by
    refine Subset.antisymm (closure_minimal (fun y hy => hy.1.le)
      (isClosed_le continuous_const (BiSusp.continuous_ht.comp G.continuous))) fun y hy => ?_
    rw [hVdef, ← G.preimage_closure]
    exact level_subset_closure_band (by linarith) (by linarith) le_rfl ⟨hy, (BiSusp.ht_mem _).2⟩
  have hUo : IsOpen U := by rw [← hds]; exact A.isOpen_dsPart
  have hphot : A.photonPart = {y | BiSusp.ht (G y) = 0 ∨ BiSusp.ht (G y) = Real.pi / 2 ∨
      BiSusp.ht (G y) = Real.pi} := by
    have hh : A.hypPart true ∪ A.hypPart false = V := by
      cases b
      · rw [show A.hypPart false = ∅ from hhypn, show A.hypPart true = V from hhyp, union_empty]
      · rw [show A.hypPart true = ∅ from hhypn, show A.hypPart false = V from hhyp, empty_union]
    ext y
    have hm := BiSusp.ht_mem (G y)
    rw [SingularHSStructure.photonPart, hh, hds]
    simp only [hUdef, hVdef, mem_compl_iff, mem_union, mem_preimage, mem_setOf_eq, not_or, not_and,
      not_lt]
    constructor
    · rintro ⟨h, h'⟩
      rcases hm.1.eq_or_lt with e | e
      · exact Or.inl e.symm
      · rcases (h' e).eq_or_lt with e' | e'
        · exact Or.inr (Or.inl e'.symm)
        · exact Or.inr (Or.inr (le_antisymm hm.2 (h e')))
    · rintro (h | h | h) <;> rw [h] <;> constructor <;> intro h' <;> linarith
  have hadj : IsAdjacentAlong A U V Z := by
    refine ⟨component_level G (F := {0, Real.pi / 2, Real.pi}) (Set.toFinite _).countable
      (fun y hy => ?_) hc fun y hy => ?_, nonempty_level_circle φ G hc, fun y hy => ⟨?_, ?_⟩⟩
    · rw [hphot] at hy; exact hy
    · rw [hphot]; exact Or.inr (Or.inl hy)
    · rw [hcU]; exact (show BiSusp.ht (G y) = Real.pi / 2 from hy).le
    · rw [hcV]; exact (show BiSusp.ht (G y) = Real.pi / 2 from hy).ge
  have hNZ : BiSusp.north L ∉ Z := fun h => by
    have h' : BiSusp.ht (G (BiSusp.north L)) = Real.pi / 2 := h
    rw [hNh] at h'; linarith
  have hext : A.IsExtremeBTZLikeAt (BiSusp.north L) :=
    ⟨L, inferInstance, C, Δ.isApexLink_north, b, hC⟩
  have hfr : frontier U = insert (BiSusp.north L) Z := by
    rw [frontier, hUo.interior_eq, hcU]
    ext y
    constructor
    · rintro ⟨h, h'⟩
      rcases (BiSusp.ht_mem (G y)).1.eq_or_lt with e | e
      · exact Or.inl (hN0 y e.symm)
      · exact Or.inr (le_antisymm h (not_lt.1 fun e' => h' ⟨e, e'⟩))
    · rintro (rfl | h)
      · refine ⟨?_, fun h' => ?_⟩
        · show BiSusp.ht (G (BiSusp.north L)) ≤ Real.pi / 2
          rw [hNh]; linarith
        · have := h'.1
          rw [hNh] at this; exact lt_irrefl _ this
      · have h' : BiSusp.ht (G y) = Real.pi / 2 := h
        exact ⟨h'.le, fun h'' => h''.2.ne h'⟩
  have hSV : BiSusp.south L ∉ V := fun h => h.2.ne hSh
  have hbar : hypCompletion A V = insert (BiSusp.south L) V := by
    ext y
    constructor
    · rintro (h | ⟨h, L', _, C', hC', -⟩)
      · exact Or.inr h
      · have hs := hC'.mem_sing
        rw [show A.sing = {BiSusp.north L, BiSusp.south L} from h5] at hs
        rcases hs with rfl | rfl
        · rw [hcV] at h
          have h' : Real.pi / 2 ≤ BiSusp.ht (G (BiSusp.north L)) := h
          rw [hNh] at h'; linarith
        · exact Or.inl rfl
    · rintro (rfl | h)
      · refine Or.inr ⟨?_, L, inferInstance, C.antipode, Δ.isApexLink_south, !b, hanti⟩
        rw [hcV]
        show Real.pi / 2 ≤ BiSusp.ht (G (BiSusp.south L))
        rw [hSh]; linarith
      · exact Or.inl h
  have hdisk : IsOpenDisk (hypCompletion A V) := by
    have e : hypCompletion A V =
        G ⁻¹' (BiSusp.flip ⁻¹' {y : BiSusp L | BiSusp.ht y < Real.pi / 2}) := by
      rw [hbar]
      ext y
      simp only [mem_preimage, mem_setOf_eq, BiSusp.ht_flip]
      constructor
      · rintro (rfl | h)
        · rw [hSh]; linarith
        · linarith [h.1]
      · intro h
        rcases (BiSusp.ht_mem (G y)).2.eq_or_lt with e | e
        · exact Or.inl (hSπ y e)
        · exact Or.inr ⟨by linarith, e⟩
    rw [e]
    exact ((BiSusp.isOpenDisk_ht_lt_pi_div_two φ).preimage_homeomorph _).preimage_homeomorph G
  exact ⟨h4, h4', ⟨h1, compactSpace_biSusp φ, connectedSpace_biSusp φ, h3⟩, U, V, Z,
    hdsR, ⟨hhR, hhRb⟩, hadj, ⟨hNZ, hext, hfr⟩, Or.inr ⟨_, hNZ, hext, hfr⟩,
    hSV, ⟨_, Δ.isApexLink_south, hanti⟩, hbar, hdisk⟩

/-- **Instance of the sanity check**: for each sign `ε`, at the base point `p₀` of `dS²`, a BTZ-like
circle whose suspension, a causal surface positive in both readings, satisfies all the
hypotheses of `bbsprop:hyphyp` and its conclusion. -/
theorem exists_btz_hyphyp (ε : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (GammaLinkCircle.btzType ε) ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.IsPositiveGlue ∧ ∃ T H Z : Set (BiSusp L),
        HyphypHyps Δ.suspStructure T H Z ∧ HyphypConcl Δ.suspStructure T Z := by
  obtain ⟨L, _, C, Δ, -, hC, -⟩ := exists_btz_thierryHoles_isoBasePt ε
  obtain ⟨h1, h2, T, H, Z, h3, -, -, h4⟩ := btz_hyphyp Δ hC
  exact ⟨L, inferInstance, C, Δ, hC, h1, h2, T, H, Z, h3, h4⟩

/-- **Instance of the sanity check, second alternative**: for each `b`, an extreme BTZ-like circle
at a point of `∂ℍ²_b` whose suspension, a causal surface positive in both readings, has an
adjacent pair, `T` a de Sitter region and `H` a hyperbolic one, satisfying the conclusion. -/
theorem exists_extreme_hyphyp (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ b) ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.IsPositiveGlue ∧ IsClosedCausalHSSurface Δ.suspStructure ∧
      ∃ T H Z : Set (BiSusp L), T ∈ Δ.suspStructure.dsRegions ∧
        H ∈ Δ.suspStructure.hypRegions (!b) ∧ IsAdjacentAlong Δ.suspStructure T H Z ∧
        ∃ x, x ∉ Z ∧ Δ.suspStructure.IsExtremeBTZLikeAt x ∧ frontier T = insert x Z := by
  obtain ⟨-, -, L, _, C, Δ, -, hC, -⟩ := exists_extreme_thierryHoles b
  obtain ⟨h1, h2, h3, T, H, Z, hT, ⟨hH, -⟩, h4, h5, -⟩ := extreme_hyphyp Δ hC
  exact ⟨L, inferInstance, C, Δ, hC, h1, h2, h3, T, H, Z, hT ▸ rfl, hH ▸ rfl, h4, _, h5⟩

end Sanity

end HyphypNonPositive

end GX
