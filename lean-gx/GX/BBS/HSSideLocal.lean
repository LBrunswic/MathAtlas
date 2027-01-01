import GX.BBS.HSHypDegreeLightlike

/-!
# The `ℝP¹`-structure of a circle of photons from the de Sitter side is local at the circle

Research target `T-bbs-ds-side-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 2), a step towards `bbsprop:hyphyp` with space-like singularities (tachyons) in the de Sitter region (`papers/bbs/legacy/labeled/colI_v1.tex` l.1907–1926). No label is marked: the
passage has none. 0 `sorry`, standard axioms only.

> Consider a closed annulus $A$ in $\Sigma$ containing $C$ so that all HS-singularities in
> $A$ lie in $C$. (l.1898–1899)
>
> An adequate selection of this annulus ensures that the leaf space of each of these foliations
> is homeomorphic to the circle - actually, there is a natural identification
> between this leaf space and $C$: the map associating to a leaf its extremity.
> These foliations are transversely projective: hence they induce a $\R\PP^1$-structure
> on $C$. (l.1910–1914)
>
> This structure is the same for both foliations, we call it \textit{$\R\PP^1$-structure on $C$ from the de Sitter side.} (l.1916)
>
> If $C$ contains no light-like singularity, the $\R\PP^1$-structures from the hyperbolic and de Sitter sides coincide.
> But it is not necessarily true if $C$ contains light-like singularities. (l.1923–1924)

`GX.DeSitterSide` and `GX.LightlikeSides` prove these facts for a de Sitter region `T` without closed causal curve whose singular points are BTZ-like, because they start from the product `T ∖ 𝒮 ≃ₜ Z × ℝ`. Here nothing is asked of `T`.

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `b` the sign of the photons of `Z` (`true` future), `ℝP̃¹ = ℝ`, `G̃ = GTilde`, `signed A b` the structure `A` if `b = true`, the antipodal one if `b = false`. From the de Sitter side a pair is `GX.DeSitterSide.IsSidePair A T Z b E D_S`,
from the hyperbolic side `GX.HypExpDisc.IsHypSidePair A Z H b E D` (DEC-321 (a)).

* `Hyps A T H Z b`, **the hypotheses**: `A` a singular HS-surface no photon of which has degree `≥ 4`; `Z` a component of the non-isolated photons, homeomorphic to `Circle`; `T`, `H` its two sides, `GX.PhotonSides.Sides A Z b T H`. `exists_hyps`: every `Z ⊆ A.photonPart` homeomorphic to
  `Circle` in such a surface has such `b`, `T`, `H`. `Hyps.of_adjacent`: from `T ∈ A.dsRegions` and a point of sign `b` of `Z` in `closure T`. `Hyps.of_deSitterSide`, `Hyps.of_twoSides`: `GX.DeSitterSide.Hyps` and `GX.LightlikeSides.TwoSides` are special cases.

The following are for `Hyps A T H Z b`.

* **(1) Existence** `Hyps.exists_isSidePair`: along every periodic covering `E` of `Z` there is `D_S` with `(E, D_S)` a pair, one for both foliations. `Hyps.isSidePair_iff_one`: a pair that reads one foliation reads the other.
* **(1) Uniqueness** `Hyps.exists_eq`: two pairs satisfy `E₂ = E₁ ∘ ψ`, `D₂ = g ∘ D₁ ∘ ψ`, `g ∈ G̃`, `ψ` a continuous bijection of `ℝ`, increasing with `ψ (s + 1) = ψ s + 1` or decreasing with `ψ (s + 1) = ψ s − 1`. `Hyps.existsUnique_eq`: for every continuous `ψ` with `E₂ = E₁ ∘ ψ` there is exactly one such `g`.
  `Hyps.comp`: conversely `(E ∘ ψ, g ∘ D ∘ ψ)` is a pair for every `g ∈ G̃` and every continuous `ψ` for which `E ∘ ψ` is a periodic covering.
* `Hyps.isOpenMap`, `Hyps.injective`, `Hyps.strictMono_or_strictAnti`, `Hyps.existsUnique_holonomy` (`D_S (s + 1) = f_S (D_S s)`), `Hyps.surjective_iff` (« `D_S` is onto » does not depend on the pair), `Hyps.exists_leaf`, `Hyps.exists_transversal`, `Hyps.reads_both`, `Hyps.reads_unique`.
* **(2) The comparison** `Hyps.pointCompare`: `GX.LightlikeSides.PointCompare` at every `a`, for every pair `(E, D_S)` and every hyperbolic-side pair `(E, D)`, along one covering `E`; for two coverings change the parameter first, `Hyps.comp`. `Hyps.isSidePair_iff_isHypSidePair`: if `Z` has no singular point the two kinds of pairs `(E, D)`, `E : ℝ → Z`, are the same (l.1923).
* **(3) The direction.** `Hyps.surjective_of_positiveGlue`: if every singular point of `Z` satisfies `GX.SingularHSStructure.IsPositiveGlueAt` (the convention of record) and the `D_S` of one pair is onto, the `D` of every hyperbolic-side pair, along any covering, is onto. `Hyps.holonomy_le`: under the same sign hypothesis,
  for two pairs along one covering, `D` increasing, `D (s + 1) = f (D s)` and `D_S (s + 1) = f_S (D_S s)`, `f_S ≤ Γ f Γ⁻¹` for one `Γ ∈ G̃`. For the literal sign, `GX.SingularHSStructure.IsPositiveAt`, the implication and the inequality are the other ones: `Hyps.surjective_of_positive`, from « `D` onto » to « `D_S` onto », and `Hyps.holonomy_ge`.
* **The local part.** `NearSide A T Z`: what is used of `T` near `Z`, for `b = true`. `Hyps.nearSide` proves it, `NearSide.of_side` gives it from `GX.DeSitterSide.Side`. `exists_transversal_near`: the transversal, without the product. `pointCompare_of_labels`: the comparison at one photon, from one label on each side.
* **Instances.** `instance_deSitter_declared`, both `b`: `HS²` with a point of `dS²` declared singular; all the hypotheses, `GX.DeSitterSide.Hyps` holds for no region, circle and sign; every `D_S` is onto, `Z` has no singular point, so those of (3) hold too. `instance_lightlike`, both `b`: `Z` has a light-like
  point of non-trivial holonomy, positive in the convention of record for `c = false`, in the literal reading for `c = true`; `D_S` and `D` are onto, so all the hypotheses of (3) hold for `c = false`. `instance_torus`, both `b`, every `ζ > 0`: the regular HS-torus, `T` contains a closed causal curve, and no `D_S` is onto.

## The proof

*Why it is local.* `𝒮` is discrete and closed, so near `z ∈ Z` there is no singular point but, maybe, `z`; `z` is a photon of degree `2` or regular. A half-leaf that ends at `z` is a leaf of the regular part, and whatever it met before does not matter: its label is carried back along it (`GX.DeSitterSide.exists_readsLabel_of_rel`).
*The transversal.* Let `U` be the set of the points of `T` whose half-leaf ends in `Z`. It is open: the end is continuous at such a point, and near `z` the points of `closure T` that are not regular de Sitter points are in `Z`. The end `U → Z` is continuous, and two points with one end are on one leaf (`GX.RegionAnnulus.ends_at_circle_point`), so
`GX.RegionAnnulus.exists_lineBox` gives a box at each point of `U`, a level of which is the transversal. `T` may have other half-leaves, that end elsewhere, at a tachyon, or nowhere; the box uses only that a half-leaf that converges does not close up (`GX.LeafEndsRegular.ConvergesTo.eq_of_cycle`), so no hypothesis on closed causal curves is needed.
*The two foliations.* Near `z` one map `dev` to `HS²`, a chart or the slit cone of `GX.DeSitterSide.exists_isSideDev_apex`, reads the end of a leaf of either foliation as `dev z'`, `z'` its end on `Z`: the two labels are the same function of `z'`. Mess's Proposition 17 and the curve pushed in `A_S` (l.1917–1921) are not used.

## Hypothesis checklist

| roadmap (T-bbs-ds-side-tachyon) / BBS | here |
|---|---|
| « `A` a singular HS-surface on a Hausdorff `M` » | ✓ carried; `IsSingularHSSurface` contains Hausdorff; not compact |
| « no photon of degree `≥ 4` » (l.1116: a clause of « causal ») | ✓ carried, for all the photons of `Σ` |
| « `Z ∈ nonisolatedComponents A.photonPart` homeomorphic to `Circle` » | ✓ carried; `exists_hyps` for any circle contained in the photons |
| « `T`, `H` its two sides (`PhotonSides.Sides A Z b T H`) » | ✓ carried |
| (1) « along every periodic covering `E` of `Z` » | ✓ |
| (2) « for every pair `(E, D_S)` and every hyperbolic-side pair `(E, D)` » | ✓ the same `E` in both, as `PointCompare` asks |
| (3) « every singular point of `Z` satisfies `IsPositiveGlueAt` », « one `D_S` is onto » | ✓ carried, in (3) only |
| « no closed causal curve is excluded and the points of `T ∩ A.sing` are arbitrary » | ✓ |
| closed, connected, causal, positive (l.1862) | not used, but for « no photon of degree `≥ 4` » and, in (3), the sign of the points of `Z` |
| « all HS-singularities in `A` lie in `C` » (l.1898–1899) | ⚠ the region `T` itself, with its singular points; no annulus is chosen |

## SCOPE (disclosed)

* **(a) The structure is given by its developing pairs** (DEC-321 (a)), not as an atlas on `Z`; under `GX.DeSitterSide.Hyps` the atlas is `GX.DeSitterSide.sideChartedSpace`. The homeomorphism of `Z` with the leaf space (l.1911–1913) is not stated: a leaf is identified with its end.
* **(b) The leaves are those of the regular part**: they stop at the singular points of `T`. Nothing is said on the leaves of `T` that do not end on `Z`, nor on the leaves extended through the tachyons (`GX.ExtLeafProduct`), nor of `T` as a product.
* **(c) Whether `D_S` is onto** is a hypothesis in (3); it can fail under `Hyps`, `instance_torus`. It holds if moreover `Σ` is compact, `T` has no singular point and contains no closed causal curve, and `frontier T` has no isolated photon (`GX.DeSitterSideFullTurn.full_turn`); and, with « every singular point of `T` is in `S₂` and positive of record » in place of « `T` has no singular point », if `T` contains moreover, for `ε = ±1`, no closed `ε`-leaf continued through `S₂` (`GX.TurnTachyon.turn_tachyon`). That « `D` onto » makes `H` a disc is not said here, and `bbsprop:hyphyp` is not proved here.
* **(d) The two conventions.** OQ-179 is not used here (it is answered since, DEC-388). (1) and (2) use no sign; (3) is stated for both signs, with opposite implications. That the implication of (3) fails for the literal sign is not proved here.
* **(e) « Coincide »** (l.1923): `Hyps.isSidePair_iff_isHypSidePair` asks that `Z` have no singular point, so a photon of trivial holonomy declared singular is excluded too. The holonomies are compared by an inequality; « composing […] by parabolic elements, one for each » (l.1924–1925) is not stated
  here, see `GX.LightlikeSides.TwoSides.one_point`.
* **(f) The instances.** None has a tachyon of non-trivial holonomy in `T`: the point of `instance_deSitter_declared` has trivial holonomy. (`exists_hyps` applies to any surface with a circle of photons and no photon of degree `≥ 4`; for the suspension of a circle of type `.spacelike false 2`, with both apices in `T`, positive of record and of non-trivial holonomy, a circle `Z` of each sign `b` and the hypotheses `GX.TurnTachyon.Hyps`, from which
  `GX.TurnTachyon.Hyps.exists_side` gives `Hyps`, are in `GX.TurnTachyon.instance_spacelike`, not here.)
  In `instance_lightlike` the hypotheses of `GX.LightlikeSides.TwoSides` hold too, by `GX.LightlikeSides.instance_lightlike`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHypDegreeLightlike` (and through it `HSDeSitterSide`, `HSLightlikeSides`, `HSRegionAnnulus`, `HSPhotonSides`, `HSLeafExtended`). The proofs of `NearSide.dev_near`, `labels_dev`, `labels_unique`, `labels_injOn`, `reads_iff`, `reads_both` follow those
of `GX.DeSitterSide.Side`, with the local transversal; `pointCompare_of_labels` is the second half of the proof of `GX.LightlikeSides.exists_pair_of_local`; `Hyps.steps`, `holonomy_le`, `holonomy_ge`, `surjective_aux` follow `GX.LightlikeSides.TwoSides`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology
open GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionAnnulus
open GX.AnnulusFullTurn (Reads signed)
open GX.DeSitterSide (IsSideDev IsSidePair ReadsEnds ReadsLabel Labels exists_readsLabel_of_rel futureEnd_unique exists_box)
open GX.HypExpDisc (IsHypSidePair bdPt)
open GX.ConeRecutCircle (lor)
open GX.LightlikeSides (LocalSides Compared PointCompare Steps SignAt)
open GX.SingularHSStructure (isoBasePt isoBasePt_mem)
open scoped MatrixGroups

namespace GX.SideLocal

/-! ## 1. The transversal, without the product -/

section Transversal

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {η : ℝ} {p : M}

/-- **A transversal parametrised by the ends, near one end.** `M` is Hausdorff; `T` is open and stable along the future `η`-half-leaves; near each point of `Z` the points of `closure T` that are not regular de Sitter points are in `Z`; the points of `Z` have the sink property and two half-leaves that end at one of
them are on one leaf; `Z` is locally homeomorphic to `ℝ`. If the half-leaf of `p ∈ T` ends at `z ∈ Z`, then through `p` there is `σ : Z → M`, continuous at `z`, such that for `z'` near `z` the half-leaf of `σ z'` ends at `z'`. Nothing is asked of the other half-leaves of `T`. -/
theorem exists_transversal_near [T2Space M] (hη : η ^ 2 = 1) (hTo : IsOpen T) (hsat : ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T)
    (hnear : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, ∀ z' ∈ V, z' ∈ closure T → z' ∉ A.regDeSitter → z' ∈ Z) (hsink : ∀ z ∈ Z, Sink A η z)
    (huniq : ∀ z ∈ Z, ∀ p p', FutureEnd A η p z → FutureEnd A η p' z → A.IsoFutLeafRel η p p' ∨ A.IsoFutLeafRel η p' p)
    (hZ : ∀ z : Z, LocallyRealAt Z z) {z : Z} (hp : p ∈ T) (hE : FutureEnd A η p z) :
    ∃ σ : Z → M, ContinuousAt σ z ∧ σ z = p ∧ ∀ᶠ z' : Z in 𝓝 z, σ z' ∈ T ∧ FutureEnd A η (σ z') z' := by
  -- the points of `T` whose half-leaf ends in `Z`
  set U : Set M := {q | q ∈ T ∧ ∃ z' ∈ Z, FutureEnd A η q z'} with hU
  have hUd : U ⊆ A.regDeSitter := fun q hq => by
    obtain ⟨-, z', -, h⟩ := hq
    exact mem_of_futureEnd hη h
  have hcl : ∀ {q z' : M}, q ∈ T → FutureEnd A η q z' → z' ∈ closure T := fun {q z'} hq h => by
    obtain ⟨c, -, -, -, him, hlim⟩ := h
    refine mem_closure_of_tendsto hlim ((eventually_ge_atTop 0).mono fun s hs => ?_)
    have : c s ∈ c '' Ici 0 := mem_image_of_mem _ hs
    rw [him] at this
    exact hsat q hq _ this
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun q ⟨hq, z', hz', h⟩ => by
    obtain ⟨V, hV, hVZ⟩ := hnear z' hz'
    filter_upwards [hTo.mem_nhds hq, eventually_end hη h (hsink z' hz') hV] with q' h1 ⟨z'', h2, h3, h4⟩
    exact ⟨h1, z'', hVZ z'' h2 (hcl h1 h4) h3, h4⟩
  choose q hq using fun x : U => x.2.2
  set Q : U → Z := fun x => ⟨q x, (hq x).1⟩ with hQ
  have hQE : ∀ x : U, FutureEnd A η x (Q x) := fun x => (hq x).2
  have hQc : Continuous Q := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x V hV => ?_)
    have := continuous_subtype_val.continuousAt.eventually (eventually_end hη (hQE x) (hsink _ (Q x).2) hV)
    show ∀ᶠ x' : U in 𝓝 x, (Q x' : M) ∈ V
    filter_upwards [this] with x' ⟨z', h1, _, h2⟩
    rw [futureEnd_unique (hQE x') h2]; exact h1
  set x₀ : U := ⟨p, hp, z, z.2, hE⟩ with hx₀
  obtain ⟨β, hβ⟩ := exists_lineBox hη hUo hUd hQc (fun x => ⟨hQE x, hsink _ (Q x).2⟩)
    (fun x x' h => huniq (Q x) (Q x).2 x x' (hQE x) (h ▸ hQE x')) hZ x₀
  have hQ0 : Q x₀ = z := Subtype.ext (futureEnd_unique (hQE x₀) hE)
  have h0 : (z, (β.chart x₀).2) = β.chart x₀ := Prod.ext (by rw [β.fst_eq _ hβ, hQ0]) rfl
  have ht : (z, (β.chart x₀).2) ∈ β.chart.target := by rw [h0]; exact β.chart.map_source hβ
  have hc : ContinuousAt (fun z' : Z => (z', (β.chart x₀).2)) z := by fun_prop
  refine ⟨fun z' => (β.chart.symm (z', (β.chart x₀).2) : M), continuous_subtype_val.continuousAt.comp (ContinuousAt.comp (f := fun z' : Z => (z', (β.chart x₀).2)) (x := z) (β.chart.continuousAt_symm ht) hc), ?_, ?_⟩
  · show ((β.chart.symm (z, (β.chart x₀).2) : U) : M) = p
    rw [h0, β.chart.left_inv hβ]
  · filter_upwards [hc.preimage_mem_nhds (β.chart.open_target.mem_nhds ht)] with z' hz'
    have h1 := β.fst_eq _ (β.chart.map_target hz')
    rw [β.chart.right_inv hz'] at h1
    refine ⟨(β.chart.symm (z', (β.chart x₀).2)).2.1, ?_⟩
    have h2 := hQE (β.chart.symm (z', (β.chart x₀).2))
    rwa [← h1] at h2

end Transversal

/-! ## 2. The data near the circle, and what they give -/

section Side

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {η η' : ℝ}

/-- **The data on the side of `T`, near `Z` only**, future form. As `GX.DeSitterSide.Side`, with the product `T ∖ 𝒮 ≃ₜ Z × ℝ` replaced by what is used of it, for both foliations: some half-leaf of `T` ends at each `z ∈ Z`; through each point of `T` whose half-leaf ends at `z` there is a
transversal parametrised, near `z`, by the ends. -/
structure NearSide (A : SingularHSStructure M) (T Z : Set M) : Prop where
  sat : ∀ η : ℝ, η ^ 2 = 1 → ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T
  leaf : ∀ η : ℝ, η ^ 2 = 1 → ∀ z : Z, ∃ p ∈ T, FutureEnd A η p z
  transversal : ∀ η : ℝ, η ^ 2 = 1 → ∀ z : Z, ∀ p ∈ T, FutureEnd A η p z →
    ∃ σ : Z → M, ContinuousAt σ z ∧ σ z = p ∧ ∀ᶠ z' : Z in 𝓝 z, σ z' ∈ T ∧ FutureEnd A η (σ z') z'
  photon : Z ⊆ PhotonSides.bdPart A true
  sink : ∀ η : ℝ, η ^ 2 = 1 → ∀ z ∈ Z, Sink A η z
  dev : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, ∃ dev, IsSideDev A V dev

/-- **The old data are a special case**: the product gives a half-leaf at every end, and a transversal over the whole of `Z`. -/
theorem NearSide.of_side [T2Space M] (h : DeSitterSide.Side A T Z) : NearSide A T Z where
  sat := h.sat
  leaf _ hη z := h.exists_leaf hη z
  transversal _ hη _ _ hp hE := by
    obtain ⟨σ, h1, h2, h3, h4⟩ := h.exists_transversal hη hp hE
    exact ⟨σ, h1.continuousAt, h2, Eventually.of_forall fun z' => ⟨h3 z', h4 z'⟩⟩
  photon := h.photon
  sink := h.sink
  dev := h.dev

variable {ℓ ℓ' : Z → HS 2} {z : Z} {p : M} {E : ℝ → Z} {D D₁ D₂ : ℝ → ℝ} {a : ℝ}

/-- Near `z`, a development reads every leaf that ends in `Z`, with one element for both foliations. -/
theorem NearSide.dev_near [T2Space M] (h : NearSide A T Z) {V : Set M} (hV : V ∈ 𝓝 (z : M)) {dev : M → HS 2}
    (hd : IsSideDev A V dev) : ∃ W ∈ 𝓝 (z : M), W ⊆ V ∧ ∀ q ∈ W, q ∈ A.regDeSitter → ∀ η : ℝ, η ^ 2 = 1 →
      ∀ z' : Z, FutureEnd A η q z' → (z' : M) ∈ V ∧ isoField η (dev q) = dev z' := by
  have h1 := fun (η : ℝ) (hη : η ^ 2 = 1) => h.sink η hη z z.2 V hV
  refine ⟨_, inter_mem hV (inter_mem (h1 1 (one_pow 2)) (h1 (-1) neg_one_sq)), inter_subset_left, ?_⟩
  rintro q ⟨-, hq1, hq2⟩ hqd η hη z' hz'
  have h3 : ∃ z'' ∈ V, z'' ∉ A.regDeSitter ∧ FutureEnd A η q z'' ∧ {w | A.IsoFutLeafRel η q w} ⊆ V := by
    rcases eq_one_or_neg_one hη with rfl | rfl
    · exact hq1 hqd
    · exact hq2 hqd
  obtain ⟨z'', h4, -, h5, h6⟩ := h3
  obtain rfl := futureEnd_unique h5 hz'
  exact ⟨h4, hd.end_eq hη h6 h4 (h.photon z'.2) hz'⟩

/-- **A development near `z` labels the leaves of both foliations**, along the whole of their half-leaves in `T`. -/
theorem NearSide.labels_dev [T2Space M] (h : NearSide A T Z) {V : Set M} (hV : V ∈ 𝓝 (z : M)) {dev : M → HS 2}
    (hd : IsSideDev A V dev) (hη : η ^ 2 = 1) : Labels A T η (fun z' : Z => dev z') z := by
  intro p hp hE
  obtain ⟨W, hW, hWV, hWr⟩ := h.dev_near hV hd
  obtain ⟨w, hw, hw'⟩ := ConvergesTo.eventually hE SingularHSStructure.isoFutLeafRel_trans (eventually_mem_nhds_iff.2 hW)
  replace hw : A.IsoFutLeafRel η p w := hw
  have hwd := (SingularHSStructure.isoLeafRel_regDeSitter hη hw.isoLeafRel).2
  have hwW : W ∈ 𝓝 w := hw' w (SingularHSStructure.isoFutLeafRel_refl hwd)
  refine exists_readsLabel_of_rel hη (h.sat η hη) hw fun e he hwe => ?_
  obtain ⟨g, hg⟩ := hd.reads_chart (hWV (mem_of_mem_nhds hwW)) hwd he hwe
  refine ⟨g, ?_⟩
  filter_upwards [hg, hwW] with q h1 h2 hT z' hz'
  have hqd := mem_of_futureEnd hη hz'
  obtain ⟨-, h3⟩ := hWr q h2 hqd η hη z' hz'
  rw [h1, isoField_smul hη g (hd.mem_deSitter (hWV h2) hqd), h3]

/-- **Two labels differ by an element of `SO₀(1,2)`.** One foliation is enough. -/
theorem NearSide.labels_unique (h : NearSide A T Z) (hη : η ^ 2 = 1) (hℓ : Labels A T η ℓ z)
    (hℓ' : Labels A T η ℓ' z) : ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z' in 𝓝 z, ℓ' z' = G • ℓ z' := by
  obtain ⟨p, hp, hE⟩ := h.leaf η hη z
  obtain ⟨e, he, hpe, -⟩ := mem_of_futureEnd hη hE
  obtain ⟨σ, hσ, hσz, hσE⟩ := h.transversal η hη z p hp hE
  obtain ⟨G, hG⟩ := hℓ p hp hE e he hpe
  obtain ⟨G', hG'⟩ := hℓ' p hp hE e he hpe
  have h1 : Tendsto σ (𝓝 z) (𝓝 p) := by have := hσ.tendsto; rwa [hσz] at this
  refine ⟨G'⁻¹ * G, ?_⟩
  filter_upwards [h1.eventually hG, h1.eventually hG', hσE] with z' h2 h3 h4
  rw [mul_smul, eq_inv_smul_iff, ← h2 h4.1 z' h4.2, ← h3 h4.1 z' h4.2]

/-- **A label is injective near `z`.** -/
theorem NearSide.labels_injOn [T2Space M] (h : NearSide A T Z) (hη : η ^ 2 = 1) (hℓ : Labels A T η ℓ z) :
    ∃ N ∈ 𝓝 z, InjOn ℓ N := by
  obtain ⟨p, hp, hE⟩ := h.leaf η hη z
  obtain ⟨e, he, hpe, hpd⟩ := mem_of_futureEnd hη hE
  obtain ⟨σ, hσ, hσz, hσE⟩ := h.transversal η hη z p hp hE
  obtain ⟨G, hG⟩ := hℓ p hp hE e he hpe
  obtain ⟨U, hU, hbox⟩ := exists_box hη he hpe hpd
  have h1 : Tendsto σ (𝓝 z) (𝓝 p) := by have := hσ.tendsto; rwa [hσz] at this
  refine ⟨_, inter_mem (h1.eventually hG) (inter_mem (h1 hU) hσE), ?_⟩
  rintro z₁ ⟨h2, h3, hT, hF⟩ z₂ ⟨h2', h3', hT', hF'⟩ he
  have h4 : isoField η (e (σ z₁)) = isoField η (e (σ z₂)) := by
    rw [h2 hT z₁ hF, h2' hT' z₂ hF', he]
  rcases hbox _ h3 _ h3' h4 with h5 | h5
  · exact Subtype.ext (futureEnd_unique (futureEnd_of_later hF h5) hF')
  · exact Subtype.ext (futureEnd_unique hF (futureEnd_of_later hF' h5))

/-- **Reading at `a`, compared with a label at `E a`**: `D` reads the ends of the `η`-leaves of `T` near `E a` when it is the label up to one element of `SO₀(1,2)`. -/
theorem NearSide.reads_iff (h : NearSide A T Z) (hη : η ^ 2 = 1) (hE : Continuous E) (hℓ : Labels A T η ℓ (E a)) :
    (∀ p ∈ T, FutureEnd A η p (E a) → ∀ e ∈ A.atlas, p ∈ e.source → ∃ G, Reads A T (fun a => (E a : M)) D η e p a G) ↔
      ∃ G : Causal.Flat.lorentz 2, ∀ᶠ a' in 𝓝 a, bdPt true (D a') = G • ℓ (E a') := by
  constructor
  · intro hR
    obtain ⟨p, hp, hpE⟩ := h.leaf η hη (E a)
    obtain ⟨e, he, hpe, -⟩ := mem_of_futureEnd hη hpE
    obtain ⟨σ, hσ, hσz, hσE⟩ := h.transversal η hη _ p hp hpE
    obtain ⟨G, hG⟩ := hR p hp hpE e he hpe
    obtain ⟨G', hG'⟩ := hℓ p hp hpE e he hpe
    have h1 : Tendsto (fun a' => σ (E a')) (𝓝 a) (𝓝 p) := by
      have := hσ.tendsto.comp (hE.tendsto a)
      rwa [hσz] at this
    refine ⟨G⁻¹ * G', ?_⟩
    filter_upwards [(h1.prodMk_nhds tendsto_id).eventually hG, h1.eventually hG', hE.continuousAt.eventually hσE] with a' h2 h3 h4
    rw [mul_smul, eq_inv_smul_iff, ← h3 h4.1 (E a') h4.2]
    exact (h2 h4.1 h4.2).symm
  · rintro ⟨G₀, h0⟩ p hp hpE e he hpe
    obtain ⟨G, hG⟩ := hℓ p hp hpE e he hpe
    refine ⟨G * G₀⁻¹, ?_⟩
    filter_upwards [continuousAt_fst.eventually hG, continuousAt_snd.eventually h0] with x h1 h2 hT hF
    rw [h1 hT (E x.2) hF, show ((bdAngle (D x.2) : HS.piece 2 .bdPlus) : HS 2) = G₀ • ℓ (E x.2) from h2, mul_smul, inv_smul_smul]

/-- **One foliation determines the other** (l.1916): if `D` reads the ends of the `η`-leaves, it reads those of the `η'`-leaves. -/
theorem NearSide.readsEnds_of [T2Space M] (h : NearSide A T Z) (hη : η ^ 2 = 1) (hη' : η' ^ 2 = 1) (hE : Continuous E)
    (hR : ReadsEnds A T E D η) : ReadsEnds A T E D η' := fun a => by
  obtain ⟨V, hV, dev, hd⟩ := h.dev (E a) (E a).2
  exact (h.reads_iff hη' hE (h.labels_dev hV hd hη')).2 ((h.reads_iff hη hE (h.labels_dev hV hd hη)).1 (hR a))

/-- **Near a point of `Z`, one element serves both foliations.** -/
theorem NearSide.reads_both [T2Space M] (h : NearSide A T Z) (hE : Continuous E) (hη : η ^ 2 = 1) (hR : ReadsEnds A T E D η) (a : ℝ) :
    ∃ N ∈ 𝓝 a, ∃ W ∈ 𝓝 (E a : M), ∀ p ∈ W, p ∈ A.regDeSitter → ∀ e ∈ A.atlas, p ∈ e.source →
      ∃ G, ∀ η' : ℝ, η' ^ 2 = 1 → ∀ a' ∈ N, Reads A T (fun a => (E a : M)) D η' e p a' G := by
  obtain ⟨V, hV, dev, hd⟩ := h.dev (E a) (E a).2
  obtain ⟨k, hk⟩ := (h.reads_iff hη hE (h.labels_dev hV hd hη)).1 (hR a)
  obtain ⟨W, hW, hWV, hWr⟩ := h.dev_near hV hd
  obtain ⟨N, hN, hNo, haN⟩ := eventually_nhds_iff.1 hk
  obtain ⟨W', hW'W, hW'o, hzW'⟩ := mem_nhds_iff.1 hW
  refine ⟨N, hNo.mem_nhds haN, W', hW'o.mem_nhds hzW', fun p hp hpd e he hpe => ?_⟩
  obtain ⟨g, hg⟩ := hd.reads_chart (hWV (hW'W hp)) hpd he hpe
  refine ⟨g * k⁻¹, fun η' hη' a' ha' => ?_⟩
  filter_upwards [continuousAt_fst.eventually hg, continuousAt_fst.eventually (hW'o.mem_nhds hp),
    continuousAt_snd.eventually (hNo.mem_nhds ha')] with x h1 h2 h3 hT hF
  have hqd := mem_of_futureEnd hη' hF
  obtain ⟨-, h4⟩ := hWr x.1 (hW'W h2) hqd η' hη' (E x.2) hF
  rw [h1, isoField_smul hη' g (hd.mem_deSitter (hWV (hW'W h2)) hqd), h4,
    show ((bdAngle (D x.2) : HS.piece 2 .bdPlus) : HS 2) = k • dev (E x.2) from hN x.2 h3, mul_smul, inv_smul_smul]

/-- **Existence.** Along every periodic covering `E` of the circle `Z` there is a continuous `D : ℝ → ℝP̃¹` that reads the ends of the leaves of `T`, one `D` for both foliations. -/
theorem NearSide.exists_reads [T2Space M] (h : NearSide A T Z) (hZ : IsCircle Z) (hE : IsPeriodicCover E) :
    ∃ D : ℝ → ℝ, Continuous D ∧ ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η := by
  choose V hV dev hd using fun z : Z => h.dev z z.2
  have hin : ∀ z : Z, ∀ᶠ z' : Z in 𝓝 z, V z ∈ 𝓝 (z' : M) := fun z =>
    continuous_subtype_val.continuousAt.eventually (eventually_mem_nhds_iff.2 (hV z))
  have h1 : ∀ z : Z, ∀ᶠ z' : Z in 𝓝 z, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z'' : Z in 𝓝 z', dev z z'' = G • dev z' z'' := fun z => by
    filter_upwards [hin z] with z' hz'
    exact h.labels_unique (one_pow 2) (h.labels_dev (hV z') (hd z') (one_pow 2)) (h.labels_dev hz' (hd z) (one_pow 2))
  have h2 : ∀ z : Z, ∀ᶠ z' : Z in 𝓝 z, ContinuousAt (fun z' : Z => dev z z') z' ∧ dev z z' ∈ HS.piece 2 .bdPlus := fun z => by
    filter_upwards [eventually_eventually_nhds.2 (hin z)] with z' hz'
    have h1 := mem_of_mem_nhds hz'.self_of_nhds
    refine ⟨?_, (hd z).photon z' h1 (h.photon z'.2)⟩
    exact ((hd z).cont z' ⟨h1, Or.inr (h.photon z'.2)⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨continuous_subtype_val.continuousAt, hz'.mono fun z'' h2 => ⟨mem_of_mem_nhds h2, Or.inr (h.photon z''.2)⟩⟩)
  obtain ⟨D, hD, hread⟩ := LightlikeSides.exists_development hZ (lab := fun z z' => dev z z') h1 h2
    (fun z => h.labels_injOn (one_pow 2) (h.labels_dev (hV z) (hd z) (one_pow 2))) hE
  exact ⟨D, hD, fun η hη a => (h.reads_iff hη hE.isCoveringMap.continuous (h.labels_dev (hV (E a)) (hd (E a)) hη)).2 (hread a)⟩

/-- A continuous map `ℝ → ℝ` that is injective near every point is open. -/
theorem isOpenMap_of_locally_injOn (hD : Continuous D) (h : ∀ a, ∃ N ∈ 𝓝 a, InjOn D N) : IsOpenMap D := by
  refine isOpenMap_iff_nhds_le.2 fun a => ?_
  obtain ⟨N, hN, hi⟩ := h a
  obtain ⟨I, hIN, hIo, haI⟩ := mem_nhds_iff.1 hN
  have hR : ∀ x : ℝ, LocallyRealAt ℝ x := fun x => ⟨univ, isOpen_univ, trivial, ⟨Homeomorph.Set.univ ℝ⟩⟩
  obtain ⟨f, haf, hfI, hfD⟩ := exists_localHomeo_of_injOn hIo hD.continuousOn (hi.mono hIN) haI (hR _) (hR _)
  have h1 : f =ᶠ[𝓝 a] D := by filter_upwards [f.open_source.mem_nhds haf] with x hx using hfD x hx
  rw [← hfD a haf, ← f.map_nhds_eq haf, Filter.map_congr h1]

/-- **`D` is open.** -/
theorem NearSide.isOpenMap [T2Space M] (h : NearSide A T Z) (hη : η ^ 2 = 1) (hE : IsPeriodicCover E) (hD : Continuous D)
    (hR : ReadsEnds A T E D η) : IsOpenMap D := isOpenMap_of_locally_injOn hD fun a => by
  obtain ⟨V, hV, dev, hd⟩ := h.dev (E a) (E a).2
  have hℓ := h.labels_dev hV hd hη
  obtain ⟨G, hG⟩ := (h.reads_iff hη hE.isCoveringMap.continuous hℓ).1 (hR a)
  obtain ⟨N, hN, hNi⟩ := h.labels_injOn hη hℓ
  refine ⟨_, inter_mem hG (inter_mem (hE.isCoveringMap.continuous.continuousAt.preimage_mem_nhds hN)
    (Ioo_mem_nhds (sub_lt_self a (one_half_pos (α := ℝ))) (lt_add_of_pos_right a (one_half_pos (α := ℝ))))), ?_⟩
  rintro s ⟨h1, h2, h3⟩ t ⟨h1', h2', h3'⟩ hst
  have h4 : G • dev (E s) = G • dev (E t) := by
    rw [← (h1 : bdPt true (D s) = _), ← (h1' : bdPt true (D t) = _), hst]
  obtain ⟨n, hn⟩ := hE.fiber s t (hNi h2 h2' (smul_left_cancel _ h4))
  rw [AnnulusFullTurn.int_eq_zero_of_abs (n := n) (abs_lt.2 ⟨by linarith [h3.1, h3.2, h3'.1, h3'.2], by linarith [h3.1, h3.2, h3'.1, h3'.2]⟩),
    Int.cast_zero, add_zero] at hn
  exact hn.symm

/-- **Uniqueness for one covering**: two readings of the ends of the `η`-leaves along the same `E` differ by one element of `G̃`. -/
theorem NearSide.exists_eq_comp [T2Space M] (h : NearSide A T Z) (hη : η ^ 2 = 1) (hE : IsPeriodicCover E) (hD₁ : Continuous D₁)
    (hD₂ : Continuous D₂) (h₁ : ReadsEnds A T E D₁ η) (h₂ : ReadsEnds A T E D₂ η) : ∃ g : GTilde, ∀ s, D₂ s = g (D₁ s) := by
  obtain ⟨g, hg⟩ := ConeRecutCircle.exists_forall_germ (D₁ := D₂) (h.isOpenMap hη hE hD₁ h₁) isPreconnected_univ (fun a _ => by
    obtain ⟨V, hV, dev, hd⟩ := h.dev (E a) (E a).2
    have hℓ := h.labels_dev hV hd hη
    obtain ⟨G₁, hG₁⟩ := (h.reads_iff hη hE.isCoveringMap.continuous hℓ).1 (h₁ a)
    obtain ⟨G₂, hG₂⟩ := (h.reads_iff hη hE.isCoveringMap.continuous hℓ).1 (h₂ a)
    obtain ⟨γ, -, hγ⟩ := ConeRecutCircle.exists_germ_lift (b := true) (g := G₂ * G₁⁻¹) hD₂ hD₁ (a := a) (by
      filter_upwards [hG₁, hG₂] with s h1 h2
      rw [h1, h2, mul_smul, inv_smul_smul])
    exact ⟨γ, hγ⟩) (mem_univ 0)
  exact ⟨g, fun s => (hg s trivial).self_of_nhds⟩

/-- A reading composed with a change of the parameter and an element of `G̃` is a reading. -/
theorem NearSide.readsEnds_comp [T2Space M] (h : NearSide A T Z) (hη : η ^ 2 = 1) (hE : Continuous E) (hR : ReadsEnds A T E D η)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (g : GTilde) : ReadsEnds A T (fun s => E (ψ s)) (fun s => g (D (ψ s))) η := fun a => by
  obtain ⟨V, hV, dev, hd⟩ := h.dev (E (ψ a)) (E (ψ a)).2
  have hℓ := h.labels_dev hV hd hη
  obtain ⟨G, hG⟩ := (h.reads_iff hη hE hℓ).1 (hR (ψ a))
  refine (h.reads_iff (E := fun s => E (ψ s)) hη (hE.comp hψ) hℓ).2 ⟨lor g * G, ?_⟩
  filter_upwards [hψ.continuousAt.eventually hG] with s hs
  rw [ConeRecutCircle.bdPt_apply, hs, mul_smul]

/-- **The element of a reading is unique**, for one foliation. -/
theorem NearSide.reads_unique [T2Space M] (h : NearSide A T Z) (hη : η ^ 2 = 1) (hE : IsPeriodicCover E) (hD : Continuous D)
    (hR : ReadsEnds A T E D η) {e : OpenPartialHomeomorph M (HS 2)} {G G' : Causal.Flat.lorentz 2} (hp : p ∈ T) (hpE : FutureEnd A η p (E a))
    (h1 : Reads A T (fun a => (E a : M)) D η e p a G) (h2 : Reads A T (fun a => (E a : M)) D η e p a G') : G = G' := by
  obtain ⟨σ, hσ, hσz, hσE⟩ := h.transversal η hη _ p hp hpE
  refine AnnulusFullTurn.eq_of_eventually_smul (h.isOpenMap hη hE hD hR) (a := a) ?_
  have hEc := hE.isCoveringMap.continuous
  have ht : Tendsto (fun a' => (σ (E a'), a')) (𝓝 a) (𝓝 (p, a)) := by
    have := hσ.tendsto.comp (hEc.tendsto a)
    rw [hσz] at this
    exact this.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h1, ht.eventually h2, hEc.continuousAt.eventually hσE] with a' h3 h4 h5
  rw [← h3 h5.1 h5.2, h4 h5.1 h5.2]

end Side

/-! ## 3. The comparison with the hyperbolic side, from the labels -/

section Compare

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H T Z : Set M}

/-- **The comparison at one photon, from two labels.** `ℓ` labels the photons near `E a` from the hyperbolic side, `dev` from the de Sitter side, `D` and `D_S` are the two developments, each equal to its label up to an element near `a`. Then `D` and `D_S` are compared at `a`.
No region and no leaf appears. (This is the second half of the proof of `GX.LightlikeSides.exists_pair_of_local`.) -/
theorem pointCompare_of_labels {E : ℝ → Z} (hEc : Continuous E) {ℓ : Z → HS 2} {dev : M → HS 2} {a : ℝ} (hcomp : Compared A (E a) ℓ dev)
    {D DS : ℝ → ℝ} (hDc : Continuous D) (hDSc : Continuous DS) {Γ : GTilde} (hΓ : ∀ᶠ s in 𝓝 a, bdPt true (Γ⁻¹ (D s)) = ℓ (E s))
    {GS : Causal.Flat.lorentz 2} (hGS : ∀ᶠ s in 𝓝 a, bdPt true (DS s) = GS • dev (E s)) : PointCompare A (fun s => (E s : M)) D DS a := by
  obtain ⟨x₀, γm, γp, hx₀, hm0, hp0, hr, hsign, htw, hev⟩ := hcomp
  -- `D`, moved so that its value at `a` is `x₀`
  obtain ⟨Γ', hΓ', hΓ0⟩ : ∃ Γ' : GTilde, (∀ᶠ s in 𝓝 a, bdPt true (Γ' (D s)) = ℓ (E s)) ∧ Γ' (D a) = x₀ := by
    obtain ⟨n, hn⟩ := HypExpDisc.bdPt_eq_iff.1 (hx₀.trans hΓ.self_of_nhds.symm)
    refine ⟨GTilde.delta ^ n * Γ⁻¹, ?_, ?_⟩
    · filter_upwards [hΓ] with s hs
      rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, ConeRecutCircle.bdPt_add_int, hs]
    · rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; linarith
  have hev' := hEc.continuousAt.eventually hev
  have hat : dev (E a) = ℓ (E a) := by
    have := (hev.self_of_nhds x₀ hx₀).1 (by linarith) le_rfl
    rw [this, ← hx₀, ← ConeRecutCircle.bdPt_apply, hm0]
  obtain ⟨Λ, hΛ, hΛ0⟩ : ∃ Λ : GTilde, lor Λ = GS ∧ Λ x₀ = DS a := by
    obtain ⟨Λ₀, rfl⟩ := ConeRecutCircle.lor_surjective GS
    have h4 : bdPt true (DS a) = bdPt true (Λ₀ x₀) := by
      rw [ConeRecutCircle.bdPt_apply, hx₀, ← hat]; exact hGS.self_of_nhds
    obtain ⟨n, hn⟩ := HypExpDisc.bdPt_eq_iff.1 h4
    refine ⟨GTilde.delta ^ n * Λ₀, ?_, ?_⟩
    · rw [lor, map_mul, map_zpow, GTilde.toPSL_delta, one_zpow, one_mul]; rfl
    · rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; linarith
  have hΓc : Continuous fun s => Γ' (D s) := (GTilde.continuous Γ').comp hDc
  have hgerm : ∀ γ : GTilde, γ x₀ = x₀ → ∀ᶠ s in 𝓝 a, dev (E s) = lor γ • ℓ (E s) → DS s = (Λ * γ * Γ') (D s) := by
    intro γ hγ
    have h5 := LightlikeSides.eventually_eq_of_bdPt hDSc (G := fun s => (Λ * γ * Γ') (D s)) ((GTilde.continuous (Λ * γ * Γ')).comp hDc) (a := a) (by
      simp only [GTilde.coe_mul_apply, hΓ0, hγ, hΛ0])
    filter_upwards [h5, hGS, hΓ'] with s h6 h7 h8 h9
    refine h6 ?_
    rw [show (Λ * γ * Γ') (D s) = Λ (γ (Γ' (D s))) from rfl, ConeRecutCircle.bdPt_apply, ConeRecutCircle.bdPt_apply, h8, hΛ, ← h9]
    exact h7
  refine ⟨Λ * γm * Γ', Λ * γp * Γ', ?_, fun h => by rw [(hr h).1, (hr h).2], fun b hb y => ?_, fun h he => htw h ?_, ?_⟩
  · simp only [GTilde.coe_mul_apply, hΓ0, hm0, hp0]
  · exact (hsign b hb (Γ' y)).map (GTilde.strictMono Λ).monotone
  · exact mul_left_cancel (mul_right_cancel he)
  · have hn1 : ∀ᶠ s in 𝓝 a, Γ' (D s) ∈ Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) := by
      refine hΓc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;> rw [hΓ0] <;> linarith
    filter_upwards [hn1, hgerm γm hm0, hgerm γp hp0, hΓ', hev'] with s h5 h6 h7 h8 h9
    refine ⟨fun h => h6 ((h9 _ h8).1 h5.1 ?_), fun h => h7 ((h9 _ h8).2 ?_ h5.2)⟩
    · rw [← hΓ0]; exact (GTilde.strictMono Γ').monotone h
    · rw [← hΓ0]; exact (GTilde.strictMono Γ').monotone h

/-- **One hyperbolic-side pair is compared with every reading of the ends of the leaves of `T`**, future form: `GX.LightlikeSides.exists_pair_of_local` with `NearSide` for `GX.DeSitterSide.Side`. -/
theorem NearSide.exists_pair (h : NearSide A T Z) (hA : IsSingularHSSurface M A) (hZ : IsCircle Z) (hloc : LocalSides A H Z) {E : ℝ → Z}
    (hE : IsPeriodicCover E) : ∃ D, IsHypSidePair A Z H true (fun s => (E s : M)) D ∧
      ∀ DS, Continuous DS → ReadsEnds A T E DS 1 → ∀ a, PointCompare A (fun s => (E s : M)) D DS a := by
  haveI := hA.1.t2Space
  choose lab N k hlab V hV dev hdev hcomp using hloc
  obtain ⟨D, hD, hnorm⟩ := HypDegreeLightlike.exists_pair_of_labels hA hZ hlab hE
  have hEc := hE.isCoveringMap.continuous
  refine ⟨D, hD, fun DS hDSc hR a => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hnorm a
  obtain ⟨GS, hGS⟩ := (h.reads_iff (one_pow 2) hEc (h.labels_dev (hV (E a)) (hdev (E a)) (one_pow 2))).1 (hR a)
  exact pointCompare_of_labels hEc (hcomp (E a)) hD.contD hDSc hΓ hGS

end Compare

/-! ## 4. The hypotheses -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z : Set M} {b : Bool}

/-- The two sides of `Z` for the antipodal structure. -/
theorem sides_neg (h : PhotonSides.Sides A Z false T H) : PhotonSides.Sides A.neg Z true T H where
  mem_ds := by rw [SingularHSStructure.dsRegions_neg]; exact h.mem_ds
  mem_hyp := by rw [SingularHSStructure.hypRegions_neg]; exact h.mem_hyp
  sign := by rw [bdPart_neg]; exact h.sign
  closure_ds := h.closure_ds
  closure_hyp := h.closure_hyp
  collar := by
    obtain ⟨W, h1, h2, h3, h4⟩ := h.collar
    refine ⟨W, h1, h2, by rw [SingularHSStructure.dsPart_neg]; exact h3, ?_⟩
    rw [PhotonSides.hypAll, SingularHSStructure.hypPart_neg, SingularHSStructure.hypPart_neg, union_comm]
    exact h4
  ds_unique D' hD' := h.ds_unique D' (by rwa [SingularHSStructure.dsRegions_neg] at hD')
  hyp_unique b' H' hH' hm := by
    rw [SingularHSStructure.hypRegions_neg] at hH'
    obtain ⟨h1, h2⟩ := h.hyp_unique _ H' hH' hm
    exact ⟨by simpa using h1, h2⟩

/-- **The hypotheses**: `A` a singular HS-surface (Hausdorff, not asked to be compact) no photon of which has degree `≥ 4`; `Z` a component of the non-isolated photons, homeomorphic to the circle, its points singular or not; `T` and `H` its two sides, de Sitter and hyperbolic, `b` its sign
(`true`: `Z ⊆ ∂ℍ²₊(Σ)`). Nothing is asked of the singular points of `T`, nor of the closed causal curves. -/
structure Hyps (A : SingularHSStructure M) (T H Z : Set M) (b : Bool) : Prop where
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  component : Z ∈ nonisolatedComponents A.photonPart
  circle : IsCircle Z
  sides : PhotonSides.Sides A Z b T H

/-- The hypotheses for the structure `signed A b`, of which `Z` is a circle of future photons. -/
theorem Hyps.signed (h : Hyps A T H Z b) : Hyps (signed A b) T H Z true := by
  cases b
  · exact ⟨h.surface.neg, hhd_neg h.degrees, by show Z ∈ nonisolatedComponents A.neg.photonPart; rw [photonPart_neg]; exact h.component, h.circle, sides_neg h.sides⟩
  · exact h

/-- **The hypotheses hold for every circle of photons**: in a singular HS-surface no photon of which has degree `≥ 4`, every `Z ⊆ A.photonPart` homeomorphic to `Circle` has a sign and two sides. -/
theorem exists_hyps (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hZP : Z ⊆ A.photonPart) (hZ : IsCircle Z) : ∃ b T H, Hyps A T H Z b := by
  obtain ⟨φ⟩ := id hZ
  have hc := (HypDegreeLightlike.photonCircle_eq_component hA hhd hZP hZ (φ.symm 1).2).2
  obtain ⟨b, T, H, hS⟩ := PhotonSides.component_sides hA hhd hc
  exact ⟨b, T, H, hA, hhd, hc, hZ, hS⟩

/-- **The hypotheses from the de Sitter region alone**: `A` a singular HS-surface no photon of which has degree `≥ 4`, `T` a de Sitter region, `Z` a component of the non-isolated photons, homeomorphic to the circle, with a point of sign `b` in `closure T`. Then they hold for one hyperbolic region `H`. -/
theorem Hyps.of_adjacent (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZc : IsCircle Z) (hm : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : ∃ H, Hyps A T H Z b := by
  obtain ⟨z₀, ⟨hz₀, hz₀T⟩, hz₀b⟩ := hm
  obtain ⟨b', H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ ⟨z₀, hz₀, hz₀T⟩
  obtain rfl := PhotonSides.bdPart_sign_unique (HyphypRegular.subset_photonPart_of_mem hZ hz₀) (hS.sign hz₀) hz₀b
  exact ⟨H, hA, hhd, hZ, hZc, hS⟩

/-- **The hypotheses of `GX.DeSitterSide` are a special case**, with `H` the hyperbolic region beside `Z`. -/
theorem Hyps.of_deSitterSide (h : DeSitterSide.Hyps A T Z b) : ∃ H, Hyps A T H Z b :=
  Hyps.of_adjacent h.surface h.degrees h.region h.component h.circle h.adjacent

/-- **The hypotheses of `GX.LightlikeSides.TwoSides` are a special case**, with the same `T`, `H`, `Z`, `b`. -/
theorem Hyps.of_twoSides (h : LightlikeSides.TwoSides A T H Z b) : Hyps A T H Z b := by
  obtain ⟨H', h'⟩ := Hyps.of_deSitterSide h.hyps
  obtain ⟨φ⟩ := id h.hyps.circle
  obtain ⟨-, rfl⟩ := h'.sides.hyp_unique b H h.mem ⟨_, (φ.symm 1).2, h.adj (φ.symm 1).2⟩
  exact h'

/-- **The data near `Z`, from the hypotheses**, future form. Saturation is `GX.LeafEndsRegular.future_subset`, the sink property `GX.RegionAnnulus.sink_photon`, « one leaf ends at `z` » `GX.RegionAnnulus.ends_at_circle_point`, the development is a chart or `GX.DeSitterSide.exists_isSideDev_apex`. -/
theorem Hyps.nearSide (h : Hyps A T H Z true) : NearSide A T Z := by
  have hA := h.surface
  haveI := hA.1.t2Space
  have hT := h.sides.mem_ds
  have hZP := HyphypRegular.subset_photonPart_of_mem h.component
  have hni : ∀ z ∈ Z, ¬ IsIsolatedPt A.photonPart z := fun z hz => HypDegreeLightlike.nonisolated_of_circle (fun _ h => hZP h) h.circle hz
  have hhd : ∀ z ∈ Z, ¬ A.HasHighDegreeAt z := fun z hz hh => by
    obtain ⟨L, _, C, hC, -⟩ := id hh
    exact h.degrees z hC.mem_sing (hZP hz) hh
  have hends := fun (η : ℝ) (hη : η ^ 2 = 1) z (hz : z ∈ Z) =>
    ends_at_circle_point hη hT (h.sides.closure_ds hz) (h.sides.sign hz) (hhd z hz) (hni z hz)
  have hsat : ∀ η : ℝ, η ^ 2 = 1 → ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T := fun η hη p hp w hw => future_subset hη hT hp hw
  have hsink : ∀ η : ℝ, η ^ 2 = 1 → ∀ z ∈ Z, Sink A η z := fun η hη z hz => sink_photon hη hT (h.sides.closure_ds hz) (h.sides.sign hz)
  refine ⟨hsat, fun η hη z => ?_, fun η hη z p hp hE => ?_, h.sides.sign, hsink, fun z hz => ?_⟩
  · obtain ⟨W, hWo, hZW, hWT, -⟩ := h.sides.collar
    obtain ⟨q, hqW, hqd, hq⟩ := (hends η hη z z.2).1 W (hWo.mem_nhds (hZW z.2))
    exact ⟨q, hWT ⟨hqW, Or.inl hqd⟩, hq⟩
  · obtain ⟨φ⟩ := id h.circle
    refine exists_transversal_near hη (hA.isOpen_of_mem_dsRegions hT) (hsat η hη) (fun z hz => ?_) (hsink η hη) (fun z hz => (hends η hη z hz).2)
      (fun _ => .of_homeomorph (φ.trans rp1ToBdPlus) (locallyRealAt_bdPlus _)) hp hE
    -- near `z` a point of `closure T` that is not a regular de Sitter point is `z` or a photon of `Z`
    obtain ⟨V, hVo, hzV, hVZ⟩ := HypDegreeLightlike.exists_open_of_circle hZP h.circle hz
      ((hA.photonPart_isolated_or_line h.degrees z (hZP hz)).resolve_left (hni z hz))
    obtain ⟨W, hW, hWs⟩ := HypDegreeLightlike.exists_nhds_inter_sing hA z
    refine ⟨_, inter_mem (hVo.mem_nhds hzV) hW, fun z' hz' hcl hzd => ?_⟩
    rcases LeafEndsNoTachyon.mem_or_photon_of_closure hT hcl with h1 | h1
    · by_cases hs : z' ∈ A.sing
      · rw [show z' = z from hWs ⟨hz'.2, hs⟩]; exact hz
      · exact absurd ((diff_sing_eq hT).subset ⟨h1, hs⟩).2 hzd
    · exact hVZ ⟨hz'.1, h1⟩
  · rcases LeafEndsNoTachyon.photon_types hT (h.sides.closure_ds hz) (h.sides.sign hz) with h1 | ⟨L, _, C, hC, hp, h1 | ⟨k, -, hk, hd, -⟩⟩
    · obtain ⟨e, he, hze, -⟩ := h1
      exact ⟨_, e.open_source.mem_nhds hze, e, DeSitterSide.isSideDev_chart he⟩
    · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h1) (hni z hz)
    · exact DeSitterSide.exists_isSideDev_apex hC (HypDegreeLightlike.exists_nhds_inter_sing hA z) hp (by omega)

/-- **The labels of the photons from the two sides**, future form. -/
theorem Hyps.localSides (h : Hyps A T H Z true) : LocalSides A H Z := by
  have hA := h.surface
  obtain ⟨W, hWo, hZW, -, hWH⟩ := h.sides.collar
  have hWH' : W ∩ A.hypPart true ⊆ H := (inter_subset_inter_right W (PhotonSides.hypPart_subset_hypAll _)).trans hWH
  intro z
  have hzP := HyphypRegular.subset_photonPart_of_mem h.component z.2
  rcases LeafEndsNoTachyon.photon_types h.sides.mem_ds (h.sides.closure_ds z.2) (h.sides.sign z.2) with h1 | ⟨L, _, C, hC, hp, h1 | ⟨k, -, -, hk, hk2, -⟩⟩
  · exact LightlikeSides.exists_label_regular ((A.mem_regPiece_iff.1 h1).1) h.sides.sign hWo (hZW z.2) hWH'
  · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h1)
      (HypDegreeLightlike.nonisolated_of_circle (HyphypRegular.subset_photonPart_of_mem h.component) h.circle z.2)
  · exact LightlikeSides.exists_label_apex h.sides.sign hC hp (by rw [hk, hk2 (h.degrees z hC.mem_sing hzP)])
      (HypDegreeLightlike.exists_nhds_inter_sing hA _) (hWo.mem_nhds (hZW z.2)) hWH'

/-! ## 5. The structure from the de Sitter side -/

variable {E E₁ E₂ : ℝ → Z} {D D₁ D₂ DS : ℝ → ℝ} {η : ℝ}

/-- **(1) Existence**, along every periodic covering of `Z`: one `D_S` for both foliations. -/
theorem Hyps.exists_isSidePair (h : Hyps A T H Z b) (hE : IsPeriodicCover E) : ∃ DS, IsSidePair A T Z b E DS := by
  haveI := h.surface.1.t2Space
  obtain ⟨D, hD, hR⟩ := h.signed.nearSide.exists_reads h.circle hE
  exact ⟨D, hE, hD, hR⟩

/-- **The structure is the same for both foliations** (l.1916): a pair that reads the ends of the leaves of one foliation reads those of the other. -/
theorem Hyps.isSidePair_iff_one (h : Hyps A T H Z b) (hη : η ^ 2 = 1) :
    IsSidePair A T Z b E D ↔ IsPeriodicCover E ∧ Continuous D ∧ ReadsEnds (AnnulusFullTurn.signed A b) T E D η := by
  haveI := h.surface.1.t2Space
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 η hη⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun η' hη' => h.signed.nearSide.readsEnds_of hη hη' h1.isCoveringMap.continuous h3⟩⟩

/-- `D_S` is an open map. -/
theorem Hyps.isOpenMap (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) : IsOpenMap DS := by
  haveI := h.surface.1.t2Space
  exact h.signed.nearSide.isOpenMap (one_pow 2) hP.cover hP.cont (hP.reads 1 (one_pow 2))

theorem Hyps.injective (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) : Function.Injective DS :=
  injective_of_isOpenMap_real hP.cont (h.isOpenMap hP)

/-- `D_S` is strictly increasing or strictly decreasing. -/
theorem Hyps.strictMono_or_strictAnti (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) : StrictMono DS ∨ StrictAnti DS :=
  hP.cont.strictMono_of_inj (h.injective hP)

/-- **(1) The changes that are allowed**: for a pair `(E, D)`, `g ∈ G̃` and `ψ : ℝ → ℝ` continuous such that `E ∘ ψ` is a periodic covering, `(E ∘ ψ, g ∘ D ∘ ψ)` is a pair. -/
theorem Hyps.comp (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E D) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hE : IsPeriodicCover fun s => E (ψ s)) (g : GTilde) :
    IsSidePair A T Z b (fun s => E (ψ s)) fun s => g (D (ψ s)) := by
  haveI := h.surface.1.t2Space
  exact ⟨hE, (GTilde.continuous g).comp (hP.cont.comp hψ), fun η hη =>
    h.signed.nearSide.readsEnds_comp hη hP.cover.isCoveringMap.continuous (hP.reads η hη) hψ g⟩

/-- **(1) Uniqueness**: for two pairs `(E₁, D₁)`, `(E₂, D₂)` and every continuous `ψ` with `E₂ = E₁ ∘ ψ` there is exactly one `g ∈ G̃` with `D₂ = g ∘ D₁ ∘ ψ`. -/
theorem Hyps.existsUnique_eq (h : Hyps A T H Z b) (h₁ : IsSidePair A T Z b E₁ D₁) (h₂ : IsSidePair A T Z b E₂ D₂) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hE : ∀ s, E₂ s = E₁ (ψ s)) : ∃! g : GTilde, ∀ s, D₂ s = g (D₁ (ψ s)) := by
  haveI := h.surface.1.t2Space
  obtain rfl : E₂ = fun s => E₁ (ψ s) := funext hE
  have h₃ : IsSidePair A T Z b (fun s => E₁ (ψ s)) fun s => D₁ (ψ s) := h.comp h₁ hψ h₂.cover 1
  obtain ⟨g, hg⟩ := h.signed.nearSide.exists_eq_comp (one_pow 2) h₂.cover h₃.cont h₂.cont (h₃.reads 1 (one_pow 2)) (h₂.reads 1 (one_pow 2))
  refine ⟨g, hg, fun g' hg' => GTilde.eq_of_eqOn (h.isOpenMap h₃ univ isOpen_univ) ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact (hg' s).symm.trans (hg s)

/-- **(1) Two pairs of `Z`**: `E₂ = E₁ ∘ ψ`, `D₂ = g ∘ D₁ ∘ ψ`, `g ∈ G̃`, where `ψ` is an increasing continuous bijection of `ℝ` with `ψ (s + 1) = ψ s + 1`, or a decreasing one with `ψ (s + 1) = ψ s − 1`. The first when `E₁` and `E₂` run `Z` in the same sense. -/
theorem Hyps.exists_eq (h : Hyps A T H Z b) (h₁ : IsSidePair A T Z b E₁ D₁) (h₂ : IsSidePair A T Z b E₂ D₂) :
    ∃ (g : GTilde) (ψ : ℝ → ℝ), Continuous ψ ∧ Function.Surjective ψ ∧ ((StrictMono ψ ∧ ∀ s, ψ (s + 1) = ψ s + 1) ∨ StrictAnti ψ ∧ ∀ s, ψ (s + 1) = ψ s - 1) ∧
      (∀ s, E₂ s = E₁ (ψ s)) ∧ ∀ s, D₂ s = g (D₁ (ψ s)) := by
  obtain ⟨ψ, ε, hψc, hψ, hψ1, hε⟩ := HypDegreeLightlike.exists_reparam h₁.cover h₂.cover
  obtain ⟨χ, ε', hχc, hχ, hχ1, hε'⟩ := HypDegreeLightlike.exists_reparam h₂.cover h₁.cover
  obtain ⟨g, hg, -⟩ := h.existsUnique_eq h₁ h₂ hψc fun s => (hψ s).symm
  have hinj : Function.Injective ψ := fun s t hst => h.injective h₂ (by rw [hg, hg, hst])
  have hsur : Function.Surjective ψ := by
    obtain ⟨m, hm⟩ := h₁.cover.fiber 0 (ψ (χ 0)) (by rw [hψ, hχ])
    have h1 : ∀ s, ψ (χ s) = s + m := congrFun (h₁.cover.isCoveringMap.eq_of_comp_eq (g₁ := fun s => ψ (χ s)) (g₂ := fun s => s + m)
      (hψc.comp hχc) (continuous_id.add continuous_const) (funext fun s => by
        simp only [Function.comp_apply]; rw [hψ, hχ, h₁.cover.add_int]) 0 hm)
    exact fun y => ⟨χ (y - m), by rw [h1]; ring⟩
  refine ⟨g, ψ, hψc, hsur, ?_, fun s => (hψ s).symm, hg⟩
  have h0 := hψ1 0
  rcases hψc.strictMono_of_inj hinj with hm | hm
  · refine Or.inl ⟨hm, ?_⟩
    have := hm (show (0 : ℝ) < 0 + 1 by norm_num)
    rcases hε with rfl | rfl
    · simpa using hψ1
    · push_cast at h0; linarith
  · refine Or.inr ⟨hm, ?_⟩
    have := hm (show (0 : ℝ) < 0 + 1 by norm_num)
    rcases hε with rfl | rfl
    · push_cast at h0; linarith
    · intro s; rw [hψ1]; push_cast; ring

/-- **« `D_S` is onto » does not depend on the pair.** -/
theorem Hyps.surjective_iff (h : Hyps A T H Z b) (h₁ : IsSidePair A T Z b E₁ D₁) (h₂ : IsSidePair A T Z b E₂ D₂) :
    Function.Surjective D₁ ↔ Function.Surjective D₂ := by
  have key : ∀ {E₁ E₂ : ℝ → Z} {D₁ D₂ : ℝ → ℝ}, IsSidePair A T Z b E₁ D₁ → IsSidePair A T Z b E₂ D₂ → Function.Surjective D₁ → Function.Surjective D₂ := by
    intro E₁ E₂ D₁ D₂ h₁ h₂ hs y
    obtain ⟨g, ψ, -, hψ, -, -, hg⟩ := h.exists_eq h₁ h₂
    obtain ⟨x, hx⟩ := hs (g⁻¹ y)
    obtain ⟨s, rfl⟩ := hψ x
    exact ⟨s, by rw [hg, hx, GTilde.apply_inv_apply]⟩
  exact ⟨key h₁ h₂, key h₂ h₁⟩

/-- **The lifted holonomy from the de Sitter side**: `D_S (s + 1) = f_S (D_S s)` for exactly one `f_S ∈ G̃`. -/
theorem Hyps.existsUnique_holonomy (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) : ∃! f : GTilde, ∀ s, DS (s + 1) = f (DS s) := by
  have hE : (fun s => E (s + 1)) = E := funext hP.cover.add_one
  have h' : IsSidePair A T Z b E fun s => DS (s + 1) := by
    have := h.comp hP (ψ := fun s => s + 1) (by fun_prop) (by rw [hE]; exact hP.cover) 1
    rwa [hE] at this
  exact h.existsUnique_eq hP h' continuous_id fun _ => rfl

/-- **The condition on a pair is not empty**: at every `z ∈ Z`, for both foliations, some half-leaf of `T` ends. -/
theorem Hyps.exists_leaf (h : Hyps A T H Z b) (hη : η ^ 2 = 1) (z : Z) : ∃ p ∈ T, FutureEnd (AnnulusFullTurn.signed A b) η p z :=
  h.signed.nearSide.leaf η hη z

/-- **The transversal**, for both foliations: through every `p ∈ T` whose `η`-half-leaf of `signed A b` ends at `z ∈ Z`, a map `σ : Z → M`, continuous at `z`, such that for `z'` near `z` the half-leaf of `σ z' ∈ T` ends at `z'`. -/
theorem Hyps.exists_transversal (h : Hyps A T H Z b) (hη : η ^ 2 = 1) {z : Z} {p : M} (hp : p ∈ T) (hE : FutureEnd (AnnulusFullTurn.signed A b) η p z) :
    ∃ σ : Z → M, ContinuousAt σ z ∧ σ z = p ∧ ∀ᶠ z' : Z in 𝓝 z, σ z' ∈ T ∧ FutureEnd (AnnulusFullTurn.signed A b) η (σ z') z' :=
  h.signed.nearSide.transversal η hη z p hp hE

/-- **One element for both foliations near `Z`.** -/
theorem Hyps.reads_both (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) (a : ℝ) :
    ∃ N ∈ 𝓝 a, ∃ W ∈ 𝓝 (E a : M), ∀ p ∈ W, p ∈ A.regDeSitter → ∀ e ∈ (AnnulusFullTurn.signed A b).atlas, p ∈ e.source →
      ∃ G, ∀ η : ℝ, η ^ 2 = 1 → ∀ a' ∈ N, Reads (AnnulusFullTurn.signed A b) T (fun a => (E a : M)) DS η e p a' G := by
  haveI := h.surface.1.t2Space
  obtain ⟨N, hN, W, hW, h1⟩ := h.signed.nearSide.reads_both hP.cover.isCoveringMap.continuous (one_pow 2) (hP.reads 1 (one_pow 2)) a
  refine ⟨N, hN, W, hW, fun p hp hpd => h1 p hp ?_⟩
  cases b
  · show p ∈ A.neg.regDeSitter
    rw [SingularHSStructure.regDeSitter_neg]; exact hpd
  · exact hpd

/-- **The element of a reading is unique**, for one foliation. -/
theorem Hyps.reads_unique (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) (hη : η ^ 2 = 1) {p : M} {a : ℝ} {e : OpenPartialHomeomorph M (HS 2)}
    {G G' : Causal.Flat.lorentz 2} (hp : p ∈ T) (hpE : FutureEnd (AnnulusFullTurn.signed A b) η p (E a))
    (h1 : Reads (AnnulusFullTurn.signed A b) T (fun a => (E a : M)) DS η e p a G) (h2 : Reads (AnnulusFullTurn.signed A b) T (fun a => (E a : M)) DS η e p a G') : G = G' := by
  haveI := h.surface.1.t2Space
  exact h.signed.nearSide.reads_unique hη hP.cover hP.cont (hP.reads η hη) hp hpE h1 h2

/-! ## 6. The two sides compared -/

/-- **(2) The comparison at every photon of `Z`**, for every de Sitter-side pair `(E, D_S)` and every hyperbolic-side pair `(E, D)` along one covering `E`. -/
theorem Hyps.pointCompare (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) (a : ℝ) :
    PointCompare A (fun s => (E s : M)) D DS a := by
  obtain ⟨D₀, hD₀, hc⟩ := h.signed.nearSide.exists_pair h.signed.surface h.circle h.signed.localSides hP.cover
  obtain ⟨γ, hγ⟩ := ConeRecutCircle.exists_eq_comp h.surface (LightlikeSides.isHypSidePair_of_signed hD₀) hH
  obtain ⟨Λm, Λp, h1, h2, h3, h4, h5⟩ := (hc DS hP.cont (hP.reads 1 (one_pow 2)) a).comp γ
  have hsing : (AnnulusFullTurn.signed A b).sing = A.sing := by cases b <;> rfl
  simp only [← hγ] at h1 h5
  exact ⟨Λm, Λp, h1, fun h => h2 (by rw [hsing]; exact h), fun b' hb => h3 b' (LightlikeSides.signAt_signed hb b),
    fun h => h4 (LightlikeSides.twisted_signed h b), h5⟩

theorem Hyps.steps (h : Hyps A T H Z b) (hP : IsSidePair A T Z b E DS) (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D)
    {b' : Bool} (hs : ∀ z ∈ Z, z ∈ A.sing → SignAt b' A z) : Steps b' D DS := fun a => by
  obtain ⟨Λm, Λp, -, -, h3, -, h5⟩ := h.pointCompare hP hH a
  refine ⟨Λm, Λp, h3 b' ?_, h5⟩
  by_cases hsg : (E a : M) ∈ A.sing
  · exact hs _ (E a).2 hsg
  · exact fun L _ C hC _ => absurd hC.mem_sing hsg

/-- **The two holonomies, compared**, `D` increasing, `D (s + 1) = f (D s)`, `D_S (s + 1) = f_S (D_S s)`. If every singular point of `Z` is positive in the convention of record, then for one `Γ ∈ G̃`, `D_S = Γ ∘ D` just before `0`, `D_S ≤ Γ ∘ D` after `0`, `D_S ≥ Γ ∘ D` before, and `f_S ≤ Γ f Γ⁻¹`. -/
theorem Hyps.holonomy_le (h : Hyps A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z) (hP : IsSidePair A T Z b E DS)
    (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) (hD : StrictMono D) {f fS : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) (hfS : ∀ s, DS (s + 1) = fS (DS s)) :
    ∃ Γ : GTilde, (∀ᶠ s in 𝓝[≤] 0, DS s = Γ (D s)) ∧ (∀ s, 0 ≤ s → DS s ≤ Γ (D s)) ∧ (∀ s, s ≤ 0 → Γ (D s) ≤ DS s) ∧ ∀ y, fS y ≤ (Γ * f * Γ⁻¹) y :=
  (h.steps hP hH fun z hz hz' => LightlikeSides.signAt_true (hs z hz hz')).exists_normal hH.contD hD hf hfS

/-- **The literal sign**: if every singular point of `Z` satisfies `GX.SingularHSStructure.IsPositiveAt`, all the inequalities are reversed. -/
theorem Hyps.holonomy_ge (h : Hyps A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveAt z) (hP : IsSidePair A T Z b E DS)
    (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) (hD : StrictMono D) {f fS : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) (hfS : ∀ s, DS (s + 1) = fS (DS s)) :
    ∃ Γ : GTilde, (∀ᶠ s in 𝓝[≤] 0, DS s = Γ (D s)) ∧ (∀ s, 0 ≤ s → Γ (D s) ≤ DS s) ∧ (∀ s, s ≤ 0 → DS s ≤ Γ (D s)) ∧ ∀ y, (Γ * f * Γ⁻¹) y ≤ fS y :=
  (h.steps hP hH fun z hz hz' => LightlikeSides.signAt_false (hs z hz hz')).exists_normal hH.contD hD hf hfS

theorem Hyps.surjective_aux (h : Hyps A T H Z b) {b' : Bool} (hs : ∀ z ∈ Z, z ∈ A.sing → SignAt b' A z) (hP : IsSidePair A T Z b E DS)
    (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) :
    if b' then Function.Surjective DS → Function.Surjective D else Function.Surjective D → Function.Surjective DS := by
  obtain ⟨f, hf, -⟩ := ConeRecutCircle.existsUnique_holonomy h.surface hH
  obtain ⟨fS, hfS, -⟩ := h.existsUnique_holonomy hP
  exact (h.steps hP hH hs).surjective hH.contD (ConeRecutCircle.strictMono_or_strictAnti hH) hP.cont (h.injective hP) hf hfS

/-- **(3) « Onto » passes from the de Sitter side to the hyperbolic side**, in the convention of record: if every singular point of `Z` satisfies `GX.SingularHSStructure.IsPositiveGlueAt` and the `D_S` of one de Sitter-side pair is onto, the `D` of every hyperbolic-side pair is onto. The two pairs need not
have the same covering. -/
theorem Hyps.surjective_of_positiveGlue (h : Hyps A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z)
    (hP : IsSidePair A T Z b E DS) (hon : Function.Surjective DS) {E' : ℝ → M} (hH : IsHypSidePair A Z H b E' D) : Function.Surjective D := by
  haveI := h.surface.1.t2Space
  obtain ⟨E₁, hE₁, rfl⟩ := LightlikeSides.isPeriodicCover_of_pair hH
  obtain ⟨DS₁, hP₁⟩ := h.exists_isSidePair hE₁
  exact h.surjective_aux (b' := true) (fun z hz hz' => LightlikeSides.signAt_true (hs z hz hz')) hP₁ hH ((h.surjective_iff hP hP₁).1 hon)

/-- **(3) for the literal sign: the implication goes the other way**, from the hyperbolic side to the de Sitter side. -/
theorem Hyps.surjective_of_positive (h : Hyps A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveAt z)
    {E' : ℝ → M} (hH : IsHypSidePair A Z H b E' D) (hon : Function.Surjective D) (hP : IsSidePair A T Z b E DS) : Function.Surjective DS := by
  haveI := h.surface.1.t2Space
  obtain ⟨E₁, hE₁, rfl⟩ := LightlikeSides.isPeriodicCover_of_pair hH
  obtain ⟨DS₁, hP₁⟩ := h.exists_isSidePair hE₁
  exact (h.surjective_iff hP₁ hP).1 (h.surjective_aux (b' := false) (fun z hz hz' => LightlikeSides.signAt_false (hs z hz hz')) hP₁ hH hon)

/-- **Without singular point on `Z` the two structures coincide** (l.1923), whatever the singular points of `T`: the de Sitter-side pairs are exactly the hyperbolic-side pairs. -/
theorem Hyps.isSidePair_iff_isHypSidePair (h : Hyps A T H Z b) (hns : ∀ z ∈ Z, z ∉ A.sing) :
    IsSidePair A T Z b E D ↔ IsHypSidePair A Z H b (fun s => (E s : M)) D := by
  haveI := h.surface.1.t2Space
  have key : ∀ {D DS : ℝ → ℝ}, IsSidePair A T Z b E DS → IsHypSidePair A Z H b (fun s => (E s : M)) D → ∃ g : GTilde, ∀ s, DS s = g (D s) := by
    intro D DS hP hH
    obtain ⟨g, hg⟩ := ConeRecutCircle.exists_forall_germ (D₁ := DS) hH.isOpenMap isPreconnected_univ (fun a _ => by
      obtain ⟨Λm, Λp, -, h2, -, -, h5⟩ := h.pointCompare hP hH a
      obtain rfl := h2 (hns _ (E a).2)
      refine ⟨Λm, ?_⟩
      filter_upwards [h5] with t ht
      exact (le_total (D t) (D a)).elim ht.1 ht.2) (mem_univ 0)
    exact ⟨g, fun s => (hg s trivial).self_of_nhds⟩
  constructor
  · intro hP
    obtain ⟨φ⟩ := id h.circle
    obtain ⟨D₀, hD₀⟩ := HypDegreeLightlike.exists_isHypSidePair h.surface h.degrees h.component h.circle h.sides.mem_hyp
      ⟨_, (φ.symm 1).2, h.sides.closure_hyp (φ.symm 1).2⟩ hP.cover
    obtain ⟨g, hg⟩ := key hP hD₀
    rw [funext hg]; exact ConeRecutCircle.isHypSidePair_smul hD₀ g
  · intro hH
    obtain ⟨E₁, hE₁, he⟩ := LightlikeSides.isPeriodicCover_of_pair hH
    obtain rfl : E₁ = E := funext fun s => Subtype.ext (congrFun he s)
    obtain ⟨DS, hP⟩ := h.exists_isSidePair hE₁
    obtain ⟨g, hg⟩ := key hP hH
    have := h.comp hP continuous_id hE₁ g⁻¹
    rwa [show (fun s => g⁻¹ (DS (id s))) = D from funext fun s => by rw [id, hg, GTilde.inv_apply_apply]] at this

end Main

/-! ## 7. The statements of the strict files, from the new hypotheses -/

section Old

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z : Set M} {b : Bool} {E E₁ E₂ : ℝ → Z} {D D₁ D₂ DS : ℝ → ℝ}

/-- `GX.DeSitterSide.exists_isSidePair` and `GX.LightlikeSides.exists_isSidePair_along`. -/
example (h : DeSitterSide.Hyps A T Z b) (hE : IsPeriodicCover E) : ∃ DS, IsSidePair A T Z b E DS :=
  (Hyps.of_deSitterSide h).choose_spec.exists_isSidePair hE

/-- `GX.DeSitterSide.IsSidePair.exists_eq`. -/
example (h : DeSitterSide.Hyps A T Z b) (h₁ : IsSidePair A T Z b E₁ D₁) (h₂ : IsSidePair A T Z b E₂ D₂) :
    ∃ (g : GTilde) (ψ : ℝ → ℝ), Continuous ψ ∧ (∀ s, E₂ s = E₁ (ψ s)) ∧ ∀ s, D₂ s = g (D₁ (ψ s)) := by
  obtain ⟨g, ψ, h1, -, -, h2, h3⟩ := (Hyps.of_deSitterSide h).choose_spec.exists_eq h₁ h₂
  exact ⟨g, ψ, h1, h2, h3⟩

/-- `GX.LightlikeSides.existsUnique_holonomy_side`. -/
example (h : DeSitterSide.Hyps A T Z b) (hP : IsSidePair A T Z b E DS) : ∃! f : GTilde, ∀ s, DS (s + 1) = f (DS s) :=
  (Hyps.of_deSitterSide h).choose_spec.existsUnique_holonomy hP

/-- `GX.LightlikeSides.TwoSides.pointCompare`. -/
example (h : LightlikeSides.TwoSides A T H Z b) (hP : IsSidePair A T Z b E DS) (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) (a : ℝ) :
    PointCompare A (fun s => (E s : M)) D DS a := (Hyps.of_twoSides h).pointCompare hP hH a

/-- `GX.LightlikeSides.lightlike_two_sides`. -/
example (h : LightlikeSides.TwoSides A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (∃ E D, IsHypSidePair A Z H b E D) ∧ ∀ (E : ℝ → Z) (DS : ℝ → ℝ), IsSidePair A T Z b E DS → Function.Surjective DS →
      ∀ (E' : ℝ → M) (D : ℝ → ℝ), IsHypSidePair A Z H b E' D → Function.Surjective D := by
  have h' := Hyps.of_twoSides h
  obtain ⟨φ⟩ := id h'.circle
  obtain ⟨E, hE⟩ := exists_isPeriodicCover h'.circle
  obtain ⟨D, hD⟩ := HypDegreeLightlike.exists_isHypSidePair h'.surface h'.degrees h'.component h'.circle h.mem ⟨_, (φ.symm 1).2, h.adj (φ.symm 1).2⟩ hE
  exact ⟨⟨_, D, hD⟩, fun E DS hP hon E' D hH => h'.surjective_of_positiveGlue hs hP hon hH⟩

end Old

/-! ## 8. The instance -/

section Instances

/-- The hyperbolic-side pair of `∂ℍ²_b` in `HS²` with a declared de Sitter point: `E s = bdPt b s`, `D s = s`, the side map being the identity. -/
theorem isHypSidePair_hsPt (b : Bool) : IsHypSidePair LeafExtended.hsPt (HS.piece 2 (bdPiece b)) (HS.piece 2 (hypPiece b)) b (bdPt b) fun s => s where
  contE := HypExpDisc.continuous_bdPt b
  range := by
    ext σ
    exact ⟨fun ⟨s, hs⟩ => hs ▸ HypExpDisc.bdPt_mem b s, fun h => HypExpDisc.exists_bdPt h⟩
  fiber s t := HypExpDisc.bdPt_eq_iff
  contD := continuous_id
  side a := by
    refine ⟨univ, fun σ => σ, isOpen_univ, mem_univ _, continuousOn_id, injOn_id _, ⟨continuousOn_id, fun σ hσ => ⟨fun hs => ?_, fun e he hσe => ?_⟩⟩,
      fun σ hσ => hσ.2, Eventually.of_forall fun s => rfl⟩
    · have h1 : σ = isoBasePt := (hs : σ ∈ (∅ ∪ {isoBasePt} : Set (HS 2))).resolve_left fun h => h
      have h2 := HS.region_eq_of_mem hσ.2
      rw [h1, HS.region_eq_of_mem isoBasePt_mem] at h2
      cases b <;> exact absurd h2 (by decide)
    · exact ⟨1, Eventually.of_forall fun σ' => by rw [LeafExtended.hsPt_apply he, one_smul]⟩

/-- **The instance**, both signs: `HS²` with one point of `dS²` declared singular, `T = dS²`, `Z = ∂ℍ²_b`, `H = ℍ²_b`. All the hypotheses at once, with a singular point in `T`; `GX.DeSitterSide.Hyps` holds for no region, circle and sign. A de Sitter-side pair exists, every `D_S` is onto, and `Z` has no
singular point, so the hypotheses of (3) hold too. -/
theorem instance_deSitter_declared (b : Bool) :
    let A := LeafExtended.hsPt
    let T := HS.piece 2 .deSitter
    let Z := HS.piece 2 (bdPiece b)
    let H := HS.piece 2 (hypPiece b)
    Hyps A T H Z b ∧ A.sing = {isoBasePt} ∧ isoBasePt ∈ T ∧ (∀ T' Z' b', ¬ DeSitterSide.Hyps A T' Z' b') ∧ (∀ z ∈ Z, z ∉ A.sing) ∧
      (∃ E DS, IsSidePair A T Z b E DS) ∧ (∀ E DS, IsSidePair A T Z b E DS → Function.Surjective DS) ∧
      ∀ E' D, IsHypSidePair A Z H b E' D → Function.Surjective D := by
  intro A T Z H
  obtain ⟨hA, hsing, hmem, hhd, hZ, hZc, hH, hZH, hno, -⟩ := HypDegreeLightlike.instance_deSitter_declared b
  obtain ⟨φ⟩ := id hZc
  obtain ⟨b', T', H', hS⟩ := PhotonSides.component_sides hA hhd hZ
  obtain ⟨rfl, rfl⟩ := hS.hyp_unique b H hH ⟨_, (φ.symm 1).2, hZH (φ.symm 1).2⟩
  have hds : A.dsRegions = {T} := by
    obtain ⟨-, p2, -⟩ := HyphypRegular.parts_declareAt (A := SingularHSStructure.ofHSSurface (HS 2)) rfl isoBasePt
    rw [← SingularHSStructure.dsRegions_ofHSSurface_hs2]
    show {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x} = _
    rw [show A.dsPart = _ from p2]; rfl
  have hT : T' = T := by have := hS.mem_ds; rwa [hds, mem_singleton_iff] at this
  rw [hT] at hS
  have h : Hyps A T H Z b := ⟨hA, hhd, hZ, hZc, hS⟩
  have hns : ∀ z ∈ Z, z ∉ A.sing := fun z hz hs => by
    rw [hsing, mem_singleton_iff] at hs
    refine absurd ?_ (HyphypRegular.subset_photonPart_of_mem hZ hz)
    rw [hs]; exact Or.inr (PhotonSides.dsRegions_subset hS.mem_ds hmem)
  have hon : ∀ E DS, IsSidePair A T Z b E DS → Function.Surjective DS := fun E DS hP =>
    h.surjective_of_positive (fun z hz hz' => absurd hz' (hns z hz)) (isHypSidePair_hsPt b) Function.surjective_id hP
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hZc
  obtain ⟨DS, hP⟩ := h.exists_isSidePair hE
  refine ⟨h, hsing, hmem, fun T' Z' b' h' => ?_, hns, ⟨E, DS, hP⟩, hon, fun E' D hD =>
    h.surjective_of_positiveGlue (fun z hz hz' => absurd hz' (hns z hz)) hP (hon E DS hP) hD⟩
  obtain ⟨H', h''⟩ := LightlikeSides.exists_twoSides h'
  exact hno T' H' Z' b' h''

/-- **Instances with a light-like point of non-trivial holonomy on `Z`**, both signs `b` of the photons and both signs `c` of the point, from `GX.LightlikeSides.instance_lightlike`: all the hypotheses; the singular points of `Z` satisfy `IsPositiveGlueAt` for `c = false`, `IsPositiveAt` for `c = true`; `D_S` and `D` are onto. Here `GX.LightlikeSides.TwoSides` holds too. -/
theorem instance_lightlike (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (T H Z : Set (BiSusp L)), C.HasType (.lightlike b c 2) ∧
      Hyps Δ.suspStructure T H Z b ∧ (Z ∩ Δ.suspStructure.sing).Nonempty ∧ (c = false → ∀ z ∈ Z, z ∈ Δ.suspStructure.sing → Δ.suspStructure.IsPositiveGlueAt z) ∧
      (c = true → ∀ z ∈ Z, z ∈ Δ.suspStructure.sing → Δ.suspStructure.IsPositiveAt z) ∧
      ∃ (E : ℝ → Z) (DS D : ℝ → ℝ), IsSidePair Δ.suspStructure T Z b E DS ∧ IsHypSidePair Δ.suspStructure Z H b (fun s => (E s : BiSusp L)) D ∧
        Function.Surjective DS ∧ Function.Surjective D := by
  obtain ⟨L, _, C, Δ, hC, h0, h1, T, H, Z, h, hN, E, D, DS, κ, hH, hP, hD, hDS, -⟩ := LightlikeSides.instance_lightlike b c
  exact ⟨L, inferInstance, C, Δ, T, H, Z, hC, .of_twoSides h, ⟨_, hN⟩, fun hc z _ hz => (h0 hc).1 z hz, fun hc z _ hz => (h1 hc).1 z hz, E, DS, D, hP, hH, hDS, hD⟩

/-- **An instance with a closed causal curve in `T`**, both signs, every `ζ > 0`: the regular HS-torus, `T = D_I`. All the hypotheses hold, `T` contains a closed causal curve, a de Sitter-side pair exists, and no `D_S` is onto: that `D_S` is onto does not follow from the hypotheses. -/
theorem instance_torus {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let T := TorusAdjacent.dsReg ζ true
    let Z := TorusAdjacent.photonCircle ζ true b
    Hyps A T (A.hypPart b) Z b ∧ (∃ γ : ℝ → PosposGlue.Tor ζ, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ (∃ E DS, IsSidePair A T Z b E DS) ∧
      ∀ E DS, IsSidePair A T Z b E DS → ¬ Function.Surjective DS := by
  intro A T Z
  obtain ⟨hA, hhd, hZP, hZc, hH, hZH, -, -, -, -, E', D, f, hD, hf, ⟨y, hy⟩, -⟩ := HypDegreeLightlike.instance_torus hζ b
  obtain ⟨-, -, hT, -, hc, ⟨z₀, hz₀, hz₀b, hZ⟩, -⟩ := AnnulusFullTurn.no_ccc_needed_torus hζ b
  have hz₀Z : z₀ ∈ Z := by rw [show Z = _ from hZ]; exact mem_connectedComponentIn (AnnulusFullTurn.mem_photonPart_of_regPiece hz₀b)
  obtain ⟨b', T', H', h⟩ := exists_hyps hA hhd hZP hZc
  obtain ⟨rfl, hH'⟩ := h.sides.hyp_unique b _ hH ⟨z₀, hz₀Z, hZH hz₀Z⟩
  have hT' : T = T' := h.sides.ds_unique _ hT ⟨z₀, hz₀Z, frontier_subset_closure hz₀⟩
  rw [← hT', ← hH'] at h
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hZc
  obtain ⟨DS, hP⟩ := h.exists_isSidePair hE
  refine ⟨h, hc, ⟨E, DS, hP⟩, fun E DS hP hon => ?_⟩
  have hs : Function.Surjective D := h.surjective_of_positiveGlue (fun z _ hz => absurd hz (by rw [hsTorusQuotient_sing]; exact notMem_empty z)) hP hon hD
  obtain ⟨s, rfl⟩ := hs y
  have hinj : Function.Injective D := injective_of_isOpenMap_real hD.contD hD.isOpenMap
  have := hinj ((hf s).trans hy)
  linarith

end Instances

end GX.SideLocal
