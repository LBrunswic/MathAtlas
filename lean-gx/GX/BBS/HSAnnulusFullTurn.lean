import GX.BBS.HSRegionAnnulus
import GX.BBS.HSIsotropicApexOrient
import GX.BBS.HSTorusAdjacent

/-!
# A region of `dS²(Σ)` without singular point in its closure: the developing map of its circle of photons is onto

Research target `T-bbs-ds-annulus-full-turn` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 4), the de Sitter half of
`bbsprop:hyphyp` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2148) for such a region. **No label is marked** (SCOPE (a)). 0 `sorry`,
standard axioms only.

> this structure is hyperbolic of degree $0$: it is the quotient of an interval $I$ of $\R\PP^1$ by a hyperbolic element $\gamma_{0}$,
> with no fixed point inside $I$. (l.2099–2100)
>
> The developing map $\cD: \widetilde{T}' \to \R\PP^1 \times \R\PP^1 \setminus \kD$ maps every leaf of
> $\widetilde{\cF}'_{1}$ into a fiber $\{ \ast \} \times \R\PP^1$. Besides, as affine lines, they are complete affine lines,
> meaning that they still develop onto the entire geodesic $\{ \ast \} \times (\R\PP^1 \setminus \{ \ast \})$. (l.2107–2109)
>
> Finally, let $g$ be a parabolic or hyperbolic element of $\tilde{G}$ fixing a point $x_0$
> in $\widetilde{\R\PP}^1$. […] Then the action of $g$ on $]x_0, x_1[$ is free and properly discontinuous, the quotient space
> is a \textit{parabolic} or \textit{hyperbolic circle of degree $0$.} (l.705–710)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`; `b` a sign, `false` past, `true` future; `ε = ±1` the foliation. `Z` is the component of the
photons through a regular photon `z₀ ∈ frontier T` of sign `b`. `ℝP̃¹ = ℝ`, `δ x = x + 1`.

* **The theorem** `full_turn`: `Σ` compact, `T ∈ A.dsRegions`, `closure T ∩ 𝒮 = ∅`, no closed causal curve contained in `T`, `Z` a circle.
  Then `Z ⊆ frontier T`, all its points are regular photons of sign `b`, and for **every** periodic covering `E : ℝ → Z` and **every** continuous lift
  `D : ℝ → ℝP̃¹` of a developing map along `E` (`IsDev`), `D` is onto; such a pair exists; `Z` is not of degree `0`
  (`CircleOfDegreeZero`). `not_degreeZero_of_adjacent`: the same in the form of the proposition, `T` adjacent to a region `H` along `Z`.
  `holonomy_of_circle`: every lifted holonomy `f` of `Z` satisfies `f x > x` for all `x`, so `Z` is elliptic or, if `f = δᵏ g` with `g` having a fixed point, `k ≥ 1`.
* **The leaf** `leaf_turn` (l.2107–2109): the `ε`-leaf of `T` that ends at `E a`, run by `c : ℝ → T`; the `(−ε)`-leaf through `c s` ends at `E (β s)`,
  `β` continuous; `s ↦ D (β s)` is injective with image `]D a, D a + 1[` or `]D a − 1, D a[`, according to the sign `ε · turnSign b`.
* **« Of degree `0` ».** `IsDegreeZero L`, for an `ℝP¹`-circle `L`: a holonomy of `L`, lifted to `G̃` as in l.729–740 (`GX.HasLiftedHolonomy`), has a
  fixed point; equivalently `k = 0` in `f = δᵏ g` (`isDegreeZero_iff_factor`). `isDegreeZero_iff`: `L` is of degree `0` if and only if `D` is not onto, for any
  developing pair `(E, D)`. `IsDevPair.exists_eq`, `IsDevPair.surjective_iff`: change of covering, developing map and lift. `exists_Ioo_of_fixed`:
  then `f` is parabolic or hyperbolic and the developed image is the interval `]x₀, x₁[` of l.705–710 between two fixed points of `f`.
* **The structure on `Z`** is that of `GX.IsPhotonCircle.rp1ChartedSpace` on the HS-surface `Σ ∖ 𝒮` (`isPhotonCircle`, `regSet`). `isDev_iff`: `(E, D)` is a
  developing pair if and only if in every chart `e` of `A`, near every `a`, `e ∘ E = G • (∂ℍ²± ≅ ℝP¹)(D)` for some `G ∈ SO₀(1,2)`.
* **The steps.** `fibred`: `T ≃ₜ Z × ℝ` by the ends, for both foliations, with no hypothesis on the degrees of the singular points of `Σ` (they are not in
  `closure T`: `component_subset_closure`). `Reads … G`: in a chart at `p ∈ T`, `G ∈ SO₀(1,2)` sends `D` at the end of the `η`-half-leaf of a point `q` near `p` to the label of
  `q` in `dS²`; such a `G` exists (`exists_reads`) and is unique (`Fibred.reads_unique`). `Fibred.exists_readsBoth`: along the leaf one `G` serves both
  foliations, because it does at the photon `E a`. So `D (β s)` is a lift of the moving label of a leaf of `dS²`: `ε D (β s)` increases (`LeafPath.strictMono`), `D (β s)` is never `D a`
  modulo `ℤ` (`LeafPath.ne`), and returns to `D a` modulo `ℤ` at the other end of the leaf, which is a regular photon (`LeafPath.tendsto_bdAngle`): `Fibred.turn`.
* **The hypothesis on closed causal curves is used**, `no_ccc_needed_torus`: on the regular HS-torus `GX.hsTorusQuotient`, every `ζ > 0`, for `T = D_I` and both signs, all the
  other hypotheses hold, `T` contains a closed causal curve, one `D` has its values in `]−1/4, 1/4[`, no `D` is onto, and `Z` is of degree `0`.
* **Instances.** `instance_hs2`: `HS²`, `T = dS²`, both `b`. `instance_elliptic`: for every `θ > 0`, the suspension of an elliptic circle of cone angle `θ`, which has two
  singular points, every de Sitter region, both `b`; there `Z` is proved to be a circle (`isCircle_component`).

## Hypothesis checklist

| roadmap (T-bbs-ds-annulus-full-turn) / BBS | here |
|---|---|
| « `A` a compact singular HS-surface » | ✓ carried (`CompactSpace M`, `IsSingularHSSurface M A`) |
| « `T ∈ A.dsRegions` with closure `T ∩ A.sing = ∅` » | ✓ carried; the second is **not in the paper** (SCOPE (a)) |
| « no closed causal curve in `T` » (l.2044) | ✓ carried, for curves contained in `T`; not droppable (`no_ccc_needed_torus`) |
| « `Z` the circle of photons of `∂ℍ²₋(Σ)` in `frontier T` », « the same for the future circle » | ✓ both signs `b`; `Z` a component of the photons with one point in `frontier T`, the rest is proved. ⚠ `Z` homeomorphic to the circle is a hypothesis (SCOPE (b)) |
| « `e : ℝ → Z` its universal cover, `D : ℝ → ℝ` the lift of its developing map » | ✓ every choice of the three; no orientation is asked |
| « (the charts of `A` along `Z`) » | ✓ `isDev_iff` |
| connected (l.1862), positive (l.2058), no singular point of degree `≥ 4` (l.1116) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hyphyp`.** The hypothesis « `H̄` is not homeomorphic to the disk » does not appear: the proposition needs `bbsprop:hypdegree0`,
  of which « of degree `0` », for a circle without singular point, is `GX.HypDegreeZero.circleOfDegreeZero`. With it `full_turn` excludes such a `T` beside such an `H`, if the cone angles of `H` are `≤ 2π`: `GX.HypDegreeZero.isOpenDisk_of_adjacent`.
  The regions with a singular point in their closure are not treated: neither those with a BTZ-like point in `T` or an extreme BTZ-like point in `frontier T` (the two
  alternatives of the conclusion, l.2061–2062, so both fail for the `T` of this file), nor those with a tachyon in `T` or a light-like point on a boundary circle, for which
  the paper uses its regularization (l.2074–2096) and positivity (l.2131–2148).
  For light-like points on the boundary circles, `T` itself without singular point, see `GX.BBS.HSDeSitterSideFullTurn` and, for the comparison with the side of `H`, `GX.BBS.HSLightlikeSides`.
* **(b) The circle.** That a component of the photons without singular point is homeomorphic to `Circle` follows from the classification of compact connected 1-manifolds
  (`CompactOneManifoldInput`, DEC-295, proved in `GX.CompactOneManifold.compactOneManifoldInput`); here it is a hypothesis, as in « the circle of photons ». It is proved in the instances, without the input.
* **(c) Which structure.** The structure on `Z` is read in the charts of `A` at the points of `Z`. By `GX.BBS.PhotonCircles`, SCOPE (c), this is the reading of the hub for the structure
  « from the hyperbolic side » (l.1903–1905). The structure « from the de Sitter side » (l.1907–1922) is not defined here; `Fibred.exists_readsBoth` is stated along one leaf,
  not as an equality of two structures. It is defined in `GX.BBS.HSDeSitterSide`, light-like points on `Z` allowed. The paper asserts that the two coincide when `Z` has no light-like singularity (l.1923);
  for `Z` without singular point, and under the hypotheses of that file, they have the same developing pairs (`GX.DeSitterSide.isDev_iff_isSidePair`). `full_turn` does not need it.
  `CircleOfDegreeZero A Z` is for a `Z` without singular point: it is false for a circle through one (`not_circleOfDegreeZero_of_sing`), so it does not state
  `bbsprop:hypdegree0` for a circle `C` with light-like singularities, whose structure from the hyperbolic side is read on the pairs of `GX.HypExpDisc.IsHypSidePair` (DEC-321).
* **(d) Degree `0`.** `IsDegreeZero` covers the parabolic and the hyperbolic circles of degree `0` (l.710); `bbsprop:hypdegree0` says « hyperbolic of degree 0 », which implies it. That `L` is isomorphic to
  the quotient of `]x₀, x₁[` by `f` (l.717, l.752–753) is not restated. `bbsprop:hypdegree0` is `GX.HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle`.
* **(e)** In `leaf_turn` the image of `D ∘ β` is found from its limits at the two ends. The developing map of the universal cover of `T` (l.2107) is not constructed, nor `W` (l.2110).
* **(f)** Positivity is not used, so neither convention (OQ-179) matters; OQ-176 is not touched.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSRegionAnnulus`, `GX.BBS.HSIsotropicApexOrient` and
`GX.BBS.HSTorusAdjacent` (and through them `GX.BBS.PhotonCircles`, `GX.BBS.RP1Circles`, `GX.BBS.HSLeafEndsRegular`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSinkLight GX.RegionAnnulus
open scoped MatrixGroups

namespace GX.AnnulusFullTurn

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Labels, and the developing map read in the charts -/

section Local

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {ε η : ℝ}

theorem isoField_isoCurve (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    isoField ε (isoCurve ε σ s) = isoField ε σ :=
  ((mem_isoLeaf_iff' hε hσ).1 (isoCurve_mem_isoLeaf ε σ s)).2

/-- The `(−ε)`-field along the `ε`-leaf is the moving label. -/
theorem isoField_neg_eq (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    isoField (-ε) (σ : HS 2) = (dsLabel ε hε σ : HS 2) := by
  have h := coe_isoField_eq_iota (neg_sq_eq_one hε) ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩
  rw [h]
  exact congrArg _ (iota_congr (neg_neg ε) _ hε _)

theorem isoField_ne (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    isoField ε σ ≠ isoField (-ε) σ := by
  have h1 := isoField_neg_eq hε ⟨σ, hσ⟩
  have h2 := coe_isoField_eq_iota hε ⟨σ, mem_closedDS_of_mem_deSitter hσ⟩
  intro h
  refine dsLabel_ne hε ⟨σ, hσ⟩ (Subtype.ext ?_)
  rw [← h1]
  exact h.symm.trans h2

/-- **The developing map read in the charts of `A`**: `E : ℝ → Σ` with values photons of `∂ℍ²₊(Σ)`, `D : ℝ → ℝ`;
near every `a`, in every chart `e` at `E a`, `e ∘ E = G • bdAngle ∘ D` for some `G ∈ SO₀(1,2)`. -/
def BdDev (A : SingularHSStructure M) (E : ℝ → M) (D : ℝ → ℝ) : Prop :=
  ∀ e ∈ A.atlas, ∀ a, E a ∈ e.source →
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ a' in 𝓝 a, e (E a') = G • (bdAngle (D a') : HS 2)

/-- `G` reads the ends: for `q ∈ T` near `p` whose future `η`-half-leaf ends at `E a'`, `a'` near `a`, the end of the
`η`-leaf of `e q` in `dS²` is `G • bdAngle (D a')`. -/
def Reads (A : SingularHSStructure M) (T : Set M) (E : ℝ → M) (D : ℝ → ℝ) (η : ℝ)
    (e : OpenPartialHomeomorph M (HS 2)) (p : M) (a : ℝ) (G : Causal.Flat.lorentz 2) : Prop :=
  ∀ᶠ x : M × ℝ in 𝓝 (p, a), x.1 ∈ T → FutureEnd A η x.1 (E x.2) →
    isoField η (e x.1) = G • (bdAngle (D x.2) : HS 2)

/-- Near a regular photon of `∂ℍ²₊(Σ)`, every chart reads the end of the half-leaves. -/
theorem chart_core [T2Space M] (hε : ε ^ 2 = 1) {y : M} {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hye : y ∈ e.source) (hyb : e y ∈ HS.piece 2 .bdPlus) {V : Set M} (hV : V ∈ 𝓝 y) :
    ∀ᶠ q in 𝓝 y, q ∈ A.regDeSitter → isoField ε (e q) ∈ e.target ∧
      e.symm (isoField ε (e q)) ∈ V ∧ FutureEnd A ε q (e.symm (isoField ε (e q))) := by
  have hV' : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hye))
      ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds ?_)
    rwa [e.left_inv hye]
  filter_upwards [e.open_source.mem_nhds hye,
    (e.continuousAt hye).eventually (eventually_isoCurve_mem hε hyb hV')] with q hqe hq hqd
  have hd : e q ∈ HS.piece 2 .deSitter := (A.mem_regDeSitter_iff.1 hqd).2 e he hqe
  obtain ⟨h1, h2⟩ := hq hd
  have hzb : e.symm (isoField ε (e q)) ∈ A.regPiece .bdPlus :=
    ⟨e, he, e.map_target h2.1, by rw [e.right_inv h2.1]; exact isoField_mem_bdPlus hε hd⟩
  have hlim : Tendsto (fun s => e.symm (isoCurve ε (e q) s)) atTop (𝓝 (e.symm (isoField ε (e q)))) :=
    (e.continuousAt_symm h2.1).tendsto.comp (tendsto_isoCurve_atTop hε hd)
  have hq0 : e.symm (isoCurve ε (e q) 0) = q := by rw [isoCurve_zero, e.left_inv hqe]
  have hread : ReadsLeaf A ε (e q) fun s => e.symm (isoCurve ε (e q) s) :=
    ⟨hd, e.continuousOn_symm.comp (continuous_isoCurve hε hd).continuousOn fun s hs => (h1 s hs).1,
      fun r _ => ⟨e, he, 1, 1, one_pos, fun r' hr' _ =>
        ⟨e.map_target (h1 r' hr').1, by rw [e.right_inv (h1 r' hr').1, one_smul]⟩⟩⟩
  have hE := hread.futureEnd hε hlim (notMem_regDeSitter_of_bdPlus hzb)
  rw [hq0] at hE
  exact ⟨h2.1, h2.2, hE.1⟩

variable {E : ℝ → M} {D : ℝ → ℝ} {e e' : OpenPartialHomeomorph M (HS 2)} {p x y : M} {a : ℝ}
  {G G' : Causal.Flat.lorentz 2}

/-- **At the photon `E a` one `G` reads the ends of both foliations.** -/
theorem reads_photon [T2Space M] (hTd : T ⊆ A.regDeSitter) (hD : BdDev A E D) (he : e ∈ A.atlas)
    (hae : E a ∈ e.source) (hab : E a ∈ A.regPiece .bdPlus) :
    ∃ G, ∀ η : ℝ, η ^ 2 = 1 → Reads A T E D η e (E a) a G := by
  obtain ⟨G, hG⟩ := hD e he a hae
  have hb : e (E a) ∈ HS.piece 2 .bdPlus := (A.mem_regPiece_iff.1 hab).2 e he hae
  refine ⟨G, fun η hη => ?_⟩
  filter_upwards [continuousAt_fst.eventually (chart_core hη he hae hb univ_mem),
    continuousAt_snd.eventually hG] with x h1 h2 hT hF
  obtain ⟨h3, -, h4⟩ := h1 (hTd hT)
  rw [← h2, ConvergesTo.unique h4 hF SingularHSStructure.isoFutLeafRel_trans, e.right_inv h3]

/-- Change of chart, the same for both foliations and all `a`. -/
theorem reads_chart (he : e ∈ A.atlas) (he' : e' ∈ A.atlas) (hp : p ∈ A.regDeSitter) (hpe : p ∈ e.source)
    (hpe' : p ∈ e'.source) : ∃ g : Causal.Flat.lorentz 2, ∀ (η : ℝ) (_ : η ^ 2 = 1) (a : ℝ) (G : _),
      Reads A T E D η e p a G → Reads A T E D η e' p a (g * G) := by
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hpe hpe'
  have hd := (A.mem_regDeSitter_iff.1 hp).2 e he hpe
  have hd' := (e.continuousAt hpe).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hd)
  refine ⟨g, fun η hη a G h => ?_⟩
  filter_upwards [h, continuousAt_fst.eventually hg, continuousAt_fst.eventually hd'] with x h1 h2 h3 hT hF
  rw [h2, isoField_smul hη g h3, h1 hT hF, mul_smul]

/-- Backwards along an arc read in one chart. -/
theorem reads_back (hη : η ^ 2 = 1) (hsat : ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T) (he : e ∈ A.atlas)
    (hxe : x ∈ e.source) (hxd : e x ∈ HS.piece 2 .deSitter) {L : ℝ} (hL : 0 ≤ L)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, isoCurve η (e x) (t * L) ∈ e.target)
    (h : Reads A T E D η e (e.symm (isoCurve η (e x) L)) a G) : Reads A T E D η e x a G := by
  obtain ⟨hc, hev⟩ := flow_near hη he hxe hxd (p := fun _ => L) continuousAt_const hseg
  have h1 : isoCurve η (e x) L ∈ e.target := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have h2 : ∀ᶠ q in 𝓝 x, e q ∈ HS.piece 2 .deSitter ∧ isoCurve η (e q) L ∈ e.target := by
    obtain ⟨d, hdc, hdx, hd⟩ := exists_reading hxe hxd
    have h3 : ContinuousAt (fun q => isoCurve η (d q : HS 2) L) x :=
      ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve η (v.1 : HS 2) v.2)
        (f := fun q => (d q, L)) (continuous_isoCurve_uncurry hη).continuousAt
        (hdc.prodMk continuousAt_const)
    filter_upwards [hd, h3.preimage_mem_nhds (e.open_target.mem_nhds (by rwa [hdx]))] with q h4 h5
    rw [← h4.2]; exact ⟨(d q).2, h5⟩
  have h3 : ContinuousAt (fun u : M × ℝ => (e.symm (isoCurve η (e u.1) L), u.2)) (x, a) :=
    (ContinuousAt.comp (g := fun q => e.symm (isoCurve η (e q) L)) (f := Prod.fst) hc
      continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [h3.eventually h, continuousAt_fst.eventually hev, continuousAt_fst.eventually h2]
    with u h4 h5 h6 hT hF
  have hr : A.IsoFutLeafRel η u.1 (e.symm (isoCurve η (e u.1) L)) := Relation.TransGen.single (h5.1 hL)
  have := h4 (hsat _ hT _ hr) (futureEnd_of_later hF hr)
  rwa [e.right_inv h6.2, isoField_isoCurve hη h6.1] at this

/-- **Every point of `T` has, in every chart, an element that reads the ends of the `η`-half-leaves near it.** -/
theorem exists_reads [T2Space M] (hη : η ^ 2 = 1) (hTd : T ⊆ A.regDeSitter)
    (hsat : ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T) (hD : BdDev A E D)
    (hab : E a ∈ A.regPiece .bdPlus) (hF : FutureEnd A η p (E a)) (he : e ∈ A.atlas) (hpe : p ∈ e.source) :
    ∃ G, Reads A T E D η e p a G := by
  obtain ⟨e₁, he₁, hae, -⟩ := id hab
  obtain ⟨G₁, hG₁⟩ := reads_photon hTd hD he₁ hae hab
  have h1 : ∀ᶠ q in 𝓝 (E a), Reads A T E D η e₁ q a G₁ :=
    (show ContinuousAt (fun q : M => (q, a)) (E a) by fun_prop).eventually (eventually_eventually_nhds.2 (hG₁ η hη))
  obtain ⟨w, hw, hw'⟩ := ConvergesTo.eventually hF SingularHSStructure.isoFutLeafRel_trans
    (inter_mem h1 (e₁.open_source.mem_nhds hae))
  replace hw : A.IsoFutLeafRel η p w := hw
  have hwd := (SingularHSStructure.isoLeafRel_regDeSitter hη hw.isoLeafRel).2
  obtain ⟨h2, h3⟩ := hw' w (SingularHSStructure.isoFutLeafRel_refl hwd)
  have step : ∀ {x y}, A.IsoFutArc η x y →
      (∀ e ∈ A.atlas, y ∈ e.source → ∃ G, Reads A T E D η e y a G) →
        ∀ e ∈ A.atlas, x ∈ e.source → ∃ G, Reads A T E D η e x a G := by
    intro x y h ih e he hxe
    have hxd := (SingularHSStructure.isoLeafRel_regDeSitter hη
      (show A.IsoFutLeafRel η x y from Relation.TransGen.single h).isoLeafRel).1
    obtain ⟨e₀, he₀, hx₀, hd₀, L, hL, hseg, rfl⟩ := read_from_start hη h
    obtain ⟨G, hG⟩ := ih e₀ he₀ (e₀.map_target (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩))
    obtain ⟨g, hg⟩ := reads_chart (T := T) (E := E) (D := D) he₀ he hxd hx₀ hxe
    exact ⟨_, hg η hη a G (reads_back hη hsat he₀ hx₀ hd₀ hL hseg hG)⟩
  have base : ∀ e ∈ A.atlas, w ∈ e.source → ∃ G, Reads A T E D η e w a G := fun e he hwe => by
    obtain ⟨g, hg⟩ := reads_chart (T := T) (E := E) (D := D) he₁ he hwd h3 hwe
    exact ⟨_, hg η hη a _ h2⟩
  have key : ∀ e ∈ A.atlas, p ∈ e.source → ∃ G, Reads A T E D η e p a G := by
    clear hF hpe he
    induction hw using Relation.TransGen.head_induction_on with
    | single h => exact step h base
    | head h _ ih => exact step h ih
  exact key e he hpe

/-- Two elements that agree on a developed open set are equal. -/
theorem eq_of_eventually_smul (hDo : IsOpenMap D)
    (h : ∀ᶠ a' in 𝓝 a, G • (bdAngle (D a') : HS 2) = G' • (bdAngle (D a') : HS 2)) : G = G' := by
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 h
  have hW : IsOpen (RP1.proj '' (D '' U)) := RP1.isOpenMap_proj _ (hDo _ hUo)
  have := psl_eq_of_eqOn (g := pslEquivLorentz.symm G) (h := pslEquivLorentz.symm G') hW
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ haU)⟩ (by
      rintro _ ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      have h1 := hU a' ha'
      rw [bdAngle, smul_rp1ToBdPlus, smul_rp1ToBdPlus] at h1
      exact rp1ToBdPlus.injective (Subtype.ext h1))
  exact pslEquivLorentz.symm.injective this

end Local

/-! ## 2. The fibration by the ends, and the full turn -/

/-- **The data**: `T` open in the regular de Sitter part, a union of leaves of both foliations, `Z` a set of regular photons
of `∂ℍ²₊(Σ)`; for `ε = ±1`, `T ≃ₜ Z × ℝ`, the first component being the future end and the second increasing to the
future along the leaves; every past half-leaf ends at a regular photon of `∂ℍ²₋(Σ)`. -/
structure Fibred {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (T Z : Set M) : Prop where
  ds : T ⊆ A.regDeSitter
  sat : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∀ w, A.IsoFutLeafRel ε p w → w ∈ T
  sat' : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∀ w, A.IsoFutLeafRel ε w p → w ∈ T
  bd : Z ⊆ A.regPiece .bdPlus
  prod : ∀ ε : ℝ, ε ^ 2 = 1 → ∃ Ψ : T ≃ₜ Z × ℝ, (∀ p : T, FutureEnd A ε p (Ψ p).1) ∧
    ∀ p p' : T, A.IsoFutLeafRel ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2
  past : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∃ z ∈ A.regPiece .bdMinus, PastEnd A ε p z

section Turn

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {ε η : ℝ}
  {E : ℝ → Z} {D : ℝ → ℝ} {e : OpenPartialHomeomorph M (HS 2)} {p : M} {a : ℝ} {G G' : Causal.Flat.lorentz 2}

theorem Fibred.reads_unique [T2Space M] (hF : Fibred A T Z) (hη : η ^ 2 = 1) (hEc : Continuous E)
    (hDo : IsOpenMap D) (hp : p ∈ T) (hpE : FutureEnd A η p (E a))
    (h : Reads A T (fun a => (E a : M)) D η e p a G) (h' : Reads A T (fun a => (E a : M)) D η e p a G') :
    G = G' := by
  obtain ⟨Ψ, h1, -⟩ := hF.prod η hη
  set q : ℝ → T := fun a' => Ψ.symm (E a', (Ψ ⟨p, hp⟩).2) with hq
  have hqa : (q a : M) = p := by
    have : E a = (Ψ ⟨p, hp⟩).1 := Subtype.ext
      (ConvergesTo.unique (h1 ⟨p, hp⟩) hpE SingularHSStructure.isoFutLeafRel_trans)
    simp only [hq, this, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have hc : ContinuousAt (fun a' => ((q a' : M), a')) a := by
    have : Continuous q := Ψ.symm.continuous.comp (hEc.prodMk continuous_const)
    exact ((continuous_subtype_val.comp this).prodMk continuous_id).continuousAt
  have ht : Tendsto (fun a' => ((q a' : M), a')) (𝓝 a) (𝓝 (p, a)) := by
    have := hc.tendsto; rwa [hqa] at this
  refine eq_of_eventually_smul hDo (a := a) ?_
  filter_upwards [ht.eventually h, ht.eventually h'] with a' h2 h3
  have h4 : FutureEnd A η (q a') (E a') := by
    have := h1 (q a')
    rwa [show (Ψ (q a')).1 = E a' by simp [hq]] at this
  rw [← h2 (q a').2 h4, h3 (q a').2 h4]

/-- A continuous function that increases to the right of every point is increasing. -/
theorem strictMono_of_right {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ s, ∀ᶠ s' in 𝓝[>] s, f s < f s') :
    StrictMono f := by
  have key : ∀ u v, u ≤ v → f u ≤ f v := fun u v huv => by
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv) hf.continuousOn
    rcases hm.2.eq_or_lt with rfl | hlt
    · exact hmax ⟨le_rfl, huv⟩
    · obtain ⟨s', h1, h2⟩ := ((h m).and (Ioo_mem_nhdsGT hlt)).exists
      exact absurd (hmax ⟨hm.1.trans h2.1.le, h2.2.le⟩) (not_le.2 h1)
  intro u v huv
  obtain ⟨s', h1, h2⟩ := ((h u).and (Ioo_mem_nhdsGT huv)).exists
  exact h1.trans_le (key _ _ h2.2.le)

/-- **The `ε`-leaf over `a`, with the ends of the `(−ε)`-leaves that cross it**: `c : ℝ → T` runs over the whole `ε`-leaf
that ends at `E a`, to the future; `β` is continuous and the `(−ε)`-half-leaf of `c s` ends at `E (β s)`. -/
structure LeafPath (A : SingularHSStructure M) (T : Set M) {Z : Set M} (E : ℝ → Z) (ε a : ℝ) (c : ℝ → M) (β : ℝ → ℝ) :
    Prop where
  cont : Continuous c
  mem : ∀ s, c s ∈ T
  fixed : ∀ s, FutureEnd A ε (c s) (E a)
  rel : ∀ s s', A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s'
  onto : ∀ s w, A.IsoFutLeafRel ε (c s) w ∨ A.IsoFutLeafRel ε w (c s) → ∃ s', c s' = w
  contβ : Continuous β
  moving : ∀ s, FutureEnd A (-ε) (c s) (E (β s))

theorem LeafPath.injective {c : ℝ → M} {β : ℝ → ℝ} (h : LeafPath A T E ε a c β) (hTd : T ⊆ A.regDeSitter) :
    Function.Injective c := fun s s' hs => by
  have h1 : A.IsoFutLeafRel ε (c s) (c s) := SingularHSStructure.isoFutLeafRel_refl (hTd (h.mem s))
  exact le_antisymm ((h.rel s s').1 (hs ▸ h1)) ((h.rel s' s).1 (by rw [← hs]; exact h1))

theorem LeafPath.tendsto_end {c : ℝ → M} {β : ℝ → ℝ} (h : LeafPath A T E ε a c β) :
    Tendsto c atTop (𝓝 (E a : M)) := fun V hV => by
  obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually (h.fixed 0) SingularHSStructure.isoFutLeafRel_trans hV
  obtain ⟨s₁, rfl⟩ := h.onto 0 q (Or.inl hq)
  show ∀ᶠ s in atTop, c s ∈ V
  filter_upwards [eventually_ge_atTop s₁] with s hs
  exact hqV _ ((h.rel _ _).2 hs)

theorem LeafPath.tendsto_past {c : ℝ → M} {β : ℝ → ℝ} (h : LeafPath A T E ε a c β) {z : M}
    (hz : PastEnd A ε (c 0) z) : Tendsto c atBot (𝓝 z) := fun V hV => by
  obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually hz
    (fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁) hV
  obtain ⟨s₁, rfl⟩ := h.onto 0 q (Or.inr hq)
  show ∀ᶠ s in atBot, c s ∈ V
  filter_upwards [eventually_le_atBot s₁] with s hs
  exact hqV _ ((h.rel _ _).2 hs)

/-- Near the photon `E a` the `(−ε)`-half-leaves end at `E a'`, `a'` near `a`. -/
theorem eventually_moving [T2Space M] (hF : Fibred A T Z) (hη : η ^ 2 = 1) (hEo : IsOpenMap E)
    {N : Set ℝ} (hN : N ∈ 𝓝 a) : ∀ᶠ q in 𝓝 (E a : M), q ∈ T → ∃ a' ∈ N, FutureEnd A η q (E a') := by
  obtain ⟨e, he, hae, hb⟩ := hF.bd (E a).2
  obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).1 (hEo.image_mem_nhds hN)
  obtain ⟨Ψ, h1, -⟩ := hF.prod η hη
  filter_upwards [chart_core hη he hae hb hV] with q hq hqT
  obtain ⟨-, h2, h3⟩ := hq (hF.ds hqT)
  have h4 := ConvergesTo.unique (h1 ⟨q, hqT⟩) h3 SingularHSStructure.isoFutLeafRel_trans
  rw [h4] at h2 h3
  obtain ⟨a', ha', h5⟩ := hVN (show (Ψ ⟨q, hqT⟩).1 ∈ _ from h2)
  exact ⟨a', ha', by rw [h5]; exact h3⟩

/-- Two integers closer than `1`. -/
theorem int_eq_zero_of_abs {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  have : |n| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

/-- **Existence of the leaf path over `a`**, with `β s → a` at the photon `E a`. -/
theorem Fibred.exists_leafPath [T2Space M] (hF : Fibred A T Z) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E) (a : ℝ) :
    ∃ c β, LeafPath A T E ε a c β ∧ Tendsto β atTop (𝓝 a) := by
  have hEo : IsOpenMap E := hE.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hε' := neg_sq_eq_one hε
  obtain ⟨Ψ, h1, h2⟩ := hF.prod ε hε
  obtain ⟨Φ, h3, -⟩ := hF.prod (-ε) hε'
  set c₀ : ℝ → T := fun s => Ψ.symm (E a, s) with hc₀
  have hc₀c : Continuous c₀ := Ψ.symm.continuous.comp (by fun_prop)
  have hΨ : ∀ s, Ψ (c₀ s) = (E a, s) := fun s => Ψ.apply_symm_apply _
  have hfix : ∀ s, FutureEnd A ε (c₀ s) (E a) := fun s => by have := h1 (c₀ s); rwa [hΨ] at this
  have hrel : ∀ s s', A.IsoFutLeafRel ε (c₀ s) (c₀ s') ↔ s ≤ s' := fun s s' => by
    rw [h2, hΨ, hΨ]; simp
  have honto : ∀ s w, A.IsoFutLeafRel ε (c₀ s) w ∨ A.IsoFutLeafRel ε w (c₀ s) → ∃ s', (c₀ s' : M) = w := by
    intro s w hw
    have key : ∃ hw : w ∈ T, (Ψ ⟨w, hw⟩).1 = E a := by
      rcases hw with hw | hw
      · have hwT := hF.sat ε hε _ (c₀ s).2 w hw
        have := ((h2 (c₀ s) ⟨w, hwT⟩).1 hw).1
        rw [hΨ] at this
        exact ⟨hwT, this.symm⟩
      · have hwT := hF.sat' ε hε _ (c₀ s).2 w hw
        have := ((h2 ⟨w, hwT⟩ (c₀ s)).1 hw).1
        rw [hΨ] at this
        exact ⟨hwT, this⟩
    obtain ⟨hwT, h⟩ := key
    refine ⟨(Ψ ⟨w, hwT⟩).2, ?_⟩
    simp only [hc₀, ← h, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have htop : Tendsto (fun s => (c₀ s : M)) atTop (𝓝 (E a : M)) := fun V hV => by
    obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually (hfix 0) SingularHSStructure.isoFutLeafRel_trans hV
    obtain ⟨s₁, rfl⟩ := honto 0 q (Or.inl hq)
    show ∀ᶠ s in atTop, (c₀ s : M) ∈ V
    filter_upwards [eventually_ge_atTop s₁] with s hs
    exact hqV _ ((hrel _ _).2 hs)
  -- the moving end, lifted
  set m : C(ℝ, Z) := ⟨fun s => (Φ (c₀ s)).1, continuous_fst.comp (Φ.continuous.comp hc₀c)⟩ with hm
  have hmoving : ∀ N ∈ 𝓝 a, ∀ᶠ s in atTop, ∃ a' ∈ N, E a' = m s := fun N hN => by
    filter_upwards [htop.eventually (eventually_moving hF hε' hEo hN)] with s hs
    obtain ⟨a', ha', h⟩ := hs (c₀ s).2
    exact ⟨a', ha', Subtype.ext (ConvergesTo.unique (h3 (c₀ s)) h SingularHSStructure.isoFutLeafRel_trans)⟩
  have hN₀ : Ioo (a - 1 / 2) (a + 1 / 2) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hmoving _ hN₀)
  obtain ⟨a₀, ha₀, hEa₀⟩ := hs₀ s₀ le_rfl
  obtain ⟨β, ⟨hβ0, hβ⟩, -⟩ := hE.isCoveringMap.existsUnique_continuousMap_lifts m s₀ a₀ hEa₀
  have hβ' : ∀ s, E (β s) = m s := fun s => congrFun hβ s
  -- it stays in the fundamental interval
  have hstay : ∀ s, s₀ ≤ s → β s ∈ Ioo (a - 1 / 2) (a + 1 / 2) := by
    have hno : ∀ s, s₀ ≤ s → β s ≠ a - 1 / 2 ∧ β s ≠ a + 1 / 2 := fun s hs => by
      obtain ⟨a', ha', h⟩ := hs₀ s hs
      obtain ⟨n, hn⟩ := hE.fiber _ _ (h.trans (hβ' s).symm)
      constructor <;> intro h' <;> rw [h'] at hn
      · have h4 : (-1 : ℝ) < n := by linarith [ha'.1, ha'.2]
        have h5 : (n : ℝ) < 0 := by linarith [ha'.1, ha'.2]
        have h4' : (-1 : ℤ) < n := by exact_mod_cast h4
        have h5' : n < (0 : ℤ) := by exact_mod_cast h5
        omega
      · have h4 : (0 : ℝ) < n := by linarith [ha'.1, ha'.2]
        have h5 : (n : ℝ) < 1 := by linarith [ha'.1, ha'.2]
        have h4' : (0 : ℤ) < n := by exact_mod_cast h4
        have h5' : n < (1 : ℤ) := by exact_mod_cast h5
        omega
    intro s hs
    have hc : ContinuousOn β (Icc s₀ s) := β.continuous.continuousOn
    constructor
    · by_contra hle
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hs hc
        (show a - 1 / 2 ∈ Icc (β s) (β s₀) from ⟨not_lt.1 hle, by rw [hβ0]; exact ha₀.1.le⟩)
      exact (hno t ht.1).1 h
    · by_contra hle
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc hs hc
        (show a + 1 / 2 ∈ Icc (β s₀) (β s) from ⟨by rw [hβ0]; exact ha₀.2.le, not_lt.1 hle⟩)
      exact (hno t ht.1).2 h
  refine ⟨fun s => c₀ s, β, ⟨continuous_subtype_val.comp hc₀c, fun s => (c₀ s).2, hfix, hrel, honto, β.continuous,
    fun s => by rw [hβ' s]; exact h3 (c₀ s)⟩, fun N hN => ?_⟩
  show ∀ᶠ s in atTop, β s ∈ N
  filter_upwards [hmoving _ (inter_mem hN hN₀), eventually_ge_atTop s₀] with s ⟨a', ha', h⟩ hs
  obtain ⟨n, hn⟩ := hE.fiber _ _ (h.trans (hβ' s).symm)
  have h4 := hstay s hs
  have h5 := ha'.2
  have : n = 0 := int_eq_zero_of_abs (abs_lt.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩)
  rw [this, Int.cast_zero, add_zero] at hn
  show β s ∈ N
  rw [hn]; exact ha'.1

/-- `G` reads the two ends at `c s`: that of the leaf itself, fixed, and that of the `(−ε)`-leaf, moving. -/
def ReadsBoth (A : SingularHSStructure M) (T : Set M) {Z : Set M} (E : ℝ → Z) (D : ℝ → ℝ) (ε a : ℝ) (c : ℝ → M)
    (β : ℝ → ℝ) (e : OpenPartialHomeomorph M (HS 2)) (s : ℝ) (G : Causal.Flat.lorentz 2) : Prop :=
  Reads A T (fun a => (E a : M)) D ε e (c s) a G ∧ Reads A T (fun a => (E a : M)) D (-ε) e (c s) (β s) G

variable {c : ℝ → M} {β : ℝ → ℝ} {s : ℝ}

theorem ReadsBoth.eventually (hP : LeafPath A T E ε a c β) (h : ReadsBoth A T E D ε a c β e s G) :
    ∀ᶠ s' in 𝓝 s, ReadsBoth A T E D ε a c β e s' G := by
  have h1 : ContinuousAt (fun s' => (c s', a)) s := (hP.cont.prodMk continuous_const).continuousAt
  have h2 : ContinuousAt (fun s' => (c s', β s')) s := (hP.cont.prodMk hP.contβ).continuousAt
  exact (h1.eventually (eventually_eventually_nhds.2 h.1)).and
    (h2.eventually (eventually_eventually_nhds.2 h.2))

/-- **What `G` says at `c s`.** -/
theorem ReadsBoth.eq (hP : LeafPath A T E ε a c β) (h : ReadsBoth A T E D ε a c β e s G) :
    isoField ε (e (c s)) = G • (bdAngle (D a) : HS 2) ∧
      isoField (-ε) (e (c s)) = G • (bdAngle (D (β s)) : HS 2) :=
  ⟨h.1.self_of_nhds (hP.mem s) (hP.fixed s), h.2.self_of_nhds (hP.mem s) (hP.moving s)⟩

/-- **One element reads the two ends, all along the leaf**: it does near the photon `E a`, and the two elements given by
the two foliations are locally constant along the leaf. -/
theorem Fibred.exists_readsBoth [T2Space M] (hF : Fibred A T Z) (hε : ε ^ 2 = 1) (hEc : Continuous E)
    (hD : BdDev A (fun a => (E a : M)) D) (hDo : IsOpenMap D) (hP : LeafPath A T E ε a c β)
    (hβ : Tendsto β atTop (𝓝 a)) (s : ℝ) :
    ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G := by
  have hε' := neg_sq_eq_one hε
  have hloc : IsLocallyConstant fun s => ∀ e ∈ A.atlas, c s ∈ e.source →
      ∃ G, ReadsBoth A T E D ε a c β e s G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hsd := hF.ds (hP.mem s)
    obtain ⟨e, he, hse, -⟩ := id hsd
    obtain ⟨G₁, h1⟩ := exists_reads (p := c s) hε hF.ds (hF.sat ε hε) hD (hF.bd (E a).2) (hP.fixed s) he hse
    obtain ⟨G₂, h2⟩ := exists_reads (p := c s) hε' hF.ds (hF.sat _ hε') hD (hF.bd (E (β s)).2) (hP.moving s) he hse
    have key : ∀ᶠ s' in 𝓝 s, (∀ e ∈ A.atlas, c s' ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s' G) ↔ G₁ = G₂ := by
      have h3 : ContinuousAt (fun s' => (c s', a)) s := (hP.cont.prodMk continuous_const).continuousAt
      have h4 : ContinuousAt (fun s' => (c s', β s')) s := (hP.cont.prodMk hP.contβ).continuousAt
      filter_upwards [h3.eventually (eventually_eventually_nhds.2 h1),
        h4.eventually (eventually_eventually_nhds.2 h2),
        hP.cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse)] with s' h5 h6 h7
      constructor
      · intro h
        obtain ⟨G, h8, h9⟩ := h e he h7
        rw [hF.reads_unique hε hEc hDo (hP.mem s') (hP.fixed s') h5 h8,
          hF.reads_unique hε' hEc hDo (hP.mem s') (hP.moving s') h6 h9]
      · rintro rfl e' he' h8
        obtain ⟨g, hg⟩ := reads_chart (T := T) (E := fun a => (E a : M)) (D := D) he he'
          (hF.ds (hP.mem s')) h7 h8
        exact ⟨_, hg ε hε _ _ h5, hg (-ε) hε' _ _ h6⟩
    filter_upwards [key] with s' hs'
    exact propext (hs'.trans key.self_of_nhds.symm)
  -- near the photon
  obtain ⟨e, he, hae, -⟩ := id (hF.bd (E a).2)
  obtain ⟨G, hG⟩ := reads_photon (E := fun a => (E a : M)) hF.ds hD he hae (hF.bd (E a).2)
  have h1 : Tendsto (fun s => (c s, a)) atTop (𝓝 ((E a : M), a)) := hP.tendsto_end.prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun s => (c s, β s)) atTop (𝓝 ((E a : M), a)) := hP.tendsto_end.prodMk_nhds hβ
  obtain ⟨s₀, h3, h4, h5⟩ := ((h1.eventually (eventually_eventually_nhds.2 (hG ε hε))).and
    ((h2.eventually (eventually_eventually_nhds.2 (hG (-ε) hε'))).and
      (hP.tendsto_end.eventually (e.open_source.mem_nhds hae)))).exists
  rw [hloc.apply_eq_of_preconnectedSpace s s₀]
  intro e' he' h8
  obtain ⟨g, hg⟩ := reads_chart (T := T) (E := fun a => (E a : M)) (D := D) he he' (hF.ds (hP.mem s₀)) h5 h8
  exact ⟨_, hg ε hε _ _ h3, hg (-ε) hε' _ _ h4⟩

/-- **The moving label is never the fixed one.** -/
theorem LeafPath.ne [T2Space M] (hF : Fibred A T Z) (hε : ε ^ 2 = 1) (hP : LeafPath A T E ε a c β)
    (hB : ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G) (s : ℝ) (n : ℤ) :
    D (β s) ≠ D a + n := fun h => by
  obtain ⟨e, he, hse, hd⟩ := hF.ds (hP.mem s)
  obtain ⟨G, hG⟩ := hB s e he hse
  obtain ⟨h1, h2⟩ := hG.eq hP
  refine isoField_ne hε hd ?_
  rw [h1, h2, bdAngle_eq_bdAngle_iff.2 ⟨n, h⟩]

/-- **The moving label turns in the direction `ε`** along the leaf. -/
theorem LeafPath.strictMono [T2Space M] (hF : Fibred A T Z) (hε : ε ^ 2 = 1) (hDc : Continuous D)
    (hP : LeafPath A T E ε a c β)
    (hB : ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G) :
    StrictMono fun s => ε * D (β s) := by
  refine strictMono_of_right (continuous_const.mul (hDc.comp hP.contβ)) fun s => ?_
  obtain ⟨e, he, hse, hd⟩ := hF.ds (hP.mem s)
  obtain ⟨G, hG⟩ := hB s e he hse
  set σ : HS.piece 2 .deSitter := ⟨e (c s), hd⟩ with hσ
  obtain ⟨g, hgc, hgm, hg⟩ := exists_continuous_bdAngle_isoCurve hε σ
  obtain ⟨F, hFc, hFm, hFG⟩ := exists_continuous_strictMono_bdAngle_smul G
  -- the arc of the leaf after `c s`, in the chart
  have h0 : isoCurve ε (e (c s)) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hse
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((continuous_isoCurve hε hd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0))
    (hgc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g 0) (show (0 : ℝ) < 1 / 2 by norm_num))))
  have hin : ∀ t ∈ Icc 0 (δ / 2), t ∈ Metric.ball (0 : ℝ) δ := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  have htar : ∀ t ∈ Icc 0 (δ / 2), isoCurve ε (e (c s)) t ∈ e.target := fun t ht => (hball (hin t ht)).1
  have hc0 : e.symm (isoCurve ε (e (c s)) 0) = c s := by rw [isoCurve_zero, e.left_inv hse]
  have hδ0 : 0 ≤ δ / 2 := by linarith
  have harc : A.IsoFutLeafRel ε (c s) (e.symm (isoCurve ε (e (c s)) (δ / 2))) := by
    have := isoFutArc_of_isoCurve hε he hd hδ0 htar
    rw [hc0] at this
    exact Relation.TransGen.single this
  obtain ⟨s₁, hs₁⟩ := hP.onto s _ (Or.inl harc)
  have hss : s < s₁ := by
    refine ((hP.rel s s₁).1 (by rw [hs₁]; exact harc)).lt_of_ne fun h => ?_
    rw [← h] at hs₁
    have h1 := congrArg e hs₁
    rw [e.right_inv (htar _ ⟨hδ0, le_rfl⟩)] at h1
    have h2 : isoCurve ε (e (c s)) 0 = isoCurve ε (e (c s)) (δ / 2) := by rw [isoCurve_zero]; exact h1
    have := isoCurve_injective hε hd h2
    linarith
  have hreach : ∀ s' ∈ Ioo s s₁, ∃ t ∈ Ioc 0 (δ / 2), c s' = e.symm (isoCurve ε (e (c s)) t) := by
    intro s' hs'
    have hstd : A.IsoStdArc ε e (e (c s)) (δ / 2) := ⟨he, hd, hδ0, htar⟩
    rcases mem_arc_or hε (z := (E a : M)) (notMem_regDeSitter_of_bdPlus (hF.bd (E a).2)) hstd
      (by rw [← hs₁]; exact hP.fixed s₁) (w := c s') (by rw [hc0]; exact (hP.rel _ _).2 hs'.1.le) with ⟨t, ht, h⟩ | h
    · refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2⟩, h.symm⟩
      rintro rfl
      rw [hc0] at h
      exact hs'.1.ne (hP.injective hF.ds h)
    · rw [← hs₁] at h
      exact absurd ((hP.rel _ _).1 h) (not_le.2 hs'.2)
  -- the labels
  have hlab : ∀ s' t, ReadsBoth A T E D ε a c β e s' G → e (c s') = isoCurve ε (e (c s)) t →
      ∃ n : ℤ, F (D (β s')) = g t + n := fun s' t h h' => by
    have h1 := (h.eq hP).2
    have h2 : isoField (-ε) (e (c s')) = (bdAngle (g t) : HS 2) := by
      rw [h', ← hg]; exact isoField_neg_eq hε (isoCurvePt hε σ t)
    rw [h2, ← coe_smul_piece, hFG] at h1
    exact bdAngle_eq_bdAngle_iff.1 (Subtype.ext h1.symm)
  obtain ⟨n, hn⟩ := hlab s 0 hG (by rw [isoCurve_zero])
  have hnear : ∀ᶠ s' in 𝓝 s, F (D (β s')) ∈ Metric.ball (F (D (β s))) (1 / 2) :=
    (hFc.comp (hDc.comp hP.contβ)).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [Ioo_mem_nhdsGT hss, nhdsWithin_le_nhds (hG.eventually hP), nhdsWithin_le_nhds hnear]
    with s' h1 h2 h3
  obtain ⟨t, ht, h4⟩ := hreach s' h1
  have ht' : t ∈ Icc 0 (δ / 2) := ⟨ht.1.le, ht.2⟩
  obtain ⟨n', hn'⟩ := hlab s' t h2 (by rw [h4, e.right_inv (htar t ht')])
  have h5 : |g t - g 0| < 1 / 2 := by
    have := (hball (hin t ht')).2; rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  rw [Metric.mem_ball, Real.dist_eq, hn, hn'] at h3
  have h6 : n' - n = 0 := int_eq_zero_of_abs (by
    push_cast
    have := abs_lt.1 h3; have := abs_lt.1 h5
    exact abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain rfl : n' = n := by omega
  have h7 : ε * g 0 < ε * g t := hgm ht.1
  have h8 : ε * F (D (β s)) < ε * F (D (β s')) := by rw [hn, hn', mul_add, mul_add]; linarith
  show ε * D (β s) < ε * D (β s')
  rcases eq_one_or_neg_one hε with rfl | rfl
  · rw [one_mul, one_mul] at h8 ⊢; exact hFm.lt_iff_lt.1 h8
  · rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff] at h8 ⊢; exact hFm.lt_iff_lt.1 h8

/-- **At the other end the moving label returns to the fixed one.** -/
theorem LeafPath.tendsto_bdAngle [T2Space M] (hF : Fibred A T Z) (hε : ε ^ 2 = 1) (hEc : Continuous E)
    (hDo : IsOpenMap D) (hP : LeafPath A T E ε a c β)
    (hB : ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G) :
    Tendsto (fun s => bdAngle (D (β s))) atBot (𝓝 (bdAngle (D a))) := by
  have hε' := neg_sq_eq_one hε
  obtain ⟨z, ⟨e, he, hze, hzb⟩, hz⟩ := hF.past ε hε (c 0) (hP.mem 0)
  have hcz := hP.tendsto_past hz
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hcz.eventually (e.open_source.mem_nhds hze))
  obtain ⟨G, hG⟩ := hB s₂ e he (hs₂ s₂ le_rfl)
  -- one element on the whole end of the leaf
  have hall : ∀ s ≤ s₂, ReadsBoth A T E D ε a c β e s G := by
    have huniq : ∀ {s G G'}, ReadsBoth A T E D ε a c β e s G → ReadsBoth A T E D ε a c β e s G' → G = G' :=
      fun {s} _ _ h h' => hF.reads_unique hε hEc hDo (hP.mem s) (hP.fixed s) h.1 h'.1
    intro s hs
    exact (isPreconnected_Iic (a := s₂)).induction₂'
      (fun x y => ∀ G, ReadsBoth A T E D ε a c β e x G → ReadsBoth A T E D ε a c β e y G) (fun x hx => by
        obtain ⟨G₀, hG₀⟩ := hB x e he (hs₂ x hx)
        filter_upwards [nhdsWithin_le_nhds (hG₀.eventually hP)] with y hy
        exact ⟨fun G h => huniq hG₀ h ▸ hy, fun G h => huniq hy h ▸ hG₀⟩)
      (fun x y z _ _ _ h1 h2 G h => h2 G (h1 G h)) self_mem_Iic hs G hG
  -- both labels tend to the antipode of `e z`
  have hzc : e z ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inr hzb))
  have hlim : ∀ η : ℝ, η ^ 2 = 1 → Tendsto (fun s => isoField η (e (c s))) atBot (𝓝 (-(e z))) := by
    intro η hη
    have hη' := neg_sq_eq_one hη
    have hc : Continuous fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2) :=
      continuous_subtype_val.comp (continuous_iota hη')
    intro V hV
    have h1 : (fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2)) ⁻¹' V ∈ 𝓝 (⟨e z, hzc⟩ : HS.closedDS) := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      rw [iota_of_mem_bdMinus hη' (σ := ⟨e z, hzc⟩) hzb]
      exact hV
    obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype _ _ _).1 h1
    show ∀ᶠ s in atBot, isoField η (e (c s)) ∈ V
    filter_upwards [((e.continuousAt hze).tendsto.comp hcz).eventually hU, eventually_le_atBot s₂] with s h2 h3
    have hd : e (c s) ∈ HS.piece 2 .deSitter := (A.mem_regDeSitter_iff.1 (hF.ds (hP.mem s))).2 e he (hs₂ s h3)
    rw [coe_isoField_eq_iota hη ⟨_, mem_closedDS_of_mem_deSitter hd⟩]
    exact hUV (show (⟨e (c s), mem_closedDS_of_mem_deSitter hd⟩ : HS.closedDS).1 ∈ U from h2)
  have h1 : G • (bdAngle (D a) : HS 2) = -(e z) := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (f := (atBot : Filter ℝ))).congr' ?_) (hlim ε hε)
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact ((hall s hs).eq hP).1.symm
  have h2 : Tendsto (fun s => G • (bdAngle (D (β s)) : HS 2)) atBot (𝓝 (G • (bdAngle (D a) : HS 2))) := by
    rw [h1]
    refine (hlim (-ε) hε').congr' ?_
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact ((hall s hs).eq hP).2
  have h3 := ((continuous_const_smul G⁻¹).tendsto _).comp h2
  simp only [Function.comp_def, inv_smul_smul] at h3
  exact tendsto_subtype_rng.2 h3

/-- **The moving label runs over a full turn** (l.2108–2109: the leaves « develop onto the entire geodesic »): from the
other end of the `ε`-leaf over `a` to the photon `E a`, `ε (D (β s) − D a)` increases from `−1` to `0`. -/
theorem Fibred.turn [T2Space M] (hF : Fibred A T Z) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E)
    (hD : BdDev A (fun a => (E a : M)) D) (hDc : Continuous D) (hDo : IsOpenMap D) (a : ℝ) :
    ∃ c β, LeafPath A T E ε a c β ∧ StrictMono (fun s => ε * (D (β s) - D a)) ∧
      Tendsto (fun s => ε * (D (β s) - D a)) atTop (𝓝 0) ∧
      Tendsto (fun s => ε * (D (β s) - D a)) atBot (𝓝 (-1)) := by
  have hEc := hE.isCoveringMap.continuous
  obtain ⟨c, β, hP, hβ⟩ := hF.exists_leafPath hε hE a
  have hB := hF.exists_readsBoth hε hEc hD hDo hP hβ
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  set f : ℝ → ℝ := fun s => ε * (D (β s) - D a) with hf
  have hfc : Continuous f := continuous_const.mul ((hDc.comp hP.contβ).sub continuous_const)
  have hm : StrictMono f := fun s s' h => by
    have := hP.strictMono hF hε hDc hB h
    simp only [hf, mul_sub]
    simp only at this
    linarith
  have hDf : ∀ s, D (β s) = D a + ε * f s := fun s => by
    simp only [hf]; rw [← mul_assoc, hεε]; ring
  have htop : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun s => ε * (D (β s) - D a)) atTop (𝓝 (ε * (D a - D a))) :=
      (((hDc.tendsto a).comp hβ).sub_const _).const_mul _
    rwa [sub_self, mul_zero] at this
  have hno : ∀ s, f s ≠ -1 := fun s h => by
    obtain ⟨n, hn⟩ := exists_int_mul_eq hε (-1)
    refine hP.ne hF hε hB s n ?_
    rw [hDf, h, ← hn]; push_cast; ring
  have hgt : ∀ s, -1 < f s := fun s => by
    by_contra hle
    obtain ⟨s', hs', h1⟩ := ((eventually_ge_atTop s).and
      (htop.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)))).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hs' hfc.continuousOn
      (show (-1 : ℝ) ∈ Icc (f s) (f s') from ⟨not_lt.1 hle, h1.le⟩)
    exact hno t ht
  have hlt : ∀ s, f s < 0 := fun s => (hm (lt_add_one s)).trans_le (hm.monotone.ge_of_tendsto htop _)
  have hbdd : BddBelow (range f) := ⟨-1, by rintro _ ⟨s, rfl⟩; exact (hgt s).le⟩
  have hbot := tendsto_atBot_ciInf hm.monotone hbdd
  set l := ⨅ s, f s with hl
  have hl0 : l < 0 := (ciInf_le hbdd 0).trans_lt (hlt 0)
  have hl1 : -1 ≤ l := le_ciInf fun s => (hgt s).le
  have h1 : bdAngle (D a + ε * l) = bdAngle (D a) := by
    refine tendsto_nhds_unique ?_ (hP.tendsto_bdAngle hF hε hEc hDo hB)
    have h2 : Continuous fun x : ℝ => bdAngle (D a + ε * x) :=
      rp1ToBdPlus.continuous.comp (RP1.continuous_proj.comp (by fun_prop))
    refine ((h2.tendsto l).comp hbot).congr fun s => ?_
    show bdAngle (D a + ε * f s) = _
    rw [← hDf]
  obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 h1
  obtain ⟨m, hm'⟩ := exists_int_mul_eq hε n
  have h3 : l = m := by
    rw [← hm', ← add_left_cancel hn, ← mul_assoc, hεε, one_mul]
  have h4 : m = -1 := by
    rw [h3] at hl0 hl1
    have h5 : m < (0 : ℤ) := by exact_mod_cast hl0
    have h6 : (-1 : ℤ) ≤ m := by exact_mod_cast hl1
    omega
  refine ⟨c, β, hP, hm, htop, ?_⟩
  rw [h3, h4] at hbot
  simpa using hbot

/-- **`D` is onto.** -/
theorem Fibred.surjective [T2Space M] (hF : Fibred A T Z) (hE : IsPeriodicCover E)
    (hD : BdDev A (fun a => (E a : M)) D) (hDc : Continuous D) (hDo : IsOpenMap D) : Function.Surjective D := by
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ a, ∀ r < (1 : ℝ), ∃ a', r < ε * (D a - D a') := fun ε hε a r hr => by
    obtain ⟨c, β, -, -, -, h⟩ := hF.turn hε hE hD hDc hDo a
    obtain ⟨s, hs⟩ := (h.eventually (gt_mem_nhds (show (-1 : ℝ) < -r by linarith))).exists
    exact ⟨β s, by linarith [show ε * (D a - D (β s)) = -(ε * (D (β s) - D a)) by ring]⟩
  -- not bounded, above nor below
  have hun : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ x, ∃ a, ε * D a < x := fun ε hε x => by
    by_contra hcon
    push Not at hcon
    have hb : BddBelow (range fun a => ε * D a) := ⟨x, by rintro _ ⟨a, rfl⟩; exact hcon a⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (range_nonempty fun a => ε * D a)
      (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨a', ha'⟩ := key ε hε a (1 / 2) (by norm_num)
    have := csInf_le hb ⟨a', rfl⟩
    simp only at ha this
    linarith [mul_sub ε (D a) (D a')]
  intro x
  obtain ⟨u, hu⟩ := hun 1 (one_pow 2) x
  obtain ⟨v, hv⟩ := hun (-1) neg_one_sq (-x)
  exact mem_range_of_exists_le_of_exists_ge hDc ⟨u, by linarith⟩ ⟨v, by linarith⟩

end Turn

/-! ## 3. A region without singular point in its closure is fibred over its circle of photons -/

section Region

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T : Set M} {z₀ : M}

theorem not_highDegree {x : M} (hx : x ∉ A.sing) : ¬ A.HasHighDegreeAt x := fun h => by
  obtain ⟨L, _, C, hC, -⟩ := h
  exact hx hC.mem_sing

theorem diff_sing_of_closure (hTs : closure T ∩ A.sing = ∅) : T \ A.sing = T :=
  sdiff_eq_left.2 ((Set.disjoint_iff_inter_eq_empty.2 hTs).mono_left subset_closure)

/-- **The component `Z` of the photons through a point of `closure T`** is contained in `closure T`, if `closure T` has no
singular point. No hypothesis on the degrees of the singular points of `Σ`. -/
theorem component_subset_closure (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hz : z₀ ∈ closure T) (hz₀ : z₀ ∈ A.photonPart) :
    connectedComponentIn A.photonPart z₀ ⊆ closure T := by
  have hns : ∀ y ∈ closure T, y ∉ A.sing := fun y hy hs => (hTs ▸ (⟨hy, hs⟩ : y ∈ closure T ∩ A.sing) : y ∈ (∅ : Set M))
  have hsides : ∀ y, y ∉ A.sing → y ∈ A.photonPart → ∃ b D H, PhotonSides.Sides A {y} b D H := fun y hs hy =>
    PhotonSides.photon_sides hA hy (not_highDegree hs) (A.hasRealLineChart_photonPart hs hy).nonisolated
  have hW : ∀ y ∈ closure T, y ∈ A.photonPart → ∃ W, IsOpen W ∧ y ∈ W ∧ ∀ y' ∈ W, y' ∈ A.photonPart → y' ∈ closure T := by
    intro y hy hyP
    obtain ⟨b, D, H, hS⟩ := hsides y (hns y hy) hyP
    obtain rfl := hS.ds_unique T hT ⟨y, rfl, hy⟩
    obtain ⟨W, hWo, hyW, hWT, -⟩ := hS.collar
    refine ⟨W ∩ A.singᶜ, hWo.inter A.isOpen_compl_sing, ⟨hyW rfl, hns y hy⟩, fun y' hy' hP' => ?_⟩
    obtain ⟨b', D', H', hS'⟩ := hsides y' hy'.2 hP'
    obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 (hS'.closure_ds rfl) W hWo hy'.1
    have hwT := hWT ⟨hw, PhotonSides.dsRegions_subset hS'.mem_ds hwD⟩
    have : D' = T := by
      by_contra hne
      exact Set.disjoint_left.1 (A.pairwiseDisjoint_dsRegions hS'.mem_ds hT hne) hwD hwT
    exact this ▸ hS'.closure_ds rfl
  choose! W hWo hyW hWT using hW
  by_contra hcon
  obtain ⟨y₁, hy₁, hy₁T⟩ := not_subset.1 hcon
  have hsub := connectedComponentIn_subset A.photonPart z₀
  obtain ⟨y, hy, hyU, hyV⟩ := isPreconnected_connectedComponentIn (⋃ y ∈ closure T ∩ A.photonPart, W y) (closure T)ᶜ
    (isOpen_biUnion fun y hy => hWo y hy.1 hy.2) isClosed_closure.isOpen_compl
    (fun y hy => (em (y ∈ closure T)).imp (fun h => mem_biUnion ⟨h, hsub hy⟩ (hyW y h (hsub hy))) id)
    ⟨z₀, mem_connectedComponentIn hz₀, mem_biUnion ⟨hz, hz₀⟩ (hyW z₀ hz hz₀)⟩ ⟨y₁, hy₁, hy₁T⟩
  obtain ⟨y', hy', h⟩ := mem_iUnion₂.1 hyU
  exact hyV (hWT y' hy'.1 hy'.2 y h (hsub hy))

/-- Its two sides; the de Sitter one is `T`. -/
theorem component_sides_regular (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hz : z₀ ∈ closure T) (hz₀ : z₀ ∈ A.photonPart) :
    ∃ b H, PhotonSides.Sides A (connectedComponentIn A.photonPart z₀) b T H := by
  have hZT := component_subset_closure hA hT hTs hz hz₀
  have hsub := connectedComponentIn_subset A.photonPart z₀
  have hns : ∀ y ∈ connectedComponentIn A.photonPart z₀, y ∉ A.sing := fun y hy hs =>
    (hTs ▸ (⟨hZT hy, hs⟩ : y ∈ closure T ∩ A.sing) : y ∈ (∅ : Set M))
  obtain ⟨b, D, H, hS⟩ := PhotonSides.sides_of_isPreconnected hA isPreconnected_connectedComponentIn
    ⟨z₀, mem_connectedComponentIn hz₀⟩ hsub (fun y hy => not_highDegree (hns y hy))
    fun y hy => (A.hasRealLineChart_photonPart (hns y hy) (hsub hy)).nonisolated
  obtain rfl := hS.ds_unique T hT ⟨z₀, mem_connectedComponentIn hz₀, hz⟩
  exact ⟨b, H, hS⟩

theorem mem_photonPart_of_regPiece {b : Bool} {x : M} (h : x ∈ A.regPiece (bdPiece b)) : x ∈ A.photonPart := by
  obtain ⟨hs, h'⟩ := A.mem_regPiece_iff.1 h
  refine (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hs).2 fun e he hxe => ?_
  have := h' e he hxe
  cases b
  · exact Or.inr this
  · exact Or.inl this

/-- **The sign**: `Z` is made of regular photons of the sign of `z₀`. -/
theorem component_subset_regPiece (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hz : z₀ ∈ closure T) {b : Bool} (hz₀ : z₀ ∈ A.regPiece (bdPiece b)) :
    connectedComponentIn A.photonPart z₀ ⊆ A.regPiece (bdPiece b) := by
  have hP := mem_photonPart_of_regPiece hz₀
  obtain ⟨b', H, hS⟩ := component_sides_regular hA hT hTs hz hP
  obtain rfl := PhotonSides.bdPart_sign_unique hP (hS.sign (mem_connectedComponentIn hP)) (Or.inl hz₀)
  exact fun y hy => (hS.sign hy).resolve_right fun h =>
    (hTs ▸ (⟨hS.closure_ds hy, A.singPiece_subset_sing _ h⟩ : y ∈ closure T ∩ A.sing) : y ∈ (∅ : Set M))

/-- **The fibration, future form, from the data on the ends.** -/
theorem fibred_of_endData [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hz : z₀ ∈ closure T) (hz₀ : z₀ ∈ A.regPiece .bdPlus)
    (hZ : IsCircle (connectedComponentIn A.photonPart z₀)) (hE : ∀ ε : ℝ, ε ^ 2 = 1 → EndData A ε T)
    (hpast : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∃ z ∈ A.regPiece .bdMinus, PastEnd A ε p z) :
    Fibred A T (connectedComponentIn A.photonPart z₀) := by
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  obtain ⟨φ⟩ := hZ
  set Z := connectedComponentIn A.photonPart z₀ with hZdef
  have hTd : T ⊆ A.regDeSitter := fun p hp => mem_regDeSitter_of_region hT hTs hp
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hTc := (SingularHSStructure.isConnected_of_mem_dsRegions hT).isPreconnected
  have hP : z₀ ∈ A.photonPart := mem_photonPart_of_regPiece (b := true) hz₀
  have hZr : Z ⊆ A.regPiece .bdPlus := component_subset_regPiece (b := true) hA hT hTs hz hz₀
  obtain ⟨b, H, hS⟩ := component_sides_regular hA hT hTs hz hP
  obtain ⟨W, hWo, hZW, hWT, -⟩ := hS.collar
  have hZP : Z ⊆ A.photonPart := connectedComponentIn_subset _ _
  have hns : ∀ y ∈ Z, y ∉ A.sing := fun y hy => A.regPiece_subset_compl_sing _ (hZr hy)
  haveI : TopologicalSpace.PseudoMetrizableSpace Z := φ.isInducing.pseudoMetrizableSpace
  have hreal : ∀ z : Z, LocallyRealAt Z z := fun z =>
    .of_homeomorph (φ.trans rp1ToBdPlus) (locallyRealAt_bdPlus _)
  refine ⟨hTd, fun ε hε p hp w hw => future_subset hε hT hp hw, fun ε hε p hp w hw => past_subset hε hT hp hw,
    hZr, fun ε hε => ?_, hpast⟩
  have hcirc := fun z hz => ends_at_circle_point hε hT (hS.closure_ds hz) (Or.inl (hZr hz)) (not_highDegree (hns z hz))
    (A.hasRealLineChart_photonPart (hns z hz) (hZP hz)).nonisolated
  have honto : ∀ z ∈ Z, ∃ p ∈ T, FutureEnd A ε p z := fun z hz => by
    obtain ⟨q, hqW, hqd, h⟩ := (hcirc z hz).1 W (hWo.mem_nhds (hZW hz))
    exact ⟨q, hWT ⟨hqW, Or.inl hqd⟩, h⟩
  have hall : ∀ p ∈ T, ∃ z ∈ Z, FutureEnd A ε p z := by
    obtain ⟨p₀, hp₀, h₀⟩ := honto z₀ (mem_connectedComponentIn hP)
    rcases one_end hε hTo hTc (hE ε hε) hp₀ h₀ with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd hP h
    · exact h
  exact exists_product hε hTo hTd (fun p hp w hw => future_subset hε hT hp hw)
    (fun p hp => by obtain ⟨z, hz, h⟩ := hall p hp; exact ⟨z, hz, h, sink_regular hε (hZr hz)⟩) honto
    (fun z hz p _ p' _ h h' => (hcirc z hz).2 p p' h h') hreal

/-- `A` for `b = true`, the antipodal structure for `b = false`. -/
def signed (A : SingularHSStructure M) (b : Bool) : SingularHSStructure M := cond b A A.neg

/-- **The region is fibred over its future circle, and, for the antipodal structure, over its past circle.** -/
theorem fibred [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hz : z₀ ∈ closure T) {b : Bool} (hz₀ : z₀ ∈ A.regPiece (bdPiece b))
    (hZ : IsCircle (connectedComponentIn A.photonPart z₀)) :
    Fibred (signed A b) T (connectedComponentIn A.photonPart z₀) := by
  have hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := fun x hx =>
    absurd (hTs ▸ (⟨subset_closure hx.1, hx.2⟩ : x ∈ closure T ∩ A.sing) : x ∈ (∅ : Set M)) (notMem_empty x)
  have hd := diff_sing_of_closure hTs
  have hends := fun (ε : ℝ) (hε : ε ^ 2 = 1) p (hp : p ∈ T) => leaf_ends hA hε hT hTs hc hp
  cases b
  · have hPn : A.neg.photonPart = A.photonPart := photonPart_neg
    have h := fibred_of_endData (A := A.neg) (T := T) (z₀ := z₀) hA.neg
      (by rw [SingularHSStructure.dsRegions_neg]; exact hT) hTs hz
      (by show z₀ ∈ (antipodal A).regPiece .bdPlus; rw [regPiece_bdPlus_antipodal]; exact hz₀)
      (by rw [hPn]; exact hZ)
      (fun ε hε => by
        have := endData_past hA (neg_sq_eq_one hε) hT hc hs
        rwa [neg_neg, hd] at this)
      (fun ε hε p hp => by
        obtain ⟨⟨z, hz, h, -⟩, -⟩ := hends (-ε) (neg_sq_eq_one hε) p hp
        obtain ⟨e, he, hze, hzb⟩ := hz.2
        refine ⟨z, ⟨_, ⟨e, he, rfl⟩, ?_, ?_⟩, ?_⟩
        · show z ∈ (e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph).source
          simpa using hze
        · show -(e z) ∈ HS.piece 2 .bdMinus
          exact HS.neg_mem_bdMinus_iff.2 hzb
        · have h1 := isoFutLeafRel_antipodal (A := A) (neg_sq_eq_one hε)
          rw [neg_neg] at h1
          show ConvergesTo (fun x y => (antipodal A).IsoFutLeafRel ε y x) p z
          rw [h1]; exact h)
    rw [hPn] at h
    exact h
  · exact fibred_of_endData hA hT hTs hz hz₀ hZ
      (fun ε hε => by have := endData_future hA hε hT hc hs; rwa [hd] at this)
      fun ε hε p hp => by
        obtain ⟨-, z, hz, h, -⟩ := hends ε hε p hp
        exact ⟨z, hz.2, h⟩

end Region

/-! ## 4. The `ℝP¹`-circles: « of degree `0` » and the developed image -/

section Degree

variable {L : Type*} [TopologicalSpace L] [ChartedSpace RP1 L]

/-- **An `ℝP¹`-circle of degree `0`** (l.705–710, l.739–740): its holonomy, lifted to `G̃` as in l.733–737
(`GX.HasLiftedHolonomy`), has a fixed point in `ℝP̃¹`; that is, it is `δᵏ g`, `g` with a fixed point, with `k = 0`
(`isDegreeZero_iff_factor`). -/
def IsDegreeZero (L : Type*) [TopologicalSpace L] [ChartedSpace RP1 L] : Prop :=
  ∃ f : GTilde, HasLiftedHolonomy L f ∧ ∃ x, f x = x

theorem isDegreeZero_iff_factor : IsDegreeZero L ↔ ∃ (f g : GTilde) (k : ℤ), HasLiftedHolonomy L f ∧
    (∃ x, g x = x) ∧ f = GTilde.delta ^ k * g ∧ k = 0 := by
  constructor
  · rintro ⟨f, hf, hx⟩
    exact ⟨f, f, 0, hf, hx, by rw [zpow_zero, one_mul], rfl⟩
  · rintro ⟨f, g, k, hf, hx, h, rfl⟩
    rw [zpow_zero, one_mul] at h
    exact ⟨f, hf, h ▸ hx⟩

variable [HasGroupoid L (gxGroupoid PSL(2, ℝ) RP1)]

/-- **A developing pair** of an `ℝP¹`-circle: `E : ℝ → L` a periodic covering, and `D : ℝ → ℝP̃¹ = ℝ` a continuous lift of a
developing map along `E`. No orientation is chosen. -/
def IsDevPair (E : ℝ → L) (D : ℝ → ℝ) : Prop :=
  IsPeriodicCover E ∧ Continuous D ∧ IsDevAlong E (RP1.proj ∘ D)

omit [HasGroupoid L (gxGroupoid PSL(2, ℝ) RP1)] in
theorem exists_isDevPair_of_holonomy {f : GTilde} (h : HasLiftedHolonomy L f) :
    ∃ (E : ℝ → L) (D : ℝ → ℝ), IsDevPair E D ∧ IsLiftedDevPair E D f := by
  obtain ⟨E, D, h1, h2, h3, h4, h5⟩ := h
  exact ⟨E, D, ⟨h1, h2, h4⟩, h1, h2, h3, h4, h5⟩

theorem exists_isDevPair (hL : IsCircle L) : ∃ (E : ℝ → L) (D : ℝ → ℝ), IsDevPair E D := by
  obtain ⟨f, hf⟩ := exists_hasLiftedHolonomy hL
  obtain ⟨E, D, h, -⟩ := exists_isDevPair_of_holonomy hf
  exact ⟨E, D, h⟩

/-- **The choices do not matter**: two developing pairs, `D₂ = h ∘ D₁ ∘ ψ` with `h ∈ G̃` and `ψ` continuous. -/
theorem IsDevPair.exists_eq {E₁ E₂ : ℝ → L} {D₁ D₂ : ℝ → ℝ} (h₁ : IsDevPair E₁ D₁) (h₂ : IsDevPair E₂ D₂) :
    ∃ (h : GTilde) (ψ : ℝ → ℝ), Continuous ψ ∧ (∀ s, E₂ s = E₁ (ψ s)) ∧ ∀ s, D₂ s = h (D₁ (ψ s)) := by
  obtain ⟨hE₁, hD₁c, hD₁⟩ := h₁
  obtain ⟨hE₂, hD₂c, hD₂⟩ := h₂
  obtain ⟨e₀, he₀⟩ := hE₁.surjective (E₂ 0)
  obtain ⟨ψ, ⟨-, hψ0⟩, -⟩ := hE₁.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨E₂, hE₂.isCoveringMap.continuous⟩ 0 e₀ he₀
  have hE : E₁ ∘ ψ = E₂ := hψ0
  have hD₁ψ : IsDevAlong E₂ (RP1.proj ∘ (D₁ ∘ ψ)) := by
    have := hD₁.comp_continuous ψ.continuous
    rwa [hE] at this
  obtain ⟨g, hg⟩ := hD₁ψ.exists_eq_smul hE₂.isCoveringMap.isLocalHomeomorph hD₂
  obtain ⟨h₀, hh₀⟩ := GTilde.toPSL_surjective g
  have hg' : ∀ s, RP1.proj (D₂ s) = RP1.proj (h₀ (D₁ (ψ s))) := fun s => by
    rw [GTilde.proj_apply, hh₀]; exact hg s
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 (hg' 0)
  have hD₂eq : ∀ s, D₂ s = h₀ (D₁ (ψ s)) + n := fun s => congrFun
    (RP1.isCoveringMap_proj.eq_of_comp_eq (g₁ := D₂) (g₂ := fun s => h₀ (D₁ (ψ s)) + n) hD₂c
      (((GTilde.continuous h₀).comp (hD₁c.comp ψ.continuous)).add continuous_const)
      (funext fun s => by simp only [Function.comp_apply, RP1.proj_add_int]; exact hg' s) 0 hn) s
  exact ⟨GTilde.delta ^ n * h₀, ψ, ψ.continuous, fun s => (congrFun hE s).symm, fun s => by
    rw [hD₂eq, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]⟩

/-- **« Onto » does not depend on the choices.** -/
theorem IsDevPair.surjective_iff {E₁ E₂ : ℝ → L} {D₁ D₂ : ℝ → ℝ} (h₁ : IsDevPair E₁ D₁) (h₂ : IsDevPair E₂ D₂) :
    Function.Surjective D₁ ↔ Function.Surjective D₂ := by
  have key : ∀ {E₁ E₂ : ℝ → L} {D₁ D₂ : ℝ → ℝ}, IsDevPair E₁ D₁ → IsDevPair E₂ D₂ →
      Function.Surjective D₂ → Function.Surjective D₁ := by
    intro E₁ E₂ D₁ D₂ h₁ h₂ hs x
    obtain ⟨h, ψ, -, -, hψ⟩ := h₁.exists_eq h₂
    obtain ⟨s, hs⟩ := hs (h x)
    rw [hψ] at hs
    exact ⟨ψ s, (GTilde.strictMono h).injective hs⟩
  exact ⟨key h₂ h₁, key h₁ h₂⟩

/-- The developed image of a pair with its holonomy: onto if and only if the holonomy has no fixed point. -/
theorem surjective_iff_of_holonomy {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde} (h : IsLiftedDevPair E D f) :
    Function.Surjective D ↔ ∀ x, f x ≠ x :=
  ⟨fun hs x hx => by
    obtain ⟨s, rfl⟩ := hs x
    exact (h.isComp.lt_apply _ (mem_range_self s)).ne' hx,
  fun hf => range_eq_univ.1 (h.isComp.eq_univ hf)⟩

/-- **« Of degree `0` » is « the developing map is not onto `ℝP̃¹` »**, for one developing pair or for all; and it is read on
any lifted holonomy. -/
theorem isDegreeZero_iff {E : ℝ → L} {D : ℝ → ℝ} (h : IsDevPair E D) :
    IsDegreeZero L ↔ ¬ Function.Surjective D := by
  constructor
  · rintro ⟨f, hf, x, hx⟩ hs
    obtain ⟨E', D', h', h''⟩ := exists_isDevPair_of_holonomy hf
    exact (surjective_iff_of_holonomy h'').1 ((h.surjective_iff h').1 hs) x hx
  · intro hs
    have hL : IsCircle L := by
      obtain ⟨hE, -, -⟩ := h
      have hc : Continuous (Function.Periodic.lift (f := E) (c := 1) hE.add_one) :=
        continuous_quot_lift _ hE.isCoveringMap.continuous
      have hi : Function.Injective (Function.Periodic.lift (f := E) (c := 1) hE.add_one) := by
        intro x y
        induction x using QuotientAddGroup.induction_on with | _ s =>
        induction y using QuotientAddGroup.induction_on with | _ t =>
        intro h
        obtain ⟨n, hn⟩ := hE.fiber s t h
        exact (QuotientAddGroup.eq_iff_sub_mem.2 ⟨-n, by simp [hn]⟩)
      have hsj : Function.Surjective (Function.Periodic.lift (f := E) (c := 1) hE.add_one) := fun x => by
        obtain ⟨s, rfl⟩ := hE.surjective x
        exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩
      have ho : IsOpenMap (Function.Periodic.lift (f := E) (c := 1) hE.add_one) := fun U hU => by
        have : Function.Periodic.lift (f := E) (c := 1) hE.add_one '' U =
            E '' ((fun s : ℝ => (s : AddCircle (1 : ℝ))) ⁻¹' U) := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            induction y using QuotientAddGroup.induction_on with | _ s => exact ⟨s, hy, rfl⟩
          · rintro ⟨s, hy, rfl⟩
            exact ⟨_, hy, rfl⟩
        rw [this]
        exact hE.isCoveringMap.isLocalHomeomorph.isOpenMap _ (hU.preimage continuous_quot_mk)
      exact ⟨((Equiv.ofBijective _ ⟨hi, hsj⟩).toHomeomorphOfContinuousOpen hc ho).symm.trans
        RP1.addCircleHomeomorph⟩
    obtain ⟨f, hf⟩ := exists_hasLiftedHolonomy hL
    obtain ⟨E', D', h', h''⟩ := exists_isDevPair_of_holonomy hf
    refine ⟨f, hf, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hs ((h.surjective_iff h').2 ((surjective_iff_of_holonomy h'').2 hcon))

/-- **The paper's form of degree `0`** (l.705–710, l.752–759): if the lifted holonomy `f` of `L` has a fixed point, it is parabolic or
hyperbolic, and the developed image is an interval `]x₀, x₁[` between two fixed points of `f`, `x₁ ≤ x₀ + 1`, on which `f x > x`. -/
theorem exists_Ioo_of_fixed {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}
    (h : IsLiftedDevPair E D f) (hf : ∃ x, f x = x) :
    (GTilde.IsParabolic f ∨ GTilde.IsHyperbolic f) ∧ ∃ x₀ x₁, x₀ < x₁ ∧ x₁ ≤ x₀ + 1 ∧ f x₀ = x₀ ∧ f x₁ = x₁ ∧
      range D = Ioo x₀ x₁ ∧ ∀ x ∈ Ioo x₀ x₁, x < f x := by
  obtain ⟨c, hc⟩ := hf
  have hJ := h.isComp
  constructor
  · rcases PSL2.trichotomy (GTilde.toPSL f) with h1 | h1 | h1 | h1
    · exfalso
      have hk : f ∈ GTilde.toPSL.ker := h1
      rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
      obtain ⟨j, rfl⟩ := hk
      have h2 := hJ.lt_apply _ (mem_range_self 0)
      rw [GTilde.delta_zpow_apply] at hc h2
      linarith
    · exact absurd hc (GTilde.IsElliptic.apply_ne (f := f) h1 c)
    · exact Or.inl h1
    · exact Or.inr h1
  · have hcn : ∀ n : ℤ, f (c + n) = c + n := fun n => by rw [GTilde.map_add_int, hc]
    have hno : ∀ n : ℤ, c + n ∉ range D := fun n hn => (hJ.lt_apply _ hn).ne' (hcn n)
    set n := ⌊D 0 - c⌋ with hn
    have hn1 : c + n ≤ D 0 := by linarith [Int.floor_le (D 0 - c)]
    have hn2 : D 0 < c + n + 1 := by linarith [Int.lt_floor_add_one (D 0 - c)]
    have hsub : range D ⊆ Ioo (c + n) (c + n + 1) := by
      intro x hx
      constructor
      · by_contra hle
        exact hno n (hJ.isPreconnected.Icc_subset hx (mem_range_self 0) ⟨not_lt.1 hle, hn1⟩)
      · by_contra hle
        exact hno (n + 1) (hJ.isPreconnected.Icc_subset (mem_range_self 0) hx
          ⟨by push_cast; linarith, by push_cast; linarith [not_lt.1 hle]⟩)
    have hbb : BddBelow (range D) := ⟨c + n, fun x hx => (hsub hx).1.le⟩
    have hba : BddAbove (range D) := ⟨c + n + 1, fun x hx => (hsub hx).2.le⟩
    have hlo : sInf (range D) ∉ range D := fun hm => by
      obtain ⟨l, hl, hls⟩ := (mem_nhds_iff_exists_Ioo_subset.1 (hJ.isOpen.mem_nhds hm))
      obtain ⟨y, hy1, hy2⟩ := exists_between hls.1.1
      exact absurd (csInf_le hbb (hls.2 ⟨hy1, hy2.trans hls.1.2⟩)) (not_le.2 hy2)
    have hhi : sSup (range D) ∉ range D := fun hm => by
      obtain ⟨l, hl, hls⟩ := (mem_nhds_iff_exists_Ioo_subset.1 (hJ.isOpen.mem_nhds hm))
      obtain ⟨y, hy1, hy2⟩ := exists_between hls.1.2
      exact absurd (le_csSup hba (hls.2 ⟨hls.1.1.trans hy1, hy2⟩)) (not_le.2 hy1)
    have hr : range D = Ioo (sInf (range D)) (sSup (range D)) := by
      apply Subset.antisymm
      · exact fun x hx => ⟨(csInf_le hbb hx).lt_of_ne fun h => hlo (h ▸ hx), (le_csSup hba hx).lt_of_ne fun h => hhi (h ▸ hx)⟩
      · rintro x ⟨hx1, hx2⟩
        obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hJ.nonempty hx1
        obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hJ.nonempty hx2
        exact hJ.isPreconnected.Icc_subset hu hv ⟨hux.le, hxv.le⟩
    have h0 : D 0 ∈ Ioo (sInf (range D)) (sSup (range D)) := hr ▸ mem_range_self 0
    refine ⟨_, _, h0.1.trans h0.2, ?_, hJ.fixed _ (csInf_mem_closure hJ.nonempty hbb) hlo,
      hJ.fixed _ (csSup_mem_closure hJ.nonempty hba) hhi, hr, fun x hx => hJ.lt_apply x (hr ▸ hx)⟩
    have h1 : sSup (range D) ≤ c + n + 1 := csSup_le hJ.nonempty fun x hx => (hsub hx).2.le
    have h2 : c + n ≤ sInf (range D) := le_csInf hJ.nonempty fun x hx => (hsub hx).1.le
    linarith

/-- **What « not of degree `0` » says**: every lifted holonomy `f` moves every point of `ℝP̃¹` to the right, `f x > x`; if
`f = δᵏ g`, `g` with a fixed point, then `k ≥ 1`; the real angle is `> 0`. -/
theorem not_isDegreeZero (h : ¬ IsDegreeZero L) {f : GTilde} (hf : HasLiftedHolonomy L f) :
    (∀ x, x < f x) ∧ (∀ (k : ℤ) (g : GTilde), (∃ x, g x = x) → f = GTilde.delta ^ k * g → 1 ≤ k) ∧
      0 < GTilde.angle f := by
  have hfix : ∀ x, f x ≠ x := fun x hx => h ⟨f, hf, x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hf.lt_apply
  have hpos := GTilde.angle_pos_of_forall_ne hfix hx₀
  refine ⟨fun x => GTilde.lt_apply_of_forall_ne hfix hx₀ x, fun k g hg hfg => ?_, hpos⟩
  rw [GTilde.angle_eq_of_delta_zpow_mul hg hfg] at hpos
  have hk : (0 : ℝ) < k := by
    have := Real.pi_pos
    by_contra hle
    nlinarith [not_lt.1 hle]
  exact_mod_cast hk

end Degree

/-! ## 5. The `ℝP¹`-structure of a circle of regular photons of a singular HS-surface -/

section Structure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {Z : Set M}

/-- `Z` as a set of points of the regular part `Σ ∖ 𝒮`. -/
def regSet (A : SingularHSStructure M) (Z : Set M) : Set A.regOpens := {x | (x : M) ∈ Z}

/-- `Z` and `regSet A Z` are the same space, if `Z` has no singular point. -/
def regSetHomeo (h : ∀ z ∈ Z, z ∉ A.sing) : regSet A Z ≃ₜ Z where
  toFun x := ⟨((x : A.regOpens) : M), x.2⟩
  invFun z := ⟨⟨z, h z z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isPeriodicCover_regSetHomeo (h : ∀ z ∈ Z, z ∉ A.sing) {E : ℝ → regSet A Z} (hE : IsPeriodicCover E) :
    IsPeriodicCover (regSetHomeo h ∘ E) :=
  ⟨hE.isCoveringMap.homeomorph_comp _, (regSetHomeo h).surjective.comp hE.surjective,
    fun s => congrArg (regSetHomeo h) (hE.add_one s), fun s t h' => hE.fiber s t ((regSetHomeo h).injective h')⟩

/-- **A circle component of the photons without singular point is a circle of photons** of the HS-surface `Σ ∖ 𝒮`
(`GX.IsPhotonCircle`). -/
theorem isPhotonCircle {z₀ : M} (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    (hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing) :
    letI := A.regChartedSpace
    haveI := A.hasGroupoid_reg
    IsPhotonCircle (regSet A (connectedComponentIn A.photonPart z₀)) := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  have hsub := connectedComponentIn_subset A.photonPart z₀
  refine ⟨fun x hx => (A.mem_photonPart_iff_isPhoton x).1 (hsub hx), fun x hx => ?_, ?_⟩
  · obtain ⟨U, hU, hxU, f, hf, hr⟩ := A.hasRealLineChart_photonPart x.2 (hsub hx)
    have hc : range f ⊆ connectedComponentIn A.photonPart (x : M) :=
      (isPreconnected_range hf.continuous).subset_connectedComponentIn (by rw [hr]; exact ⟨hxU, hsub hx⟩)
        (by rw [hr]; exact inter_subset_right)
    rw [← connectedComponentIn_eq hx, hr] at hc
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hyP
    exact hc ⟨hy, (A.mem_photonPart_iff_isPhoton y).2 hyP⟩
  · obtain ⟨φ⟩ := hZ
    exact ⟨(regSetHomeo hns).trans φ⟩

/-- **A developing pair of the circle `Z`**, for the `ℝP¹`-structure given by the charts of `A` along `Z`
(`GX.IsPhotonCircle.rp1ChartedSpace`, l.1903–1905): `E : ℝ → Z` a periodic covering, `D : ℝ → ℝP̃¹ = ℝ` a continuous lift of a
developing map. -/
def IsDev (A : SingularHSStructure M) (Z : Set M) (E : ℝ → regSet A Z) (D : ℝ → ℝ) : Prop :=
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  ∃ hC : IsPhotonCircle (regSet A Z), @IsDevPair _ _ hC.rp1ChartedSpace E D

/-- **The circle of photons `Z` is of degree `0`** as an `ℝP¹`-circle, for the structure given by the charts of `A`. For `Z` without singular point:
it asks that `Z ∖ 𝒮` be a circle of photons, so it is false for a circle through a singular point (`not_circleOfDegreeZero_of_sing`). -/
def CircleOfDegreeZero (A : SingularHSStructure M) (Z : Set M) : Prop :=
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  ∃ hC : IsPhotonCircle (regSet A Z), @IsDegreeZero _ _ hC.rp1ChartedSpace

theorem circleOfDegreeZero_iff {E : ℝ → regSet A Z} {D : ℝ → ℝ} (h : IsDev A Z E D) :
    CircleOfDegreeZero A Z ↔ ¬ Function.Surjective D := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hC, h⟩ := h
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  rw [← isDegreeZero_iff h]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hC, h⟩⟩

/-- **A circle with a singular point is never `CircleOfDegreeZero`**, whatever its two `ℝP¹`-structures (l.1895–1896) are: `regSet A Z` is then
`Z` minus its singular points, not a circle. So the predicate is to be used for circles without singular point only. -/
theorem not_circleOfDegreeZero_of_sing [T2Space M] (hZ : IsCircle Z) (hs : (Z ∩ A.sing).Nonempty) :
    ¬ CircleOfDegreeZero A Z := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  rintro ⟨hC, -⟩
  obtain ⟨φ⟩ := hZ
  obtain ⟨ψ⟩ := hC.isCircle
  haveI : CompactSpace (regSet A Z) := ψ.symm.compactSpace
  haveI : ConnectedSpace Z := φ.symm.surjective.connectedSpace φ.symm.continuous
  let j : regSet A Z → Z := fun x => ⟨((x : A.regOpens) : M), x.2⟩
  have hj : Continuous j := by fun_prop
  have hr : range j = {z : Z | (z : M) ∉ A.sing} := by
    ext z
    exact ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun hz => ⟨⟨⟨z, hz⟩, z.2⟩, rfl⟩⟩
  have hu := IsClopen.eq_univ ⟨(isCompact_range hj).isClosed,
    by rw [hr]; exact A.isOpen_compl_sing.preimage continuous_subtype_val⟩ ⟨_, mem_range_self (ψ.symm 1)⟩
  obtain ⟨z, hz, hzs⟩ := hs
  have h : (⟨z, hz⟩ : Z) ∈ range j := hu ▸ mem_univ _
  rw [hr] at h
  exact h hzs

theorem exists_isDev
    (hC : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (regSet A Z)) :
    ∃ E D, IsDev A Z E D := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  obtain ⟨E, D, h⟩ := exists_isDevPair hC.isCircle
  exact ⟨E, D, hC, h⟩

theorem isOpenMap_of_isDev {E : ℝ → regSet A Z} {D : ℝ → ℝ} (h : IsDev A Z E D) : IsOpenMap D := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hC, hE, hDc, hD⟩ := h
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  exact (hD.isLocalHomeomorph_lift hE.isCoveringMap.isLocalHomeomorph hDc).isOpenMap

/-- `E`, `D` read in the charts of `A`: near each `a`, `e (E a') = G • rp1ToBd b (proj (D a'))`. -/
def ReadsBd (A : SingularHSStructure M) {Z : Set M} (b : Bool) (E : ℝ → regSet A Z) (D : ℝ → ℝ) : Prop :=
  ∀ e ∈ A.atlas, ∀ a, ((E a : A.regOpens) : M) ∈ e.source → ∃ G : Causal.Flat.lorentz 2,
    ∀ᶠ a' in 𝓝 a, e ((E a' : A.regOpens) : M) = G • (rp1ToBd b (RP1.proj (D a')) : HS 2)

/-- **Developing pairs are read in the charts of `A`**, in both directions. -/
theorem isDev_iff
    (hC : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (regSet A Z)) {b : Bool}
    (hb : Z ⊆ A.regPiece (bdPiece b)) {E : ℝ → regSet A Z} {D : ℝ → ℝ} :
    IsDev A Z E D ↔ IsPeriodicCover E ∧ Continuous D ∧ ReadsBd A b E D := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  -- the sign of the structure is `b`
  have hsign : hC.exists_bdPiece.choose = b := by
    obtain ⟨x⟩ : Nonempty (regSet A Z) := by
      obtain ⟨φ⟩ := hC.isCircle; exact ⟨φ.symm 1⟩
    have h1 := hC.exists_bdPiece.choose_spec.1 x x.2
    have h2 : hsRegion (x : A.regOpens) = bdPiece b :=
      HS.region_eq_of_mem ((A.mem_regPiece_iff.1 (hb x.2)).2 _ (A.chartFor_mem x) (A.mem_chartFor_source x))
    rw [h1] at h2
    revert h2
    generalize hC.exists_bdPiece.choose = b'
    cases b <;> cases b' <;> simp [bdPiece]
  -- the chart of the structure is the chart of `A`
  have hchart : ∀ x y : regSet A Z, ((y : A.regOpens) : M) ∈ (A.chartFor x).source →
      (rp1ToBd b (chartAt RP1 x y) : HS 2) = A.chartFor x ((y : A.regOpens) : M) := by
    intro x y hy
    have h := rp1ToBd_photonChartOf hC.exists_bdPiece.choose (regSet A Z) hC.exists_bdPiece.choose_spec.1
      hC.exists_bdPiece.choose_spec.2
      ((gxGroupoid (Causal.Flat.lorentz 2) (HS 2)).chart_mem_maximalAtlas (x : A.regOpens)) x (y := y)
      (by show (y : A.regOpens) ∈ ((A.chartFor x).subtypeRestr ⟨(x : A.regOpens)⟩).source
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hy)
    have h' : ∀ b', b' = b → ∀ w, (rp1ToBd b' w : HS 2) = (rp1ToBd b w : HS 2) := by rintro _ rfl _; rfl
    rw [← h' _ hsign]
    exact h
  have hev : ∀ (hE : Continuous E) (a : ℝ), ∀ᶠ a' in 𝓝 a, ((E a' : A.regOpens) : M) ∈ (A.chartFor (E a)).source :=
    fun hE a => (show Continuous fun a' => ((E a' : A.regOpens) : M) by fun_prop).continuousAt.preimage_mem_nhds
      ((A.chartFor (E a)).open_source.mem_nhds (A.mem_chartFor_source _))
  constructor
  · rintro ⟨hC', hE, hDc, hD⟩
    refine ⟨hE, hDc, fun e he a hae => ?_⟩
    obtain ⟨g, hg⟩ := hD a
    obtain ⟨γ, hγ⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible _ (A.chartFor_mem (E a)) e he)
      (A.mem_chartFor_source _) hae
    refine ⟨γ * pslEquivLorentz g⁻¹, ?_⟩
    have hEc : Continuous fun a' => ((E a' : A.regOpens) : M) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp hE.isCoveringMap.continuous)
    filter_upwards [hg, hev hE.isCoveringMap.continuous a, hEc.continuousAt.eventually hγ] with a' h1 h2 h3
    rw [Function.comp_apply] at h1
    rw [h3, ← hchart _ _ h2, mul_smul, h1, smul_rp1ToBd b (pslEquivLorentz g⁻¹), MulEquiv.symm_apply_apply,
      inv_smul_smul]
  · rintro ⟨hE, hDc, hD⟩
    refine ⟨hC, hE, hDc, fun a => ?_⟩
    obtain ⟨G, hG⟩ := hD _ (A.chartFor_mem (E a)) a (A.mem_chartFor_source _)
    refine ⟨(pslEquivLorentz.symm G)⁻¹, ?_⟩
    filter_upwards [hG, hev hE.isCoveringMap.continuous a] with a' h1 h2
    rw [← hchart _ _ h2, smul_rp1ToBd] at h1
    rw [(rp1ToBd b).injective (Subtype.ext h1), inv_smul_smul]
    rfl

theorem ReadsBd.bdDev {b : Bool} {E : ℝ → regSet A Z} {D : ℝ → ℝ} (h : ReadsBd A b E D) :
    BdDev (signed A b) (fun a => ((E a : A.regOpens) : M)) D := by
  cases b
  · rintro _ ⟨e, he, rfl⟩ a hae
    replace hae : ((E a : A.regOpens) : M) ∈ (e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph).source := hae
    obtain ⟨G, hG⟩ := h e he a (by simpa using hae)
    refine ⟨G, ?_⟩
    filter_upwards [hG] with a' h1
    show -(e ((E a' : A.regOpens) : M)) = _
    rw [h1, ← hs_smul_neg]
    congr 1
    show -(-(rp1ToBdPlus (RP1.proj (D a')) : HS 2)) = _
    rw [neg_neg]; rfl
  · exact h

end Structure

/-! ## 6. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T : Set M} {z₀ : M} {b : Bool}

/-- `+1` for the past circle, `−1` for the future one. -/
def turnSign (b : Bool) : ℝ := cond b (-1) 1

/-- **The leaf over `a`** (N64 § 4, l.2107–2109). `T` a de Sitter region without singular point in its closure and without closed causal curve,
`Z` the circle of photons through `z₀ ∈ frontier T`, of sign `b`, `(E, D)` a developing pair of `Z`, `ε = ±1`, `a : ℝ`. There is a curve `c`
that runs over a whole `ε`-leaf in `T`, to the future, the end of sign `b` of which is `E a`, and a continuous `β` such that the
`(−ε)`-leaf of `c s` has its end of sign `b` at `E (β s)`; and `s ↦ D (β s)` runs injectively over a full turn: over
`]D a, D a + 1[` if `ε = turnSign b`, over `]D a − 1, D a[` otherwise. -/
theorem leaf_turn [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hz : z₀ ∈ frontier T) (hz₀ : z₀ ∈ A.regPiece (bdPiece b)) (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    {E : ℝ → regSet A (connectedComponentIn A.photonPart z₀)} {D : ℝ → ℝ} (h : IsDev A _ E D) {ε : ℝ} (hε : ε ^ 2 = 1)
    (a : ℝ) :
    ∃ (c : ℝ → M) (β : ℝ → ℝ), Continuous c ∧ (∀ s s', A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s') ∧
      (∀ s, range c = A.isoFolLeaf ε (c s)) ∧ range c ⊆ T ∧ Continuous β ∧
      (∀ s, EndsAt A b ε (c s) ((E a : A.regOpens) : M)) ∧ (∀ s, EndsAt A b (-ε) (c s) ((E (β s) : A.regOpens) : M)) ∧
      Function.Injective (fun s => D (β s)) ∧
      range (fun s => ε * turnSign b * (D (β s) - D a)) = Ioo 0 1 := by
  haveI := hA.1.t2Space
  have hz' := frontier_subset_closure hz
  have hF := fibred hA hT hTs hc hz' hz₀ hZ
  have hZb := component_subset_regPiece hA hT hTs hz' hz₀
  have hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing := fun z hz => A.regPiece_subset_compl_sing _ (hZb hz)
  obtain ⟨hE, hDc, hR⟩ := (isDev_iff (isPhotonCircle hZ hns) hZb).1 h
  have hDo : IsOpenMap D := isOpenMap_of_isDev h
  have hE' := isPeriodicCover_regSetHomeo hns hE
  -- the range, from the limits
  have hrange : ∀ {f : ℝ → ℝ}, Continuous f → StrictMono f → Tendsto f atTop (𝓝 0) → Tendsto f atBot (𝓝 (-1)) →
      range f = Ioo (-1) 0 := fun {f} hf hm h1 h2 => by
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      exact ⟨(hm.monotone.le_of_tendsto h2 _).trans_lt (hm (sub_one_lt s)),
        (hm (lt_add_one s)).trans_le (hm.monotone.ge_of_tendsto h1 _)⟩
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨u, hu⟩ := (h2.eventually (gt_mem_nhds hx1)).exists
      obtain ⟨v, hv⟩ := (h1.eventually (lt_mem_nhds hx2)).exists
      exact mem_range_of_exists_le_of_exists_ge hf ⟨u, hu.le⟩ ⟨v, hv.le⟩
  have hinj : ∀ {η : ℝ} {β : ℝ → ℝ}, StrictMono (fun s => η * (D (β s) - D a)) → Function.Injective fun s => D (β s) :=
    fun hm s s' h => hm.injective (by simp only at h ⊢; rw [h])
  have hrange' : ∀ {η : ℝ} {β : ℝ → ℝ}, range (fun s => η * (D (β s) - D a)) = Ioo (-1) 0 →
      range (fun s => -η * (D (β s) - D a)) = Ioo 0 1 := fun {η β} h => by
    have : (fun s => -η * (D (β s) - D a)) = Neg.neg ∘ fun s => η * (D (β s) - D a) :=
      funext fun s => by simp
    rw [this, range_comp, h, image_neg_eq_neg, neg_Ioo, neg_zero, neg_neg]
  -- the curve, whatever the sign
  have core : ∃ (c : ℝ → M) (β : ℝ → ℝ), Continuous c ∧ (∀ s s', A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s') ∧
      (∀ s w, A.IsoFutLeafRel ε (c s) w ∨ A.IsoFutLeafRel ε w (c s) → ∃ s', c s' = w) ∧ (∀ s, c s ∈ T) ∧ Continuous β ∧
      (∀ s, EndsAt A b ε (c s) ((E a : A.regOpens) : M)) ∧ (∀ s, EndsAt A b (-ε) (c s) ((E (β s) : A.regOpens) : M)) ∧
      Function.Injective (fun s => D (β s)) ∧
      range (fun s => ε * turnSign b * (D (β s) - D a)) = Ioo 0 1 := by
    cases b
    · have hε' := neg_sq_eq_one hε
      obtain ⟨c, β, hP, hm, h1, h2⟩ := hF.turn hε' hE' hR.bdDev hDc hDo a
      have hrel : ∀ p p', A.neg.IsoFutLeafRel (-ε) p p' ↔ A.IsoFutLeafRel ε p' p := fun p p' =>
        isoFutLeafRel_antipodal_iff hε
      have hpe : ∀ (η : ℝ), η ^ 2 = 1 → ∀ p z, EndsAt A false η p z ↔ FutureEnd A.neg (-η) p z := fun η hη p z => by
        show PastEnd A η p z ↔ _
        rw [LeafSink.pastEnd_eq hη]; rfl
      refine ⟨fun s => c (-s), fun s => β (-s), hP.cont.comp continuous_neg, fun s s' => ?_, fun s w hw => ?_,
        fun s => hP.mem _, hP.contβ.comp continuous_neg, fun s => (hpe ε hε _ _).2 (hP.fixed _),
        fun s => (hpe (-ε) hε' _ _).2 (hP.moving _), (hinj hm).comp neg_injective, ?_⟩
      · rw [← hrel]; exact (hP.rel _ _).trans neg_le_neg_iff
      · obtain ⟨s', hs'⟩ := hP.onto (-s) w (hw.symm.imp (hrel _ _).2 (hrel _ _).2)
        exact ⟨-s', by simpa using hs'⟩
      · have h3 := hrange' (hrange (continuous_const.mul ((hDc.comp hP.contβ).sub continuous_const)) hm h1 h2)
        rw [← h3, neg_neg]
        show range ((fun s => ε * 1 * (D (β s) - D a)) ∘ Neg.neg) = _
        rw [neg_surjective.range_comp, mul_one]
    · obtain ⟨c, β, hP, hm, h1, h2⟩ := hF.turn hε hE' hR.bdDev hDc hDo a
      refine ⟨c, β, hP.cont, hP.rel, hP.onto, hP.mem, hP.contβ, hP.fixed, hP.moving, hinj hm, ?_⟩
      show range (fun s => ε * -1 * (D (β s) - D a)) = _
      rw [mul_neg_one]
      exact hrange' (hrange (continuous_const.mul ((hDc.comp hP.contβ).sub continuous_const)) hm h1 h2)
  obtain ⟨c, β, h1, h2, h3, h4, h5⟩ := core
  refine ⟨c, β, h1, h2, fun s => ?_, range_subset_iff.2 h4, h5⟩
  have hsd := mem_regDeSitter_of_region hT hTs (h4 s)
  have hself := SingularHSStructure.mem_isoFolLeaf_self (ε := ε) hsd
  apply Subset.antisymm
  · rintro _ ⟨s', rfl⟩
    rcases le_total s s' with h | h
    · exact ((h2 s s').2 h).isoLeafRel
    · exact SingularHSStructure.isoLeafRel_symm hε ((h2 s' s).2 h).isoLeafRel
  · intro w hw
    exact h3 s w (SingularHSStructure.isoFutLeafRel_total hε hself hw)

/-- **`D` is onto** (T-bbs-ds-annulus-full-turn). `Σ` a compact singular HS-surface, `T` a de Sitter region without singular point in its
closure, no closed causal curve contained in `T`, `Z` the component of the photons through a regular photon `z₀ ∈ frontier T` of
sign `b` (`false` past, `true` future), a circle. Then `Z` is contained in `frontier T` and made of regular photons of sign `b`, so it has
the `ℝP¹`-structure given by the charts of `A`; for **every** periodic covering `E : ℝ → Z` and every continuous lift `D : ℝ → ℝP̃¹` of a developing map
along `E`, `D` is onto, and such a pair exists. So `Z` is not of degree `0`. -/
theorem full_turn [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hz : z₀ ∈ frontier T) (hz₀ : z₀ ∈ A.regPiece (bdPiece b)) (hZ : IsCircle (connectedComponentIn A.photonPart z₀)) :
    connectedComponentIn A.photonPart z₀ ⊆ frontier T ∩ A.regPiece (bdPiece b) ∧
      (∃ E D, IsDev A (connectedComponentIn A.photonPart z₀) E D) ∧
      (∀ E D, IsDev A (connectedComponentIn A.photonPart z₀) E D → Function.Surjective D) ∧
      ¬ CircleOfDegreeZero A (connectedComponentIn A.photonPart z₀) := by
  haveI := hA.1.t2Space
  have hz' := frontier_subset_closure hz
  have hP := mem_photonPart_of_regPiece hz₀
  have hF := fibred hA hT hTs hc hz' hz₀ hZ
  have hZb := component_subset_regPiece hA hT hTs hz' hz₀
  have hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing := fun z hz => A.regPiece_subset_compl_sing _ (hZb hz)
  have hC := isPhotonCircle hZ hns
  have key : ∀ E D, IsDev A (connectedComponentIn A.photonPart z₀) E D → Function.Surjective D := fun E D h => by
    obtain ⟨hE, hDc, hR⟩ := (isDev_iff hC hZb).1 h
    exact hF.surjective (isPeriodicCover_regSetHomeo hns hE) hR.bdDev hDc (isOpenMap_of_isDev h)
  have hex := exists_isDev hC
  refine ⟨fun y hy => ⟨mem_frontier hT (component_subset_closure hA hT hTs hz' hP hy)
    (connectedComponentIn_subset _ _ hy), hZb hy⟩, hex, key, ?_⟩
  obtain ⟨E, D, h⟩ := hex
  rw [circleOfDegreeZero_iff h, not_not]
  exact key E D h

/-- **The holonomy of the circle**: every lifted holonomy `f ∈ G̃` of `Z` satisfies `f x > x` for all `x ∈ ℝP̃¹`; if `f = δᵏ g` with `g` having a
fixed point, then `k ≥ 1`; and the real angle of `Z` is `> 0`. -/
theorem holonomy_of_circle [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hz : z₀ ∈ frontier T) (hz₀ : z₀ ∈ A.regPiece (bdPiece b)) (hZ : IsCircle (connectedComponentIn A.photonPart z₀)) :
    letI := A.regChartedSpace
    haveI := A.hasGroupoid_reg
    ∀ hC : IsPhotonCircle (regSet A (connectedComponentIn A.photonPart z₀)), ∀ f : GTilde,
      @HasLiftedHolonomy _ _ hC.rp1ChartedSpace f →
        (∀ x, x < f x) ∧ (∀ (k : ℤ) (g : GTilde), (∃ x, g x = x) → f = GTilde.delta ^ k * g → 1 ≤ k) ∧
          0 < GTilde.angle f := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  intro hC f hf
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  exact not_isDegreeZero (fun h => (full_turn hA hT hTs hc hz hz₀ hZ).2.2.2 ⟨hC, h⟩) hf

/-- **For a region adjacent to a hyperbolic region along a circle of photons** (`IsAdjacentAlong`, the form of `bbsprop:hyphyp`):
`Z` is not of degree `0`. -/
theorem not_degreeZero_of_adjacent [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) {H Z : Set M}
    (hZ : PosposBothAssembly.IsAdjacentAlong A T H Z) :
    (∀ E D, IsDev A Z E D → Function.Surjective D) ∧ ¬ CircleOfDegreeZero A Z := by
  obtain ⟨z, hz, rfl⟩ := hZ.component
  have hzT := (hZ.subset (mem_connectedComponentIn hz)).1
  have hzs : z ∉ A.sing := fun hs => (hTs ▸ (⟨hzT, hs⟩ : z ∈ closure T ∩ A.sing) : z ∈ (∅ : Set M))
  obtain ⟨b, hb⟩ := (TorusAdjacent.mem_photonPart_iff_regPiece hzs).1 hz
  exact (full_turn hA hT hTs hc (mem_frontier hT hzT hz) hb hZ.circle).2.2

end Main

/-! ## 7. Instances -/

section Instances

/-- **The instance `HS²`**: `T = dS²`, `Z = ∂ℍ²₊` or `∂ℍ²₋`. All the hypotheses of `full_turn`, and its conclusion. -/
theorem instance_hs2 (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let T := HS.piece 2 .deSitter
    let Z := HS.piece 2 (bdPiece b)
    CompactSpace (HS 2) ∧ IsSingularHSSurface (HS 2) A ∧ T ∈ A.dsRegions ∧ closure T ∩ A.sing = ∅ ∧
      (¬ ∃ γ : ℝ → HS 2, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∃ z₀ ∈ frontier T, z₀ ∈ A.regPiece (bdPiece b) ∧ Z = connectedComponentIn A.photonPart z₀) ∧ IsCircle Z ∧
      (∃ E D, IsDev A Z E D) ∧ (∀ E D, IsDev A Z E D → Function.Surjective D) ∧ ¬ CircleOfDegreeZero A Z := by
  intro A T Z
  obtain ⟨h, hcirc, -⟩ := RegionAnnulus.instance_hs2 b
  obtain ⟨-, -, -, hS⟩ := PhotonSides.hs2_sides b
  haveI := h.compact
  have hTs : closure T ∩ A.sing = ∅ := inter_empty _
  obtain ⟨σ, hσ⟩ := HS.piece_nonempty (d := 2) (by norm_num) (bdPiece b)
  obtain ⟨x, hx, hZx⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
  have hZσ : Z = connectedComponentIn A.photonPart σ := by
    rw [show Z = connectedComponentIn A.photonPart x from hZx]
    exact connectedComponentIn_eq (hZx ▸ (show σ ∈ Z from hσ))
  have hσb : σ ∈ A.regPiece (bdPiece b) := (hS.sign hσ).resolve_right fun h' => A.singPiece_subset_sing _ h'
  have hσf : σ ∈ frontier T := mem_frontier h.region (hS.closure_ds hσ) (mem_photonPart_of_regPiece hσb)
  have hcirc' : IsCircle Z := hcirc
  refine ⟨h.compact, h.surface, h.region, hTs, h.no_ccc, ⟨σ, hσf, hσb, hZσ⟩, hcirc', ?_⟩
  rw [hZσ] at hcirc' ⊢
  exact (full_turn h.surface h.region hTs h.no_ccc hσf hσb hcirc').2

/-- The lifted angle of the photon of parameter `x` of the torus: `arctan (sinh (x / 2)) / 2π`. -/
def torusAngle (x : ℝ) : ℝ := Real.arctan (Real.sinh (x / 2)) / (2 * Real.pi)

theorem torusAngle_mem (x : ℝ) : torusAngle x ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan (Real.sinh (x / 2))
  have h2 := Real.arctan_lt_pi_div_two (Real.sinh (x / 2))
  constructor
  · rw [torusAngle, lt_div_iff₀ (by positivity)]; linarith
  · rw [torusAngle, div_lt_iff₀ (by positivity)]; linarith

theorem photonPt_eq (x : ℝ) (b : Bool) :
    PosposBothRegions.photonPt x b = (rp1ToBd b (RP1.proj (torusAngle x)) : HS 2) := by
  have h : PosposBothRegions.photonPt x true = (bdAngle (torusAngle x) : HS 2) := by
    refine Subtype.ext ?_
    have hpi := Real.pi_pos
    have hs : √(1 + Real.sinh (x / 2) ^ 2) = Real.cosh (x / 2) := by
      rw [add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]
    rw [PosposBothRegions.coe_photonPt_true, coe_bdAngle, torusAngle,
      mul_div_cancel₀ _ (show (2 * Real.pi) ≠ 0 by positivity), Real.cos_arctan, Real.sin_arctan, hs,
      Real.tanh_eq_sinh_div_cosh]
  cases b
  · show -PosposBothRegions.photonPt x true = -(rp1ToBdPlus (RP1.proj (torusAngle x)) : HS 2)
    rw [h]; rfl
  · exact h

open PosposBothAssembly PosposGlue in
/-- **The hypothesis on closed causal curves is used.** On the regular HS-torus, for the region `D_I` and its circle of photons of sign `b`
(both `b`): every hypothesis of `full_turn` holds but the one on closed causal curves, `D_I` contains one, and the conclusion fails: `Z` has a
developing pair, no developing pair is onto, one has its values in `]−1/4, 1/4[`, and `Z` is of degree `0`. -/
theorem no_ccc_needed_torus {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let T := TorusAdjacent.dsReg ζ true
    let Z := TorusAdjacent.photonCircle ζ true b
    CompactSpace (Tor ζ) ∧ IsSingularHSSurface (Tor ζ) A ∧ T ∈ A.dsRegions ∧ closure T ∩ A.sing = ∅ ∧
      (∃ γ : ℝ → Tor ζ, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∃ z₀ ∈ frontier T, z₀ ∈ A.regPiece (bdPiece b) ∧ Z = connectedComponentIn A.photonPart z₀) ∧ IsCircle Z ∧
      (∃ E D, IsDev A Z E D ∧ range D ⊆ Ioo (-(1 / 4)) (1 / 4)) ∧ (∀ E D, IsDev A Z E D → ¬ Function.Surjective D) ∧
      CircleOfDegreeZero A Z := by
  intro A T Z
  haveI := t2Space_hsTorusOrbits hζ
  haveI := compactSpace_hsTorusOrbits hζ
  have hs : ∀ x, x ∉ A.sing := fun x h => by rw [hsTorusQuotient_sing] at h; exact h
  have hT : T ∈ A.dsRegions := by
    rw [(hsTorusQuotient_dsRegions hζ).1]; exact Or.inl TorusAdjacent.dsReg_true
  have hcirc : IsCircle Z := TorusAdjacent.nonempty_circleHomeo hζ true b
  obtain ⟨z₀, hz₀⟩ := (TorusAdjacent.isConnected_photonCircle hζ true b).nonempty
  have hZz : Z = connectedComponentIn A.photonPart z₀ := (TorusAdjacent.connectedComponentIn_photonPart hζ true b hz₀).symm
  have hZb : Z ⊆ A.regPiece (bdPiece b) := TorusAdjacent.photonCircle_subset_regPiece hζ true b
  have hzf : z₀ ∈ frontier T := by
    rw [TorusAdjacent.frontier_dsReg hζ]
    cases b
    · exact Or.inl hz₀
    · exact Or.inr hz₀
  -- the covering
  haveI : Fact (0 < 2 * ζ) := ⟨by linarith⟩
  have h2 : (2 * ζ) ≠ 0 := by linarith
  have he : IsEmbedding (TorusAdjacent.circMap ζ b) :=
    ((TorusAdjacent.continuous_circMap b).isClosedEmbedding (TorusAdjacent.injective_circMap b)).isEmbedding
  let h : AddCircle (2 * ζ) ≃ₜ regSet A Z :=
    (he.toHomeomorph.trans (Homeomorph.setCongr (TorusAdjacent.range_circMap b))).trans
      (regSetHomeo (A := A) (Z := Z) fun z _ => hs z).symm
  let E : ℝ → regSet A Z := fun s => h ((2 * ζ * s : ℝ) : AddCircle (2 * ζ))
  have hEv : ∀ s, ((E s : A.regOpens) : Tor ζ) = orbitMk (Multiplicative ℤ) (phT ζ (2 * ζ * s) b) := fun s => rfl
  have hE : IsPeriodicCover E := by
    refine ⟨((AddCircle.isCoveringMap_coe (2 * ζ)).comp_homeomorph (Homeomorph.mulLeft₀ (2 * ζ) h2)).homeomorph_comp h,
      fun x => ?_, fun s => ?_, fun s t hst => ?_⟩
    · obtain ⟨y, rfl⟩ := h.surjective x
      induction y using QuotientAddGroup.induction_on with | _ r =>
      exact ⟨r / (2 * ζ), by simp only [E]; rw [mul_div_cancel₀ _ h2]⟩
    · refine congrArg h ?_
      rw [mul_add, mul_one]; exact AddCircle.coe_add_period _ _
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (h.injective hst))
      refine ⟨n, mul_left_cancel₀ h2 ?_⟩
      rw [zsmul_eq_mul] at hn
      linear_combination -hn
  have hdev : IsDev A Z E fun s => torusAngle (2 * ζ * s) := by
    have hC : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (regSet A Z) := by
      rw [hZz] at hcirc ⊢; exact isPhotonCircle hcirc fun z _ => hs z
    refine (isDev_iff hC hZb).2 ⟨hE, ?_, fun e he a hae => ?_⟩
    · unfold torusAngle
      exact (Real.continuous_arctan.comp (Real.continuous_sinh.comp (by fun_prop))).div_const _
    · obtain ⟨g, hg⟩ := TorusAdjacent.chart_reading hζ he (phT ζ (2 * ζ * a) b) hae
      have hc : Continuous fun a' => phT ζ (2 * ζ * a') b :=
        (isEmbedding_phT b).continuous.comp (by fun_prop : Continuous fun a' : ℝ => 2 * ζ * a')
      refine ⟨g, ?_⟩
      filter_upwards [hc.continuousAt.eventually hg] with a' h3
      rw [hEv, h3, ← photonPt_eq]
      rfl
  have hr : range (fun s => torusAngle (2 * ζ * s)) ⊆ Ioo (-(1 / 4)) (1 / 4) := by
    rintro _ ⟨s, rfl⟩; exact torusAngle_mem _
  have hns : ¬ Function.Surjective fun s => torusAngle (2 * ζ * s) := fun hsj => by
    obtain ⟨s, hs⟩ := hsj 1
    have := (hr ⟨s, rfl⟩).2
    simp only at hs this
    rw [hs] at this
    norm_num at this
  have hdeg : CircleOfDegreeZero A Z := (circleOfDegreeZero_iff hdev).2 hns
  exact ⟨inferInstance, TorusPillow.isSingularHSSurface_hsTorusQuotient hζ, hT, by rw [hsTorusQuotient_sing, inter_empty],
    ⟨_, isClosedCausalCurve_hsTorusLoopI hζ, by
      show _ ⊆ TorusAdjacent.dsReg ζ true
      rw [TorusAdjacent.dsReg_true]; exact range_subset_iff.2 hsTorusLoopI_mem⟩,
    ⟨z₀, hzf, hZb hz₀, hZz⟩, hcirc, ⟨E, _, hdev, hr⟩, fun E' D' h' => (circleOfDegreeZero_iff h').1 hdeg, hdeg⟩

/-! ### The suspension of an elliptic circle: `Σ` has singular points, outside `closure T` -/

section Elliptic

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- An injective continuous image, through a periodic covering, of a circle in a Hausdorff space is a circle. -/
theorem isCircle_range {X : Type*} [TopologicalSpace X] [T2Space X] (hL : IsCircle L) {E : ℝ → L} (hE : IsPeriodicCover E)
    {g : ℝ → X} (hg : Continuous g) (h : ∀ s t, g s = g t ↔ E s = E t) :
    IsCircle (range g) ∧ IsCompact (range g) := by
  obtain ⟨φ⟩ := hL
  haveI : CompactSpace L := φ.symm.compactSpace
  have hq : Topology.IsQuotientMap E := hE.isCoveringMap.isQuotientMap hE.surjective
  set k : L → X := fun x => g (hE.surjective x).choose with hk
  have hkE : ∀ s, k (E s) = g s := fun s => (h _ _).2 (hE.surjective (E s)).choose_spec
  have hkc : Continuous k := hq.continuous_iff.2 (by convert hg using 1; exact funext hkE)
  have hki : Function.Injective k := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := hE.surjective x
    obtain ⟨t, rfl⟩ := hE.surjective y
    rw [hkE, hkE] at hxy
    exact (h s t).1 hxy
  have hr : range k = range g := by
    rw [← hE.surjective.range_comp k]; exact congrArg range (funext hkE)
  refine ⟨⟨(Homeomorph.setCongr hr.symm).trans ((hkc.isClosedEmbedding hki).isEmbedding.toHomeomorph.symm.trans φ)⟩, ?_⟩
  rw [← hr]; exact isCompact_range hkc

theorem arcPerpQ_pos {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0) {w : 𝕄} (hw : tpMk p w ≠ 0) : 0 < arcPerpQ p w := by
  refine div_pos (Causal.Flat.minkQ_pos_of_orth_timelike hp (minkB_perpLin (p := p) w) ?_) (by have := hp.ne; positivity)
  exact fun h => hw ((perpLin_eq_zero_iff p hp.ne).1 h)

/-- The two photons `[E s, t]` of the half-line `s`, at a time-like `p`: `cot t = −λ(s) ± √(Q(w′)/−Q(p))`, `σ = ±1`. -/
def twoCot (Δ : C.DevData) (σ : ℝ) (s : ℝ) : ℝ :=
  -arcLam C.pt (Δ.vlift s) + σ * √(arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄))

/-- `arccot`, valued in `]0, π[`. -/
def acot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

theorem acot_mem (x : ℝ) : acot x ∈ Ioo 0 Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  unfold acot; constructor <;> linarith

theorem acot_injective : Function.Injective acot := fun x y h =>
  Real.arctan_injective (by unfold acot at h; linarith)

/-- For `t ∈ ]0, π[`: `cos t = x sin t` if and only if `t = acot x`. -/
theorem eq_acot_iff {t x : ℝ} (ht : t ∈ Ioo 0 Real.pi) : Real.cos t = x * Real.sin t ↔ t = acot x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  constructor
  · intro h
    have h1 : Real.tan (Real.pi / 2 - t) = x := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, h, mul_div_cancel_right₀ _ hs.ne']
    have h2 : Real.arctan x = Real.pi / 2 - t := by
      rw [← h1]; exact Real.arctan_tan (by linarith [ht.2]) (by linarith [ht.1])
    unfold acot; linarith
  · rintro rfl
    unfold acot
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_mul_cos (Real.cos_arctan_pos x).ne',
      Real.tan_arctan]

/-- **Every component of the photons of the suspension at a time-like `p` is a circle** (by the proof there are two: the graphs of `acot ∘ twoCot Δ (±1)`). -/
theorem isCircle_component (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {z₀ : BiSusp L}
    (hz₀ : z₀ ∈ Δ.suspStructure.photonPart) (hsing : ∀ x ∈ Δ.suspStructure.photonPart, x ∉ Δ.suspStructure.sing)
    [T2Space (BiSusp L)] : IsCircle (connectedComponentIn Δ.suspStructure.photonPart z₀) := by
  have hw := fun s => arcPerpQ_pos hp (Δ.tpMk_vlift_ne s)
  have hr : ∀ s, 0 < √(arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄)) := fun s =>
    Real.sqrt_pos.2 (div_pos (hw s) (by linarith))
  have hcot : ∀ σ, Continuous (twoCot Δ σ) := fun σ =>
    Δ.continuous_arcLam_vlift.neg.add (continuous_const.mul (Δ.continuous_arcPerpQ_vlift.div_const _).sqrt)
  have hper : ∀ σ s (n : ℤ), twoCot Δ σ (s + n) = twoCot Δ σ s := fun σ s n => by
    have : Function.Periodic (twoCot Δ σ) 1 := fun s => by
      unfold twoCot; rw [Δ.arcLam_vlift_add_one, Δ.arcPerpQ_vlift_add_one]
    have := this.int_mul n s
    rwa [mul_one] at this
  set g : ℝ → ℝ → BiSusp L := fun σ s => conePt Δ s (acot (twoCot Δ σ s)) with hg
  have hgm : ∀ σ s, g σ s = BiSusp.mk (Δ.E s) ⟨acot (twoCot Δ σ s), Ioo_subset_Icc_self (acot_mem _)⟩ := fun σ s => by
    simp only [hg, conePt]; rw [projIcc_of_mem]
  have hgc : ∀ σ, Continuous (g σ) := fun σ =>
    continuous_conePt Δ continuous_id (continuous_const.sub (Real.continuous_arctan.comp (hcot σ)))
  have hgg : ∀ σ s σ' t, g σ s = g σ' t ↔ Δ.E s = Δ.E t ∧ twoCot Δ σ s = twoCot Δ σ' t := fun σ s σ' t => by
    have h1 := acot_mem (twoCot Δ σ s)
    rw [hgm, hgm, BiSusp.mk_eq_mk]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact ⟨h, acot_injective (congrArg Subtype.val h')⟩
      · exact absurd h h1.1.ne'
      · exact absurd h h1.2.ne
    · rintro ⟨h, h'⟩
      exact Or.inl ⟨h, Subtype.ext (congrArg acot h')⟩
  have hgE : ∀ σ s t, g σ s = g σ t ↔ Δ.E s = Δ.E t := fun σ s t => by
    rw [hgg]
    refine and_iff_left_of_imp fun h => ?_
    obtain ⟨n, rfl⟩ := Δ.periodic.fiber s t h
    exact (hper σ s n).symm
  have hcirc := fun σ => isCircle_range C.isCircle Δ.periodic (hgc σ) (hgE σ)
  -- the photons
  have hkey : ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), (t : ℝ) ∈ Ioo 0 Real.pi → (BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.photonPart ↔
      (t : ℝ) = acot (twoCot Δ 1 s) ∨ (t : ℝ) = acot (twoCot Δ (-1) s)) := fun s t ht => by
    have hns : BiSusp.mk (Δ.E s) t ∉ Δ.suspStructure.sing := by
      show _ ∉ BiSusp.poles L
      rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ht
    have h1 : BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.photonPart ↔
        Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) = 0 := by
      rw [SingularHSStructure.mem_photonPart_iff_of_notMem_sing hns]
      constructor
      · intro h
        obtain ⟨e, he, hqe⟩ := Δ.suspStructure.exists_chart hns
        exact (Δ.minkQ_chart_eq_zero_iff ht.1 ht.2 he hqe).1 ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h e he hqe))
      · intro h e he hqe
        exact (HS.minkQ_eq_zero_iff_mem_bd _).1 ((Δ.minkQ_chart_eq_zero_iff ht.1 ht.2 he hqe).2 h)
    have hsn := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [h1, minkQ_arcVec hp.ne, ← eq_acot_iff ht, ← eq_acot_iff ht]
    have hsq : √(arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄)) ^ 2 =
        arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄) := Real.sq_sqrt (div_pos (hw s) (by linarith)).le
    set r := √(arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄)) with hrdef
    have hP : arcPerpQ C.pt (Δ.vlift s) = r ^ 2 * -Causal.Flat.minkQ (C.pt : 𝕄) := by
      rw [hsq, div_mul_cancel₀ _ (by linarith)]
    have h2 : (Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t) ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) +
        Real.sin t ^ 2 * arcPerpQ C.pt (Δ.vlift s) = Causal.Flat.minkQ (C.pt : 𝕄) *
          ((Real.cos t - twoCot Δ 1 s * Real.sin t) * (Real.cos t - twoCot Δ (-1) s * Real.sin t)) := by
      rw [hP]; simp only [twoCot, ← hrdef]; ring
    rw [h2, mul_eq_zero, or_iff_right hp.ne, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hph : Δ.suspStructure.photonPart = range (g 1) ∪ range (g (-1)) := by
    ext x
    obtain ⟨ℓ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective ℓ
    constructor
    · intro h
      have ht : (t : ℝ) ∈ Ioo 0 Real.pi := by
        have h1 := hsing _ h
        have h2 : BiSusp.mk (Δ.E s) t ∉ BiSusp.poles L := h1
        rwa [BiSusp.notMem_poles_iff, BiSusp.ht_mk] at h2
      rcases (hkey s t ht).1 h with h | h
      · exact Or.inl ⟨s, by rw [hgm]; congr 1; exact Subtype.ext h.symm⟩
      · exact Or.inr ⟨s, by rw [hgm]; congr 1; exact Subtype.ext h.symm⟩
    · have hback : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ s', g σ s' ∈ Δ.suspStructure.photonPart := fun σ hσ s' => by
        rw [hgm]
        refine (hkey s' _ (acot_mem _)).2 ?_
        rcases hσ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rintro (⟨s', h⟩ | ⟨s', h⟩)
      · rw [← h]; exact hback 1 (Or.inl rfl) s'
      · rw [← h]; exact hback (-1) (Or.inr rfl) s'
  have hdisj : Disjoint (range (g 1)) (range (g (-1))) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    obtain ⟨h1, h2⟩ := (hgg _ _ _ _).1 h
    obtain ⟨n, rfl⟩ := Δ.periodic.fiber t s h1
    rw [hper] at h2
    simp only [twoCot] at h2
    linarith [hr t]
  -- the components
  obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hcirc 1).2 (hcirc (-1)).2 hdisj
  have hcomp : ∀ {P Q U V : Set (BiSusp L)}, Δ.suspStructure.photonPart = P ∪ Q → IsPreconnected P → IsOpen U → IsOpen V →
      P ⊆ U → Q ⊆ V → Disjoint U V → z₀ ∈ P → connectedComponentIn Δ.suspStructure.photonPart z₀ = P := by
    intro P Q U V hPQ hP hU hV hPU hQV hUV hz
    apply Subset.antisymm
    · have h1 : connectedComponentIn Δ.suspStructure.photonPart z₀ ⊆ U :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
          ((connectedComponentIn_subset _ _).trans (hPQ ▸ union_subset_union hPU hQV))
          ⟨z₀, mem_connectedComponentIn hz₀, hPU hz⟩
      intro x hx
      have := connectedComponentIn_subset _ _ hx
      rw [hPQ] at this
      exact this.resolve_right fun h => Set.disjoint_left.1 hUV (h1 hx) (hQV h)
    · exact hP.subset_connectedComponentIn hz (hPQ ▸ subset_union_left)
  have hz₀' := hz₀
  rw [hph] at hz₀'
  rcases hz₀' with hz | hz
  · rw [hcomp hph (isPreconnected_range (hgc 1)) hU hV h1U h2V hUV hz]; exact (hcirc 1).1
  · rw [hcomp (hph.trans (union_comm _ _)) (isPreconnected_range (hgc (-1))) hV hU h2V h1U hUV.symm hz]
    exact (hcirc (-1)).1

/-- **Instances with singular points**: for every `θ > 0`, the suspension of an elliptic circle of cone angle `θ` (its two
apices are the singular points, outside `closure T` for every `T`). For every de Sitter region `T` (there is one) and both signs `b`, all the hypotheses of `full_turn` hold for some `z₀`, and its conclusion. -/
theorem instance_elliptic {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.coneAngle = θ ∧
      CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
      Δ.suspStructure.dsRegions.Nonempty ∧ ∀ T ∈ Δ.suspStructure.dsRegions, closure T ∩ Δ.suspStructure.sing = ∅ ∧
        (¬ ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ ∀ b, ∃ z₀ ∈ frontier T,
          z₀ ∈ Δ.suspStructure.regPiece (bdPiece b) ∧ IsCircle (connectedComponentIn Δ.suspStructure.photonPart z₀) ∧
          (∃ E D, IsDev Δ.suspStructure (connectedComponentIn Δ.suspStructure.photonPart z₀) E D) ∧
          (∀ E D, IsDev Δ.suspStructure (connectedComponentIn Δ.suspStructure.photonPart z₀) E D → Function.Surjective D) ∧
          ¬ CircleOfDegreeZero Δ.suspStructure (connectedComponentIn Δ.suspStructure.photonPart z₀) := by
  obtain ⟨L, _, C, Δ, hpt, hang, hA, hcpt, hsing, hne, h⟩ := leaf_ends_elliptic hθ
  haveI := hA.1.t2Space
  haveI := hcpt
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hpt
  -- the singular points are not photons
  have hns : ∀ x ∈ Δ.suspStructure.photonPart, x ∉ Δ.suspStructure.sing := fun x hx hs => by
    haveI := C.nonempty
    have hb : ∀ q : HS 2, Causal.Flat.minkQ (q : 𝕄) < 0 → q ∉ HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus := fun q hq h =>
      hq.ne ((HS.minkQ_eq_zero_iff_mem_bd q).2 h)
    have h1 := (SingularHSStructure.mem_photonPart_iff_of_mem_sing hs).1 hx
    rw [hsing] at hs
    rcases hs with rfl | rfl
    · exact hb _ hp (h1 L inferInstance C Δ.isApexLink_north)
    · refine hb _ ?_ (h1 L inferInstance C.antipode Δ.isApexLink_south)
      show Causal.Flat.minkQ ((-C.pt : HS 2) : 𝕄) < 0
      rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
  refine ⟨L, inferInstance, C, Δ, hang, hcpt, hA, hsing, hne, fun T hT => ?_⟩
  obtain ⟨h1, h2, -, h3⟩ := h T hT
  refine ⟨h1, h2, fun b => ?_⟩
  obtain ⟨p, hpT⟩ := (SingularHSStructure.isConnected_of_mem_dsRegions hT).nonempty
  obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := h3 1 (one_pow 2) p hpT
  obtain ⟨z₀, hz₀, hz₀b⟩ : ∃ z₀ ∈ frontier T, z₀ ∈ Δ.suspStructure.regPiece (bdPiece b) := by
    cases b
    · exact ⟨z', hz'.1, hz'.2⟩
    · exact ⟨z, hz.1, hz.2⟩
  have hcirc := isCircle_component Δ hp (mem_photonPart_of_regPiece hz₀b) hns
  exact ⟨z₀, hz₀, hz₀b, hcirc, (full_turn hA hT h1 h2 hz₀ hz₀b hcirc).2⟩

end Elliptic

end Instances

end GX.AnnulusFullTurn
