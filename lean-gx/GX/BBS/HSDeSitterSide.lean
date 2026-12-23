import GX.BBS.HSAnnulusFullTurn

/-!
# The `ℝP¹`-structure of a circle of photons from the de Sitter side, light-like points allowed

Research target `T-bbs-ds-side-structure` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 5), a step towards
`bbsprop:hyphyp` for circles through a light-like point (`papers/bbs/legacy/labeled/colI_v1.tex` l.1907–1923). No label is marked:
the passage has none. 0 `sorry`, standard axioms only.

> An adequate selection of this annulus ensures that the leaf space of each of these foliations
> is homeomorphic to the circle - actually, there is a natural identification
> between this leaf space and $C$: the map associating to a leaf its extremity.
> These foliations are transversely projective: hence they induce a $\R\PP^1$-structure
> on $C$. (l.1910–1914)
>
> This structure is the same for both foliations, we call it \textit{$\R\PP^1$-structure on $C$ from the de Sitter side.} (l.1916)
>
> If $C$ contains no light-like singularity, the $\R\PP^1$-structures from the hyperbolic and de Sitter sides coincide. (l.1923)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `b` a sign (`true` future), `η = ±1` the foliation, `ℝP̃¹ = ℝ`, `signed A b` the structure `A`
if `b = true` and the antipodal one if `b = false`: the future half-leaves of `signed A b` are the half-leaves of sign `b` of `A` (`endsAt_iff_signed`).

* `Hyps A T Z b`, the hypotheses: `Σ` a compact singular HS-surface, no photon of degree `≥ 4`, `T ∈ A.dsRegions` that contains no closed causal curve,
  every point of `T ∩ 𝒮` BTZ-like, `Z` a component of the non-isolated photons, a circle, with a point of sign `b` in `closure T`.
* `IsSidePair A T Z b E D`, **a de Sitter-side pair**: `E : ℝ → Z` a periodic covering, `D : ℝ → ℝ` continuous, and for both `η`, for every `a` and every regular
  `p ∈ T` whose `η`-half-leaf of sign `b` ends at `E a`, every chart at `p` reads the ends of the `η`-leaves near `p` by one `G ∈ SO₀(1,2)` applied to `D`
  (`GX.AnnulusFullTurn.Reads`).
* **(1)** `exists_isSidePair`: such a pair exists, one `D` for both foliations. `isSidePair_iff_one`: a pair that reads one foliation reads the other.
  `IsSidePair.reads_both`: near `E a` the same `G` serves both.
* **(2)** `IsSidePair.exists_eq`: two pairs satisfy `E₂ = E₁ ∘ ψ`, `D₂ = g ∘ D₁ ∘ ψ`, `ψ : ℝ → ℝ` continuous, `g ∈ G̃`. `IsSidePair.surjective_iff`: « `D` is onto »
  does not depend on the pair; it is « not of degree `0` » for the structure below (`IsSidePair.isDegreeZero_iff`).
* **(3)** `isDev_iff_isSidePair`, `isSidePair_iff_isDev`: if `Z` has no singular point, the de Sitter-side pairs are exactly the developing pairs
  `GX.AnnulusFullTurn.IsDev A Z`.
* **The structure.** `leafCharts A T Z η`: the charts `Z ⇀ ℝP¹` that label the `η`-leaves by their ends, up to `SO₀(1,2)`. `sideChartedSpace`,
  `side_hasGroupoid`: they are the atlas of an `ℝP¹`-structure on `Z`; `side_atlas_eq`: the atlas is the same for `η = 1` and `η = −1` (l.1916).
  `isSidePair_iff_isDevPair`: the de Sitter-side pairs are its developing pairs.
* **The light-like points.** `IsSideDev A V dev`: `dev : M → HS²`, continuous on the regular points of `dS²(Σ)` and the photons of `∂ℍ²₊(Σ)` in `V`, which it sends to `∂ℍ²₊`, equal to a chart up to `SO₀(1,2)`
  near every regular de Sitter point of `V`. `exists_isSideDev_apex`: it exists near every apex over `∂ℍ²₊` of degree `≥ 1`, isolated in `𝒮`: the cone is slit along a direction that enters
  `ℍ²₊`, so that near the apex the slit avoids `dS²(Σ)` and the other photons. `IsSideDev.end_eq`: a half-leaf in `V` that ends at the photon `z`, singular or not, has
  the label `dev z`, for both `η`. This is where the two foliations give the same label. The hypothesis on the degrees
  enters only through the sides of `Z` and the product `T ∖ 𝒮 ≃ₜ Z × ℝ` (`GX.RegionAnnulus.regionOver_of_adjacent`). Mess's Proposition 17 (l.1917–1921) is not used.
* **Instances** of all the hypotheses, both `b`. `instance_hs2`: `HS²`, with (3). `instance_btz`: the suspension of every BTZ-like circle, where `T` has a singular
  point. `instance_singular_photon`: circles of type `.lightlike b c 2`, both `c`, and `.trivialHolonomy 2`, the light-like apex being on `Z`. There `Z ≃ₜ Circle`
  is proved (`isCircle_component_north`: the component through the apex of the suspension of any circle over `∂ℍ²±` of degree `2`), without
  `CompactOneManifoldInput`.

## Hypothesis checklist

| roadmap (T-bbs-ds-side-structure) / BBS | here |
|---|---|
| « `A` a singular HS-surface on a compact `M` » | ✓ carried |
| « no photon of degree `≥ 4` » | ✓ carried; for all the photons of `Σ`, as in `regionOver_of_adjacent` |
| « `T ∈ A.dsRegions` with no closed causal curve contained in `T` » | ✓ carried |
| « every point of `T ∩ A.sing` BTZ-like » | ✓ carried; **not in the paper** |
| « `Z ∈ nonisolatedComponents A.photonPart` homeomorphic to Circle, with a point of sign `b` in `closure T` » | ✓ carried |
| « if `Z` has no singular point » in (3) | ✓ carried; the paper says « no light-like singularity » (l.1923). A point of `Z` of trivial holonomy declared singular is excluded too: `IsDev A Z` is for a `Z` of regular points |
| closed annulus with all its singularities on `C` (l.1898), « reducing `A` if necessary » | ⚠ the region `T` itself, which may have a BTZ-like point |
| connected, positive (l.1862) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) A definition.** The text gives the structure by the leaf space; `leafCharts` and `IsSidePair` are the reading of it taken here. A leaf is identified with
  its end `z ∈ Z`; that this is a homeomorphism from the leaf space is not stated separately (`GX.RegionAnnulus`, SCOPE (b)).
* **(b) The hyperbolic side.** Nothing is said here on it at a light-like point, nor on the difference of the two structures there (l.1923–1926); see `GX.LightlikeSides.TwoSides.pointCompare`. In (3) the structure given by the
  charts of `A` along `Z` is the hub's reading of the one « from the hyperbolic side » (`GX.BBS.PhotonCircles`, SCOPE (c)). (3) compares the developing pairs;
  the equality of the two atlases is not stated.
* **(c) Orientation.** `E` and `D` are not oriented: `ψ` in (2) may reverse the orientation; `g ∈ G̃` preserves it. That `ψ` is a homeomorphism, and that
  conversely `(E ∘ ψ, g ∘ D ∘ ψ)` is a pair, are not stated.
* **(d) One `G`.** In `IsSidePair` the element `G` may depend on `η`; that one serves both is stated near the points of `Z` only (`IsSidePair.reads_both`), not along a leaf;
  at every point of `T`, if `T` has no singular point and `frontier T` no isolated photon, it is `GX.DeSitterSideFullTurn.exists_one_element`.
  For one `η` it is unique (`IsSidePair.reads_unique`), and no `a` is without a leaf (`IsSidePair.exists_leaf`).
  For `b = false` the charts are those of the antipodal structure, `−e` for `e ∈ A.atlas`.
* **(e)** Whether `D` is onto is not studied here. It is if `T` has no singular point and `frontier T` no isolated photon (`GX.DeSitterSideFullTurn.full_turn`).
* **(f)** Positivity is not used, so neither convention (OQ-179) matters.
* **(g) The hypotheses on `Σ` and `T`** (compact, no closed causal curve in `T`, BTZ-like points) serve only the product `T ∖ 𝒮 ≃ₜ Z × ℝ`. Without them, for a singular HS-surface no photon of which has degree `≥ 4`, `Z` a component of the non-isolated photons, homeomorphic to
  the circle, and `T`, `H` its two sides (`GX.SideLocal.Hyps`): (1) is `GX.SideLocal.Hyps.exists_isSidePair` and `isSidePair_iff_one`; (2) is `exists_eq`, with `ψ` a homeomorphism, and its converse `comp`; if `Z` has no singular point the pairs are the hyperbolic-side pairs,
  `isSidePair_iff_isHypSidePair`. The atlas `sideChartedSpace` and (3) in the form `IsDev` are here for `Hyps` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSAnnulusFullTurn` (and through it on
`GX.BBS.HSRegionAnnulus`, `GX.BBS.HSLeafSinkLight`, `GX.BBS.HSPhotonApexArcs`, `GX.BBS.RP1Circles`); lean-causal only through it (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSinkLight GX.RegionAnnulus
open GX.AnnulusFullTurn (Reads signed IsDev regSet regSetHomeo)
open scoped MatrixGroups

namespace GX.DeSitterSide

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A map to `HS²` that reads the de Sitter side of a photon -/

section Local

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {η : ℝ} {V W : Set M} {dev : M → HS 2}

/-- **A development of the de Sitter side on `V`**: `dev` is continuous on the regular de Sitter points and the photons of
`∂ℍ²₊(Σ)` in `V`, regular or singular; near every regular de Sitter point of `V` some chart of `A` is `g • dev`, `g ∈ SO₀(1,2)`; and
the photons are sent to `∂ℍ²₊`. Nothing is asked at the points of `ℍ²(Σ)`. -/
structure IsSideDev (A : SingularHSStructure M) (V : Set M) (dev : M → HS 2) : Prop where
  cont : ContinuousOn dev (V ∩ (A.regDeSitter ∪ PhotonSides.bdPart A true))
  reads : ∀ w ∈ V, w ∈ A.regDeSitter → ∃ e ∈ A.atlas, w ∈ e.source ∧
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 w, e w' = g • dev w'
  photon : ∀ w ∈ V, w ∈ PhotonSides.bdPart A true → dev w ∈ HS.piece 2 .bdPlus

theorem IsSideDev.reads_chart (h : IsSideDev A V dev) {w : M} (hw : w ∈ V) (hd : w ∈ A.regDeSitter)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hwe : w ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 w, e w' = g • dev w' := by
  obtain ⟨e₀, he₀, hwe₀, g₀, hg₀⟩ := h.reads w hw hd
  obtain ⟨k, hk⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₀ he₀ e he) hwe₀ hwe
  refine ⟨k * g₀, ?_⟩
  filter_upwards [hg₀, hk] with w' h1 h2
  rw [h2, h1, mul_smul]

theorem IsSideDev.mem_deSitter (h : IsSideDev A V dev) {w : M} (hw : w ∈ V) (hd : w ∈ A.regDeSitter) :
    dev w ∈ HS.piece 2 .deSitter := by
  obtain ⟨e, he, hwe, g, hg⟩ := h.reads w hw hd
  have := (A.mem_regDeSitter_iff.1 hd).2 e he hwe
  rw [hg.self_of_nhds] at this
  exact (HS.smul_mem_piece_iff g).1 this

/-- The label is constant along a half-leaf contained in `V`. -/
theorem IsSideDev.isoField_eq (h : IsSideDev A V dev) (hη : η ^ 2 = 1) {q w : M}
    (hV : {w | A.IsoFutLeafRel η q w} ⊆ V) (hw : A.IsoFutLeafRel η q w) :
    isoField η (dev w) = isoField η (dev q) := by
  have step : ∀ x y, A.IsoFutLeafRel η q x → A.IsoFutArc η x y → isoField η (dev y) = isoField η (dev x) := by
    intro x y hx hxy
    obtain ⟨e, he, hxe, hxd, L, hL, hseg, rfl⟩ := read_from_start hη hxy
    have hT : ∀ s ∈ Icc 0 L, isoCurve η (e x) s ∈ e.target := fun s hs => by
      rcases hL.eq_or_lt with h0 | h0
      · have h1 : s = 0 := le_antisymm (hs.2.trans h0.symm.le) hs.1
        have := hseg 0 ⟨le_rfl, zero_le_one⟩
        rwa [zero_mul, ← h1] at this
      · have := hseg (s / L) ⟨div_nonneg hs.1 hL, (div_le_one h0).2 hs.2⟩
        rwa [div_mul_cancel₀ _ h0.ne'] at this
    set c : ℝ → M := fun s => e.symm (isoCurve η (e x) s) with hc
    have hc0 : c 0 = x := by simp only [hc]; rw [isoCurve_zero, e.left_inv hxe]
    have hstd : A.IsoStdArc η e (e x) L := ⟨he, hxd, hL, hT⟩
    have hrel : ∀ s ∈ Icc 0 L, A.IsoFutLeafRel η x (c s) := fun s hs => by
      have := hstd.isoFutArc hη ⟨le_rfl, hL⟩ hs hs.1
      rw [show e.symm (isoCurve η (e x) 0) = x from hc0] at this
      exact Relation.TransGen.single this
    have hcc : ContinuousOn c (Icc 0 L) :=
      e.continuousOn_symm.comp (continuous_isoCurve hη hxd).continuousOn hT
    have key := (isPreconnected_Icc (a := (0 : ℝ)) (b := L)).induction₂'
      (fun s s' => isoField η (dev (c s)) = isoField η (dev (c s'))) (fun s hs => by
        have h1 := SingularHSStructure.isoFutLeafRel_trans hx (hrel s hs)
        have hsd := (SingularHSStructure.isoLeafRel_regDeSitter hη (hrel s hs).isoLeafRel).2
        have hse : c s ∈ e.source := e.map_target (hT s hs)
        obtain ⟨g, hg⟩ := h.reads_chart (hV h1) hsd he hse
        have hf : ∀ s' ∈ Icc 0 L, e (c s') = g • dev (c s') →
            isoField η (dev (c s')) = g⁻¹ • isoField η (e x) := fun s' hs' h2 => by
          have h3 : dev (c s') = g⁻¹ • isoCurve η (e x) s' := by
            rw [← e.right_inv (hT s' hs'), eq_inv_smul_iff]; exact h2.symm
          rw [h3, isoField_smul hη _ (isoCurve_mem_deSitter hη hxd _), AnnulusFullTurn.isoField_isoCurve hη hxd]
        filter_upwards [(hcc s hs).eventually hg, self_mem_nhdsWithin] with s' h2 hs'
        have h3 := hf s hs hg.self_of_nhds
        have h4 := hf s' hs' h2
        exact ⟨h3.trans h4.symm, h4.trans h3.symm⟩)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (right_mem_Icc.2 hL) (left_mem_Icc.2 hL)
    rw [hc0] at key
    exact key
  induction hw with
  | single h1 =>
    exact step _ _ (SingularHSStructure.isoFutLeafRel_refl
      (SingularHSStructure.isoLeafRel_regDeSitter hη (show A.IsoFutLeafRel η q _ from Relation.TransGen.single h1).isoLeafRel).1) h1
  | tail h1 h2 ih => exact (step _ _ h1 h2).trans ih

/-- The label tends to the photon. -/
theorem tendsto_isoField (hη : η ^ 2 = 1) {ι : Type*} {l : Filter ι} {f : ι → HS 2} {m : HS 2}
    (hf : ∀ i, f i ∈ HS.piece 2 .deSitter) (hm : m ∈ HS.piece 2 .bdPlus) (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun i => isoField η (f i)) l (𝓝 m) := by
  have hη' := neg_sq_eq_one hη
  have hmc : m ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inl hm))
  have hc : Continuous fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2) :=
    continuous_subtype_val.comp (continuous_iota hη')
  have h1 := (hc.tendsto ⟨m, hmc⟩).comp
    (tendsto_subtype_rng.2 h : Tendsto (fun i => (⟨f i, mem_closedDS_of_mem_deSitter (hf i)⟩ : HS.closedDS)) l (𝓝 ⟨m, hmc⟩))
  rw [iota_of_mem_bdPlus hη' (σ := ⟨m, hmc⟩) hm] at h1
  refine h1.congr fun i => ?_
  exact (coe_isoField_eq_iota hη ⟨f i, mem_closedDS_of_mem_deSitter (hf i)⟩).symm

/-- **The developed photon is the label of the leaf**: if the future `η`-half-leaf of `q` stays in `V` and ends at the photon
`z ∈ V`, regular or singular, then `dev z` is the end in `dS²` of the `η`-leaf of `dev q`. For both `η`, with the same `dev`. -/
theorem IsSideDev.end_eq (h : IsSideDev A V dev) (hη : η ^ 2 = 1) {q z : M}
    (hV : {w | A.IsoFutLeafRel η q w} ⊆ V) (hz : z ∈ V) (hzb : z ∈ PhotonSides.bdPart A true)
    (hE : FutureEnd A η q z) : isoField η (dev q) = dev z := by
  obtain ⟨c, hc, h0, hle, him, hlim⟩ := id hE
  have hrel : ∀ r : ℝ, A.IsoFutLeafRel η q (c (max r 0)) := fun r => by
    have : c (max r 0) ∈ c '' Ici 0 := mem_image_of_mem _ (le_max_right r 0)
    rwa [him] at this
  have hreg : ∀ r : ℝ, c (max r 0) ∈ A.regDeSitter := fun r =>
    (SingularHSStructure.isoLeafRel_regDeSitter hη (hrel r).isoLeafRel).2
  have hlim' : Tendsto (fun r : ℝ => c (max r 0)) atTop (𝓝 z) :=
    hlim.comp (tendsto_atTop_mono (fun r => le_max_left r 0) tendsto_id)
  have h1 : Tendsto (fun r : ℝ => dev (c (max r 0))) atTop (𝓝 (dev z)) :=
    (h.cont z ⟨hz, Or.inr hzb⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim', Eventually.of_forall fun r => ⟨hV (hrel r), Or.inl (hreg r)⟩⟩)
  have h2 := tendsto_isoField hη (fun r => h.mem_deSitter (hV (hrel r)) (hreg r)) (h.photon z hz hzb) h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun r => ?_) h2
  exact (h.isoField_eq hη hV (hrel r)).symm

/-- Near a regular photon of `∂ℍ²₊(Σ)`, every chart is such a map. -/
theorem isSideDev_chart {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) : IsSideDev A e.source e where
  cont := e.continuousOn.mono inter_subset_left
  reads w hw _ := ⟨e, he, hw, 1, Eventually.of_forall fun w' => (one_smul _ _).symm⟩
  photon w hw hb := by
    have hns : w ∉ A.sing := by
      have : w ∈ support A.atlas := mem_support.2 ⟨e, he, hw⟩
      rwa [A.support_eq] at this
    exact (A.mem_regPiece_iff.1 (hb.resolve_right fun h => hns (A.singPiece_subset_sing _ h))).2 e he hw

/-- A direction that enters `ℍ²±` at a light-like `p`, for a developing map onto the link. -/
theorem exists_photonB_neg {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hk : 1 ≤ C.linkType.degree) : ∃ c, Δ.photonB c < 0 := by
  obtain ⟨θ, H, hH⟩ := exists_devHomeo Δ hk
  have hF1 : nullPairingCover θ (0 + 1) = -nullPairingCover θ 0 := by
    rw [nullPairingCover_add θ 0 1, mul_one, Real.cos_pi, Real.sin_pi]; ring
  have hF2 : nullPairingCover θ (0 + 1 / 2 + 1) = -nullPairingCover θ (0 + 1 / 2) := by
    rw [nullPairingCover_add θ _ 1, mul_one, Real.cos_pi, Real.sin_pi]; ring
  obtain ⟨x, hx⟩ : ∃ x, nullPairingCover θ x < 0 := by
    rcases lt_trichotomy (nullPairingCover θ 0) 0 with h | h | h
    · exact ⟨_, h⟩
    · rcases (nullPairingCover_ne_zero hp θ h).lt_or_gt with h' | h'
      · exact ⟨_, h'⟩
      · exact ⟨_, by rw [hF2]; linarith⟩
    · exact ⟨_, by rw [hF1]; linarith⟩
  obtain ⟨κ, hκ, h⟩ := Δ.photonB_eq_mul hp (D := H) hH (H.symm x)
  refine ⟨H.symm x, ?_⟩
  rw [h, H.apply_symm_apply]
  exact mul_neg_of_pos_of_neg hκ hx

/-- `(s, t) ↦ [E s, t]` sends neighbourhoods to neighbourhoods, off the poles. -/
theorem image_conePt_mem_nhds {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {s₀ t₀ : ℝ}
    (h0 : 0 < t₀) (hπ : t₀ < Real.pi) {P : Set (ℝ × ℝ)} (hP : P ∈ 𝓝 (s₀, t₀)) :
    (fun q : ℝ × ℝ => conePt Δ q.1 q.2) '' (P ∩ {q | q.2 ∈ Ioo 0 Real.pi}) ∈ 𝓝 (conePt Δ s₀ t₀) := by
  set F : ℝ × Ioo (0 : ℝ) Real.pi → BiSusp L := HyphypNonPositive.regMap ∘ Prod.map Δ.E id with hF
  have hFo : IsOpenMap F := HyphypNonPositive.isOpenEmbedding_regMap.isOpenMap.comp
    (Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id)
  have hFv : ∀ q, F q = conePt Δ q.1 q.2 := fun q => by
    show BiSusp.mk _ _ = BiSusp.mk _ _
    congr 1
    exact Subtype.ext (coe_proj q.2.2.1 q.2.2.2).symm
  have h1 : (fun q : ℝ × Ioo (0 : ℝ) Real.pi => (q.1, (q.2 : ℝ))) ⁻¹' P ∈ 𝓝 (s₀, (⟨t₀, h0, hπ⟩ : Ioo (0 : ℝ) Real.pi)) :=
    (show Continuous fun q : ℝ × Ioo (0 : ℝ) Real.pi => (q.1, (q.2 : ℝ)) by fun_prop).continuousAt.preimage_mem_nhds hP
  have h2 := hFo.image_mem_nhds h1
  rw [hFv] at h2
  refine mem_of_superset h2 ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(q.1, q.2), ⟨hq, q.2.2⟩, (hFv q).symm⟩

/-- **Near a light-like apex of degree `≥ 1`.** `C` a link of `x` at `p̄`, `p = C.pt ∈ ∂ℍ²₊`, `x` isolated in `𝒮`. The cone of `x` is slit along a
direction `c` that enters `ℍ²₊`; on the slit cone `[E s, t] ↦ [cos t p + sin t w(s)]`, `c < s < c + 1`, is well defined, and near `x` the slit
meets neither `dS²(Σ)` nor the photons other than `x`. -/
theorem exists_isSideDev_apex {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (h : A.IsApexLink x C)
    (hsd : ∃ W ∈ 𝓝 x, W ∩ A.sing ⊆ {x}) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hk : 1 ≤ C.linkType.degree) :
    ∃ V ∈ 𝓝 x, ∃ dev, IsSideDev A V dev := by
  classical
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨W, hW, hWs⟩ := hsd
  obtain ⟨c, hc⟩ := exists_photonB_neg Δ hq hk
  -- the slit is in `ℍ²` near the apex
  obtain ⟨δc, hδc, hslit⟩ : ∃ δc > 0, ∀ t, 0 < t → t < δc → arcPt C.pt (Δ.vlift c) t ∉ HS.closedDS := by
    have h1 : Continuous fun t : ℝ => 2 * Real.cos t * Δ.photonB c + Real.sin t * Δ.photonQ c := by fun_prop
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, 2 * Real.cos t * Δ.photonB c + Real.sin t * Δ.photonQ c < 0 :=
      h1.continuousAt.eventually (gt_mem_nhds (by simp; linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun t ht0 ht hcl => ?_⟩
    have h3 := hball (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht.trans_le (min_le_left _ _))
    have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (ht.trans_le (min_le_right _ _))
    have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne c) t
    have h4 : Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift c) t : HS 2) : 𝕄) < 0 := by
      rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul, minkQ_arcVec_of_null hq]
      exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2) (mul_neg_of_pos_of_neg hs h3)
    rcases HS.mem_closedDS_iff.1 hcl with h | h
    · exact absurd (minkQ_pos_of_mem_deSitter h) (by linarith)
    · have := (HS.minkQ_eq_zero_iff_mem_bd _).2 h
      linarith
  obtain ⟨δ₁, hδ₁, hδ₁π, -, htgt, hrep⟩ := exists_rep hx hφ h0 (univ_mem (f := 𝓝 x)) (univ_mem (f := 𝓝 C.pt))
  set S : Set M := A.regDeSitter ∪ PhotonSides.bdPart A true with hS
  set dev : M → HS 2 := fun w => if h : ∃ q : ℝ × ℝ, q.1 ∈ Ioo c (c + 1) ∧ q.2 ∈ Ioo 0 Real.pi ∧ φ w = conePt Δ q.1 q.2
    then arcPt C.pt (Δ.vlift h.choose.1) h.choose.2 else C.pt with hdev
  have hdevv : ∀ w s t, s ∈ Ioo c (c + 1) → t ∈ Ioo 0 Real.pi → φ w = conePt Δ s t →
      dev w = arcPt C.pt (Δ.vlift s) t := by
    intro w s t hs ht hw
    have hex : ∃ q : ℝ × ℝ, q.1 ∈ Ioo c (c + 1) ∧ q.2 ∈ Ioo 0 Real.pi ∧ φ w = conePt Δ q.1 q.2 := ⟨(s, t), hs, ht, hw⟩
    simp only [hdev]
    rw [dif_pos hex]
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    replace h3 := hw.symm.trans h3
    obtain ⟨h4, h5⟩ := BiSusp.eq_of_mk_eq_mk_of_pos (by rw [coe_proj ht.1 ht.2]; exact ht.1)
      (by rw [coe_proj ht.1 ht.2]; exact ht.2) h3
    have h6 := congrArg Subtype.val h5
    rw [coe_proj ht.1 ht.2, coe_proj h2.1 h2.2] at h6
    obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h4
    have : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (abs_lt.2
      ⟨by linarith [h1.1, h1.2, hs.1, hs.2], by linarith [h1.1, h1.2, hs.1, hs.2]⟩)
    rw [this, Int.cast_zero, add_zero] at hn
    rw [hn, ← h6]
  -- the points near `x`
  set δ := min δ₁ δc with hδ
  have hopen : {w | BiSusp.ht (φ w) < δ} ∈ 𝓝 x :=
    (φ.continuousAt hx).preimage_mem_nhds ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by
      show BiSusp.ht (φ x) < _; rw [h0]; exact lt_min hδ₁ hδc))
  set V : Set M := {w | (w ∉ A.sing → ∃ s ∈ Icc (0 : ℝ) 1, ∃ t, 0 < t ∧ t < δ₁ ∧ φ.symm (conePt Δ s t) = w) ∧
    BiSusp.ht (φ w) < δ ∧ w ∈ φ.source ∧ w ∈ W} with hV
  have hVx : V ∈ 𝓝 x := by
    filter_upwards [hrep, hopen, φ.open_source.mem_nhds hx, hW] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hns : ∀ w ∈ V, w ≠ x → w ∉ A.sing := fun w hw hne hs => hne (hWs ⟨hw.2.2.2, hs⟩)
  have hcone : ∀ w ∈ V, w ∈ S → w ≠ x → ∃ s ∈ Ioo c (c + 1), ∃ t, 0 < t ∧ t < δ₁ ∧ w = φ.symm (conePt Δ s t) := by
    intro w hw hwS hne
    have hsg := hns w hw hne
    obtain ⟨s', -, t, ht0, ht1, he⟩ := hw.1 hsg
    obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem c s'
    have hcp : conePt Δ (s' + n) t = conePt Δ s' t := by rw [conePt, conePt, Δ.periodic.add_int]
    rw [← hcp] at he
    refine ⟨s' + n, ⟨hn.1.lt_of_ne ?_, hn.2⟩, t, ht0, ht1, he.symm⟩
    intro hcs
    rw [← hcs] at he
    have htg := (htgt c t ht0 ht1).1
    have hht := hw.2.1
    rw [← he, φ.right_inv htg, ht_conePt Δ c ht0 (ht1.trans_le hδ₁π)] at hht
    refine hslit t ht0 (hht.trans_le (min_le_right _ _)) ?_
    have key : ∀ P, w ∈ A.regPiece P → arcPt C.pt (Δ.vlift c) t ∈ HS.piece 2 P := fun P h =>
      (mem_regPiece_conePt (P := P) hφ ht0 (ht1.trans_le hδ₁π) htg).1 (by rw [he]; exact h)
    rcases hwS with h | h
    · exact HS.mem_closedDS_iff.2 (Or.inl (key .deSitter h))
    · exact HS.mem_closedDS_iff.2 (Or.inr (Or.inl (key .bdPlus (h.resolve_right fun h => hsg (A.singPiece_subset_sing _ h)))))
  -- the reading at a point of the slit cone
  have hread : ∀ s ∈ Ioo c (c + 1), ∀ t, 0 < t → t < δ₁ → ∃ e ∈ A.atlas, φ.symm (conePt Δ s t) ∈ e.source ∧
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 (φ.symm (conePt Δ s t)), e w' = g • dev w' := by
    intro s hs t ht0 ht1
    have htπ := ht1.trans_le hδ₁π
    have htg := (htgt s t ht0 ht1).1
    set w := φ.symm (conePt Δ s t) with hw
    have hws : w ∈ φ.source := φ.map_target htg
    have hφw : φ w = conePt Δ s t := φ.right_inv htg
    have hnp := conePt_notMem_poles Δ s ht0 htπ
    have hwn : w ∉ A.sing := fun h => hnp (by have := (hφ.1 _ hws).2 h; rwa [hφw] at this)
    obtain ⟨e, he, hwe⟩ := A.exists_chart hwn
    obtain ⟨e', he', hwe'⟩ := Δ.suspStructure.exists_chart hnp
    obtain ⟨g, hg⟩ := hφ.2 _ hws hwn e he hwe e' he' (by rw [hφw]; exact hwe')
    obtain ⟨g', hg'⟩ := Δ.eventually_chart_lift' (X := ℝ × ℝ) he' (ŝ := Prod.fst) continuous_fst
      (τ := fun q => projIcc 0 Real.pi Real.pi_pos.le q.2) (x₀ := (s, t))
      (by rw [coe_proj ht0 htπ]; exact ht0) (by rw [coe_proj ht0 htπ]; exact htπ) hwe'
    have hP : {q : ℝ × ℝ | q.1 ∈ Ioo c (c + 1)} ∈ 𝓝 (s, t) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs.1 hs.2)
    have h1 := (φ.continuousAt hws).preimage_mem_nhds
      (by rw [hφw]; exact image_conePt_mem_nhds Δ ht0 htπ (inter_mem hg' hP))
    refine ⟨e, he, hwe, g⁻¹ * (g' : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hg, h1] with w' h2 ⟨q, ⟨⟨h3, h4⟩, h5⟩, h6⟩
    have h6' : φ w' = conePt Δ q.1 q.2 := h6.symm
    rw [hdevv w' q.1 q.2 h4 h5 h6', mul_smul, eq_inv_smul_iff, ← h2, h6']
    have h3' := h3
    simp only [mem_setOf_eq] at h3'
    rw [coe_proj h5.1 h5.2] at h3'
    exact h3'
  have hxp : dev x = C.pt := by
    simp only [hdev]
    rw [dif_neg]
    rintro ⟨q, -, h2, h3⟩
    have := congrArg BiSusp.ht h3
    rw [h0, ht_conePt Δ _ h2.1 h2.2] at this
    exact h2.1.ne this
  refine ⟨V, hVx, dev, ⟨?_, ?_, ?_⟩⟩
  · rintro w ⟨hw, hwS⟩
    by_cases hwx : w = x
    · rw [hwx, ContinuousWithinAt, hxp]
      intro N hN
      obtain ⟨δ', hδ', hδN⟩ := exists_height_of_nhds Δ c (c + 1) hN
      have h1 : {w | BiSusp.ht (φ w) < δ'} ∈ 𝓝 x :=
        (φ.continuousAt hx).preimage_mem_nhds ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by
          show BiSusp.ht (φ x) < _; rw [h0]; exact hδ'))
      show ∀ᶠ w' in 𝓝[_] x, dev w' ∈ N
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w' h2 h3
      by_cases hwx' : w' = x
      · rw [hwx', hxp]; exact mem_of_mem_nhds hN
      · obtain ⟨s, hs, t, ht0, ht1, he⟩ := hcone w' h3.1 h3.2 hwx'
        have hφw : φ w' = conePt Δ s t := by rw [he]; exact φ.right_inv (htgt s t ht0 ht1).1
        have htπ := ht1.trans_le hδ₁π
        rw [hdevv w' s t hs ⟨ht0, htπ⟩ hφw]
        refine hδN s (Ioo_subset_Icc_self hs) t ht0 ?_
        have h2' : BiSusp.ht (φ w') < δ' := h2
        rwa [hφw, ht_conePt Δ s ht0 htπ] at h2'
    · obtain ⟨s, hs, t, ht0, ht1, rfl⟩ := hcone w hw hwS hwx
      obtain ⟨e, he, hwe, g, hg⟩ := hread s hs t ht0 ht1
      refine ContinuousAt.continuousWithinAt ?_
      refine (((continuous_const_smul g⁻¹).continuousAt.comp (e.continuousAt hwe)).congr ?_)
      filter_upwards [hg] with w' h1
      show g⁻¹ • e w' = _
      rw [h1, inv_smul_smul]
  · intro w hw hwd
    have hwx : w ≠ x := by
      rintro rfl
      have hxs : w ∈ A.sing := (hφ.1 w hx).1 (by rw [BiSusp.eq_north_of_ht h0]; exact Or.inl rfl)
      exact (A.mem_regDeSitter_iff.1 hwd).1 hxs
    obtain ⟨s, hs, t, ht0, ht1, rfl⟩ := hcone w hw (Or.inl hwd) hwx
    exact hread s hs t ht0 ht1
  · intro w hw hwb
    by_cases hwx : w = x
    · rw [hwx, hxp]; exact hp
    · have hsg := hns w hw hwx
      obtain ⟨s, hs, t, ht0, ht1, rfl⟩ := hcone w hw (Or.inr hwb) hwx
      obtain ⟨e, he, hwe, g, hg⟩ := hread s hs t ht0 ht1
      have := (A.mem_regPiece_iff.1 (hwb.resolve_right fun h => hsg (A.singPiece_subset_sing _ h))).2 e he hwe
      rw [hg.self_of_nhds] at this
      exact (HS.smul_mem_piece_iff g).1 this

end Local

/-! ## 2. The labels of the leaves on the circle -/

section Side

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {η : ℝ}

/-- **The data on the side of `T`**, future form: `T ∖ 𝒮 ≃ₜ Z × ℝ` for both foliations by the future ends, the points of `Z` are
photons of `∂ℍ²₊(Σ)`, regular or singular, with the sink property, and near each of them there is a development of the de Sitter side. -/
structure Side (A : SingularHSStructure M) (T Z : Set M) : Prop where
  sat : ∀ η : ℝ, η ^ 2 = 1 → ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T
  prod : ∀ η : ℝ, η ^ 2 = 1 → ∃ Ψ : ↥(T \ A.sing) ≃ₜ Z × ℝ, (∀ p : ↥(T \ A.sing), FutureEnd A η p (Ψ p).1) ∧
    ∀ p p' : ↥(T \ A.sing), A.IsoFutLeafRel η p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2
  photon : Z ⊆ PhotonSides.bdPart A true
  sink : ∀ η : ℝ, η ^ 2 = 1 → ∀ z ∈ Z, Sink A η z
  dev : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, ∃ dev, IsSideDev A V dev

/-- `G` reads `ℓ : Z → HS²` at `p`: for `q ∈ T` near `p` whose future `η`-half-leaf ends at `z ∈ Z`, the end of the `η`-leaf of `e q`
in `dS²` is `G • ℓ z`. -/
def ReadsLabel (A : SingularHSStructure M) (T : Set M) {Z : Set M} (ℓ : Z → HS 2) (η : ℝ)
    (e : OpenPartialHomeomorph M (HS 2)) (p : M) (G : Causal.Flat.lorentz 2) : Prop :=
  ∀ᶠ q in 𝓝 p, q ∈ T → ∀ z : Z, FutureEnd A η q z → isoField η (e q) = G • ℓ z

/-- **`ℓ` labels the `η`-leaves near `z`**: every chart at every point of every `η`-half-leaf of `T` that ends at `z` reads `ℓ`. -/
def Labels (A : SingularHSStructure M) (T : Set M) {Z : Set M} (η : ℝ) (ℓ : Z → HS 2) (z : Z) : Prop :=
  ∀ p ∈ T, FutureEnd A η p z → ∀ e ∈ A.atlas, p ∈ e.source → ∃ G, ReadsLabel A T ℓ η e p G

variable {ℓ ℓ' : Z → HS 2} {z : Z} {p q w x : M} {G : Causal.Flat.lorentz 2}

theorem futureEnd_unique [T2Space M] {z z' : M} (h : FutureEnd A η p z) (h' : FutureEnd A η p z') : z = z' :=
  (ConvergesTo.unique h h' SingularHSStructure.isoFutLeafRel_trans).symm

/-- **Back along a leaf.** -/
theorem exists_readsLabel_of_rel [T2Space M] (hη : η ^ 2 = 1) (hsat : ∀ p ∈ T, ∀ w, A.IsoFutLeafRel η p w → w ∈ T)
    (hpw : A.IsoFutLeafRel η p w) (h : ∀ e ∈ A.atlas, w ∈ e.source → ∃ G, ReadsLabel A T ℓ η e w G) :
    ∀ e ∈ A.atlas, p ∈ e.source → ∃ G, ReadsLabel A T ℓ η e p G := by
  have step : ∀ {x y}, A.IsoFutArc η x y → (∀ e ∈ A.atlas, y ∈ e.source → ∃ G, ReadsLabel A T ℓ η e y G) →
      ∀ e ∈ A.atlas, x ∈ e.source → ∃ G, ReadsLabel A T ℓ η e x G := by
    intro x y h ih e he hxe
    obtain ⟨e₀, he₀, hx₀, hd₀, L, hL, hseg, rfl⟩ := read_from_start hη h
    have hyt : isoCurve η (e₀ x) L ∈ e₀.target := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨G, hG⟩ := ih e₀ he₀ (e₀.map_target hyt)
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₀ he₀ e he) hx₀ hxe
    obtain ⟨hc, hev⟩ := flow_near hη he₀ hx₀ hd₀ (p := fun _ => L) continuousAt_const hseg
    have hcd : ContinuousAt (fun u => isoCurve η (e₀ u) L) x := by
      obtain ⟨d, hdc, hdx, hd⟩ := exists_reading hx₀ hd₀
      have h3 : ContinuousAt (fun q => isoCurve η (d q : HS 2) L) x :=
        ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve η (v.1 : HS 2) v.2)
          (f := fun q => (d q, L)) (continuous_isoCurve_uncurry hη).continuousAt
          (hdc.prodMk continuousAt_const)
      refine h3.congr ?_
      filter_upwards [hd] with q h4
      rw [h4.2]
    refine ⟨g * G, ?_⟩
    filter_upwards [hc.eventually hG, hev, hg, hcd.preimage_mem_nhds (e₀.open_target.mem_nhds hyt),
      (e₀.continuousAt hx₀).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hd₀)] with q h1 h2 h3 h4 h5 hT z hF
    have hr : A.IsoFutLeafRel η q (e₀.symm (isoCurve η (e₀ q) L)) := Relation.TransGen.single (h2.1 hL)
    have h6 := h1 (hsat _ hT _ hr) z (futureEnd_of_later hF hr)
    rw [e₀.right_inv h4, AnnulusFullTurn.isoField_isoCurve hη h5] at h6
    rw [h3, isoField_smul hη g h5, h6, mul_smul]
  induction hpw using Relation.TransGen.head_induction_on with
  | single h1 => exact step h1 h
  | head h1 _ ih => exact step h1 ih

/-- Near `z`, a development reads every leaf that ends in `Z`, with one element for both foliations. -/
theorem Side.dev_near [T2Space M] (h : Side A T Z) (hz : (z : M) ∈ Z) {V : Set M} (hV : V ∈ 𝓝 (z : M)) {dev : M → HS 2}
    (hd : IsSideDev A V dev) : ∃ W ∈ 𝓝 (z : M), W ⊆ V ∧ ∀ q ∈ W, q ∈ A.regDeSitter → ∀ η : ℝ, η ^ 2 = 1 →
      ∀ z' : Z, FutureEnd A η q z' → (z' : M) ∈ V ∧ isoField η (dev q) = dev z' := by
  have h1 := fun (η : ℝ) (hη : η ^ 2 = 1) => h.sink η hη z hz V hV
  refine ⟨_, inter_mem hV (inter_mem (h1 1 (one_pow 2)) (h1 (-1) neg_one_sq)), inter_subset_left, ?_⟩
  rintro q ⟨-, hq1, hq2⟩ hqd η hη z' hz'
  have h3 : ∃ z'' ∈ V, z'' ∉ A.regDeSitter ∧ FutureEnd A η q z'' ∧ {w | A.IsoFutLeafRel η q w} ⊆ V := by
    rcases eq_one_or_neg_one hη with rfl | rfl
    · exact hq1 hqd
    · exact hq2 hqd
  obtain ⟨z'', h4, -, h5, h6⟩ := h3
  obtain rfl := futureEnd_unique h5 hz'
  exact ⟨h4, hd.end_eq hη h6 h4 (h.photon z'.2) hz'⟩

/-- **A development labels the leaves of both foliations.** -/
theorem Side.labels_dev [T2Space M] (h : Side A T Z) {V : Set M} (hV : V ∈ 𝓝 (z : M)) {dev : M → HS 2}
    (hd : IsSideDev A V dev) (hη : η ^ 2 = 1) : Labels A T η (fun z' : Z => dev z') z := by
  intro p hp hE
  obtain ⟨W, hW, hWV, hWr⟩ := h.dev_near z.2 hV hd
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

/-- A point of `T` on a leaf that ends at `z`, and a transversal through it, parametrised by the ends. -/
theorem Side.exists_transversal [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hp : p ∈ T) (hE : FutureEnd A η p z) :
    ∃ σ : Z → M, Continuous σ ∧ σ z = p ∧ (∀ z', σ z' ∈ T) ∧ (∀ z' : Z, FutureEnd A η (σ z') z') := by
  obtain ⟨Ψ, h1, -⟩ := h.prod η hη
  have hps : p ∈ T \ A.sing := ⟨hp, (A.mem_regDeSitter_iff.1 (mem_of_futureEnd hη hE)).1⟩
  refine ⟨fun z' => Ψ.symm (z', (Ψ ⟨p, hps⟩).2), continuous_subtype_val.comp (Ψ.symm.continuous.comp (by fun_prop)), ?_,
    fun z' => (Ψ.symm _).2.1, fun z' => ?_⟩
  · have : z = (Ψ ⟨p, hps⟩).1 := Subtype.ext (futureEnd_unique hE (h1 ⟨p, hps⟩))
    simp only [this, Prod.mk.eta, Homeomorph.symm_apply_apply]
  · have := h1 (Ψ.symm (z', (Ψ ⟨p, hps⟩).2))
    rwa [Ψ.apply_symm_apply] at this

theorem Side.exists_leaf (h : Side A T Z) (hη : η ^ 2 = 1) (z : Z) : ∃ p ∈ T, FutureEnd A η p z := by
  obtain ⟨Ψ, h1, -⟩ := h.prod η hη
  refine ⟨Ψ.symm (z, 0), (Ψ.symm _).2.1, ?_⟩
  have := h1 (Ψ.symm (z, 0))
  rwa [Ψ.apply_symm_apply] at this

/-- **Two labels differ by an element of `SO₀(1,2)`.** One foliation is enough. -/
theorem Side.labels_unique [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hℓ : Labels A T η ℓ z)
    (hℓ' : Labels A T η ℓ' z) : ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z' in 𝓝 z, ℓ' z' = G • ℓ z' := by
  obtain ⟨p, hp, hE⟩ := h.exists_leaf hη z
  obtain ⟨e, he, hpe, -⟩ := mem_of_futureEnd hη hE
  obtain ⟨σ, hσ, hσz, hσT, hσE⟩ := h.exists_transversal hη hp hE
  obtain ⟨G, hG⟩ := hℓ p hp hE e he hpe
  obtain ⟨G', hG'⟩ := hℓ' p hp hE e he hpe
  refine ⟨G'⁻¹ * G, ?_⟩
  have h1 : Tendsto σ (𝓝 z) (𝓝 p) := by have := hσ.tendsto z; rwa [hσz] at this
  filter_upwards [h1.eventually hG, h1.eventually hG'] with z' h2 h3
  rw [mul_smul, eq_inv_smul_iff, ← h2 (hσT z') z' (hσE z'), ← h3 (hσT z') z' (hσE z')]

/-- The ends are continuous. -/
theorem Side.eventually_end [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hE : FutureEnd A η p z) {N : Set Z} (hN : N ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 p, ∀ z' : Z, FutureEnd A η q z' → z' ∈ N := by
  obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).1 hN
  filter_upwards [RegionAnnulus.eventually_end hη hE (h.sink η hη z z.2) hV] with q ⟨z₁, h1, _, h2⟩ z' hz'
  refine hVN (show (z' : M) ∈ V from ?_)
  rw [futureEnd_unique hz' h2]; exact h1

theorem Side.labels_of_eventually [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hℓ : Labels A T η ℓ z)
    (hG : ∀ᶠ z' in 𝓝 z, ℓ' z' = G • ℓ z') : Labels A T η ℓ' z := by
  intro p hp hE e he hpe
  obtain ⟨G₁, h1⟩ := hℓ p hp hE e he hpe
  refine ⟨G₁ * G⁻¹, ?_⟩
  filter_upwards [h1, h.eventually_end hη hE hG] with q h2 h3 hT z' hz'
  rw [h2 hT z' hz', show ℓ' z' = G • ℓ z' from h3 z' hz', mul_smul, inv_smul_smul]

/-- Two points near `p` with one label in the chart are on one leaf. -/
theorem exists_box (hη : η ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hpe : p ∈ e.source)
    (hpd : e p ∈ HS.piece 2 .deSitter) : ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, isoField η (e q) = isoField η (e q') →
      A.IsoFutLeafRel η q q' ∨ A.IsoFutLeafRel η q' q := by
  set χ := LineFoliation.DS.chart hη with hχ
  set σ₀ : HS.piece 2 .deSitter := ⟨e p, hpd⟩ with hσ₀
  have hN : {x | (χ.symm x : HS 2) ∈ e.target} ∈ 𝓝 (χ σ₀) := by
    refine (continuous_subtype_val.comp χ.symm.continuous).continuousAt.preimage_mem_nhds ?_
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact e.open_target.mem_nhds (e.map_source hpe)
  rw [show χ σ₀ = ((χ σ₀).1, (χ σ₀).2) from rfl, mem_nhds_prod_iff'] at hN
  obtain ⟨I, J₀, hI, hpI, hJ₀, hpJ₀, hIJ₀⟩ := hN
  obtain ⟨a, b, hab, habJ⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hJ₀.mem_nhds hpJ₀)
  have hbox : ∀ σ : HS.piece 2 .deSitter, χ σ ∈ I ×ˢ Ioo a b → (σ : HS 2) ∈ e.target := fun σ hσ => by
    have := hIJ₀ (show χ σ ∈ I ×ˢ J₀ from ⟨hσ.1, habJ hσ.2⟩)
    simpa only [mem_setOf_eq, Homeomorph.symm_apply_apply] using this
  have hO : (Subtype.val '' (χ ⁻¹' (I ×ˢ Ioo a b)) : Set (HS 2)) ∈ 𝓝 (e p) :=
    (HS.isOpen_deSitter.isOpenEmbedding_subtypeVal.isOpenMap _
      ((hI.prod isOpen_Ioo).preimage χ.continuous)).mem_nhds ⟨σ₀, ⟨hpI, hab⟩, rfl⟩
  refine ⟨_, inter_mem (e.open_source.mem_nhds hpe) ((e.continuousAt hpe).preimage_mem_nhds hO), ?_⟩
  rintro q ⟨hq, σ, hσ, hσq⟩ q' ⟨hq', σ', hσ', hσq'⟩ hl
  have h1 : LineFoliation.DS.leafEnd hη σ = LineFoliation.DS.leafEnd hη σ' := Subtype.ext (by
    rw [LineFoliation.DS.coe_leafEnd, LineFoliation.DS.coe_leafEnd, hσq, hσq']; exact hl)
  have key : ∀ {q q' : M} {σ σ' : HS.piece 2 .deSitter}, q ∈ e.source → q' ∈ e.source → (σ : HS 2) = e q →
      (σ' : HS 2) = e q' → χ σ ∈ I ×ˢ Ioo a b → χ σ' ∈ I ×ˢ Ioo a b →
      LineFoliation.DS.leafEnd hη σ = LineFoliation.DS.leafEnd hη σ' → (χ σ).2 ≤ (χ σ').2 → A.IsoFutLeafRel η q q' := by
    intro q q' σ σ' hq hq' h1 h2 h3 h4 h5 h6
    have := rel_of_box hη he ordConnected_Ioo hbox h3 h4 h5 h6
    rwa [h1, h2, e.left_inv hq, e.left_inv hq'] at this
  rcases le_total (χ σ).2 (χ σ').2 with h2 | h2
  · exact Or.inl (key hq hq' hσq hσq' hσ hσ' h1 h2)
  · exact Or.inr (key hq' hq hσq' hσq hσ' hσ h1.symm h2)

/-- **A label is injective near `z`.** -/
theorem Side.labels_injOn [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hℓ : Labels A T η ℓ z) :
    ∃ N ∈ 𝓝 z, InjOn ℓ N := by
  obtain ⟨p, hp, hE⟩ := h.exists_leaf hη z
  obtain ⟨e, he, hpe, hpd⟩ := mem_of_futureEnd hη hE
  obtain ⟨σ, hσ, hσz, hσT, hσE⟩ := h.exists_transversal hη hp hE
  obtain ⟨G, hG⟩ := hℓ p hp hE e he hpe
  obtain ⟨U, hU, hbox⟩ := exists_box hη he hpe hpd
  have h1 : Tendsto σ (𝓝 z) (𝓝 p) := by have := hσ.tendsto z; rwa [hσz] at this
  refine ⟨_, inter_mem (h1.eventually hG) (h1 hU), ?_⟩
  rintro z₁ ⟨h2, h3⟩ z₂ ⟨h2', h3'⟩ he
  have h4 : isoField η (e (σ z₁)) = isoField η (e (σ z₂)) := by
    rw [h2 (hσT z₁) z₁ (hσE z₁), h2' (hσT z₂) z₂ (hσE z₂), he]
  rcases hbox _ h3 _ h3' h4 with h5 | h5
  · exact Subtype.ext (futureEnd_unique (futureEnd_of_later (hσE z₁) h5) (hσE z₂))
  · exact Subtype.ext (futureEnd_unique (hσE z₁) (futureEnd_of_later (hσE z₂) h5))

end Side

/-! ## 3. The `ℝP¹`-structure, and the pairs -/

section Structure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {η η' : ℝ}

/-- **The `ℝP¹`-charts of `Z` given by the `η`-foliation of `T`** (l.1913–1914: the foliation is transversely projective, and a leaf is
identified with its end): the charts `c` of `Z` with values in `ℝP¹ ≅ ∂ℍ²₊` such that, at every point of every half-leaf that ends in the domain
of `c`, every chart of `A` reads the end in `dS²` of the leaves nearby as `G • c`, `G ∈ SO₀(1,2)`. -/
def leafCharts (A : SingularHSStructure M) (T Z : Set M) (η : ℝ) : Set (OpenPartialHomeomorph Z RP1) :=
  {c | ∀ z ∈ c.source, Labels A T η (fun z' => (rp1ToBdPlus (c z') : HS 2)) z}

/-- **The structure is the same for both foliations** (l.1916). -/
theorem Side.leafCharts_eq [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hη' : η' ^ 2 = 1) :
    leafCharts A T Z η = leafCharts A T Z η' := by
  have key : ∀ {η η' : ℝ}, η ^ 2 = 1 → η' ^ 2 = 1 → leafCharts A T Z η ⊆ leafCharts A T Z η' := by
    intro η η' hη hη' c hc z hz
    obtain ⟨V, hV, dev, hd⟩ := h.dev z z.2
    obtain ⟨G, hG⟩ := h.labels_unique hη (h.labels_dev hV hd hη) (hc z hz)
    exact h.labels_of_eventually hη' (h.labels_dev hV hd hη') hG
  exact Subset.antisymm (key hη hη') (key hη' hη)

/-- **These charts cover `Z`**, if `Z` is a circle. -/
theorem Side.exists_leafChart [T2Space M] (h : Side A T Z) (hZ : IsCircle Z) (hη : η ^ 2 = 1) (z : Z) :
    ∃ c ∈ leafCharts A T Z η, z ∈ c.source := by
  classical
  obtain ⟨V, hV, dev, hd⟩ := h.dev z z.2
  obtain ⟨N, hN, hNi⟩ := h.labels_injOn hη (h.labels_dev hV hd hη)
  have hzV : (z : M) ∈ V := mem_of_mem_nhds hV
  set F : Z → HS.piece 2 .bdPlus := fun z' => if hb : dev z' ∈ HS.piece 2 .bdPlus then ⟨dev z', hb⟩ else
    ⟨dev z, hd.photon z hzV (h.photon z.2)⟩ with hF
  have hFv : ∀ z' : Z, (z' : M) ∈ V → (F z' : HS 2) = dev z' := fun z' hz' => by
    simp only [hF]; rw [dif_pos (hd.photon z' hz' (h.photon z'.2))]
  set I : Set Z := interior (((↑) : Z → M) ⁻¹' interior V ∩ N) with hI
  have hIV : ∀ z' ∈ I, (z' : M) ∈ V := fun z' hz' => interior_subset (interior_subset hz').1
  have hzI : z ∈ I := mem_interior_iff_mem_nhds.2 (inter_mem
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hV)) hN)
  have hFc : ContinuousOn F I := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun z' : Z => dev z') ?_ fun z' hz' => hFv z' (hIV z' hz')
    exact hd.cont.comp continuous_subtype_val.continuousOn fun z' hz' => ⟨hIV z' hz', Or.inr (h.photon z'.2)⟩
  have hFi : InjOn F I := fun z₁ h1 z₂ h2 he => hNi (interior_subset h1).2 (interior_subset h2).2 (by
    show dev z₁ = dev z₂
    rw [← hFv z₁ (hIV z₁ h1), ← hFv z₂ (hIV z₂ h2), he])
  obtain ⟨φ⟩ := hZ
  obtain ⟨f, hzf, hfI, hfF⟩ := exists_localHomeo_of_injOn isOpen_interior hFc hFi hzI
    (.of_homeomorph (φ.trans rp1ToBdPlus) (locallyRealAt_bdPlus _)) (locallyRealAt_bdPlus _)
  refine ⟨f.trans rp1ToBdPlus.symm.toOpenPartialHomeomorph, fun z' hz' => ?_, by simpa using hzf⟩
  replace hz' : z' ∈ f.source := by simpa using hz'
  have hV' : V ∈ 𝓝 (z' : M) := mem_interior_iff_mem_nhds.1 (interior_subset (hfI hz')).1
  refine h.labels_of_eventually (G := 1) hη (h.labels_dev hV' hd hη) ?_
  filter_upwards [f.open_source.mem_nhds hz'] with z'' hz''
  show (rp1ToBdPlus (rp1ToBdPlus.symm (f z'')) : HS 2) = _
  rw [one_smul, Homeomorph.apply_symm_apply, hfF _ hz'', hFv _ (hIV _ (hfI hz''))]

/-- **The `ℝP¹`-structure on `Z` from the side of `T`.** -/
@[reducible] def Side.chartedSpace [T2Space M] (h : Side A T Z) (hZ : IsCircle Z) : ChartedSpace RP1 Z where
  atlas := leafCharts A T Z 1
  chartAt z := (h.exists_leafChart hZ (one_pow 2) z).choose
  mem_chart_source z := (h.exists_leafChart hZ (one_pow 2) z).choose_spec.2
  chart_mem_atlas z := (h.exists_leafChart hZ (one_pow 2) z).choose_spec.1

/-- The chart changes are in `PSL(2,ℝ)`. -/
theorem Side.hasGroupoid [T2Space M] (h : Side A T Z) (hZ : IsCircle Z) :
    letI := h.chartedSpace hZ
    HasGroupoid Z (gxGroupoid PSL(2, ℝ) RP1) := by
  letI := h.chartedSpace hZ
  refine ⟨fun {c c'} hc hc' => symm_trans_mem_gxGroupoid fun z hz => ?_⟩
  obtain ⟨G, hG⟩ := h.labels_unique (one_pow 2) (hc z hz.1) (hc' z hz.2)
  refine ⟨pslEquivLorentz.symm G, ?_⟩
  filter_upwards [hG] with z' h1
  rw [smul_rp1ToBdPlus] at h1
  exact rp1ToBdPlus.injective (Subtype.ext h1)

variable {E : ℝ → Z} {D : ℝ → ℝ} {ℓ : Z → HS 2} {a : ℝ}

/-- **`(E, D)` reads the ends of the `η`-leaves of `T`**: for every `a`, every `p ∈ T` whose future `η`-half-leaf ends at `E a` and every chart
`e` of `A` at `p`, one `G ∈ SO₀(1,2)` sends `D a'` to the end in `dS²` of the `η`-leaf of `e q`, for `q ∈ T` near `p` whose half-leaf ends at
`E a'`, `a'` near `a` (`GX.AnnulusFullTurn.Reads`). -/
def ReadsEnds (A : SingularHSStructure M) (T : Set M) {Z : Set M} (E : ℝ → Z) (D : ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ a, ∀ p ∈ T, FutureEnd A η p (E a) → ∀ e ∈ A.atlas, p ∈ e.source →
    ∃ G, Reads A T (fun a => (E a : M)) D η e p a G

/-- Reading at `a`, compared with a label at `E a`. -/
theorem Side.reads_iff [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hE : Continuous E) (hℓ : Labels A T η ℓ (E a)) :
    (∀ p ∈ T, FutureEnd A η p (E a) → ∀ e ∈ A.atlas, p ∈ e.source → ∃ G, Reads A T (fun a => (E a : M)) D η e p a G) ↔
      ∃ G : Causal.Flat.lorentz 2, ∀ᶠ a' in 𝓝 a, (bdAngle (D a') : HS 2) = G • ℓ (E a') := by
  constructor
  · intro hR
    obtain ⟨p, hp, hpE⟩ := h.exists_leaf hη (E a)
    obtain ⟨e, he, hpe, -⟩ := mem_of_futureEnd hη hpE
    obtain ⟨σ, hσ, hσz, hσT, hσE⟩ := h.exists_transversal hη hp hpE
    obtain ⟨G, hG⟩ := hR p hp hpE e he hpe
    obtain ⟨G', hG'⟩ := hℓ p hp hpE e he hpe
    have h1 : Tendsto (fun a' => σ (E a')) (𝓝 a) (𝓝 p) := by
      have := (hσ.comp hE).tendsto a
      rwa [Function.comp_apply, hσz] at this
    refine ⟨G⁻¹ * G', ?_⟩
    filter_upwards [(h1.prodMk_nhds tendsto_id).eventually hG, h1.eventually hG'] with a' h2 h3
    rw [mul_smul, eq_inv_smul_iff, ← h3 (hσT _) (E a') (hσE _)]
    exact (h2 (hσT _) (hσE _)).symm
  · rintro ⟨G₀, h0⟩ p hp hpE e he hpe
    obtain ⟨G, hG⟩ := hℓ p hp hpE e he hpe
    refine ⟨G * G₀⁻¹, ?_⟩
    filter_upwards [continuousAt_fst.eventually hG, continuousAt_snd.eventually h0] with x h1 h2 hT hF
    rw [h1 hT (E x.2) hF, h2, mul_smul, inv_smul_smul]

/-- **One foliation determines the other**: if `D` reads the ends of the `η`-leaves, it reads those of the `(−η)`-leaves. -/
theorem Side.readsEnds_of [T2Space M] (h : Side A T Z) (hη : η ^ 2 = 1) (hη' : η' ^ 2 = 1) (hE : Continuous E)
    (hR : ReadsEnds A T E D η) : ReadsEnds A T E D η' := fun a => by
  obtain ⟨V, hV, dev, hd⟩ := h.dev (E a) (E a).2
  exact (h.reads_iff hη' hE (h.labels_dev hV hd hη')).2 ((h.reads_iff hη hE (h.labels_dev hV hd hη)).1 (hR a))

/-- **The pairs are the developing pairs of the structure.** -/
theorem Side.isDevPair_iff [T2Space M] (h : Side A T Z) (hZ : IsCircle Z) (hη : η ^ 2 = 1) :
    letI := h.chartedSpace hZ
    AnnulusFullTurn.IsDevPair E D ↔ IsPeriodicCover E ∧ Continuous D ∧ ReadsEnds A T E D η := by
  letI := h.chartedSpace hZ
  refine and_congr_right fun hE => and_congr_right fun _ => forall_congr' fun a => ?_
  have hc : chartAt RP1 (E a) ∈ leafCharts A T Z η := by
    rw [h.leafCharts_eq hη (one_pow 2)]; exact chart_mem_atlas RP1 (E a)
  rw [h.reads_iff hη hE.isCoveringMap.continuous (hc _ (mem_chart_source RP1 (E a)))]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨pslEquivLorentz g, ?_⟩
    filter_upwards [hg] with a' h1
    rw [smul_rp1ToBdPlus, MulEquiv.symm_apply_apply, ← h1]; rfl
  · rintro ⟨G, hG⟩
    refine ⟨pslEquivLorentz.symm G, ?_⟩
    filter_upwards [hG] with a' h1
    rw [smul_rp1ToBdPlus] at h1
    exact rp1ToBdPlus.injective (Subtype.ext h1)

/-- **Near a point of `Z`, one element serves both foliations.** -/
theorem Side.reads_both [T2Space M] (h : Side A T Z) (hE : Continuous E) (hη : η ^ 2 = 1) (hR : ReadsEnds A T E D η) (a : ℝ) :
    ∃ N ∈ 𝓝 a, ∃ W ∈ 𝓝 (E a : M), ∀ p ∈ W, p ∈ A.regDeSitter → ∀ e ∈ A.atlas, p ∈ e.source →
      ∃ G, ∀ η' : ℝ, η' ^ 2 = 1 → ∀ a' ∈ N, Reads A T (fun a => (E a : M)) D η' e p a' G := by
  obtain ⟨V, hV, dev, hd⟩ := h.dev (E a) (E a).2
  obtain ⟨k, hk⟩ := (h.reads_iff hη hE (h.labels_dev hV hd hη)).1 (hR a)
  obtain ⟨W, hW, hWV, hWr⟩ := h.dev_near (E a).2 hV hd
  obtain ⟨N, hN, hNo, haN⟩ := eventually_nhds_iff.1 hk
  obtain ⟨W', hW'W, hW'o, hzW'⟩ := mem_nhds_iff.1 hW
  refine ⟨N, hNo.mem_nhds haN, W', hW'o.mem_nhds hzW', fun p hp hpd e he hpe => ?_⟩
  obtain ⟨g, hg⟩ := hd.reads_chart (hWV (hW'W hp)) hpd he hpe
  refine ⟨g * k⁻¹, fun η' hη' a' ha' => ?_⟩
  filter_upwards [continuousAt_fst.eventually hg, continuousAt_fst.eventually (hW'o.mem_nhds hp),
    continuousAt_snd.eventually (hNo.mem_nhds ha')] with x h1 h2 h3 hT hF
  have hqd := mem_of_futureEnd hη' hF
  obtain ⟨-, h4⟩ := hWr x.1 (hW'W h2) hqd η' hη' (E x.2) hF
  rw [h1, isoField_smul hη' g (hd.mem_deSitter (hWV (hW'W h2)) hqd), h4, hN x.2 h3, mul_smul, inv_smul_smul]

end Structure

/-! ## 4. The hypotheses, and the side of `T` -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool}

/-- **The hypotheses**: `Σ` a compact singular HS-surface, no photon of degree `≥ 4`; `T` a de Sitter region that contains no closed causal
curve and whose singular points are BTZ-like; `Z` a component of the non-isolated photons, homeomorphic to the circle, with a point of sign `b` in the
closure of `T`. The points of `Z` may be singular. -/
structure Hyps (A : SingularHSStructure M) (T Z : Set M) (b : Bool) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  region : T ∈ A.dsRegions
  no_ccc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T
  btz : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x
  component : Z ∈ nonisolatedComponents A.photonPart
  adjacent : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty
  circle : IsCircle Z

/-- **A de Sitter-side pair** for `T`, `Z`, `b`: `E : ℝ → Z` a periodic covering, `D : ℝ → ℝ = ℝP̃¹` continuous, and for `η = ±1`, for every `a` and
every regular `p ∈ T` whose `η`-half-leaf of sign `b` ends at `E a`, every chart at `p` reads the ends of the `η`-leaves near `p` by one
`G ∈ SO₀(1,2)` applied to `D`. It is written for the structure `signed A b`: `A` if `b = true`; the antipodal structure if `b = false`, the future
half-leaves of which are the past half-leaves of `A` (`endsAt_iff_signed`). No orientation of `Z` is chosen. -/
structure IsSidePair (A : SingularHSStructure M) (T Z : Set M) (b : Bool) (E : ℝ → Z) (D : ℝ → ℝ) : Prop where
  cover : IsPeriodicCover E
  cont : Continuous D
  reads : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds (signed A b) T E D η

/-- The future half-leaves of `signed A b` are the half-leaves of sign `b` of `A`; for `b = false` the two foliations are exchanged. -/
theorem endsAt_iff_signed {η : ℝ} (hη : η ^ 2 = 1) (p z : M) :
    EndsAt A b η p z ↔ FutureEnd (signed A b) (cond b η (-η)) p z := by
  cases b
  · show PastEnd A η p z ↔ _
    rw [LeafSink.pastEnd_eq hη]; rfl
  · exact Iff.rfl

/-- The data on the side of `T`, future form, from the product. -/
theorem side_core [T2Space M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hni : ∀ z ∈ Z, ¬ IsIsolatedPt A.photonPart z) (hZT : Z ⊆ closure T)
    (hZb : Z ⊆ PhotonSides.bdPart A true)
    (hprod : ∀ η : ℝ, η ^ 2 = 1 → ∃ Ψ : ↥(T \ A.sing) ≃ₜ Z × ℝ, (∀ p : ↥(T \ A.sing), FutureEnd A η p (Ψ p).1) ∧
      ∀ p p' : ↥(T \ A.sing), A.IsoFutLeafRel η p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2) : Side A T Z where
  sat η hη p hp w hw := future_subset hη hT hp hw
  prod := hprod
  photon := hZb
  sink η hη z hz := sink_photon hη hT (hZT hz) (hZb hz)
  dev z hz := by
    rcases LeafEndsNoTachyon.photon_types hT (hZT hz) (hZb hz) with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, -⟩⟩
    · obtain ⟨e, he, hze, -⟩ := h
      exact ⟨_, e.open_source.mem_nhds hze, e, isSideDev_chart he⟩
    · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h) (hni z hz)
    · refine exists_isSideDev_apex hC ?_ hp (by omega)
      haveI := hA.2.1
      obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).1
        ((isOpen_discrete ({⟨z, hC.mem_sing⟩} : Set A.sing)).mem_nhds rfl)
      exact ⟨W, hW, fun y hy => congrArg Subtype.val (h (show (⟨y, hy.2⟩ : A.sing) ∈ _ from hy.1))⟩

theorem Hyps.photon (h : Hyps A T Z b) : Z ⊆ closure T ∧ Z ⊆ PhotonSides.bdPart A b := by
  obtain ⟨z₀, ⟨hz₀, hz₀T⟩, hz₀b⟩ := h.adjacent
  haveI := h.surface.1.t2Space
  obtain ⟨b', H, hS⟩ := ThierryAssembly.sides_of_meets h.surface h.degrees h.region h.component ⟨z₀, hz₀, hz₀T⟩
  obtain ⟨x, hx, hZ⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
  obtain rfl := PhotonSides.bdPart_sign_unique ((hZ ▸ connectedComponentIn_subset _ _ : Z ⊆ A.photonPart) hz₀) (hS.sign hz₀) hz₀b
  exact ⟨hS.closure_ds, hS.sign⟩

/-- **The data on the side of `T`**, for `signed A b`. -/
theorem Hyps.side (h : Hyps A T Z b) : Side (signed A b) T Z := by
  haveI := h.compact
  have hA := h.surface
  haveI := hA.1.t2Space
  obtain ⟨hZT, hZb⟩ := h.photon
  have hR := regionOver_of_adjacent hA h.degrees h.region h.no_ccc h.btz h.component h.adjacent
  have hni : ∀ z ∈ Z, ¬ IsIsolatedPt A.photonPart z := fun z hz hi => by
    obtain ⟨x, hx, he⟩ := h.component
    rw [he] at hz
    exact (connectedComponentIn_subset _ _ hz).2 ⟨(connectedComponentIn_subset _ _ hz).1, hi⟩
  cases b
  · have hP : A.neg.photonPart = A.photonPart := photonPart_neg
    refine side_core (A := A.neg) hA.neg (by rw [SingularHSStructure.dsRegions_neg]; exact h.region)
      (by rw [hP]; exact hni) hZT
      (by rw [bdPart_neg]; exact hZb) fun η hη => ?_
    have hη' := neg_sq_eq_one hη
    obtain ⟨Ψ, h1, h2⟩ := hR.product (-η) hη'
    refine ⟨Ψ.trans ((Homeomorph.refl Z).prodCongr (Homeomorph.neg ℝ)), fun p => ?_, fun p p' => ?_⟩
    · have := (endsAt_iff_signed (A := A) (b := false) hη' p (Ψ p).1).1 (h1 p)
      rw [show cond false (-η) (- -η) = η by simp] at this
      exact this
    · have h3 : A.neg.IsoFutLeafRel η p p' ↔ A.IsoFutLeafRel (-η) p' p := by
        have := isoFutLeafRel_antipodal_iff (A := A) (x := (p' : M)) (y := (p : M)) hη'
        rwa [neg_neg] at this
      rw [h3, h2]
      show _ ↔ (Ψ p).1 = (Ψ p').1 ∧ -(Ψ p).2 ≤ -(Ψ p').2
      rw [neg_le_neg_iff, eq_comm]
  · exact side_core hA h.region hni hZT hZb hR.product

/-! ## 5. The theorems -/

variable {E E₁ E₂ : ℝ → Z} {D D₁ D₂ : ℝ → ℝ} {η : ℝ}

/-- One foliation is enough (l.1916). -/
theorem isSidePair_iff_one (h : Hyps A T Z b) (hη : η ^ 2 = 1) :
    IsSidePair A T Z b E D ↔ IsPeriodicCover E ∧ Continuous D ∧ ReadsEnds (signed A b) T E D η := by
  haveI := h.surface.1.t2Space
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 η hη⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun η' hη' => h.side.readsEnds_of hη hη' h1.isCoveringMap.continuous h3⟩⟩

/-- **The `ℝP¹`-structure on `Z` from the de Sitter side** (l.1913–1916): its atlas is `leafCharts (signed A b) T Z 1`, which is also
`leafCharts (signed A b) T Z (-1)`. -/
@[reducible] def sideChartedSpace (h : Hyps A T Z b) : ChartedSpace RP1 Z :=
  haveI := h.surface.1.t2Space
  h.side.chartedSpace h.circle

theorem side_hasGroupoid (h : Hyps A T Z b) :
    letI := sideChartedSpace h
    HasGroupoid Z (gxGroupoid PSL(2, ℝ) RP1) := by
  haveI := h.surface.1.t2Space
  exact h.side.hasGroupoid h.circle

/-- **The structure is the same for both foliations** (l.1916). -/
theorem side_atlas_eq (h : Hyps A T Z b) (hη : η ^ 2 = 1) :
    (sideChartedSpace h).atlas = leafCharts (signed A b) T Z η := by
  haveI := h.surface.1.t2Space
  exact h.side.leafCharts_eq (one_pow 2) hη

/-- The de Sitter-side pairs are the developing pairs of this structure. -/
theorem isSidePair_iff_isDevPair (h : Hyps A T Z b) :
    letI := sideChartedSpace h
    IsSidePair A T Z b E D ↔ AnnulusFullTurn.IsDevPair E D := by
  haveI := h.surface.1.t2Space
  letI := sideChartedSpace h
  rw [isSidePair_iff_one h (one_pow 2), h.side.isDevPair_iff h.circle (one_pow 2)]

/-- **(1) A de Sitter-side pair exists**, one `D` for both foliations. -/
theorem exists_isSidePair (h : Hyps A T Z b) : ∃ E D, IsSidePair A T Z b E D := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  obtain ⟨E, D, hD⟩ := AnnulusFullTurn.exists_isDevPair h.circle
  exact ⟨E, D, (isSidePair_iff_isDevPair h).2 hD⟩

/-- **(1), one element for both foliations near `Z`**: near each `E a`, one `G ∈ SO₀(1,2)` reads the ends of the leaves of both foliations. -/
theorem IsSidePair.reads_both (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (a : ℝ) :
    ∃ N ∈ 𝓝 a, ∃ W ∈ 𝓝 (E a : M), ∀ p ∈ W, p ∈ A.regDeSitter → ∀ e ∈ (signed A b).atlas, p ∈ e.source →
      ∃ G, ∀ η : ℝ, η ^ 2 = 1 → ∀ a' ∈ N, Reads (signed A b) T (fun a => (E a : M)) D η e p a' G := by
  haveI := h.surface.1.t2Space
  obtain ⟨N, hN, W, hW, h1⟩ := h.side.reads_both hP.cover.isCoveringMap.continuous (one_pow 2) (hP.reads 1 (one_pow 2)) a
  refine ⟨N, hN, W, hW, fun p hp hpd => h1 p hp ?_⟩
  cases b
  · show p ∈ A.neg.regDeSitter
    rw [SingularHSStructure.regDeSitter_neg]; exact hpd
  · exact hpd

/-- **(2) Two pairs differ by a change of covering and an element of `G̃`**: `D₂ = g ∘ D₁ ∘ ψ`, `E₂ = E₁ ∘ ψ`. -/
theorem IsSidePair.exists_eq (h : Hyps A T Z b) (h₁ : IsSidePair A T Z b E₁ D₁) (h₂ : IsSidePair A T Z b E₂ D₂) :
    ∃ (g : GTilde) (ψ : ℝ → ℝ), Continuous ψ ∧ (∀ s, E₂ s = E₁ (ψ s)) ∧ ∀ s, D₂ s = g (D₁ (ψ s)) := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  exact ((isSidePair_iff_isDevPair h).1 h₁).exists_eq ((isSidePair_iff_isDevPair h).1 h₂)

/-- **(2) « `D` is onto » does not depend on the pair.** -/
theorem IsSidePair.surjective_iff (h : Hyps A T Z b) (h₁ : IsSidePair A T Z b E₁ D₁) (h₂ : IsSidePair A T Z b E₂ D₂) :
    Function.Surjective D₁ ↔ Function.Surjective D₂ := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  exact ((isSidePair_iff_isDevPair h).1 h₁).surjective_iff ((isSidePair_iff_isDevPair h).1 h₂)

/-- `D` is a local homeomorphism. -/
theorem IsSidePair.isLocalHomeomorph (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) : IsLocalHomeomorph D := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  have hD := (isSidePair_iff_isDevPair h).1 hP
  exact hD.2.2.isLocalHomeomorph_lift hP.cover.isCoveringMap.isLocalHomeomorph hP.cont

/-- The condition on a pair is not empty: at every `a`, for both foliations, some half-leaf of `T` ends at `E a`. -/
theorem IsSidePair.exists_leaf (h : Hyps A T Z b) (hη : η ^ 2 = 1) (E : ℝ → Z) (a : ℝ) :
    ∃ p ∈ T, p ∈ A.regDeSitter ∧ FutureEnd (signed A b) η p (E a) := by
  obtain ⟨p, hp, hE⟩ := h.side.exists_leaf hη (E a)
  refine ⟨p, hp, ?_, hE⟩
  have hd := mem_of_futureEnd hη hE
  cases b
  · rw [← SingularHSStructure.regDeSitter_neg]; exact hd
  · exact hd

/-- **The element is unique**, for one foliation (`GX.AnnulusFullTurn.Fibred.reads_unique`, light-like points allowed). -/
theorem IsSidePair.reads_unique (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hη : η ^ 2 = 1) {p : M} {a : ℝ}
    {e : OpenPartialHomeomorph M (HS 2)} {G G' : Causal.Flat.lorentz 2} (hp : p ∈ T)
    (hpE : FutureEnd (signed A b) η p (E a)) (h1 : Reads (signed A b) T (fun a => (E a : M)) D η e p a G)
    (h2 : Reads (signed A b) T (fun a => (E a : M)) D η e p a G') : G = G' := by
  haveI := h.surface.1.t2Space
  obtain ⟨σ, hσ, hσz, hσT, hσE⟩ := h.side.exists_transversal hη hp hpE
  refine AnnulusFullTurn.eq_of_eventually_smul (hP.isLocalHomeomorph h).isOpenMap (a := a) ?_
  have ht : Tendsto (fun a' => (σ (E a'), a')) (𝓝 a) (𝓝 (p, a)) := by
    have := (hσ.comp hP.cover.isCoveringMap.continuous).tendsto a
    rw [Function.comp_apply, hσz] at this
    exact this.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h1, ht.eventually h2] with a' h3 h4
  rw [← h3 (hσT _) (hσE _), h4 (hσT _) (hσE _)]

/-- « Not onto » is « of degree `0` » for the structure from the de Sitter side. -/
theorem IsSidePair.isDegreeZero_iff (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) :
    letI := sideChartedSpace h
    AnnulusFullTurn.IsDegreeZero Z ↔ ¬ Function.Surjective D := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  exact AnnulusFullTurn.isDegreeZero_iff ((isSidePair_iff_isDevPair h).1 hP)

/-- At a regular photon the reading of the leaves is the reading of `Z` in the charts. -/
theorem readsEnds_iff_bdDev (h : Hyps A T Z b) (hns : ∀ z ∈ Z, z ∉ A.sing) (hE : Continuous E) (hη : η ^ 2 = 1) :
    ReadsEnds (signed A b) T E D η ↔ AnnulusFullTurn.BdDev (signed A b) (fun a => (E a : M)) D := by
  haveI := h.surface.1.t2Space
  have hS := h.side
  have key : ∀ e ∈ (signed A b).atlas, ∀ a, (E a : M) ∈ e.source →
      Labels (signed A b) T η (fun z' : Z => e z') (E a) := fun e he a hae =>
    hS.labels_dev (e.open_source.mem_nhds hae) (isSideDev_chart he) hη
  constructor
  · intro hR e he a hae
    obtain ⟨G, hG⟩ := (hS.reads_iff hη hE (key e he a hae)).1 (hR a)
    refine ⟨G⁻¹, ?_⟩
    filter_upwards [hG] with a' h1
    rw [h1, inv_smul_smul]
  · intro hB a
    have hsg : (E a : M) ∉ (signed A b).sing := by cases b <;> exact hns _ (E a).2
    obtain ⟨e, he, hae⟩ := (signed A b).exists_chart hsg
    obtain ⟨G, hG⟩ := hB e he a hae
    refine (hS.reads_iff hη hE (key e he a hae)).2 ⟨G⁻¹, ?_⟩
    filter_upwards [hG] with a' h1
    rw [h1, inv_smul_smul]

theorem readsBd_iff_bdDev {E : ℝ → regSet A Z} :
    AnnulusFullTurn.ReadsBd A b E D ↔ AnnulusFullTurn.BdDev (signed A b) (fun a => ((E a : A.regOpens) : M)) D := by
  refine ⟨fun h => h.bdDev, fun h => ?_⟩
  cases b
  · intro e he a hae
    obtain ⟨G, hG⟩ := h (e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph) ⟨e, he, rfl⟩ a (by simpa using hae)
    refine ⟨G, ?_⟩
    filter_upwards [hG] with a' h1
    have h2 : -(e ((E a' : A.regOpens) : M)) = G • (bdAngle (D a') : HS 2) := h1
    rw [← neg_neg (e _), h2, ← hs_smul_neg]; rfl
  · exact h

/-- **(3) If `Z` has no singular point** (l.1923), the de Sitter-side pairs are exactly the developing pairs `IsDev A Z` of the structure given by the
charts of `A` along `Z`. -/
theorem isDev_iff_isSidePair (h : Hyps A T Z b) (hns : ∀ z ∈ Z, z ∉ A.sing) {E : ℝ → regSet A Z} :
    IsDev A Z E D ↔ IsSidePair A T Z b (regSetHomeo hns ∘ E) D := by
  have hZb : Z ⊆ A.regPiece (bdPiece b) := fun z hz =>
    (h.photon.2 hz).resolve_right fun h' => hns z hz (A.singPiece_subset_sing _ h')
  have hC : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (regSet A Z) := by
    haveI := h.surface.1.t2Space
    obtain ⟨x, hx, hZx⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
    have hcirc := h.circle
    subst hZx
    exact AnnulusFullTurn.isPhotonCircle hcirc hns
  have hcov : IsPeriodicCover E ↔ IsPeriodicCover (regSetHomeo hns ∘ E) := by
    refine ⟨AnnulusFullTurn.isPeriodicCover_regSetHomeo hns, fun hE => ?_⟩
    have h1 : (regSetHomeo hns).symm ∘ (regSetHomeo hns ∘ E) = E := by ext s; simp
    refine ⟨by rw [← h1]; exact hE.isCoveringMap.homeomorph_comp _, fun x => ?_, fun s => ?_, fun s t hst => ?_⟩
    · obtain ⟨s, hs⟩ := hE.surjective (regSetHomeo hns x)
      exact ⟨s, (regSetHomeo hns).injective hs⟩
    · exact (regSetHomeo hns).injective (hE.add_one s)
    · exact hE.fiber s t (congrArg (regSetHomeo hns) hst)
  rw [AnnulusFullTurn.isDev_iff hC hZb, isSidePair_iff_one h (one_pow 2), hcov]
  refine and_congr_right fun hE => and_congr_right fun _ => ?_
  rw [readsBd_iff_bdDev, readsEnds_iff_bdDev h hns hE.isCoveringMap.continuous (one_pow 2)]
  rfl

/-- (3) for the pairs with values in `Z`. -/
theorem isSidePair_iff_isDev (h : Hyps A T Z b) (hns : ∀ z ∈ Z, z ∉ A.sing) :
    IsSidePair A T Z b E D ↔ IsDev A Z ((regSetHomeo hns).symm ∘ E) D := by
  rw [isDev_iff_isSidePair h hns]
  have : regSetHomeo hns ∘ (regSetHomeo hns).symm ∘ E = E := by ext s; simp
  rw [this]

end Main

/-! ## 6. The circle of photons through a light-like apex of degree `2` -/

section Circle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `B(p, ·)` along the link, with its sign: `F(σ (a + u)) = k sin(πu)`, `k < 0`. -/
theorem exists_sinusoid {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) (θ : TpHS p ≃ₗ[ℝ] ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ a k : ℝ, k < 0 ∧ ∀ u, nullPairingCover θ (σ * (a + u)) = Real.sin (Real.pi * u) * k := by
  obtain ⟨a₀, h0⟩ : ∃ a₀, nullPairingCover θ a₀ = 0 := by
    have hc : Continuous fun u : ℝ => nullPairingCover θ (0 + u) := by
      rw [show (fun u : ℝ => nullPairingCover θ (0 + u)) = fun u => Real.cos (Real.pi * u) * nullPairingCover θ 0 +
        Real.sin (Real.pi * u) * nullPairingCover θ (0 + 1 / 2) from funext (nullPairingCover_add θ 0)]
      fun_prop
    have h1 : nullPairingCover θ (0 + 1) = -nullPairingCover θ (0 + 0) := by
      rw [nullPairingCover_add θ 0 1, mul_one, Real.cos_pi, Real.sin_pi, add_zero]; ring
    rcases le_total (nullPairingCover θ (0 + 0)) 0 with h | h
    · obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, h⟩ ⟨1, by rw [h1]; linarith⟩
      exact ⟨_, hx⟩
    · obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, by rw [h1]; linarith⟩ ⟨0, h⟩
      exact ⟨_, hx⟩
  set K := nullPairingCover θ (a₀ + 1 / 2) with hK
  have hF : ∀ u, nullPairingCover θ (a₀ + u) = Real.sin (Real.pi * u) * K := fun u => by
    rw [nullPairingCover_add θ a₀ u, h0]; ring
  rcases hσ with rfl | rfl <;> rcases (nullPairingCover_ne_zero hp θ h0).lt_or_gt with h | h
  · exact ⟨a₀, K, h, fun u => by rw [one_mul, hF]⟩
  · refine ⟨a₀ + 1, -K, by linarith, fun u => ?_⟩
    rw [one_mul, add_assoc, hF, mul_add, mul_one, add_comm, Real.sin_add_pi]; ring
  · refine ⟨-a₀ + 1, K, h, fun u => ?_⟩
    rw [show -1 * (-a₀ + 1 + u) = a₀ + (-1 - u) by ring, hF, show Real.pi * (-1 - u) = -(Real.pi * u + Real.pi) by ring,
      Real.sin_neg, Real.sin_add_pi, neg_neg]
  · refine ⟨-a₀, -K, by linarith, fun u => ?_⟩
    rw [show -1 * (-a₀ + u) = a₀ + -u by ring, hF, mul_neg, Real.sin_neg]; ring

/-- **In degree `2` the direction enters `ℍ²±` over one interval of a period**: `B(p, w(s))` is negative on `]z₀, z₁[`, positive on
`]z₁, z₀ + 1[`, and zero at `z₀`, `z₁`. -/
theorem exists_two_arcs (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hdeg : C.linkType.degree = 2) :
    ∃ z₀ z₁ : ℝ, z₀ < z₁ ∧ z₁ < z₀ + 1 ∧ Δ.photonB z₀ = 0 ∧ Δ.photonB z₁ = 0 ∧
      (∀ s ∈ Ioo z₀ z₁, Δ.photonB s < 0) ∧ ∀ s ∈ Ioo z₁ (z₀ + 1), 0 < Δ.photonB s := by
  obtain ⟨θ, D, hDc, hDs, hD, hor⟩ := Δ.exists_lift_of_degree_two hdeg
  obtain ⟨σ, hσ, hm, h2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictMono (fun s => σ * D s) ∧
      ∀ s₀, (∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀) → σ * D (s₀ + 1) = σ * D s₀ + 2 := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, Or.inl rfl, fun a b h => by simpa using h1 h, fun s₀ h => by rw [h2 s₀ h]; ring⟩
    · exact ⟨-1, Or.inr rfl, fun a b h => by simpa using h1 h, fun s₀ h => by rw [h2 s₀ h]; ring⟩
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨a, k, hk, hF⟩ := exists_sinusoid hp θ hσ
  -- the sign of `B`
  have hB : ∀ s, ∃ κ : ℝ, 0 < κ ∧ Δ.photonB s = κ * (Real.sin (Real.pi * (σ * D s - a)) * k) := fun s => by
    obtain ⟨κ, hκ, h⟩ := Δ.photonB_eq_mul hp hD s
    refine ⟨κ, hκ, ?_⟩
    rw [h, ← hF, show σ * (a + (σ * D s - a)) = (σ * σ) * D s by ring, hσσ, one_mul]
  obtain ⟨z₀, hz₀⟩ := hDs (σ * a)
  obtain ⟨z₁, hz₁⟩ := hDs (σ * (a + 1))
  have e0 : σ * D z₀ = a := by rw [hz₀, ← mul_assoc, hσσ, one_mul]
  have e1 : σ * D z₁ = a + 1 := by rw [hz₁, ← mul_assoc, hσσ, one_mul]
  have b0 : Δ.photonB z₀ = 0 := by
    obtain ⟨κ, -, h⟩ := hB z₀; rw [h, e0, sub_self, mul_zero, Real.sin_zero]; ring
  have b1 : Δ.photonB z₁ = 0 := by
    obtain ⟨κ, -, h⟩ := hB z₁; rw [h, e1, add_sub_cancel_left, mul_one, Real.sin_pi]; ring
  have e2 : σ * D (z₀ + 1) = a + 2 := by
    rw [h2 z₀ fun A => smul_eq_of_null hp ((Δ.photonB_eq_zero_iff hp z₀).1 b0) A, e0]
  refine ⟨z₀, z₁, hm.lt_iff_lt.1 (by simp only [e0, e1]; linarith), hm.lt_iff_lt.1 (by simp only [e2, e1]; linarith), b0, b1,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨κ, hκ, h⟩ := hB s
    have h3 := hm hs.1; have h4 := hm hs.2
    simp only [e0, e1] at h3 h4
    rw [h]
    refine mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) hk)
    · exact mul_pos Real.pi_pos (by linarith)
    · nlinarith [Real.pi_pos]
  · obtain ⟨κ, hκ, h⟩ := hB s
    have h3 := hm hs.1; have h4 := hm hs.2
    simp only [e2, e1] at h3 h4
    rw [h]
    refine mul_pos hκ (mul_pos_of_neg_of_neg ?_ hk)
    rw [show Real.pi * (σ * D s - a) = Real.pi * (σ * D s - a - 1) + Real.pi by ring, Real.sin_add_pi, neg_lt_zero]
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) ?_
    nlinarith [Real.pi_pos]

/-- **The component of the photons through the apex `p̄` is a circle**: the suspension of a circle over `∂ℍ²±` of degree `2`, trivial holonomy
included. It is `p̄` and the photons over the directions that enter `ℍ²±`; the other photons are over the other directions, with `−p̄`. -/
theorem isCircle_component_north (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hdeg : C.linkType.degree = 2)
    [T2Space (BiSusp L)] (hN : @BiSusp.north L C.nonempty ∈ Δ.suspStructure.photonPart) :
    IsCircle (connectedComponentIn Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty)) := by
  haveI := C.nonempty
  obtain ⟨z₀, z₁, h01, h12, b0, b1, hneg, hpos⟩ := exists_two_arcs Δ hp hdeg
  have hpi := Real.pi_pos
  -- the angle of `Q − 2B i`
  set v : ℝ → ℂ := fun s => ⟨Δ.photonQ s, -2 * Δ.photonB s⟩ with hv
  have hvs : ∀ s, v s ∈ Complex.slitPlane := fun s => by
    rw [Complex.mem_slitPlane_iff]
    by_cases hB : Δ.photonB s = 0
    · exact Or.inl (minkQ_pos_of_minkB_eq_zero hp hB (Δ.tpMk_vlift_ne s))
    · exact Or.inr (mul_ne_zero (by norm_num) hB)
  have hvc : Continuous v := by
    have : v = fun s => (Δ.photonQ s : ℂ) + ((-2 * Δ.photonB s : ℝ) : ℂ) * Complex.I := by
      ext s; exact Complex.mk_eq_add_mul_I _ _
    have hQ := Δ.continuous_photonQ
    have hB := Δ.continuous_photonB
    rw [this]; fun_prop
  set α : ℝ → ℝ := fun s => Complex.arg (v s) with hα
  have hαc : Continuous α := continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (hvs s)).comp hvc.continuousAt
  have hαpi : ∀ s, α s < Real.pi := fun s => (Complex.arg_le_pi _).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 (hvs s)).1
  have hα0 : ∀ s, Δ.photonB s = 0 → α s = 0 := fun s hB => by
    have hQ : 0 < Δ.photonQ s := minkQ_pos_of_minkB_eq_zero hp hB (Δ.tpMk_vlift_ne s)
    refine Complex.arg_eq_zero_iff.2 ⟨hQ.le, ?_⟩
    simp [hv, hB]
  have hαneg : ∀ s, Δ.photonB s < 0 → 0 < α s := fun s hB => by
    refine (Complex.arg_nonneg_iff.2 ?_).lt_of_ne fun h => ?_
    · simp only [hv]; linarith
    · have := (Complex.arg_eq_zero_iff.1 h.symm).2
      simp only [hv] at this; linarith
  have hαpos : ∀ s, 0 < Δ.photonB s → α s < 0 := fun s hB => Complex.arg_neg_iff.2 (by simp only [hv]; linarith)
  have hαgt : ∀ s, -Real.pi < α s := fun s => Complex.neg_pi_lt_arg _
  -- the photons over `s`
  have hsin : ∀ s t, 2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s = 0 ↔ Real.sin (t - α s) = 0 := fun s t => by
    have h1 := Complex.norm_mul_cos_arg (v s)
    have h2 := Complex.norm_mul_sin_arg (v s)
    have h3 : 0 < ‖v s‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hvs s))
    simp only [hv] at h1 h2 h3
    have : 2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s = ‖v s‖ * Real.sin (t - α s) := by
      rw [Real.sin_sub]
      simp only [hα, hv]
      linear_combination -(Real.sin t) * h1 + Real.cos t * h2
    rw [this, mul_eq_zero, or_iff_right h3.ne']
  set g₁ : ℝ → BiSusp L := fun s => conePt Δ s (α s) with hg₁
  set g₂ : ℝ → BiSusp L := fun s => conePt Δ s (Real.pi + α s) with hg₂
  have hg₁c : Continuous g₁ := continuous_conePt Δ continuous_id hαc
  have hg₂c : Continuous g₂ := continuous_conePt Δ continuous_id (continuous_const.add hαc)
  have hnorth : ∀ s, conePt Δ s 0 = BiSusp.north L := fun s => BiSusp.eq_north_of_ht (by
    rw [conePt, BiSusp.ht_mk, projIcc_of_mem _ (left_mem_Icc.2 hpi.le)])
  have hBle : ∀ s ∈ Icc z₀ z₁, Δ.photonB s = 0 ∨ Δ.photonB s < 0 := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · exact Or.inl b0
    · rcases hs.2.eq_or_lt with rfl | h'
      · exact Or.inl b1
      · exact Or.inr (hneg s ⟨h, h'⟩)
  have hBge : ∀ s ∈ Icc z₁ (z₀ + 1), Δ.photonB s = 0 ∨ 0 < Δ.photonB s := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · exact Or.inl b1
    · rcases hs.2.eq_or_lt with rfl | h'
      · refine Or.inl ?_
        have := Δ.photonB_add_int z₀ 1
        rw [Int.cast_one] at this; rw [this, b0]
      · exact Or.inr (hpos s ⟨h, h'⟩)
  have hph : ∀ s t, 0 < t → t < Real.pi → (conePt Δ s t ∈ Δ.suspStructure.photonPart ↔ Real.sin (t - α s) = 0) :=
    fun s t h0 hπ => by
      have e := coe_proj h0 hπ
      rw [conePt, Δ.mem_photonPart_iff hp s _ (by rw [e]; exact h0) (by rw [e]; exact hπ), e, hsin]
  set P₁ := g₁ '' Icc z₀ z₁ with hP₁
  set P₂ := g₂ '' Icc z₁ (z₀ + 1) with hP₂
  have hP₁c : IsCompact P₁ := isCompact_Icc.image hg₁c
  have hP₂c : IsCompact P₂ := isCompact_Icc.image hg₂c
  have hNP : BiSusp.north L ∈ P₁ := ⟨z₀, ⟨le_rfl, h01.le⟩, by simp only [hg₁]; rw [hα0 z₀ b0, hnorth]⟩
  have hP₁ph : P₁ ⊆ Δ.suspStructure.photonPart := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hBle s hs with h | h
    · simp only [hg₁]; rw [hα0 s h, hnorth]; exact hN
    · exact (hph s _ (hαneg s h) (hαpi s)).2 (by rw [sub_self, Real.sin_zero])
  have hcover : Δ.suspStructure.photonPart ⊆ P₁ ∪ P₂ := by
    intro x hx
    obtain ⟨ℓ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨s', rfl⟩ := Δ.periodic.surjective ℓ
    obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem z₀ s'
    set s := s' + n with hs
    have hcp : BiSusp.mk (Δ.E s') t = conePt Δ s t := by rw [conePt, projIcc_val, Δ.periodic.add_int]
    rw [hcp] at hx ⊢
    rcases t.2.1.eq_or_lt with h0 | h0
    · refine Or.inl ?_
      rw [← h0, hnorth]; exact hNP
    rcases t.2.2.eq_or_lt with hπ | hπ
    · refine Or.inr ⟨z₁, ⟨le_rfl, h12.le⟩, ?_⟩
      simp only [hg₂]
      rw [hα0 z₁ b1, add_zero, hπ]
      show BiSusp.mk _ _ = BiSusp.mk _ _
      refine BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ?_))
      rw [projIcc_of_mem _ (right_mem_Icc.2 hpi.le)]
      exact ⟨rfl, rfl⟩
    have h1 := (hph s t h0 hπ).1 hx
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h1
    have hzero : ∀ m : ℤ, (-1 : ℝ) < m → (m : ℝ) < 1 → m = 0 := fun m h h' =>
      AnnulusFullTurn.int_eq_zero_of_abs (abs_lt.2 ⟨h, h'⟩)
    rcases lt_trichotomy (Δ.photonB s) 0 with hB | hB | hB
    · have h2 := hαneg s hB
      have h3 := hαpi s
      have : m = 0 := hzero m (by by_contra h; nlinarith) (by by_contra h; nlinarith)
      rw [this, Int.cast_zero, zero_mul] at hm
      refine Or.inl ⟨s, ⟨hn.1, ?_⟩, ?_⟩
      · by_contra h
        have := hpos s ⟨not_le.1 h, hn.2⟩
        linarith
      · simp only [hg₁]; congr 1; linarith
    · rw [hα0 s hB, sub_zero] at h1
      exact absurd h1 (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    · have h2 := hαpos s hB
      have h3 := hαgt s
      have : m - 1 = 0 := hzero (m - 1) (by push_cast; by_contra h; nlinarith) (by push_cast; by_contra h; nlinarith)
      have hm1 : m = 1 := by omega
      rw [hm1, Int.cast_one, one_mul] at hm
      refine Or.inr ⟨s, ⟨?_, hn.2.le⟩, ?_⟩
      · by_contra h
        rcases hBle s ⟨hn.1, (not_le.1 h).le⟩ with h | h <;> linarith
      · simp only [hg₂]; congr 1; linarith
  have hdisj : Disjoint P₁ P₂ := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
    have h2 : 0 < Real.pi + α s' := by linarith [hαgt s']
    have h2' : Real.pi + α s' ≤ Real.pi := by
      rcases hBge s' hs' with h | h
      · rw [hα0 s' h, add_zero]
      · linarith [hαpos s' h]
    have h3 : 0 ≤ α s := by
      rcases hBle s hs with h | h
      · exact (hα0 s h).ge
      · exact (hαneg s h).le
    have hht := congrArg BiSusp.ht he
    simp only [hg₁, hg₂, conePt, BiSusp.ht_mk] at hht
    rw [projIcc_of_mem _ ⟨h2.le, h2'⟩, projIcc_of_mem _ ⟨h3, (hαpi s).le⟩] at hht
    simp only at hht
    have h4 : 0 < α s := hht ▸ h2
    have h5 := (BiSusp.eq_of_mk_eq_mk_of_pos (by rw [coe_proj h4 (hαpi s)]; exact h4)
      (by rw [coe_proj h4 (hαpi s)]; exact hαpi s) (show conePt Δ s (α s) = conePt Δ s' _ from he.symm)).1
    obtain ⟨n, rfl⟩ := Δ.periodic.fiber _ _ h5
    have h6 : Δ.photonB s < 0 := (hBle s hs).resolve_left fun h => h4.ne' (hα0 s h)
    rcases hBge _ hs' with h | h <;> rw [Δ.photonB_add_int] at h <;> linarith
  -- the component
  have hcomp : connectedComponentIn Δ.suspStructure.photonPart (BiSusp.north L) = P₁ := by
    obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hP₁c hP₂c hdisj
    apply Subset.antisymm
    · have h1 : connectedComponentIn Δ.suspStructure.photonPart (BiSusp.north L) ⊆ U :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
          (((connectedComponentIn_subset _ _).trans hcover).trans (union_subset_union h1U h2V))
          ⟨_, mem_connectedComponentIn hN, h1U hNP⟩
      intro x hx
      exact (hcover (connectedComponentIn_subset _ _ hx)).resolve_right fun h =>
        Set.disjoint_left.1 hUV (h1 hx) (h2V h)
    · exact (isPreconnected_Icc.image _ hg₁c.continuousOn).subset_connectedComponentIn hNP hP₁ph
  rw [hcomp]
  -- the circle
  set f : ℝ → BiSusp L := fun u => g₁ (z₀ + (z₁ - z₀) * u) with hf
  have hfc : Continuous f := hg₁c.comp (by fun_prop)
  have hf01 : f 0 = f (0 + 1) := by
    simp only [hf, hg₁, mul_zero, zero_add, mul_one, add_zero, add_sub_cancel]
    rw [hα0 z₀ b0, hα0 z₁ b1, hnorth, hnorth]
  set k : AddCircle (1 : ℝ) → BiSusp L := AddCircle.liftIco 1 0 f with hk
  have hkc : Continuous k := AddCircle.liftIco_continuous hf01 hfc.continuousOn
  have hkv : ∀ u ∈ Ico (0 : ℝ) 1, k (u : AddCircle (1 : ℝ)) = f u := fun u hu =>
    AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have hrep : ∀ x : AddCircle (1 : ℝ), ∃ u ∈ Ico (0 : ℝ) 1, (u : AddCircle (1 : ℝ)) = x := fun x => by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨Int.fract u, ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
    refine (QuotientAddGroup.eq_iff_sub_mem.2 ⟨-⌊u⌋, ?_⟩)
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith [Int.fract_add_floor u]
  have hd : 0 < z₁ - z₀ := by linarith
  have hki : Function.Injective k := by
    intro x y hxy
    obtain ⟨u, hu, rfl⟩ := hrep x
    obtain ⟨u', hu', rfl⟩ := hrep y
    rw [hkv u hu, hkv u' hu'] at hxy
    have key : ∀ u ∈ Ico (0 : ℝ) 1, u ≠ 0 → Δ.photonB (z₀ + (z₁ - z₀) * u) < 0 := fun u hu h => by
      have := hu.1.lt_of_ne' h
      exact hneg _ ⟨by nlinarith, by nlinarith [hu.2]⟩
    have hh : ∀ u ∈ Ico (0 : ℝ) 1, f u = BiSusp.north L → u = 0 := fun u hu h => by
      by_contra hne
      have h1 := hαneg _ (key u hu hne)
      have := congrArg BiSusp.ht h
      simp only [hf, hg₁] at this
      rw [ht_conePt Δ _ h1 (hαpi _)] at this
      exact h1.ne' this
    have h0 : f 0 = BiSusp.north L := by
      simp only [hf, hg₁, mul_zero, add_zero]; rw [hα0 z₀ b0, hnorth]
    by_cases hu0 : u = 0
    · rw [hu0] at hxy ⊢
      rw [hh u' hu' (hxy.symm.trans h0)]
    · have h1 := hαneg _ (key u hu hu0)
      have h2 := hαpi (z₀ + (z₁ - z₀) * u)
      have h5 := (BiSusp.eq_of_mk_eq_mk_of_pos (by rw [coe_proj h1 h2]; exact h1)
        (by rw [coe_proj h1 h2]; exact h2) (show conePt Δ _ (α _) = conePt Δ _ _ from hxy)).1
      obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h5
      have e1 : (z₁ - z₀) * (u' - u) = n := by linear_combination hn
      have h6 : |(n : ℝ)| < 1 := by
        rw [← e1, abs_mul, abs_of_pos hd]
        have : |u' - u| < 1 := abs_lt.2 ⟨by linarith [hu.1, hu.2, hu'.1, hu'.2], by linarith [hu.1, hu.2, hu'.1, hu'.2]⟩
        nlinarith [abs_nonneg (u' - u)]
      rw [AnnulusFullTurn.int_eq_zero_of_abs h6, Int.cast_zero] at e1
      have : u' = u := by
        rcases mul_eq_zero.1 e1 with h | h <;> linarith
      rw [this]
  have hr : range k = P₁ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hrep y
      rw [hkv u hu]
      exact ⟨_, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with rfl | h
      · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [hkv 0 ⟨le_rfl, one_pos⟩, hf01]
        simp only [hf, zero_add, mul_one, add_sub_cancel]
      · have hu : (s - z₀) / (z₁ - z₀) ∈ Ico (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_lt_one hd).2 (by linarith)⟩
        refine ⟨(((s - z₀) / (z₁ - z₀) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [hkv _ hu]
        simp only [hf]
        rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  haveI : CompactSpace (AddCircle (1 : ℝ)) := haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩; inferInstance
  exact ⟨(Homeomorph.setCongr hr.symm).trans ((hkc.isClosedEmbedding hki).isEmbedding.toHomeomorph.symm.trans
    RP1.addCircleHomeomorph)⟩

end Circle

/-! ## 7. Instances -/

section Instances

/-- The hypotheses from those of `GX.RegionAnnulus`. -/
theorem Hyps.of_hypotheses {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool}
    (h : RegionAnnulus.Hypotheses A T Z b) (hc : IsCircle Z) : Hyps A T Z b := by
  haveI := h.compact
  haveI := h.surface.1.t2Space
  refine ⟨h.compact, h.surface, h.degrees, h.region, h.no_ccc, h.btz, h.component, ?_, hc⟩
  obtain ⟨ε, hε, p, hp, hpd, z, hz, hE⟩ := h.half_leaf
  have hzP : z ∈ A.photonPart := by
    obtain ⟨x, hx, h⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
    exact connectedComponentIn_subset _ _ (h ▸ hz)
  have key : LeafEndsNoTachyon.IsEnd A T b z := by
    obtain ⟨⟨z₁, h1, h2, h3⟩, z₂, h4, h5, h6⟩ := LeafEndsNoTachyon.leaf_ends h.surface hε h.region h.no_ccc h.btz hp hpd
    cases b
    · exact h6 z hE ▸ h4
    · exact h3 z hE ▸ h1
  rcases key with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact absurd (Or.inr (PhotonSides.dsRegions_subset h.region h1)) hzP
  · exact ⟨z, ⟨hz, h1.1⟩, h2⟩

/-- **The instance `HS²`**, both signs: `T = dS²`, `Z = ∂ℍ²₊` or `∂ℍ²₋`, without singular point. The hypotheses, a pair, and (3). -/
theorem instance_hs2 (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let T := HS.piece 2 .deSitter
    let Z := HS.piece 2 (bdPiece b)
    Hyps A T Z b ∧ (∃ E D, IsSidePair A T Z b E D) ∧ ∃ hns : ∀ z ∈ Z, z ∉ A.sing, ∀ (E : ℝ → regSet A Z) (D : ℝ → ℝ),
      IsDev A Z E D ↔ IsSidePair A T Z b (regSetHomeo hns ∘ E) D := by
  intro A T Z
  obtain ⟨h, hc, -⟩ := RegionAnnulus.instance_hs2 b
  have hH : Hyps A T Z b := .of_hypotheses h hc
  have hns : ∀ z ∈ Z, z ∉ A.sing := fun z _ hz => hz
  exact ⟨hH, exists_isSidePair hH, hns, fun E D => isDev_iff_isSidePair hH hns⟩

/-- **Instances with a singular point in `T`**: the suspension of every BTZ-like circle, `T` the region of the apex. -/
theorem instance_btz {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool}
    (hC : C.HasType (cond b .btzPast .btzFuture)) :
    ∃ T Z : Set (BiSusp L), Hyps Δ.suspStructure T Z b ∧ T ∩ Δ.suspStructure.sing = {@BiSusp.north L C.nonempty} ∧
      ∃ E D, IsSidePair Δ.suspStructure T Z b E D := by
  obtain ⟨T, Z, h, hc, -, hs, -⟩ := RegionAnnulus.instance_btz Δ hC
  have hH : Hyps Δ.suspStructure T Z b := .of_hypotheses h hc
  exact ⟨T, Z, hH, hs, exists_isSidePair hH⟩

/-- **Instances with a singular point on `Z`**: for the types `.lightlike b c 2`, both `c`, and `.trivialHolonomy 2` over `∂ℍ²±`, a circle of that
type, whose suspension satisfies the hypotheses with the light-like apex `p̄ ∈ Z`; `Z` is proved to be a circle, without the cited input. -/
theorem instance_singular_photon (b : Bool) (t : LinkType) (ht : (∃ c, t = .lightlike b c 2) ∨ t = .trivialHolonomy 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧ C.linkType.degree = 2 ∧
      ∃ T Z : Set (BiSusp L), Hyps Δ.suspStructure T Z b ∧ @BiSusp.north L C.nonempty ∈ Z ∩ Δ.suspStructure.sing ∧
        ∃ E D, IsSidePair Δ.suspStructure T Z b E D := by
  obtain ⟨L, _, C, Δ, hC, T, Z, h, hN, -⟩ := RegionAnnulus.instance_singular_photon b t ht
  haveI := C.nonempty
  haveI := h.surface.1.t2Space
  have hdeg : C.linkType.degree = 2 := by
    rw [GammaLinkCircle.hasType_iff.1 hC]; rcases ht with ⟨c, rfl⟩ | rfl <;> rfl
  obtain ⟨x, hx, hZ⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
  have hNP : BiSusp.north L ∈ Δ.suspStructure.photonPart := connectedComponentIn_subset _ _ (hZ ▸ hN)
  have hZN : Z = connectedComponentIn Δ.suspStructure.photonPart (BiSusp.north L) := by
    rw [hZ]; exact connectedComponentIn_eq (hZ ▸ hN)
  have hNs := Δ.isApexLink_north.mem_sing
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := (HS.minkQ_eq_zero_iff_mem_bd _).2
    ((SingularHSStructure.mem_photonPart_iff_of_mem_sing hNs).1 hNP L inferInstance C Δ.isApexLink_north)
  have hc : IsCircle Z := by rw [hZN]; exact isCircle_component_north Δ hp hdeg hNP
  have hH : Hyps Δ.suspStructure T Z b := .of_hypotheses h hc
  exact ⟨L, inferInstance, C, Δ, hC, hdeg, T, Z, hH, ⟨hN, hNs⟩, exists_isSidePair hH⟩

end Instances

end GX.DeSitterSide
