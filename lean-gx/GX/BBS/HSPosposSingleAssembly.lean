import GX.BBS.HSTorusAdjacent
import GX.BBS.HSPosposClosedLeaves

/-!
# The surgery of `bbsrem:pospos` in one de Sitter component, completed: regions, circles of photons, positivity and compact leaves on one surface

Research target `T-bbs-pospos-single-completed`, part (B) (`roadmap/roadmap.toml`;
`papers/bbs/NOTES-3+1.md` N63 § 2), on DEC-296's surgered surface completed at its two apices:
`D.completed` with the `Φ` of `GX.PosposIso.pospos_complete_iso` (`λ ≠ 0`), for `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2172). **No label is marked**: the remark makes
other claims (SCOPE (e)). 0 `sorry`, standard axioms only.

> Cut along $L$, and glue back by a parabolic isometry fixing $x$ and $y$. The main argument in the
> proof above is that if this surgery is performed in the positive way, so that $x$ and $y$ become
> positive tachyons, then the resulting spacetime still admits two CCC, leaves of the foliation
> $\cF_{2}$. But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new foliation
> $\cF_{2}$ in the new singular surface joins the two boundary components of the de Sitter region,
> which is therefore causal. (l.2167–2171)

## Main declarations (namespace `GX.PosposSingleAssembly`)

`D′ = GX.PosposCausal.region hζ λ` is the surgered de Sitter region, `regionMinus` the other one;
`x̄ = D.xBar` (at `−u₀ ∈ ∂ℍ²₋`), `ȳ = D.yBar` (at `u₀ ∈ ∂ℍ²₊`), `u₀ = [1 : 0]`.

* **Headline** `pospos_single_assembly` (every `ζ > 0`, every `λ ≠ 0`): one link `C` of `P_λ`,
  **one** cut chart `D` and **one** `Φ` with `Single D hζ λ Φ`, a structure whose fields all speak
  of the same completed surface and the same `Φ`: `connectedSpace`; `isPositiveGlue_iff`
  (convention of record: iff `0 < λ`), `isPositive_iff` (the library's: iff `λ < 0`);
  `dsRegions_eq`; `hypRegions_eq`: one hyperbolic region of each sign, homeomorphic to
  `Circle × ℝ`; `adjacent_region`, `adjacent_regionMinus`: each de Sitter region is adjacent to each
  hyperbolic region along a circle; `circS_inter_sing`, `circJ_inter_sing`: the singular points on
  the circles; `frontier_region`: the boundary of `Φ (D′)` is exactly the past circle, with `x̄`,
  and the future circle, with `ȳ`; `not_isCompact_leaf`, `encard_compactLeaves`: no compact leaf of
  `𝓕₂` in `Φ (D′)` for `λ < −tanh(ζ/4)`, two for `λ > −tanh(ζ/4)`. `single`: the same for **every**
  `D` and `Φ` as in `GX.PosposBothComplete.IsCopyIso`, once the link `C` has the type that `λ`
  prescribes.
* **The leaves join the two circles** (`Single.leaf_joins_circles`, `JoinsCircles`; also in the
  headline): for `λ < −tanh(ζ/4)`, from every `p ∈ Φ (D′)` the leaf of `𝓕₂` tends in the past to a
  photon of `circS false` and in the future to a photon of `circS true`, `x̄` and `ȳ` included.
  `Single.end_mem_circS`: a photon of sign `b` in the closure of `Φ (D′)` is on `circS b`.
* **The circles.** `circS b`: the photons of `photonCircle ζ true b` (the circle of sign `b` of
  `D_I` in the regular torus, `TorusAdjacent`) off the closed leaf, and the apex of sign `b`; the
  closed leaf removes from that circle one photon, the class of `±u₀` (`photonCircle_inter_K`).
  `circJ b`: the image of `photonCircle ζ false b`. The four circles are pairwise disjoint and are
  the photon part (`mem_photonPart_iff`, `disjoint_circ`).
* **Transport**: `tor` (sets of the torus off the closed leaf), `compactLeavesC_eq`.
* **Instances** `single_one_instance`: `ζ = 1`, `λ = 1` and `λ = −1`.

## Hypothesis checklist

| roadmap (B) / l.2167–2171 | here |
|---|---|
| `λ ≠ 0`, `ζ > 0` | ✓ carried |
| one surface for all clauses | ✓ one `D` and one `Φ`, the arguments of `Single` |
| connected | ✓ `connectedSpace` |
| `IsPositiveGlue` iff `0 < λ`, `IsPositive` iff `λ < 0` | ✓ both stated; neither is claimed to be the printed one (SCOPE (a)) |
| `dsRegions = {Φ '' region, Φ '' regionMinus}` | ✓ `dsRegions_eq`, `ds_ne` |
| one hyperbolic region of each sign, an annulus | ✓ `hypRegions_eq` |
| `region` adjacent to each along a circle, the past one containing `x̄`, the future one `ȳ` | ✓ `adjacent_region`, `circS_inter_sing`: the one singular point of each |
| « the two boundary components of the de Sitter region » (l.2171) | ✓ `frontier_region`, an equality: `circS false ∪ circS true`, disjoint circles |
| `regionMinus` adjacent to each along a circle without singular point | ✓ `adjacent_regionMinus`, `circJ_inter_sing`, `frontier_regionMinus` |
| « the closed leaves of `𝓕₂` in `T` are destroyed » (l.2170) | ✓ `not_isCompact_leaf`, for `λ < −tanh(ζ/4)`, after the completion |
| « still admits two CCC, leaves of the foliation `𝓕₂` » (l.2169) | ✓ `encard_compactLeaves`, `isCCCLeaf`, for `λ > −tanh(ζ/4)` |
| « a parabolic isometry fixing `x` and `y` » | ⚠ strengthened: `P = parab λ`, `u₀ = [1 : 0]` (SCOPE (c)) |
| « every leaf of the new foliation `𝓕₂` in the new singular surface joins the two boundary components of the de Sitter region » (l.2170–2171) | ✓ `Single.leaf_joins_circles`, for `λ < −tanh(ζ/4)` and the leaves of the surgered region (DEC-316; SCOPE (e)) |
| instances `ζ = 1`, `λ = 1`, `λ = −1` | ✓ `single_one_instance` |

## SCOPE (disclosed)

* **(a) The convention of positivity** (OQ-179) is the author's: `IsPositiveGlue` is the convention
  of record (DEC-250 (b)), `IsPositive` the library's other one, opposite here. Both are stated.
* **(b) The sign.** Which sign of `λ` is the printed « positive way » (l.2168) or « negative way »
  (l.2169) is not decided; every clause is stated in `λ`. The links at `x̄`, `ȳ` are light-like of
  degree `2`, not space-like: « positive tachyons » (l.2168) is not claimed.
* **(c) The photon.** `u₀ = [1 : 0]` and `P = parab λ`. The reduction of any photon `x` of the past
  boundary of `D_I` and any parabolic fixing it to this case is T-bbs-pospos-normalisation
  (`GX.BBS.HSPosposNormalisation`), on the surgered surface; `Single` is not restated there.
  Its clauses at every `(u, P)` are `GX.PosposRule.IsSurgery.conclusion` (`GX.BBS.HSModelGamma`).
* **(d) Readings.** Adjacency is DEC-314 (a); the boundary of a region is its frontier; « closed
  leaf » (l.2170) is read « compact leaf », and `𝓕₂` is the `1`-isotropic foliation, as in
  `GX.BBS.HSPosposClosedLeaves` SCOPE (a). A leaf is `isoFolLeaf 1` on the completed surface, which
  has no singular point.
* **(e) Not here.** « Every leaf […] in the new singular surface » (l.2170–2171) is read as every
  leaf of the surgered region: the other region keeps a closed causal curve
  (`GX.PosposSurvival.hasCCC_otherComponent`, on the surgered surface). The two families of
  `JoinsCircles` are not shown continuous; that the two half-leaves have continuous parametrisations with
  one limit each, on the two circles, and that the closure of the leaf is the leaf and its two ends, a
  closed arc, is `GX.PosposLeafClosure.leaf_closure`. The surgery made in `D_J`
  (`GX.BBS.HSModelGamma`). That `Φ (D′)` is an annulus. The causality
  of the completed surface as a whole. Two cut charts are not compared.
* **(f) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on
`TorusAdjacent` (part (A)) and the strict `GX.BBS.HSPosposClosedLeaves`,
`GX.BBS.HSPosposBothAssembly`, `GX.BBS.HSPosposBothComplete`, `GX.BBS.HSPosposRegions`,
`GX.BBS.HSPosposIso`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX


namespace PosposSingleAssembly

open GX.PosposGlue GX.PosposCausal GX.PosposBoth GX.PosposBothComplete GX.PosposLink
open GX.PosposBothAssembly (IsRegIso IsAdjacentAlong readIn signSet component_eq arcM
  isEmbedding_arcM phT exists_arcM circle_of_arc positive_iff_of_lightlike)
open GX.PosposComplete (CutChart lowDegree_of_lightlike_two)
open GX.TorusSwap
open TorusAdjacent

/-! ## 1. Reading the completed surface through the torus minus the closed leaf -/

section Torus

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
  {ζ : ℝ} (hζ : 0 < ζ)

/-- **The image in the completed surface of a set `S` of the torus**, off the closed leaf `K`. -/
def tor (S : Set (Tor ζ)) : Set (CSpace D hζ) := c₁ D hζ '' (Subtype.val ⁻¹' S)

theorem tor_mono {S T : Set (Tor ζ)} (h : S ⊆ T) : tor D hζ S ⊆ tor D hζ T :=
  image_mono (preimage_mono h)

theorem isOpen_tor {S : Set (Tor ζ)} (hS : IsOpen S) : IsOpen (tor D hζ S) :=
  (isOpenEmbedding_c₁ D hζ).isOpenMap _ (hS.preimage continuous_subtype_val)

theorem c₁_mem_tor {S : Set (Tor ζ)} {m : M₁ hζ hsTorusX_baseU} :
    c₁ D hζ m ∈ tor D hζ S ↔ (m : Tor ζ) ∈ S :=
  (isOpenEmbedding_c₁ D hζ).injective.mem_set_image

/-- Closures pass from the torus to the completed surface. -/
theorem c₁_mem_closure {S : Set (Tor ζ)} {m : M₁ hζ hsTorusX_baseU} (h : (m : Tor ζ) ∈ closure S) :
    c₁ D hζ m ∈ closure (tor D hζ S) := by
  have hv : IsOpenEmbedding (Subtype.val : M₁ hζ hsTorusX_baseU → Tor ζ) :=
    (M₁ hζ hsTorusX_baseU).isOpen.isOpenEmbedding_subtypeVal
  have h' : m ∈ closure (Subtype.val ⁻¹' S) := by
    rw [← hv.isOpenMap.preimage_closure_eq_closure_preimage hv.continuous]; exact h
  exact image_closure_subset_closure_image (isOpenEmbedding_c₁ D hζ).continuous ⟨m, h', rfl⟩

theorem tor_subset_closure {S T : Set (Tor ζ)} (h : S ⊆ closure T) :
    tor D hζ S ⊆ closure (tor D hζ T) := by
  rintro _ ⟨m, hm, rfl⟩
  exact c₁_mem_closure D hζ (h hm)

/-- A subset of the torus off `K` is embedded in the completed surface. -/
def torHomeo {S : Set (Tor ζ)} (hS : S ⊆ (M₁ hζ hsTorusX_baseU : Set (Tor ζ))) :
    tor D hζ S ≃ₜ S := by
  let f : S → M₁ hζ hsTorusX_baseU := fun y => ⟨y.1, hS y.2⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.1 IsEmbedding.subtypeVal
  have hg : IsEmbedding (c₁ D hζ ∘ f) := (isOpenEmbedding_c₁ D hζ).isEmbedding.comp hf
  have hr : range (c₁ D hζ ∘ f) = tor D hζ S := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨f y, y.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m.1, hm⟩, rfl⟩
  exact (hg.toHomeomorph.trans (Homeomorph.setCongr hr)).symm

/-- The apex of sign `b`: `ȳ` (at `u₀ ∈ ∂ℍ²₊`) for `true`, `x̄` (at `−u₀ ∈ ∂ℍ²₋`) for `false`. -/
def apex (b : Bool) : CSpace D hζ :=
  cond b (D.yBar hζ hsTorusX_baseU) (D.xBar hζ hsTorusX_baseU)

theorem c₁_ne_apex (b : Bool) (m : M₁ hζ hsTorusX_baseU) : c₁ D hζ m ≠ apex D hζ b := by
  cases b
  · exact c₁_ne_xBar D hζ m
  · exact c₁_ne_yBar D hζ m

theorem sing_eq : (CSurf D hζ).sing = {apex D hζ false, apex D hζ true} :=
  D.completed_sing hζ hsTorusX_baseU

theorem apex_mem_sing (b : Bool) : apex D hζ b ∈ (CSurf D hζ).sing := by
  rw [sing_eq]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The circle of photons of sign `b` of the surgered region**: the photons of
`photonCircle ζ true b` off the closed leaf, and the apex. -/
def circS (b : Bool) : Set (CSpace D hζ) := insert (apex D hζ b) (tor D hζ (photonCircle ζ true b))

/-- **The circle of photons of sign `b` of the other region**: the image of
`photonCircle ζ false b`. -/
def circJ (b : Bool) : Set (CSpace D hζ) := tor D hζ (photonCircle ζ false b)

/-- The four circles: `circS b` (`i = true`), `circJ b` (`i = false`). -/
def circ (i b : Bool) : Set (CSpace D hζ) := cond i (circS D hζ b) (circJ D hζ b)

/-- The open set over `X > 0` (with the closed meridian), and the open set over `X < 0`. -/
def side (i : Bool) : Set (CSpace D hζ) :=
  cond i (tor D hζ (sideX ζ true)ᶜ)ᶜ (tor D hζ (sideX ζ false))

theorem K_subset_sideX : K ζ baseU ⊆ sideX ζ true := fun m hm => by
  obtain ⟨x, hx, -, hX⟩ := overPos_of_mem_K hm
  exact ⟨x, by simpa [hsTorusSgn] using hX, hx⟩

theorem isOpen_side (i : Bool) : IsOpen (side D hζ i) := by
  haveI := compactSpace_hsTorusOrbits hζ
  haveI := D.t2Space hζ hsTorusX_baseU
  cases i
  · exact isOpen_tor D hζ (isOpen_sideX _)
  · exact (isCompact_c₁_image D hζ (isOpen_sideX true).isClosed_compl.isCompact
      fun m hm hK => hm (K_subset_sideX hK)).isClosed.isOpen_compl

/-- The other circle misses `K`. -/
theorem photonCircle_false_subset (b : Bool) :
    photonCircle ζ false b ⊆ (M₁ hζ hsTorusX_baseU : Set (Tor ζ)) := by
  rintro _ ⟨x, ⟨hx, hX⟩, rfl⟩ hK
  exact notMem_sideX (mem_closedDS_of_bdPiece hx) hX (K_subset_sideX hK)

/-- The arc `s ↦ [photonPt s b]`, `0 < s < 2ζ`, in the completed surface. -/
def arc (b : Bool) (s : Ioo 0 (2 * ζ)) : CSpace D hζ :=
  c₁ D hζ ⟨arcM hζ b s, M₀_le hζ (arcM hζ b s).2⟩

theorem isEmbedding_arc (b : Bool) : IsEmbedding (arc D hζ b) :=
  (isOpenEmbedding_c₁ D hζ).isEmbedding.comp
    ((isOpenEmbedding_opensIncl (M₀_le hζ)).isEmbedding.comp (isEmbedding_arcM hζ b))

/-- **The arc is the circle of the torus off the closed leaf.** -/
theorem range_arc (b : Bool) : range (arc D hζ b) = tor D hζ (photonCircle ζ true b) := by
  apply subset_antisymm
  · rintro _ ⟨s, rfl⟩
    refine (c₁_mem_tor D hζ).2 ?_
    rw [← range_circMap]
    exact ⟨((s : ℝ) : AddCircle (2 * ζ)), rfl⟩
  · rintro _ ⟨m, ⟨x, ⟨hx, hX⟩, hxm⟩, rfl⟩
    have hX' : 0 < hsTorusX x.val := by simpa [hsTorusSgn] using hX
    have hM : orbitMk (Multiplicative ℤ) x ∈ M₀ hζ := by
      rw [hxm]
      exact mem_M₀_of_overPos hζ m ⟨x, hxm, mem_closedDS_of_bdPiece hx, hX'⟩
    obtain ⟨s, hs⟩ := exists_arcM hζ hx hX' hM
    exact ⟨s, congrArg (c₁ D hζ) (Subtype.ext (hs.trans hxm))⟩

theorem apex_notMem (b : Bool) : apex D hζ b ∉ tor D hζ (photonCircle ζ true b) := by
  rintro ⟨m, -, hm⟩
  exact c₁_ne_apex D hζ b m hm

theorem circ_subset_side (i b : Bool) : circ D hζ i b ⊆ side D hζ i := by
  cases i
  · exact tor_mono D hζ (photonCircle_subset_sideX _ _)
  · rintro _ (rfl | ⟨m, hm, rfl⟩) h
    · obtain ⟨m, -, hm⟩ := h
      exact c₁_ne_apex D hζ b m hm
    · exact (c₁_mem_tor D hζ).1 h (photonCircle_subset_sideX _ _ hm)

/-- A circle is not on the two sides. -/
theorem circ_notMem_side (i b : Bool) {z : CSpace D hζ} (hz : z ∈ circ D hζ i b) :
    z ∉ side D hζ (!i) := by
  cases i
  · obtain ⟨m, ⟨x, ⟨hx, hX⟩, hxm⟩, rfl⟩ := hz
    refine fun h => h ((c₁_mem_tor D hζ).2 ?_)
    rw [← hxm]
    exact notMem_sideX (mem_closedDS_of_bdPiece hx) hX
  · rcases hz with rfl | ⟨m, ⟨x, ⟨hx, hX⟩, hxm⟩, rfl⟩
    · rintro ⟨m, -, hm⟩
      exact c₁_ne_apex D hζ b m hm
    · intro h
      have h' := (c₁_mem_tor D hζ).1 h
      rw [← hxm] at h'
      exact notMem_sideX (mem_closedDS_of_bdPiece hx) hX h'

end Torus

/-! ## 2. The regions, the photons, the positivity -/

section Surface

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
  {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} {Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)}

/-- `Φ` is an HS-isomorphism onto the regular part. -/
theorem isRegIso (H : IsCopyIso D hζ l Φ) : IsRegIso (Surf hζ l) (CSurf D hζ) Φ :=
  ⟨H.source_eq, by rw [H.target_eq, D.completed_sing hζ hsTorusX_baseU], H.isIso⟩

theorem image_i₁ (H : IsCopyIso D hζ l Φ) (S : Set (Tor ζ)) :
    Φ '' (i₁ hζ l '' (Subtype.val ⁻¹' S)) = tor D hζ S := by
  rw [image_image]
  exact image_congr fun m _ => H.map_i₁ m

/-- **The two apices are photons**, when the link `C` is light-like. -/
theorem sing_subset_photonPart {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k)) :
    (CSurf D hζ).sing ⊆ (CSurf D hζ).photonPart := by
  have key : ∀ {C' : GammaLinkCircle L} {b' : Bool}, C'.HasType (.lightlike b' c k) →
      Causal.Flat.minkQ ((C'.pt : HS 2) : Causal.Minkowski 2) = 0 := fun h => by
    cases c
    · exact h.isLightlikeNegative.1
    · exact h.isLightlikePositive.1
  intro x hx
  rw [D.completed_sing hζ hsTorusX_baseU] at hx
  rcases hx with rfl | rfl
  · exact (D.isApexLink_xBar hζ hsTorusX_baseU).mem_photonPart_iff_minkQ.2 (key hT)
  · exact (D.isApexLink_yBar hζ hsTorusX_baseU).mem_photonPart_iff_minkQ.2 (key hT.antipode)

theorem dsPart_eq (H : IsCopyIso D hζ l Φ) (hph : (CSurf D hζ).sing ⊆ (CSurf D hζ).photonPart) :
    (CSurf D hζ).dsPart = Φ '' region hζ l ∪ Φ '' regionMinus hζ l := by
  rw [SingularHSStructure.dsPart,
    PosposBothAssembly.singPiece_eq_empty hph (Or.inr (Or.inr rfl)), union_empty,
    ← SingularHSStructure.regPiece_deSitter, (isRegIso H).regPiece_eq,
    ← PosposRegions.dsPart_eq_regPiece, PosposRegions.dsPart_eq, image_union]

theorem dsRegions_eq (H : IsCopyIso D hζ l Φ)
    (hph : (CSurf D hζ).sing ⊆ (CSurf D hζ).photonPart) :
    (CSurf D hζ).dsRegions = {Φ '' region hζ l, Φ '' regionMinus hζ l} ∧
      Φ '' region hζ l ≠ Φ '' regionMinus hζ l := by
  have hΦ := (isRegIso H).isOpenEmbedding
  exact PosposBothRegions.dsRegions_of_dsPart_eq (dsPart_eq H hph)
    (hΦ.isOpenMap _ (isOpen_region hζ l)) (hΦ.isOpenMap _ (isOpen_regionMinus hζ l))
    ((disjoint_image_iff hΦ.injective).2 (disjoint_region hζ l))
    ((PosposRegions.isConnected_region hζ l).image _ hΦ.continuous.continuousOn)
    ((PosposRegions.isConnected_regionMinus hζ l).image _ hΦ.continuous.continuousOn)

theorem hypPart_eq (H : IsCopyIso D hζ l Φ)
    (hph : (CSurf D hζ).sing ⊆ (CSurf D hζ).photonPart) (b : Bool) :
    (CSurf D hζ).hypPart b = tor D hζ ((hsTorusQuotient hζ).hypPart b) := by
  have h1 : (Surf hζ l).hypPart b = (Surf hζ l).regPiece (hypPiece b) := by
    rw [SingularHSStructure.hypPart, PosposRegions.singPiece_eq, union_empty]
  rw [SingularHSStructure.hypPart, PosposBothAssembly.singPiece_eq_empty hph
    (by cases b <;> simp [hypPiece]), union_empty, (isRegIso H).regPiece_eq, ← h1,
    PosposRegions.hypPart_eq, image_i₁ H]

/-- **One hyperbolic region of each sign**, homeomorphic to `Circle × ℝ`. -/
theorem hypRegions_eq (H : IsCopyIso D hζ l Φ)
    (hph : (CSurf D hζ).sing ⊆ (CSurf D hζ).photonPart) (b : Bool) :
    (CSurf D hζ).hypRegions b = {(CSurf D hζ).hypPart b} ∧ ((CSurf D hζ).hypPart b).Nonempty ∧
      Nonempty ((CSurf D hζ).hypPart b ≃ₜ Circle × ℝ) := by
  have e : (CSurf D hζ).hypPart b ≃ₜ Circle × ℝ :=
    (Homeomorph.setCongr (hypPart_eq H hph b)).trans
      ((torHomeo D hζ (PosposRegions.hypPart_subset_M₁ hζ b)).trans (hsTorusHypAnnulus hζ b))
  have hc : IsConnected ((CSurf D hζ).hypPart b) :=
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  refine ⟨?_, hc.nonempty, ⟨e⟩⟩
  ext U
  simp only [SingularHSStructure.hypRegions, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

theorem image_regionMinus (H : IsCopyIso D hζ l Φ) :
    Φ '' regionMinus hζ l = tor D hζ (dsReg ζ false) := by
  rw [PosposRegions.regionMinus_eq, image_i₁ H, dsReg_false]

/-- **The positivity of the completed surface**, in both conventions. -/
theorem isPositive_iff_sign {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k)) :
    ((CSurf D hζ).IsPositiveGlue ↔ c = false) ∧ ((CSurf D hζ).IsPositive ↔ c = true) := by
  have hx : D.xBar hζ hsTorusX_baseU ∈ (CSurf D hζ).sing := apex_mem_sing D hζ false
  have h1 := D.isApexLink_xBar hζ hsTorusX_baseU
  have key : ∀ x ∈ (CSurf D hζ).sing, ∃ (C' : GammaLinkCircle L) (b' : Bool),
      (CSurf D hζ).IsApexLink x C' ∧ C'.HasType (.lightlike b' c k) := by
    intro x hx
    rw [D.completed_sing hζ hsTorusX_baseU] at hx
    rcases hx with rfl | rfl
    · exact ⟨C, b, h1, hT⟩
    · exact ⟨_, _, D.isApexLink_yBar hζ hsTorusX_baseU, hT.antipode⟩
  refine ⟨⟨fun h => ?_, fun hc x hx => ?_⟩, fun h => ?_, fun hc x hx => ?_⟩
  · exact (positive_iff_of_lightlike hT).1.1 (h.isPositiveGlueEvery _ hx _ _ _ h1)
  · obtain ⟨C', b', hL, hT'⟩ := key x hx
    exact ⟨L, inferInstance, C', hL, (positive_iff_of_lightlike hT').1.2 hc⟩
  · exact (positive_iff_of_lightlike hT).2.1 (h.isPositiveEvery _ hx _ _ _ h1)
  · obtain ⟨C', b', hL, hT'⟩ := key x hx
    exact ⟨L, inferInstance, C', hL, (positive_iff_of_lightlike hT').2.2 hc⟩

variable {c : Bool} {n : ℤ}

/-- A class of the torus off `K` is read in the piece of a representative. -/
theorem c₁_mem_regPiece (H : IsCopyIso D hζ l Φ) {m : M₁ hζ hsTorusX_baseU} {x : HSTorus ζ}
    (hx : orbitMk (Multiplicative ℤ) x = (m : Tor ζ)) {P : HSPiece} (h : x.val ∈ HS.piece 2 P) :
    c₁ D hζ m ∈ (CSurf D hζ).regPiece P := by
  rw [(isRegIso H).regPiece_eq, ← H.map_i₁]
  exact ⟨_, (PosposRegions.i₁_mem_regPiece_iff hζ l m hx P).2 h, rfl⟩

theorem tor_photonCircle_subset_regPiece (H : IsCopyIso D hζ l Φ) (i b : Bool) :
    tor D hζ (photonCircle ζ i b) ⊆ (CSurf D hζ).regPiece (bdPiece b) := by
  rintro _ ⟨m, ⟨x, ⟨hx, -⟩, hxm⟩, rfl⟩
  exact c₁_mem_regPiece H hxm hx

/-- Each circle is read on its side of `HS²` (`GX.PosposBothAssembly.signSet`). -/
theorem circ_subset_readIn (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (i b : Bool) {z : CSpace D hζ} (hz : z ∈ circ D hζ i b) :
    z ∈ readIn (CSurf D hζ) (signSet b) := by
  obtain ⟨h1, h2⟩ := PosposBothAssembly.region_pt hT
  cases i
  · exact PosposBothAssembly.mem_readIn_of_regPiece (tor_photonCircle_subset_regPiece H _ _ hz)
  · rcases hz with rfl | hz
    · cases b
      · exact PosposBothAssembly.mem_readIn_of_isApexLink (D.isApexLink_xBar hζ hsTorusX_baseU) h1
      · exact PosposBothAssembly.mem_readIn_of_isApexLink (D.isApexLink_yBar hζ hsTorusX_baseU) h2
    · exact PosposBothAssembly.mem_readIn_of_regPiece (tor_photonCircle_subset_regPiece H _ _ hz)

/-- **The photons of the completed surface** are on the four circles. -/
theorem mem_photonPart_iff (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (z : CSpace D hζ) : z ∈ (CSurf D hζ).photonPart ↔ ∃ i b, z ∈ circ D hζ i b := by
  have hsing := sing_subset_photonPart (D := D) (hζ := hζ) hT
  have hreg : ∀ i b, tor D hζ (photonCircle ζ i b) ⊆ (CSurf D hζ).photonPart := fun i b z hz => by
    have h := tor_photonCircle_subset_regPiece H i b hz
    exact (mem_photonPart_iff_regPiece ((CSurf D hζ).regPiece_subset_compl_sing _ h)).2 ⟨b, h⟩
  constructor
  · intro hz
    by_cases hs : z ∈ (CSurf D hζ).sing
    · rw [sing_eq] at hs
      rcases hs with rfl | rfl
      · exact ⟨true, false, Or.inl rfl⟩
      · exact ⟨true, true, Or.inl rfl⟩
    · obtain ⟨b, hb⟩ := (mem_photonPart_iff_regPiece hs).1 hz
      rw [(isRegIso H).regPiece_eq] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      rcases Causal.Gluing.exists_ι p with ⟨m, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨x, hx⟩ : ∃ x : HSTorus ζ, orbitMk (Multiplicative ℤ) x = (m : Tor ζ) :=
          Quotient.exists_rep _
        have hxb := (PosposRegions.i₁_mem_regPiece_iff hζ l m hx _).1 hp
        have h1 : Φ (i₁ hζ l m) = c₁ D hζ m := H.map_i₁ m
        show ∃ i b, Φ (i₁ hζ l m) ∈ circ D hζ i b
        rw [h1]
        rcases lt_or_gt_of_ne ((mem_hsTorusOmega_iff_of_mem_closedDS
          (mem_closedDS_of_bdPiece hxb)).1 x.val_mem) with hX | hX
        · exact ⟨false, b, (c₁_mem_tor D hζ).2 ⟨x, ⟨hxb, by simpa [hsTorusSgn] using hX⟩, hx⟩⟩
        · exact ⟨true, b, Or.inr
            ((c₁_mem_tor D hζ).2 ⟨x, ⟨hxb, by simpa [hsTorusSgn] using hX⟩, hx⟩)⟩
      · have hd : i₂ hζ l v ∈ (Surf hζ l).regPiece .deSitter :=
          (PosposRegions.i₂_mem_regPiece_iff hζ l v _).2 (V_sub l v).1
        exact (Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece (by cases b <;> decide))
          hp hd).elim
  · rintro ⟨_ | _, b, hz⟩
    · exact hreg _ _ hz
    · rcases hz with rfl | hz
      · exact hsing (apex_mem_sing D hζ b)
      · exact hreg _ _ hz

/-- **Each circle is closed, and is a component of the photon part as soon as it is connected.** -/
theorem circ_component (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (i b : Bool) : IsClosed (circ D hζ i b) ∧ (IsPreconnected (circ D hζ i b) →
      ∀ x ∈ circ D hζ i b, connectedComponentIn (CSurf D hζ).photonPart x = circ D hζ i b) := by
  have := component_eq (P := (CSurf D hζ).photonPart) (Z := circ D hζ) (W := side D hζ)
    (V := fun b => readIn (CSurf D hζ) (signSet b)) (isOpen_side D hζ)
    (fun b => PosposBothAssembly.isOpen_readIn_signSet b) (mem_photonPart_iff H hT)
    (fun i b z hz => ⟨circ_subset_side D hζ i b hz, circ_subset_readIn H hT i b hz⟩)
    (fun z hz h1 h2 => ?_) (fun z hz => PosposBothAssembly.not_mem_readIn_both hz) i b
  · exact ⟨this.1 (CSurf D hζ).isClosed_photonPart, this.2⟩
  · obtain ⟨i, b, hz⟩ := (mem_photonPart_iff H hT z).1 hz
    cases i
    · exact circ_notMem_side D hζ _ b hz h1
    · exact circ_notMem_side D hζ _ b hz h2

/-- The four circles are pairwise disjoint. -/
theorem disjoint_circ (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    {i b i' b' : Bool} (h : (i, b) ≠ (i', b')) : Disjoint (circ D hζ i b) (circ D hζ i' b') := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  by_cases hi : i' = i
  · subst hi
    have hP := (mem_photonPart_iff H hT z).2 ⟨_, _, hz⟩
    have h1 := circ_subset_readIn H hT _ _ hz
    have h2 := circ_subset_readIn H hT _ _ hz'
    cases b <;> cases b'
    · exact h rfl
    · exact PosposBothAssembly.not_mem_readIn_both hP h2 h1
    · exact PosposBothAssembly.not_mem_readIn_both hP h1 h2
    · exact h rfl
  · refine circ_notMem_side D hζ i b hz ?_
    rw [← Bool.eq_not_of_ne hi]
    exact circ_subset_side D hζ _ _ hz'

/-- **Each circle is homeomorphic to `Circle`.** -/
theorem circ_circle (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n)) (i b : Bool) :
    Nonempty (circ D hζ i b ≃ₜ Circle) := by
  haveI := D.t2Space hζ hsTorusX_baseU
  haveI := D.compactSpace hζ hsTorusX_baseU
  cases i
  · obtain ⟨e⟩ := nonempty_circleHomeo hζ false b
    exact ⟨(torHomeo D hζ (photonCircle_false_subset hζ b)).trans e⟩
  · have hc := (circ_component H hT true b).1.isCompact
    have h := circle_of_arc (by linarith : (0 : ℝ) < 2 * ζ) (isEmbedding_arc D hζ b)
      (y := apex D hζ b) (by rw [range_arc]; exact apex_notMem D hζ b)
      (by rw [range_arc]; exact hc)
    rw [range_arc] at h
    exact h.1

/-- **`x̄`, `ȳ` are limits of photons of the torus**, those of the past, of the future circle. -/
theorem apex_mem_closure (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (b : Bool) : apex D hζ b ∈ closure (tor D hζ (photonCircle ζ true b)) := by
  haveI := D.t2Space hζ hsTorusX_baseU
  haveI := D.compactSpace hζ hsTorusX_baseU
  have hc := (circ_component H hT true b).1.isCompact
  have h := circle_of_arc (by linarith : (0 : ℝ) < 2 * ζ) (isEmbedding_arc D hζ b)
    (y := apex D hζ b) (by rw [range_arc]; exact apex_notMem D hζ b)
    (by rw [range_arc]; exact hc)
  rw [range_arc] at h
  exact h.2

theorem isConnected_circ (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (i b : Bool) : IsConnected (circ D hζ i b) := by
  obtain ⟨e⟩ := circ_circle H hT i b
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The two de Sitter regions, indexed by the sign of `X`: `Φ (D′)` (`true`), `Φ (D_J)` (`false`),
`D_J = regionMinus`. -/
def reg (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)) (i : Bool) : Set (CSpace D hζ) :=
  cond i (Φ '' region hζ l) (Φ '' regionMinus hζ l)

/-- The classes of the band of `dS²` are in the surgered region. -/
theorem tor_bandDS_subset (H : IsCopyIso D hζ l Φ) :
    tor D hζ (orbitMk (Multiplicative ℤ) '' bandDS ζ) ⊆ Φ '' region hζ l := by
  rw [← image_i₁ H, ← PosposRegions.bandPart_eq, PosposRegions.region_eq]
  exact image_mono subset_union_left

/-- The photons of `photonCircle ζ true b` off the closed leaf are limits of the band of `dS²`. -/
theorem mem_closure_bandDS (b : Bool) {m : M₁ hζ hsTorusX_baseU}
    (hm : (m : Tor ζ) ∈ photonCircle ζ true b) :
    (m : Tor ζ) ∈ closure (orbitMk (Multiplicative ℤ) '' bandDS ζ) := by
  obtain ⟨x, ⟨hx, hX⟩, hxm⟩ := hm
  have hX' : 0 < hsTorusX x.val := by simpa [hsTorusSgn] using hX
  have hM : orbitMk (Multiplicative ℤ) x ∈ M₀ hζ := by
    rw [hxm]
    exact mem_M₀_of_overPos hζ m ⟨x, hxm, mem_closedDS_of_bdPiece hx, hX'⟩
  obtain ⟨s, hs⟩ := exists_arcM hζ hx hX' hM
  rw [← hxm, ← hs]
  have hO : IsOpen (((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo 0 (2 * ζ)) ∩
      {σ | 0 < hsTorusX σ}) :=
    (continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen isOpen_Ioo).inter
      (isOpen_lt continuous_const continuous_hsTorusX)
  have hp : PosposBothRegions.photonPt (s : ℝ) b ∈
      closure (HS.piece 2 .deSitter ∩ (((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo 0 (2 * ζ)) ∩
        {σ | 0 < hsTorusX σ})) := by
    refine hO.closure_inter ⟨mem_closure_deSitter (PosposBothAssembly.photonPt_mem' s b),
      ⟨PosposBothRegions.photonPt_mem_omega s b, ?_⟩,
      PosposBothRegions.hsTorusX_photonPt_pos s b⟩
    show hsTorusF (PosposBothRegions.photonPt s b) ∈ Ioo 0 (2 * ζ)
    rw [PosposBothRegions.hsTorusF_photonPt]
    exact s.2
  refine closure_mono ?_ (orbitMk_mem_closure (x := phT ζ s b) hp)
  refine image_mono fun y hy => ⟨?_, hy.1, hy.2.2⟩
  show hsTorusF (baseU : HS 2) < HSTorus.logF y ∧
    HSTorus.logF y < hsTorusF (baseU : HS 2) + 2 * ζ
  rw [hsTorusF_baseU, zero_add]
  exact hy.2.1.2

/-- **Each circle lies in the closures of its de Sitter region and of `ℍ²_b`.** -/
theorem circ_subset_closure (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (i b : Bool) : circ D hζ i b ⊆ closure (reg Φ i) ∩ closure ((CSurf D hζ).hypPart b) := by
  rw [hypPart_eq H (sing_subset_photonPart hT)]
  have h2 : ∀ i, tor D hζ (photonCircle ζ i b) ⊆
      closure (tor D hζ ((hsTorusQuotient hζ).hypPart b)) := fun i =>
    tor_subset_closure D hζ fun x hx => (photonCircle_subset_closure hζ i b hx).2
  cases i
  · refine subset_inter ?_ (h2 false)
    show _ ⊆ closure (Φ '' regionMinus hζ l)
    rw [image_regionMinus H]
    exact tor_subset_closure D hζ fun x hx => (photonCircle_subset_closure hζ false b hx).1
  · have h1 : tor D hζ (photonCircle ζ true b) ⊆ closure (reg Φ true) := by
      rintro _ ⟨m, hm, rfl⟩
      exact closure_mono (tor_bandDS_subset H) (c₁_mem_closure D hζ (mem_closure_bandDS b hm))
    have h := subset_inter h1 (h2 true)
    exact insert_subset ((isClosed_closure.inter isClosed_closure).closure_subset_iff.2 h
      (apex_mem_closure H hT b)) h

/-- **Adjacency (DEC-314 (a))** of each de Sitter region to each hyperbolic region. -/
theorem isAdjacentAlong (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n))
    (i b : Bool) :
    IsAdjacentAlong (CSurf D hζ) (reg Φ i) ((CSurf D hζ).hypPart b) (circ D hζ i b) := by
  have hc := isConnected_circ H hT i b
  obtain ⟨z, hz⟩ := hc.nonempty
  exact ⟨⟨z, (mem_photonPart_iff H hT z).2 ⟨i, b, hz⟩,
    ((circ_component H hT i b).2 hc.isPreconnected z hz).symm⟩, circ_circle H hT i b,
    circ_subset_closure H hT i b⟩

/-- Each de Sitter region misses the open side of the other sign. -/
theorem disjoint_reg_side (H : IsCopyIso D hζ l Φ) (i : Bool) :
    Disjoint (reg Φ i) (side D hζ (!i)) := by
  refine Set.disjoint_left.2 fun z hz hs => ?_
  cases i
  · have hz' : z ∈ Φ '' regionMinus hζ l := hz
    rw [image_regionMinus H] at hz'
    exact hs (tor_mono D hζ
      (Set.disjoint_left.1 (disjoint_dsReg_sideX (ζ := ζ) false)) hz')
  · obtain ⟨m, hm, rfl⟩ := hs
    have hm' : (m : Tor ζ) ∈ sideX ζ false := hm
    obtain ⟨p, hp, he⟩ := hz
    rw [← H.map_i₁] at he
    have hp' := H.injective he
    subst hp'
    have hO : OverPos (m : Tor ζ) := by
      rcases hp with hp | ⟨m', ⟨x, hx, hxm⟩, he'⟩
      · exact overPos_of_mem_range_i₂ hζ l m hp
      · have := (isOpenEmbedding_i₁ hζ l).injective he'
        subst this
        exact ⟨x, hxm, mem_closedDS_of_mem_deSitter hx.2.1, hx.2.2⟩
    obtain ⟨x, hxm, hxc, hX⟩ := hO
    rw [← hxm] at hm'
    exact notMem_sideX (i := true) hxc (by simpa [hsTorusSgn] using hX) hm'

/-- **The frontier of each de Sitter region** is the union of its past and its future circle. -/
theorem frontier_reg (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n)) (i : Bool) :
    frontier (reg Φ i) = circ D hζ i false ∪ circ D hζ i true := by
  have hΦ := (isRegIso H).isOpenEmbedding
  have hds := dsPart_eq H (sing_subset_photonPart (D := D) (hζ := hζ) hT)
  have hd := (disjoint_image_iff hΦ.injective).2 (disjoint_region hζ l)
  refine TorusAdjacent.frontier_eq (A := CSurf D hζ) (T := reg Φ) (Z := circ D hζ)
    (W := side D hζ) (fun i => ?_) (fun i => ?_) (fun i => ?_) (isOpen_side D hζ)
    (disjoint_reg_side H) (circ_subset_side D hζ)
    (fun i b z hz => (circ_subset_closure H hT i b hz).1)
    (mem_photonPart_iff H hT) i
  · cases i
    · rw [hds, union_comm]; rfl
    · exact hds
  · cases i
    · exact hΦ.isOpenMap _ (isOpen_regionMinus hζ l)
    · exact hΦ.isOpenMap _ (isOpen_region hζ l)
  · cases i
    · exact hd.symm
    · exact hd

/-- **The completed surface is connected.** -/
theorem connectedSpace (H : IsCopyIso D hζ l Φ) (hT : C.HasType (.lightlike false c n)) :
    ConnectedSpace (CSpace D hζ) := by
  have hph := sing_subset_photonPart (D := D) (hζ := hζ) hT
  have hΦ := (isRegIso H).isOpenEmbedding.continuous
  refine connectedSpace_of_circles (A := CSurf D hζ) (T := reg Φ) (Z := circ D hζ)
    (dsPart_eq H hph) (fun i => ?_) (fun b => ?_) (fun i b => (isConnected_circ H hT i b).nonempty)
    (circ_subset_closure H hT) (mem_photonPart_iff H hT)
  · cases i
    · exact ((PosposRegions.isConnected_regionMinus hζ l).image _ hΦ.continuousOn).isPreconnected
    · exact ((PosposRegions.isConnected_region hζ l).image _ hΦ.continuousOn).isPreconnected
  · exact ((CSurf D hζ).isConnected_of_mem_hypRegions (by
      rw [(hypRegions_eq H hph b).1]; rfl)).isPreconnected

/-- **The singular points on the circles**: `circS b` has exactly one, `x̄` (past) or `ȳ` (future);
`circJ b` has none. -/
theorem circ_inter_sing (H : IsCopyIso D hζ l Φ) (b : Bool) :
    circS D hζ b ∩ (CSurf D hζ).sing = {apex D hζ b} ∧ circJ D hζ b ∩ (CSurf D hζ).sing = ∅ := by
  have h : ∀ i, ∀ z ∈ tor D hζ (photonCircle ζ i b), z ∉ (CSurf D hζ).sing := fun i z hz =>
    (CSurf D hζ).regPiece_subset_compl_sing _ (tor_photonCircle_subset_regPiece H i b hz)
  constructor
  · ext z
    constructor
    · rintro ⟨rfl | hz, hs⟩
      · rfl
      · exact (h _ _ hz hs).elim
    · rintro rfl; exact ⟨Or.inl rfl, apex_mem_sing D hζ b⟩
  · exact eq_empty_of_forall_notMem fun z hz => h _ _ hz.1 hz.2

/-! ## 3. The compact leaves of `𝓕₂` in the surgered region, on the completed surface -/

/-- The compact `1`-leaves through the points of `Φ (D′)`. -/
def compactLeavesC (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)) : Set (Set (CSpace D hζ)) :=
  {L' | ∃ p ∈ Φ '' region hζ l, (CSurf D hζ).isoFolLeaf 1 p = L' ∧ IsCompact L'}

/-- **They are the images of those of `D′`** (`GX.PosposClosedLeaves.compactLeaves`). -/
theorem compactLeavesC_eq (H : IsCopyIso D hζ l Φ) :
    compactLeavesC Φ = image Φ '' PosposClosedLeaves.compactLeaves hζ l := by
  have hR := isRegIso H
  have hE := hR.isOpenEmbedding.isEmbedding
  have hleaf : ∀ p, Φ '' (Surf hζ l).isoFolLeaf 1 p = (CSurf D hζ).isoFolLeaf 1 (Φ p) :=
    PosposClosedLeaves.image_isoFolLeaf_of_target_regular hR.isIso (one_pow 2) hR.source_eq
      hR.target_eq
  ext L'
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl, hK⟩
    rw [← hleaf] at hK ⊢
    exact ⟨_, ⟨p, hp, rfl, hE.isCompact_iff.2 hK⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl, hK⟩, rfl⟩
    exact ⟨Φ p, ⟨p, hp, rfl⟩, (hleaf p).symm, hK.image hE.continuous⟩

/-- **The count on the completed surface**: `2`, `1`, `0` compact leaves of `𝓕₂` in `Φ (D′)` as `λ`
is `>`, `=`, `<` `−tanh(ζ/4)`. -/
theorem encard_compactLeavesC (H : IsCopyIso D hζ l Φ) :
    (-Real.tanh (ζ / 4) < l → (compactLeavesC Φ).encard = 2) ∧
    (l = -Real.tanh (ζ / 4) → (compactLeavesC Φ).encard = 1) ∧
    (l < -Real.tanh (ζ / 4) → (compactLeavesC Φ).encard = 0) := by
  rw [compactLeavesC_eq H, (H.injective.image_injective).encard_image]
  exact PosposClosedLeaves.encard_compactLeaves hζ l

end Surface

/-! ## 4. The assembly on one completed surface -/

section Assembly

/-- **The photon removed from each circle of `D_I`**: the closed leaf `K` meets the circle of sign
`b` of the torus in the class of `u₀` (`b = true`), of `−u₀` (`b = false`), which are `y` and `x` of
l.2165–2166 for `u₀ = [1 : 0]`; `circS` puts `ȳ`, `x̄` in their place. -/
theorem photonCircle_inter_K {ζ : ℝ} (b : Bool) :
    photonCircle ζ true b ∩ K ζ baseU = {orbitMk (Multiplicative ℤ) (phT ζ 0 b)} ∧
      (phT ζ 0 b).val = cond b (baseU : HS 2) (-(baseU : HS 2)) := by
  have h0 : (phT ζ 0 b).val = cond b (baseU : HS 2) (-(baseU : HS 2)) := by
    have h : HS.boost (1 : Fin 2) (0 / 2) • (baseU : HS 2) = baseU := by
      rw [zero_div, boost_one_zero, one_smul]
    cases b
    · exact congrArg (fun σ : HS 2 => -σ) h
    · exact h
  refine ⟨?_, h0⟩
  ext p
  constructor
  · rintro ⟨⟨x, ⟨hx, hX⟩, rfl⟩, y, hy, hyx⟩
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq hyx
    have hF := HSTorus.logF_smul n y
    have hy0 : HSTorus.logF y = 0 := by
      show hsTorusF y.val = 0
      rw [hsTorusF_of_mem_closure_leaf hy, hsTorusF_baseU]
    rw [hn, hy0, zero_add] at hF
    have h1 : x = n • phT ζ 0 b := by
      refine HSTorus.ext ?_
      rw [HSTorus.val_smul]
      refine (PosposBothAssembly.eq_photonPt hx (by simpa [hsTorusSgn] using hX)).trans ?_
      show PosposBothRegions.photonPt (HSTorus.logF x) b = _ • PosposBothRegions.photonPt 0 b
      rw [smul_photonPt, hF]
      congr 1; ring
    show orbitMk (Multiplicative ℤ) x = _
    rw [h1, orbitMk_smul]
  · rintro rfl
    refine ⟨⟨phT ζ 0 b, ⟨PosposBothAssembly.photonPt_mem' 0 b, ?_⟩, rfl⟩, phT ζ 0 b, ?_, rfl⟩
    · show 0 < hsTorusSgn true * hsTorusX (PosposBothRegions.photonPt 0 b)
      simpa [hsTorusSgn] using PosposBothRegions.hsTorusX_photonPt_pos 0 b
    · show (phT ζ 0 b).val ∈ closure (leafOver 1 (one_pow 2) baseU)
      rw [h0, closure_leafOver]
      cases b
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)

/-- **What is proved of one completed surface after the surgery in one component**, for one cut
chart `D` and one `Φ`: every clause is about the same `CSurf D hζ` and the same `Φ`. -/
structure Single {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
    {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ) (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)) : Prop where
  /-- `Φ` is an HS-isomorphism of the surgered surface onto the completed one minus `{x̄, ȳ}`, the
  identity on the torus minus the closed leaf -/
  isCopyIso : IsCopyIso D hζ l Φ
  /-- the link of `x̄` is light-like of degree `2` at a point of `∂ℍ²₋`, of the library's positive
  sign iff `λ < 0` -/
  hasType : C.HasType (.lightlike false (decide (l < 0)) 2)
  compactSpace : CompactSpace (CSpace D hζ)
  t2Space : T2Space (CSpace D hζ)
  /-- **connected** -/
  connectedSpace : ConnectedSpace (CSpace D hζ)
  isSingularHSSurface : IsSingularHSSurface (CSpace D hζ) (CSurf D hζ)
  sing_eq : (CSurf D hζ).sing = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}
  xBar_ne_yBar : D.xBar hζ hsTorusX_baseU ≠ D.yBar hζ hsTorusX_baseU
  /-- the links at `p̄` of `x̄` and `ȳ` -/
  isApexLink : (CSurf D hζ).IsApexLink (D.xBar hζ hsTorusX_baseU) C ∧
    (CSurf D hζ).IsApexLink (D.yBar hζ hsTorusX_baseU) C.antipode
  /-- `x̄` and `ȳ` are photons -/
  sing_subset : (CSurf D hζ).sing ⊆ (CSurf D hζ).photonPart
  /-- **positivity of record** (DEC-250 (b)) -/
  isPositiveGlue_iff : (CSurf D hζ).IsPositiveGlue ↔ 0 < l
  /-- the library's other convention, opposite at light-like points -/
  isPositive_iff : (CSurf D hζ).IsPositive ↔ l < 0
  /-- **the de Sitter regions**: the surgered one and the other one -/
  dsRegions_eq : (CSurf D hζ).dsRegions = {Φ '' region hζ l, Φ '' regionMinus hζ l}
  ds_ne : Φ '' region hζ l ≠ Φ '' regionMinus hζ l
  /-- the other one is an annulus -/
  regionMinus_annulus : Nonempty (↥(Φ '' regionMinus hζ l) ≃ₜ Circle × ℝ)
  /-- **one hyperbolic region of each sign**, an annulus -/
  hypRegions_eq : ∀ b, (CSurf D hζ).hypRegions b = {(CSurf D hζ).hypPart b} ∧
    ((CSurf D hζ).hypPart b).Nonempty ∧ Nonempty ((CSurf D hζ).hypPart b ≃ₜ Circle × ℝ)
  /-- the photons are those of the four circles, pairwise disjoint -/
  mem_photonPart : ∀ z, z ∈ (CSurf D hζ).photonPart ↔ ∃ b, z ∈ circS D hζ b ∨ z ∈ circJ D hζ b
  disjoint : Disjoint (circS D hζ false) (circS D hζ true) ∧
    Disjoint (circJ D hζ false) (circJ D hζ true) ∧ ∀ b b', Disjoint (circS D hζ b) (circJ D hζ b')
  /-- **the surgered region** is adjacent (DEC-314 (a)) to the hyperbolic region of sign `b` along
  the circle `circS b` … -/
  adjacent_region : ∀ b,
    IsAdjacentAlong (CSurf D hζ) (Φ '' region hζ l) ((CSurf D hζ).hypPart b) (circS D hζ b)
  /-- … the past circle has the one singular point `x̄`, the future one the one singular point
  `ȳ` … -/
  circS_inter_sing : circS D hζ false ∩ (CSurf D hζ).sing = {D.xBar hζ hsTorusX_baseU} ∧
    circS D hζ true ∩ (CSurf D hζ).sing = {D.yBar hζ hsTorusX_baseU}
  /-- … and **its boundary is exactly the union of the two** -/
  frontier_region : frontier (Φ '' region hζ l) = circS D hζ false ∪ circS D hζ true
  /-- **the other region** is adjacent to the hyperbolic region of sign `b` along `circJ b` … -/
  adjacent_regionMinus : ∀ b,
    IsAdjacentAlong (CSurf D hζ) (Φ '' regionMinus hζ l) ((CSurf D hζ).hypPart b) (circJ D hζ b)
  /-- … a circle without singular point … -/
  circJ_inter_sing : ∀ b, circJ D hζ b ∩ (CSurf D hζ).sing = ∅
  /-- … and its boundary is the union of the two -/
  frontier_regionMinus : frontier (Φ '' regionMinus hζ l) = circJ D hζ false ∪ circJ D hζ true
  /-- **the compact leaves of `𝓕₂` in the surgered region**: none for `λ < −tanh(ζ/4)` … -/
  not_isCompact_leaf : l < -Real.tanh (ζ / 4) → ∀ p ∈ Φ '' region hζ l,
    ¬ IsCompact ((CSurf D hζ).isoFolLeaf 1 p)
  /-- … exactly two for `λ > −tanh(ζ/4)`, one for `λ = −tanh(ζ/4)` … -/
  encard_compactLeaves : (-Real.tanh (ζ / 4) < l → (compactLeavesC Φ).encard = 2) ∧
    (l = -Real.tanh (ζ / 4) → (compactLeavesC Φ).encard = 1)
  /-- … each a closed causal curve, contained in the region -/
  isCCCLeaf : ∀ L' ∈ compactLeavesC Φ,
    PosposClosedLeaves.IsCCCLeaf (CSurf D hζ) L' ∧ L' ⊆ Φ '' region hζ l
  /-- no closed causal curve meets the surgered region for `λ < −tanh(ζ/4)` -/
  ccc_avoids : l < -Real.tanh (ζ / 4) → ∀ γ : ℝ → CSpace D hζ,
    (CSurf D hζ).IsClosedCausalCurve γ → ∀ s, γ s ∉ Φ '' region hζ l

/-- **The clauses hold for every cut chart `D` and every `Φ`** as in `IsCopyIso`, once the link `C`
has the type that `λ` prescribes. -/
theorem single {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
    {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} (hl0 : l ≠ 0)
    {Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)} (H : IsCopyIso D hζ l Φ)
    (hT : C.HasType (.lightlike false (decide (l < 0)) 2)) : Single D hζ l Φ := by
  have hph := sing_subset_photonPart (D := D) (hζ := hζ) hT
  have hR := isRegIso H
  obtain ⟨hg, hp⟩ := isPositive_iff_sign (D := D) (hζ := hζ) hT
  have hcount := encard_compactLeavesC H
  have hd : ∀ {i b i' b'}, (i, b) ≠ (i', b') → Disjoint (circ D hζ i b) (circ D hζ i' b') :=
    disjoint_circ H hT
  exact
    { isCopyIso := H
      hasType := hT
      compactSpace := D.compactSpace hζ hsTorusX_baseU
      t2Space := D.t2Space hζ hsTorusX_baseU
      connectedSpace := PosposSingleAssembly.connectedSpace H hT
      isSingularHSSurface := D.isSingularHSSurface hζ hsTorusX_baseU
      sing_eq := D.completed_sing hζ hsTorusX_baseU
      xBar_ne_yBar := D.xBar_ne_yBar hζ hsTorusX_baseU
      isApexLink := ⟨D.isApexLink_xBar hζ hsTorusX_baseU, D.isApexLink_yBar hζ hsTorusX_baseU⟩
      sing_subset := hph
      isPositiveGlue_iff := hg.trans (by
        rw [decide_eq_false_iff_not, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h hl0.symm, le_of_lt⟩)
      isPositive_iff := hp.trans decide_eq_true_iff
      dsRegions_eq := (PosposSingleAssembly.dsRegions_eq H hph).1
      ds_ne := (PosposSingleAssembly.dsRegions_eq H hph).2
      regionMinus_annulus := ⟨(hR.isOpenEmbedding.isEmbedding.homeomorphImage _).symm.trans
        (PosposRegions.regionMinusAnnulus hζ l)⟩
      hypRegions_eq := PosposSingleAssembly.hypRegions_eq H hph
      mem_photonPart := fun z => by
        rw [mem_photonPart_iff H hT, Bool.exists_bool]
        simp only [Bool.exists_bool]
        show (z ∈ circJ D hζ false ∨ z ∈ circJ D hζ true) ∨
          (z ∈ circS D hζ false ∨ z ∈ circS D hζ true) ↔ _
        tauto
      disjoint := ⟨hd (i := true) (i' := true) (by decide),
        hd (i := false) (i' := false) (by decide),
        fun b b' => hd (i := true) (i' := false) (by simp)⟩
      adjacent_region := PosposSingleAssembly.isAdjacentAlong H hT true
      circS_inter_sing := ⟨(circ_inter_sing H false).1, (circ_inter_sing H true).1⟩
      frontier_region := frontier_reg H hT true
      adjacent_regionMinus := PosposSingleAssembly.isAdjacentAlong H hT false
      circJ_inter_sing := fun b => (circ_inter_sing H b).2
      frontier_regionMinus := frontier_reg H hT false
      not_isCompact_leaf := fun hl p hp hK => by
        have h : (CSurf D hζ).isoFolLeaf 1 p ∈ compactLeavesC Φ := ⟨p, hp, rfl, hK⟩
        rw [Set.encard_eq_zero.1 (hcount.2.2 hl)] at h
        exact h
      encard_compactLeaves := ⟨hcount.1, hcount.2.1⟩
      isCCCLeaf := fun L' hL' => by
        rw [compactLeavesC_eq H] at hL'
        obtain ⟨L₀, hL₀, rfl⟩ := hL'
        obtain ⟨h1, h2⟩ := PosposClosedLeaves.isCCCLeaf_of_mem_compactLeaves hL₀
        exact ⟨h1.image hR.isIso hR.source_eq hR.target_eq, image_mono h2⟩
      ccc_avoids := fun hl => ccc_avoids_image hζ hl _ Φ hR.source_eq hR.target_eq hR.isIso }

/-- **A photon of sign `b` in the closure of the surgered region lies on the circle `circS b`** of
its boundary (and not on that of the other region). -/
theorem Single.end_mem_circS {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {D : CutChart C baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
    {Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)} (S : Single D hζ l Φ) (b : Bool)
    {q : CSpace D hζ} (hq : q ∈ (CSurf D hζ).regPiece (bdPiece b))
    (hc : q ∈ closure (Φ '' region hζ l)) : q ∈ circS D hζ b := by
  have hne : ∀ P, q ∈ (CSurf D hζ).regPiece P → bdPiece b = P := fun P hP => by
    by_contra h
    exact Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece h) hq hP
  have hnot : q ∉ Φ '' region hζ l := fun h => by
    have hds : q ∈ (CSurf D hζ).dsPart := by
      rw [dsPart_eq S.isCopyIso S.sing_subset]; exact Or.inl h
    exact (mem_photonPart_iff_regPiece
      ((CSurf D hζ).regPiece_subset_compl_sing _ hq)).2 ⟨b, hq⟩ (Or.inr hds)
  have ho : IsOpen (Φ '' region hζ l) :=
    (isRegIso S.isCopyIso).isOpenEmbedding.isOpenMap _ (isOpen_region hζ l)
  have hf : q ∈ frontier (Φ '' region hζ l) := by rw [ho.frontier_eq]; exact ⟨hc, hnot⟩
  rw [S.frontier_region] at hf
  have key : ∀ b', q ∈ circS D hζ b' → b' = b := by
    rintro b' (rfl | h)
    · exact ((CSurf D hζ).regPiece_subset_compl_sing _ hq (apex_mem_sing D hζ b')).elim
    · have := hne _ (tor_photonCircle_subset_regPiece S.isCopyIso true b' h)
      cases b <;> cases b' <;> first | rfl | exact absurd this (by decide)
  rcases hf with h | h
  · rw [← key _ h]; exact h
  · rw [← key _ h]; exact h

/-- **The leaf of `𝓕₂` through `p` joins the two boundary circles of the surgered region**
(l.2170–2171, reading DEC-316): there are `q₁` on the past circle `circS false` and `q₂` on the
future circle `circS true`, which may be `x̄` and `ȳ`, and two families of points of the leaf
`isoFolLeaf 1 p`, contained in the region: `c t`, `t ∈ ]a, b]`, before `p` and increasing along
`𝓕₂`, which tends to `q₁` as `t ↓ a`; `c t`, `t ∈ [a, b[`, after `p` and increasing, which tends to
`q₂` as `t ↑ b`. The continuity of the two families is not required. -/
def JoinsCircles {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
    {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ))
    (p : CSpace D hζ) : Prop :=
  ∃ q₁ ∈ circS D hζ false, ∃ q₂ ∈ circS D hζ true,
    (∃ (c : ℝ → CSpace D hζ) (a b : ℝ), a < b ∧
      (∀ t ∈ Ioc a b, c t ∈ (CSurf D hζ).isoFolLeaf 1 p ∩ Φ '' region hζ l ∧
        (CSurf D hζ).IsoFutLeafRel 1 (c t) p) ∧
      (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' → (CSurf D hζ).IsoFutLeafRel 1 (c t) (c t')) ∧
      Tendsto c (𝓝[>] a) (𝓝 q₁)) ∧
    ∃ (c : ℝ → CSpace D hζ) (a b : ℝ), a < b ∧
      (∀ t ∈ Ico a b, c t ∈ (CSurf D hζ).isoFolLeaf 1 p ∩ Φ '' region hζ l ∧
        (CSurf D hζ).IsoFutLeafRel 1 p (c t)) ∧
      (∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' → (CSurf D hζ).IsoFutLeafRel 1 (c t) (c t')) ∧
      Tendsto c (𝓝[<] b) (𝓝 q₂)

/-- **Every leaf of `𝓕₂` in the surgered region joins the two boundary circles of that region**,
for `λ < −tanh(ζ/4)`, on the completed surface (l.2170–2171): for **every** `D` over a link at `x =
−u₀` and every `Φ` with `Single D hζ λ Φ`. The rays are those of
`GX.PosposLeafEvery.region_leaf_every_completed`; their ends are placed by `Single.end_mem_circS`.
-/
theorem Single.leaf_joins_circles {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
    {D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
    {Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)} (S : Single D hζ l Φ)
    (hl : l < -Real.tanh (ζ / 4)) {p : CSpace D hζ} (hp : p ∈ Φ '' region hζ l) :
    JoinsCircles D hζ Φ p := by
  have H := S.isCopyIso
  have hR := isRegIso H
  have hΦ := hR.isOpenEmbedding.continuous
  obtain ⟨φ, -, hφm, hφ⟩ := exists_conj hζ hl
  obtain ⟨p, hp, rfl⟩ := hp
  have hmap : ∀ {x y}, (Surf hζ l).IsoFutLeafRel 1 x y →
      (CSurf D hζ).IsoFutLeafRel 1 (Φ x) (Φ y) := fun h =>
    hR.isIso.isoFutLeafRel_map (one_pow 2) hR.source_eq h
  -- a past ray and a future ray, with their limits
  have past : ∀ (c : ℝ → Sp hζ l) (a b : ℝ) (q : CSpace D hζ),
      PosposLeafEvery.PastRay hζ hsTorusX_baseU (parab_smul_baseU l) p c a b →
      Tendsto (Φ ∘ c) (𝓝[>] a) (𝓝 q) → q ∈ closure (Φ '' region hζ l) ∧
      ∃ (c : ℝ → CSpace D hζ) (a b : ℝ), a < b ∧
        (∀ t ∈ Ioc a b, c t ∈ (CSurf D hζ).isoFolLeaf 1 (Φ p) ∩ Φ '' region hζ l ∧
          (CSurf D hζ).IsoFutLeafRel 1 (c t) (Φ p)) ∧
        (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' → (CSurf D hζ).IsoFutLeafRel 1 (c t) (c t')) ∧
        Tendsto c (𝓝[>] a) (𝓝 q) := by
    intro c a b q hc hq
    have hreg : ∀ t ∈ Ioc a b, c t ∈ region hζ l := fun t ht => by
      obtain ⟨⟨K, -, -, hK, hy, -⟩, -⟩ :=
        PosposLeafEvery.rel_spec hζ hφm hφ (hc.rel t ht) (Or.inr hp)
      exact hK hy
    refine ⟨mem_closure_of_tendsto hq ?_, Φ ∘ c, a, b, hc.lt, fun t ht => ⟨⟨?_, _, hreg t ht, rfl⟩,
      hmap (hc.rel t ht)⟩, fun t ht t' ht' h => hmap (hc.mono t ht t' ht' h), hq⟩
    · filter_upwards [Ioc_mem_nhdsGT hc.lt] with t ht
      exact ⟨_, hreg t ht, rfl⟩
    · exact SingularHSStructure.isoLeafRel_symm (one_pow 2) (hmap (hc.rel t ht)).isoLeafRel
  have future : ∀ (c : ℝ → Sp hζ l) (a b : ℝ) (q : CSpace D hζ),
      PosposLeafEvery.FutRay hζ hsTorusX_baseU (parab_smul_baseU l) p c a b →
      Tendsto (Φ ∘ c) (𝓝[<] b) (𝓝 q) → q ∈ closure (Φ '' region hζ l) ∧
      ∃ (c : ℝ → CSpace D hζ) (a b : ℝ), a < b ∧
        (∀ t ∈ Ico a b, c t ∈ (CSurf D hζ).isoFolLeaf 1 (Φ p) ∩ Φ '' region hζ l ∧
          (CSurf D hζ).IsoFutLeafRel 1 (Φ p) (c t)) ∧
        (∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' → (CSurf D hζ).IsoFutLeafRel 1 (c t) (c t')) ∧
        Tendsto c (𝓝[<] b) (𝓝 q) := by
    intro c a b q hc hq
    have hreg : ∀ t ∈ Ico a b, c t ∈ region hζ l := fun t ht => by
      obtain ⟨⟨K, -, -, hK, -, hy, -⟩, -⟩ :=
        PosposLeafEvery.rel_spec hζ hφm hφ (hc.rel t ht) (Or.inl hp)
      exact hK hy
    refine ⟨mem_closure_of_tendsto hq ?_, Φ ∘ c, a, b, hc.lt, fun t ht => ⟨⟨?_, _, hreg t ht, rfl⟩,
      hmap (hc.rel t ht)⟩, fun t ht t' ht' h => hmap (hc.mono t ht t' ht' h), hq⟩
    · filter_upwards [Ico_mem_nhdsLT hc.lt] with t ht
      exact ⟨_, hreg t ht, rfl⟩
    · exact (hmap (hc.rel t ht)).isoLeafRel
  have hpc : ∀ {q : Sp hζ l} {P : HSPiece}, q ∈ (Surf hζ l).regPiece P →
      Φ q ∈ (CSurf D hζ).regPiece P := fun h => by rw [hR.regPiece_eq]; exact ⟨_, h, rfl⟩
  obtain ⟨q₁, hq₁, h₁⟩ : ∃ q₁ ∈ circS D hζ false, ∃ (c : ℝ → CSpace D hζ) (a b : ℝ), a < b ∧
      (∀ t ∈ Ioc a b, c t ∈ (CSurf D hζ).isoFolLeaf 1 (Φ p) ∩ Φ '' region hζ l ∧
        (CSurf D hζ).IsoFutLeafRel 1 (c t) (Φ p)) ∧
      (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' → (CSurf D hζ).IsoFutLeafRel 1 (c t) (c t')) ∧
      Tendsto c (𝓝[>] a) (𝓝 q₁) := by
    rcases PosposLeafEvery.region_past hζ hl hp with ⟨q, hq, c, a, b, hc, hT⟩ |
      ⟨-, t₀, t₂, tb, ht₀, ht₀u, -, -, -, -, he⟩
    · obtain ⟨h1, h2⟩ := past c a b (Φ q) hc ((hΦ.tendsto q).comp hT)
      exact ⟨_, S.end_mem_circS false (hpc hq) h1, h2⟩
    · exact ⟨_, Or.inl rfl, (past _ _ _ _ (he p)
        (PosposLeafEvery.tendsto_xBar D hζ H.map_i₁ ht₀ ht₀u p)).2⟩
  obtain ⟨q₂, hq₂, h₂⟩ : ∃ q₂ ∈ circS D hζ true, ∃ (c : ℝ → CSpace D hζ) (a b : ℝ), a < b ∧
      (∀ t ∈ Ico a b, c t ∈ (CSurf D hζ).isoFolLeaf 1 (Φ p) ∩ Φ '' region hζ l ∧
        (CSurf D hζ).IsoFutLeafRel 1 (Φ p) (c t)) ∧
      (∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' → (CSurf D hζ).IsoFutLeafRel 1 (c t) (c t')) ∧
      Tendsto c (𝓝[<] b) (𝓝 q₂) := by
    rcases PosposLeafEvery.region_future hζ hl hp with ⟨q, hq, c, a, b, hc, hT⟩ |
      ⟨-, t₀, t₂, ta, -, -, ht₂, ht₂u, -, -, he⟩
    · obtain ⟨h1, h2⟩ := future c a b (Φ q) hc ((hΦ.tendsto q).comp hT)
      exact ⟨_, S.end_mem_circS true (hpc hq) h1, h2⟩
    · exact ⟨_, Or.inl rfl, (future _ _ _ _ (he p)
        (PosposLeafEvery.tendsto_yBar D hζ H.map_i₁ ht₂ ht₂u p)).2⟩
  exact ⟨q₁, hq₁, q₂, hq₂, h₁, h₂⟩

/-- **T-bbs-pospos-single-completed (B)**, for every `ζ > 0` and `λ ≠ 0`: one link `C` of `P_λ` at
`−u₀` (lifted holonomy `δ² g`, `g` the lift with a fixed point of the parabolic `gammaPar λ`), one
cut chart `D` and one `Φ` for which every clause of `Single` holds, and for which every leaf of
`𝓕₂` in the surgered region joins its two boundary circles when `λ < −tanh(ζ/4)` (`JoinsCircles`).
-/
theorem pospos_single_assembly {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (θ : TpHS xPt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (Dv : ℝ → ℝ) (g : GTilde), IsOrientedTangent xPt θ ∧
      (∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g) ∧
      ∃ (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU)
        (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)), Single D hζ l Φ ∧
        (l < -Real.tanh (ζ / 4) → ∀ p ∈ Φ '' region hζ l, JoinsCircles D hζ Φ p) := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, h1, h2, D, -, -, -, Φ, hsrc, htgt, hiso,
    hι, -⟩ := PosposIso.pospos_complete_iso hζ hl0
  have S : Single D hζ l Φ := single hl0 ⟨hsrc, htgt, hiso, hι⟩ (by
    rcases lt_or_gt_of_ne hl0 with hl | hl
    · rw [decide_eq_true hl]; exact h1.2 hl
    · rw [decide_eq_false hl.not_gt]; exact h2.2 hl)
  exact ⟨L, inferInstance, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, D, Φ, S,
    fun hl _ hp => S.leaf_joins_circles hl hp⟩

/-- **Instances** `ζ = 1`: at `λ = 1` one completed surface with every clause, positive in the
convention of record (`IsPositiveGlue`), not in the library's (`IsPositive`), with two compact
leaves of `𝓕₂` in the surgered region; at `λ = −1` one with every clause, positive in the library's
convention and not in that of record, where the surgered region has no compact leaf of `𝓕₂` and
every leaf of `𝓕₂` in it joins its two boundary circles. -/
theorem single_one_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp one_pos 1) (CSpace D one_pos)),
      Single D one_pos 1 Φ ∧ (CSurf D one_pos).IsPositiveGlue ∧ ¬ (CSurf D one_pos).IsPositive ∧
        (compactLeavesC Φ).encard = 2) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp one_pos (-1)) (CSpace D one_pos)),
      Single D one_pos (-1) Φ ∧ ¬ (CSurf D one_pos).IsPositiveGlue ∧ (CSurf D one_pos).IsPositive ∧
        ∀ p ∈ Φ '' region one_pos (-1), ¬ IsCompact ((CSurf D one_pos).isoFolLeaf 1 p) ∧
          JoinsCircles D one_pos Φ p := by
  have h₁ : (-1 : ℝ) < -Real.tanh (1 / 4) := by
    have := Pospos.tanh_quarter_one_lt_one
    linarith
  have h₂ : -Real.tanh (1 / 4) < (1 : ℝ) := by
    have := Pospos.tanh_quarter_pos (ζ := 1) one_pos
    linarith
  constructor
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, Φ, h, -⟩ :=
      pospos_single_assembly one_pos (by norm_num : (1 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, Φ, h, h.isPositiveGlue_iff.2 one_pos,
      fun hp => absurd (h.isPositive_iff.1 hp) (by norm_num), h.encard_compactLeaves.1 h₂⟩
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, Φ, h, h'⟩ :=
      pospos_single_assembly one_pos (by norm_num : (-1 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, Φ, h, fun hp => absurd (h.isPositiveGlue_iff.1 hp) (by norm_num),
      h.isPositive_iff.2 (by norm_num),
      fun p hp => ⟨h.not_isCompact_leaf h₁ p hp, h' h₁ p hp⟩⟩

end Assembly

end PosposSingleAssembly

end GX
