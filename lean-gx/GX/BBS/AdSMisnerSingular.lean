import GX.BBS.AdSWedgeGlue
import GX.BBS.AdSTachyonSpacelikeWedge

/-!
# The Misner gluing (BBS § 3.7): the wedge `V` between two space-like half-planes `S₁`, `S₂` of common boundary `c`, with `S₁` glued to `S₂` by a boost, is a singular AdS spacetime with one singular line, `c`, a Misner line, space-like of degree 0; the whole space is isomorphic to `e(𝔢(L))`

Target `T-bbs-ads-wedge-chart`, part `V` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, § 3.7, l.1351–1363. No label is marked. 0 `sorry`, standard axioms only.

> Let $S_1$, $S_2$ be two space-like half-planes with common boundary as appearing in the second version of definition of tachyons
> in the previous section. Now, instead of removing the intersection $V$ between the future of $S_1$ and the past of $S_2$, keep it
> and remove the other part (the main part!) of $\uAdS_3$. Glue its two boundary components $S_1$, $S_2$ by an AdS-isometry fixing $c$
> pointwise. The reader will easily convince himself that the resulting spacetime contains a space-like line of degree $0$,
> i.e. what we have called a Misner singular line. (l.1351–1355) […] they are surrounded by CTC (footnote, l.1358)

## Main declarations

`c̃ = GX.adsInstLift`; `S_x = GX.ShiftQuotient.misnerHalfPlane x`, the points of rapidity `x` of `{|θ| < π/2, |t| < y₂}`; `S₁ = S_a`, `S₂ = S_{a+ζ}`, all
`a`, all `ζ > 0`; `V = GX.WedgeGlue.misnerWedge a (a + ζ) = I⁺(S₁) ∩ I⁻(S₂)`; `Φ_ζ` the boost of rapidity `ζ`. In `GX.MisnerWedge`:

* **The space** `Space a ζ`, the quotient of `closure V` by `p ∼ Φ_ζ p`, `p ∈ S₁`, and **its structure** `str a hζ`: the glued regular structure of the
  complement of `c` (`GX.WedgeGlue.IsSlabGlue.regStr`), carried by the inclusion.
* **The statement: `misnerWedge_singular`.** The space is a singular AdS spacetime, also in the literal form; its singular set is `c = line a ζ`, a
  closed embedded line, which is a singular line that contains every other; no interaction. The line type is `.misner`, and **every** link of
  a point of `c`, in any local model, has type `.misner`, degree `0`, `i⁺(L) = i⁻(L) = ∅`. No point of `c` is regular in fact. The structure is
  determined by its regular part, and (`str_unique_of_glue`) by the class map on `V` and the gluing map on one strip around `S₁`. Every point off
  `c` is on a closed time-like curve, and every neighbourhood of a point of `c` contains one.
* **The link: `IsLine`, `exists_isLine`**: at `p = (0; 1, 0)`, the arc of the directions `(sinh x; 0, cosh x)` of the `S_x`, `a ≤ x ≤ a + ζ`, glued along
  its ends. **`isIso_lineChart`**: for each such `L` the cone chart is an isomorphism from the whole of `e(𝔢(L))` onto the whole space, since `closure V`
  lies in the image of one cone chart of `ũAdS₃`, the sheet `|θ| < π`, `x₀ > −1` (`closure_subset_range`); so it is homeomorphic to `ℝ³` (`nonempty_homeo_R3`).
* **Instance** `misnerWedge_instance`, `a = 0`, `ζ = 1`.

General, used also for the wedge `W` (`GX.BBS.AdSExtremeSingular`):

* `GX.GammaLinkCircle.DevData.IsGlueLine.leafHomeo`, `leafChart`: the cone chart along a line, for every closed set glued along a face
  (`GX.AdSPhotonSpace.IsLeafGlue`). `GX.GammaLinkCircle.DevData.IsGlueLine.lineHomeo` asks for the outside of a wedge (`IsSlopeGlue`).
* `GX.WedgeGlue.IsSlabGlue`: the structure `spaceStr` on a glued slab, `isIso_lineChart`, the two uniqueness theorems `spaceStr_unique`,
  `spaceStr_unique_of_glue`, and `singular_of_lines`: cone charts along the lines give all the clauses above that do not name a type.
* `GX.exists_arc_devData`: the circle of degree `0` of an arc of directions glued along its ends, at any `p` with `Q(p) ≥ 0`, with developing
  data that begin at either end.

## Hypothesis checklist: l.1351–1358, sentence by sentence

| BBS | here |
|---|---|
| « two space-like half-planes with common boundary as appearing in the second version of definition of tachyons » (l.1351–1352) | ⚠ `S_a`, `S_{a+ζ}` with boundary the geodesic of record `c̃`, on its side `y₂ > 0`, `S₂` in the future of `S₁` (l.1271–1272); that they have boundary `c̃` and are acausal is `GX.SpacelikeWedge.surgery_printed`; SCOPE (a) |
| « `V` between the future of `S₁` and the past of `S₂`, keep it » (l.1352–1353) | ✓ chronological future and past, in `ũAdS₃` |
| « Glue its two boundary components » (l.1353–1354) | ⚠ reading: the quotient of `closure V`, which contains `c`, of record by DEC-372 (a); the topological boundary of `V` is `S₁ ∪ S₂ ∪ c̃`, connected |
| « by an AdS-isometry fixing `c` pointwise » (l.1354) | ✓ `Φ_ζ`, the only choice in `G₋₁` (`GX.SpacelikeWedge.glue_unique`); by hand, the other isometry reverses the time and is equal to `Φ_ζ` on `S₁` |
| « contains a space-like line of degree `0` » (l.1354–1355) | ✓ exactly one, `c`; every link |
| « what we have called a Misner singular line » (l.1355, l.876–878) | ✓ `.misner`; the developed directions are space-like, `i^±(L) = ∅` |
| « surrounded by CTC » (l.1358, l.1059–1060) | ✓ near every point of `c`, and through every point off `c`; the curves go from `S₁` up to `S₂`, along the boosts |

## SCOPE (disclosed)

* **(a) Normalisation.** The geodesic of record and its side `|t| < y₂`. For every `c` and every two such half-planes:
  `GX.GeneralLine.HalfPlanes.misner_singular` (`GX.BBS.AdSGeneralLine`).
* **(b) The structure is a choice**, of record by DEC-372 (b), defined by its regular part. The two uniqueness theorems say what the choice is: the inclusion of the
  regular part, or the two gluing maps, are embeddings. That `c` is singular is not part of it.
* **(c)** The degree is `0`, so there is no sign to state, and OQ-179 is not concerned. `.misner` does not record the chirality of `L`
  (`GX.GammaLinkCircle.IsMisnerOf`), which is not computed. That `c` has no future and no past (l.1059) is not
  stated here; it follows from the line type by `GX.SingularChartStructure.HasLineType.hasNoFuture_iff` (`GX.BBS.ClassisingPrinted`).
* **(d)** Not here: l.1357 and l.1359–1363 (the name, the Minkowski background, the 3+1 analogue); that the closed curves go once round `c` (by hand);
  a time orientation of the space.
* **(e)** The glued wedge `W` (l.1450–1453) is `GX.BBS.AdSExtremeSingular`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `IsClosedMap.isQuotientMap`, `intermediate_value_Icc`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSPhotonSpace ShiftQuotient HSCheminsing

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The cone chart along a line of a glued closed set, from the gluing alone -/

section Leaf

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {F P Λ : Set (AdSCover 2)}
  {σ : AdSCover 2 ≃ₜ AdSCover 2} {Φ : 𝕄 → AdSCover 2}

namespace GammaLinkCircle.DevData.IsGlueLine

variable (H : Δ.IsGlueLine F P Λ σ Φ) (hL : IsLeafGlue F P σ) (hΛ : Λ ⊆ F)

include H hΛ in
theorem leaf_mem_F {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) : Φ (Δ.suspDev q) ∈ F := by
  rcases (suspDev_nonneg q).lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev h
    exact (H.image _ h1).2 (h2 ▸ mem_image_of_mem _ hq)
  · refine hΛ ((H.axis _).2 ?_)
    rw [Δ.suspDev_of_eq_zero h.symm]
    exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩

/-- **The class of the developed point** of a parameter of the period. -/
def leafPt {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) : LeafQuot F P σ :=
  cls F P σ ⟨Φ (Δ.suspDev q), H.leaf_mem_F hΛ hq⟩

include hL in
/-- The two ends of the period have one class. -/
theorem leafPt_ends (t : Icc (0 : ℝ) π) (r : ℝ≥0) :
    H.leafPt hΛ (q := ((0, t), r)) zero_mem_period = H.leafPt hΛ (q := ((1, t), r)) one_mem_period := by
  rcases (suspDev_nonneg (((0 : ℝ), t), r)).lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev (q := ((0, t), r)) h
    refine (hL.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨(H.face _).2 ⟨h1, h2⟩, ?_⟩))
    show Φ (Δ.suspDev ((1, t), r)) = σ (Φ _)
    rw [H.glue, ← Δ.suspDev_add_one, zero_add]
  · refine congrArg (cls F P σ) (Subtype.ext (congrArg Φ ?_))
    rw [Δ.suspDev_of_eq_zero (q := (((0 : ℝ), t), r)) h.symm, Δ.suspDev_of_eq_zero (q := (((1 : ℝ), t), r)) h.symm]

include hL in
/-- **The fibres over a period**: two points of the period have the same coordinates in `e(𝔢(L))` iff their developed points have
one class. -/
theorem suspPt_eq_iff_leafPt {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1)
    (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1) : Δ.suspPt q = Δ.suspPt q' ↔ H.leafPt hΛ hq = H.leafPt hΛ hq' := by
  have hpt : ∀ {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1),
      q = q' → H.leafPt hΛ hq = H.leafPt hΛ hq' := by rintro q _ - - rfl; rfl
  have hdev : ∀ {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1),
      Δ.suspDev q = Δ.suspDev q' → H.leafPt hΛ hq = H.leafPt hΛ hq' := fun _ _ e =>
    congrArg (cls F P σ) (Subtype.ext (congrArg Φ e))
  constructor
  · intro e
    rcases (Δ.suspPt_eq_iff _ _).1 e with ⟨h1, h2⟩ | ⟨h1, ⟨⟨n, hn⟩, h2⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · refine hdev _ _ ?_; rw [suspDev, suspDev, h1, h2]; simp
    · obtain ⟨⟨s, t⟩, r⟩ := q
      obtain ⟨⟨s', t'⟩, r'⟩ := q'
      simp only at h1 h2 hn hq hq'
      subst h1 h2
      have e1 : (-2 : ℝ) < n := by linarith [hq.2, hq'.1]
      have e2 : (n : ℝ) < 2 := by linarith [hq.1, hq'.2]
      have e1 : (-2 : ℤ) < n := by exact_mod_cast e1
      have e2 : n < (2 : ℤ) := by exact_mod_cast e2
      obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      · have hs : s = 1 := by push_cast at hn; linarith [hq.2, hq'.1]
        have hs' : s' = 0 := by push_cast at hn; linarith [hq.2, hq'.1]
        subst hs hs'; exact (H.leafPt_ends hL hΛ t r).symm
      · refine hpt _ _ ?_; rw [hn]; simp
      · have hs : s = 0 := by push_cast at hn; linarith [hq.1, hq'.2]
        have hs' : s' = 1 := by push_cast at hn; linarith [hq.1, hq'.2]
        subst hs hs'; exact H.leafPt_ends hL hΛ t r
    · refine hdev _ _ ?_; rw [suspDev, suspDev, arcVec, arcVec, h1, h2, h3]; simp
    · refine hdev _ _ ?_; rw [suspDev, suspDev, arcVec, arcVec, h1, h2, h3]; simp
  · have key : ∀ {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}, q.1.1 ∈ Icc (0 : ℝ) 1 → q'.1.1 ∈ Icc (0 : ℝ) 1 →
        Φ (Δ.suspDev q) ∈ P → Φ (Δ.suspDev q') = σ (Φ (Δ.suspDev q)) → Δ.suspPt q = Δ.suspPt q' := by
      rintro ⟨⟨s, t⟩, r⟩ q' hs hq' h1 e
      obtain ⟨h2, h3⟩ := (H.face _).1 h1
      have hpos : 0 < (r : ℝ) * Real.sin t := by
        refine lt_of_le_of_ne (suspDev_nonneg ((s, t), r)) fun h0 => h2 ?_
        rw [Δ.suspDev_of_eq_zero h0.symm]
        exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩
      have h4 := (Δ.dirOf_suspDev (q := ((s, t), r)) hpos).2
      obtain rfl : s = 0 := H.injOn hs zero_mem_period (h4.symm.trans h3)
      rw [H.glue, ← Δ.suspDev_add_one, zero_add] at e
      have e3 := Δ.suspPt_add_int 1 0 t r
      rw [show (0 : ℝ) + (1 : ℤ) = 1 by simp] at e3
      rw [← e3]
      exact Δ.suspPt_eq_of_suspDev_eq_of_injOn H.injOn one_mem_period hq' (H.isOpenEmbedding.injective e).symm
    intro e
    rcases (hL.cls_eq_iff _ _).1 e with e | ⟨h1, e⟩ | ⟨h1, e⟩
    · exact Δ.suspPt_eq_of_suspDev_eq_of_injOn H.injOn hq hq' (H.isOpenEmbedding.injective (congrArg Subtype.val e))
    · exact key hq hq' h1 e
    · exact (key hq' hq h1 e).symm

include H hL in
theorem cls_mem_glueNhd_iff (p : F) : cls F P σ p ∈ glueNhd F P σ Φ ↔ (p : AdSCover 2) ∈ range Φ := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases (hL.cls_eq_iff _ _).1 h with rfl | ⟨-, e⟩ | ⟨-, e⟩
    · exact hq
    · rw [e, H.apply_mem_range_iff]; exact hq
    · change (q : AdSCover 2) ∈ range Φ at hq
      rwa [e, H.apply_mem_range_iff] at hq
  · exact fun h => ⟨p, h, rfl⟩

include H hL in
/-- The neighbourhood `GX.glueNhd` is open. -/
theorem isOpen_glueNhd : IsOpen (glueNhd F P σ Φ) := by
  rw [← isQuotientMap_cls.isOpen_preimage,
    show cls F P σ ⁻¹' glueNhd F P σ Φ = Subtype.val ⁻¹' range Φ from Set.ext (H.cls_mem_glueNhd_iff hL)]
  exact H.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

/-- The map of one period to the points of `F` in the image of `Φ`. -/
def toLeaf (q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0) : (cls F P σ ⁻¹' glueNhd F P σ Φ) :=
  ⟨⟨Φ (Δ.suspDev (periodIncl 0 q)), H.leaf_mem_F hΛ ⟨q.1.1.2.1, q.1.1.2.2.trans_eq (zero_add 1)⟩⟩,
    (H.cls_mem_glueNhd_iff hL _).2 (mem_range_self _)⟩

/-- One period is a quotient map onto the points of `F` in the image of `Φ`. -/
theorem isQuotientMap_toLeaf : IsQuotientMap (H.toLeaf hL hΛ) := by
  have hp := Δ.isProperMap_suspDev_period 0
  have hc : Continuous (H.toLeaf hL hΛ) :=
    ((H.isOpenEmbedding.continuous.comp hp.continuous).subtype_mk _).subtype_mk _
  let e : 𝕄 ≃ₜ range Φ := H.isOpenEmbedding.isEmbedding.toHomeomorph
  let j : (cls F P σ ⁻¹' glueNhd F P σ Φ) → range Φ := fun w =>
    ⟨((w : F) : AdSCover 2), (H.cls_mem_glueNhd_iff hL _).1 w.2⟩
  have hjc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun w w' e =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : range Φ → AdSCover 2) e))
  have hcl : IsClosedMap (j ∘ H.toLeaf hL hΛ) := by
    have : j ∘ H.toLeaf hL hΛ = e ∘ (Δ.suspDev ∘ periodIncl 0) := rfl
    rw [this]
    exact e.isClosedMap.comp hp.isClosedMap
  refine IsClosedMap.isQuotientMap (fun A hA => ?_) hc ?_
  · have : H.toLeaf hL hΛ '' A = j ⁻¹' ((j ∘ H.toLeaf hL hΛ) '' A) := by
      rw [image_comp, preimage_image_eq _ hji]
    rw [this]
    exact (hcl A hA).preimage hjc
  · intro w
    obtain ⟨u, hu⟩ := (j w).2
    change Φ u = ((w : F) : AdSCover 2) at hu
    obtain ⟨s, hs, t, r, e⟩ := H.exists_suspDev_eq (u := u) (by rw [hu]; exact w.1.2)
    refine ⟨((⟨s, by rwa [zero_add]⟩, t), r), Subtype.ext (Subtype.ext ?_)⟩
    show Φ (Δ.suspDev ((s, t), r)) = _
    rw [e, hu]

theorem isQuotientMap_leafSpace :
    IsQuotientMap ((glueNhd F P σ Φ).restrictPreimage (cls F P σ) ∘ H.toLeaf hL hΛ) :=
  (isQuotientMap_cls.restrictPreimage_isOpen (H.isOpen_glueNhd hL)).comp (H.isQuotientMap_toLeaf hL hΛ)

theorem leafSpace_eq_iff (q q' : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.suspPt (periodIncl 0 q) = Δ.suspPt (periodIncl 0 q') ↔
      ((glueNhd F P σ Φ).restrictPreimage (cls F P σ) ∘ H.toLeaf hL hΛ) q =
        ((glueNhd F P σ Φ).restrictPreimage (cls F P σ) ∘ H.toLeaf hL hΛ) q' := by
  have hm : ∀ q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0, (periodIncl 0 q).1.1 ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨q.1.1.2.1, q.1.1.2.2.trans_eq (zero_add 1)⟩
  rw [H.suspPt_eq_iff_leafPt hL hΛ (hm q) (hm q'), Subtype.ext_iff]
  exact Iff.rfl

/-- **The cone chart of a glued closed set along a line**: `e(𝔢(L))` is homeomorphic to the open neighbourhood `GX.glueNhd F P σ Φ`,
`[[E s, t], r] ↦ [Φ (r (cos t p + sin t w(s)))]` for `s` in the period `[0, 1]`. Nothing is asked of `F`, `P`, `σ` but
`GX.AdSPhotonSpace.IsLeafGlue`, and that the line lies in `F`. -/
def leafHomeo : Susp (BiSusp L) ≃ₜ glueNhd F P σ Φ :=
  Δ.periodHomeo 0 (H.isQuotientMap_leafSpace hL hΛ) (H.leafSpace_eq_iff hL hΛ)

/-- **The formula**, for `s` in the period `[0, 1]`. -/
theorem leafHomeo_suspPt {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) :
    (H.leafHomeo hL hΛ (Δ.suspPt q) : LeafQuot F P σ) = H.leafPt hΛ hq :=
  congrArg Subtype.val (Δ.periodHomeo_suspPt 0 (H.isQuotientMap_leafSpace hL hΛ) (H.leafSpace_eq_iff hL hΛ)
    ((⟨q.1.1, by rwa [zero_add]⟩, q.1.2), q.2))

include H hΛ in
theorem axis_mem_leaf (b : ℝ) : Φ (b • (C.pt : 𝕄)) ∈ F := hΛ ((H.axis _).2 ((tpMk_eq_zero_iff C.pt).2 ⟨b, rfl⟩))

/-- **The singular line of `e(𝔢(L))` goes to the line, point by point**: abscissa `b` to the class of `Φ (b p)`. -/
theorem leafHomeo_singLine (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    (H.leafHomeo hL hΛ (singLine L b) : LeafQuot F P σ) = cls F P σ ⟨_, H.axis_mem_leaf hΛ b⟩ := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨t, r, h1, h2, h3⟩ := Δ.exists_suspPt_eq_singLine b
  rw [← h1, H.leafHomeo_suspPt hL hΛ (q := ((0, t), r)) zero_mem_period]
  refine congrArg (cls F P σ) (Subtype.ext (congrArg Φ ?_))
  rw [Δ.suspDev_of_eq_zero h2, h3]

include H hL in
/-- A point of the line is alone in its class. -/
theorem cls_eq_iff_of_axis {p : F} (hp : (p : AdSCover 2) ∈ Λ) (hr : (p : AdSCover 2) ∈ range Φ) (q : F) :
    cls F P σ p = cls F P σ q ↔ p = q := by
  obtain ⟨u, hu⟩ := hr
  have h0 : tpMk C.pt u = 0 := (H.axis u).1 (hu ▸ hp)
  refine hL.cls_eq_iff_of_notMem (fun h1 => ((H.face u).1 (hu ▸ h1)).1 h0) ?_ q
  rintro ⟨w, hw, e⟩
  obtain ⟨v, rfl⟩ := (H.apply_mem_range_iff w).1 (e ▸ ⟨u, hu⟩)
  rw [H.glue, ← hu] at e
  rw [← H.isOpenEmbedding.injective e] at h0
  exact tpMk_gammaP_ne_zero _ ((H.face v).1 hw).1 h0

/-- **Only the singular line goes to the fixed set.** -/
theorem leafHomeo_mem_iff (x : Susp (BiSusp L)) :
    haveI : Nonempty L := C.nonempty
    (H.leafHomeo hL hΛ x : LeafQuot F P σ) ∈ cls F P σ '' {p | (p : AdSCover 2) ∈ Λ} ↔ x ∈ range (singLine L) := by
  haveI : Nonempty L := C.nonempty
  constructor
  · obtain ⟨q, hq, rfl⟩ := Δ.exists_suspPt_Ico x
    have hq' := Ico_subset_Icc_self hq
    rw [H.leafHomeo_suspPt hL hΛ hq']
    rintro ⟨p, hp, e⟩
    have hr : (p : AdSCover 2) ∈ range Φ :=
      (H.cls_mem_glueNhd_iff hL p).1 (e ▸ (H.cls_mem_glueNhd_iff hL _).2 (mem_range_self _))
    have h1 : p = _ := (H.cls_eq_iff_of_axis hL hp hr _).1 e
    rw [mem_setOf_eq, h1, H.axis] at hp
    have h2 : (q.2 : ℝ) * Real.sin q.1.2 = 0 := by
      by_contra hne
      exact (Δ.dirOf_suspDev (lt_of_le_of_ne (suspDev_nonneg q) (Ne.symm hne))).1 hp
    refine ⟨(q.2 : ℝ) * Real.cos q.1.2, (H.leafHomeo hL hΛ).injective (Subtype.ext ?_)⟩
    rw [H.leafHomeo_singLine hL hΛ, H.leafHomeo_suspPt hL hΛ hq']
    exact congrArg (cls F P σ) (Subtype.ext (congrArg Φ (Δ.suspDev_of_eq_zero h2).symm))
  · rintro ⟨b, rfl⟩
    rw [H.leafHomeo_singLine hL hΛ]
    exact ⟨_, (H.axis _).2 ((tpMk_eq_zero_iff C.pt).2 ⟨b, rfl⟩), rfl⟩

/-- **The cone chart as an open partial homeomorphism** `e(𝔢(L)) ⇀ F/(p ∼ σ p)`, everywhere defined. -/
def leafChart : OpenPartialHomeomorph (Susp (BiSusp L)) (LeafQuot F P σ) :=
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (Susp (BiSusp L)) := ⟨singLine L 0⟩
  ((H.isOpen_glueNhd hL).isOpenEmbedding_subtypeVal.comp (H.leafHomeo hL hΛ).isOpenEmbedding).toOpenPartialHomeomorph _

theorem leafChart_apply (z : Susp (BiSusp L)) : H.leafChart hL hΛ z = (H.leafHomeo hL hΛ z : LeafQuot F P σ) := rfl

theorem leafChart_source : (H.leafChart hL hΛ).source = univ := rfl

theorem leafChart_target : (H.leafChart hL hΛ).target = glueNhd F P σ Φ := by
  rw [← (H.leafChart hL hΛ).image_source_eq_target, leafChart_source, image_univ]
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact (H.leafHomeo hL hΛ x).2
  · intro hz
    exact ⟨(H.leafHomeo hL hΛ).symm ⟨z, hz⟩, by rw [leafChart_apply]; simp⟩

end GammaLinkCircle.DevData.IsGlueLine

end Leaf

/-! ## 2. The singular structure on a glued slab -/

namespace WedgeGlue.IsSlabGlue

variable {𝒟 : Datum} {Λ F P : Set (AdSCover 2)} {a ζ : ℝ} (hG : IsSlabGlue 𝒟 Λ F P a ζ)
  (hU : (𝒟.U : Set (AdSCover 2)).Nonempty)

include hG in
theorem subset_F : Λ ⊆ F := fun w hw => (hG.mem_F w).2 (Or.inr hw)

include hG hU in
theorem nonempty_reg : Nonempty hG.reg := ⟨hG.cov (Datum.Dom.mk hU.some hU.some_mem)⟩

/-- **The structure on the whole glued slab**: the glued regular structure of the complement of the image of `Λ`, carried by the
inclusion; the points of the image of `Λ` have no chart. -/
def spaceStr : SingularKStructure (-1) (LeafQuot F P (𝒟.Φ ζ)) :=
  hG.regStr.carry (hG.reg.openPartialHomeomorphSubtypeCoe (hG.nonempty_reg hU))

/-- **Its singular set is the image of `Λ`.** -/
theorem spaceStr_sing : (hG.spaceStr hU).sing = cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ} := by
  rw [spaceStr, SingularChartStructure.carry_sing, hG.regStr_sing, compl_empty, inter_univ, compl_eq_comm]
  simp only [Opens.openPartialHomeomorphSubtypeCoe_source, Opens.openPartialHomeomorphSubtypeCoe_coe, image_univ]
  exact Subtype.range_coe.symm

/-- The regular part embeds in it. -/
theorem isIsoEmbedding_coe : hG.regStr.IsIsoEmbedding (hG.spaceStr hU) Subtype.val :=
  ⟨_, Opens.openPartialHomeomorphSubtypeCoe_source _ _, rfl, SingularChartStructure.isIso_carry _ _⟩

/-- **Near a point of `U` the orbit map read back is an embedding of structures**: on the band `|f − f w₀| < ζ/2`. -/
theorem isIsoEmbedding_band {w₀ : AdSCover 2} (hw₀ : w₀ ∈ 𝒟.U) :
    ∃ hw : w₀ ∈ band 𝒟 (𝒟.f w₀ - ζ / 2) (𝒟.f w₀ + ζ / 2),
      (adsCoverStructure.restrictOpens (band 𝒟 (𝒟.f w₀ - ζ / 2) (𝒟.f w₀ + ζ / 2))).IsIsoEmbedding hG.regStr
        (hG.covOn (band_le 𝒟 _ _)) ∧ hG.covOn (band_le 𝒟 _ _) ⟨w₀, hw⟩ = hG.cov (Datum.Dom.mk w₀ hw₀) := by
  have hz := hG.pos
  have hw : w₀ ∈ band 𝒟 (𝒟.f w₀ - ζ / 2) (𝒟.f w₀ + ζ / 2) := ⟨hw₀, by
    show _ ∧ _; constructor <;> linarith⟩
  haveI : Nonempty (band 𝒟 (𝒟.f w₀ - ζ / 2) (𝒟.f w₀ + ζ / 2)) := ⟨⟨w₀, hw⟩⟩
  exact ⟨hw, hG.isIsoEmbedding_covOn _ fun v hv w hw => by linarith [hv.2.2, hw.2.1], rfl⟩

/-- **The class map on the open wedge `{a < f < a + ζ}` is an embedding of structures** in the whole space. -/
theorem isIsoEmbedding_wedge {i : band 𝒟 a (a + ζ) → LeafQuot F P (𝒟.Φ ζ)} (hi : ∀ w, ∃ hw, i w = cls F P (𝒟.Φ ζ) ⟨w, hw⟩) :
    (adsCoverStructure.restrictOpens (band 𝒟 a (a + ζ))).IsIsoEmbedding (hG.spaceStr hU) i := by
  haveI := nonempty_band (𝒟 := 𝒟) hU (show a < a + ζ by linarith [hG.pos])
  obtain rfl : i = Subtype.val ∘ hG.covOn (band_le 𝒟 a (a + ζ)) := funext fun w => by
    obtain ⟨hw, e⟩ := hi w
    exact e.trans (hG.cov_of_mem (Datum.Dom.mk _ _) hw).symm
  exact (hG.isIsoEmbedding_covOn _ fun v hv w hw => by linarith [hv.2.2, hw.2.1]).comp (hG.isIsoEmbedding_coe hU)

/-- **The structure is determined by any family of pieces that covers the regular part**, when no point of the image of `Λ` is regular
in fact: if every point of the complement of the image of `Λ` is in the image of a map that is an embedding of structures both
for the glued regular structure and for `S`, then the singular set of `S` is the image of `Λ`, and the identity is an isomorphism. -/
theorem spaceStr_unique_of_cover
    (hreg : ∀ x ∈ cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ}, ¬ (hG.spaceStr hU).IsRegularInFact x)
    {S : SingularKStructure (-1) (LeafQuot F P (𝒟.Φ ζ))}
    (hS : ∀ z : hG.reg, ∃ (X : Type) (_ : TopologicalSpace X) (B : SingularKStructure (-1) X) (j : X → hG.reg),
      z ∈ range j ∧ B.IsIsoEmbedding hG.regStr j ∧ B.IsIsoEmbedding S (Subtype.val ∘ j)) :
    S.sing = cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ} ∧
      (hG.spaceStr hU).IsIso S (OpenPartialHomeomorph.refl _) := by
  have hloc : ∀ x ∉ (hG.spaceStr hU).sing, ∃ ψ : OpenPartialHomeomorph (LeafQuot F P (𝒟.Φ ζ)) (LeafQuot F P (𝒟.Φ ζ)),
      x ∈ ψ.source ∧ (∀ᶠ y in 𝓝 x, y = ψ y) ∧ (hG.spaceStr hU).IsIso S ψ := by
    intro x hx
    rw [hG.spaceStr_sing hU] at hx
    obtain ⟨X, _, B, j, ⟨w, hw⟩, h₁, h₂⟩ := hS ⟨x, hx⟩
    obtain rfl : (Subtype.val ∘ j) w = x := congrArg Subtype.val hw
    obtain ⟨χ, k1, k2, k3⟩ := h₂
    exact (h₁.comp (hG.isIsoEmbedding_coe hU)).exists_isIso_eventually_eq (f := id) (k1 ▸ mem_univ w) k3
      fun w' => by rw [k2]; rfl
  have hs : S.sing = cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ} := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · by_contra hx'
      obtain ⟨ψ, k1, k2, k3⟩ := hloc x (by rwa [hG.spaceStr_sing hU])
      have k4 := k2.self_of_nhds
      rw [← hG.spaceStr_sing hU] at hx'
      exact hx' ((k3.1 x k1).1 (k4 ▸ hx))
    · by_contra hx'
      obtain ⟨e, he, hxe⟩ := S.exists_chart hx'
      refine hreg x hx ⟨e.source, e.open_source.mem_nhds hxe, e, fun y hy hys e' he' hye' => ?_⟩
      obtain ⟨ψ, k1, k2, k3⟩ := hloc y hys
      have k4 := k2.self_of_nhds
      obtain ⟨k, hk⟩ := k3.2 y k1 hys e' he' hye' e he (k4 ▸ hy)
      exact ⟨k, (k2.and hk).mono fun z hz => by rw [← hz.2, ← hz.1]⟩
  refine ⟨hs, SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => hloc x hx⟩
  rw [hs, hG.spaceStr_sing hU]; rfl

/-- **The structure is determined by its regular part.** -/
theorem spaceStr_unique
    (hreg : ∀ x ∈ cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ}, ¬ (hG.spaceStr hU).IsRegularInFact x)
    {S : SingularKStructure (-1) (LeafQuot F P (𝒟.Φ ζ))} (hS : hG.regStr.IsIsoEmbedding S Subtype.val) :
    S.sing = cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ} ∧
      (hG.spaceStr hU).IsIso S (OpenPartialHomeomorph.refl _) :=
  hG.spaceStr_unique_of_cover hU hreg fun z => by
    obtain ⟨w, hw⟩ := hG.surjective_cov z
    obtain ⟨hV, h1, h2⟩ := hG.isIsoEmbedding_band w.pt_mem
    exact ⟨_, inferInstance, _, _, ⟨⟨w.pt, hV⟩, h2.trans hw⟩, h1, h1.comp hS⟩

/-- **The structure is determined by the gluing**: by the class map on the wedge `{a < f < a + ζ}` and, on one strip `|f − a| < δ`,
`δ ≤ ζ/2`, around the face, the map `k`, `k w = [w]` if `f w ≥ a`, `k w = [Φ_ζ w]` if `f w ≤ a`. -/
theorem spaceStr_unique_of_glue
    (hreg : ∀ x ∈ cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ}, ¬ (hG.spaceStr hU).IsRegularInFact x)
    {S : SingularKStructure (-1) (LeafQuot F P (𝒟.Φ ζ))} {δ : ℝ} (hδ : 0 < δ) (hδζ : δ ≤ ζ / 2)
    {i : band 𝒟 a (a + ζ) → LeafQuot F P (𝒟.Φ ζ)} {k : band 𝒟 (a - δ) (a + δ) → LeafQuot F P (𝒟.Φ ζ)}
    (hi : ∀ w, ∃ hw, i w = cls F P (𝒟.Φ ζ) ⟨w, hw⟩)
    (hk : ∀ w : band 𝒟 (a - δ) (a + δ), a ≤ 𝒟.f w → ∃ hw, k w = cls F P (𝒟.Φ ζ) ⟨w, hw⟩)
    (hk' : ∀ w : band 𝒟 (a - δ) (a + δ), 𝒟.f w ≤ a → ∃ hw, k w = cls F P (𝒟.Φ ζ) ⟨𝒟.Φ ζ w, hw⟩)
    (h₁ : (adsCoverStructure.restrictOpens (band 𝒟 a (a + ζ))).IsIsoEmbedding S i)
    (h₂ : (adsCoverStructure.restrictOpens (band 𝒟 (a - δ) (a + δ))).IsIsoEmbedding S k) :
    S.sing = cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ} ∧
      (hG.spaceStr hU).IsIso S (OpenPartialHomeomorph.refl _) := by
  have hz := hG.pos
  have ei : i = Subtype.val ∘ hG.covOn (band_le 𝒟 a (a + ζ)) := funext fun w => by
    obtain ⟨hw, e⟩ := hi w
    exact e.trans (hG.cov_of_mem (Datum.Dom.mk _ _) hw).symm
  have ek : k = Subtype.val ∘ hG.covOn (band_le 𝒟 (a - δ) (a + δ)) := funext fun w => by
    rcases le_total a (𝒟.f w) with h | h
    · obtain ⟨hw, e⟩ := hk w h
      exact e.trans (hG.cov_of_mem (Datum.Dom.mk _ _) hw).symm
    · obtain ⟨hw, e⟩ := hk' w h
      exact e.trans (hG.cov_of_apply_mem (Datum.Dom.mk _ _) hw).symm
  subst ei ek
  haveI := nonempty_band (𝒟 := 𝒟) hU (show a < a + ζ by linarith)
  haveI := nonempty_band (𝒟 := 𝒟) hU (show a - δ < a + δ by linarith)
  refine hG.spaceStr_unique_of_cover hU hreg fun z => ?_
  rcases hG.cover hδ z with hz' | hz'
  · exact ⟨_, _, _, _, hz', hG.isIsoEmbedding_covOn _ fun v hv w hw => by linarith [hv.2.2, hw.2.1], h₁⟩
  · exact ⟨_, _, _, _, hz', hG.isIsoEmbedding_covOn _ fun v hv w hw => by linarith [hv.2.2, hw.2.1], h₂⟩

/-- A closed curve of the glued slab less the image of `Λ` is one of the whole space. -/
theorem isClosedCurve_coe {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R) {γ : ℝ → hG.reg}
    (hγ : hG.regStr.IsClosedCurve R γ) : (hG.spaceStr hU).IsClosedCurve R (fun s => (γ s : LeafQuot F P (𝒟.Φ ζ))) := by
  obtain ⟨ψ, h1, h2, h3⟩ := hG.isIsoEmbedding_coe hU
  have := h3.isClosedCurve hR hγ fun s _ => h1 ▸ mem_univ _
  rwa [h2] at this

/-! ### The line chart -/

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {Φ : 𝕄 → AdSCover 2}
  (H : Δ.IsGlueLine F P Λ (𝒟.Φ ζ) Φ)

include hG H in
/-- The holonomy of the line is not `1`: `Φ_ζ` moves the points of the face. -/
theorem hol_ne_one : Δ.hol ≠ 1 := by
  intro h1
  have h2 : Φ (Δ.vlift 0) ∈ P := (H.face _).2 ⟨Δ.tpMk_vlift_ne 0, Δ.dirOf_vlift 0⟩
  refine hG.isLeafGlue.disj _ h2 ?_
  rw [H.glue, h1]; exact h2

/-- **The cone chart along a line of the glued slab**, `e(𝔢(L)) ⇀ F/(p ∼ Φ_ζ p)`, everywhere defined, with image `GX.glueNhd`. -/
def lineChart : OpenPartialHomeomorph (Susp (BiSusp L)) (LeafQuot F P (𝒟.Φ ζ)) :=
  H.leafChart hG.isLeafGlue hG.subset_F

/-- **The reading off the line, inside the period and across the glued face**: for `−1 < s < 1`, the point `[[E s, t], r]` goes to the
orbit of `Φ (r (cos t p + sin t w(s)))`, a point of `U`, read back in the glued slab. -/
theorem lineChart_eq_cov {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Ioo (-1 : ℝ) 1)
    (hr : 0 < (q.2 : ℝ) * Real.sin q.1.2) : ∃ hw : Φ (Δ.suspDev q) ∈ 𝒟.U,
      hG.lineChart H (Δ.suspPt q) = (hG.cov (Datum.Dom.mk _ hw) : LeafQuot F P (𝒟.Φ ζ)) := by
  have key : ∀ {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}, q.1.1 ∈ Icc (0 : ℝ) 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 →
      Φ (Δ.suspDev q) ∈ 𝒟.U := fun {q} hq hr => by
    by_contra h
    exact (Δ.dirOf_suspDev hr).1 ((H.axis _).1 ((hG.notMem_iff (H.leaf_mem_F hG.subset_F hq)).1 h))
  rcases le_or_gt 0 q.1.1 with h0 | h0
  · have hq' : q.1.1 ∈ Icc (0 : ℝ) 1 := ⟨h0, hq.2.le⟩
    exact ⟨key hq' hr, (H.leafHomeo_suspPt hG.isLeafGlue hG.subset_F hq').trans
      (hG.cov_of_mem (Datum.Dom.mk _ (key hq' hr)) (H.leaf_mem_F hG.subset_F hq')).symm⟩
  · obtain ⟨⟨s, t⟩, r⟩ := q
    simp only at h0 hq hr
    have hs : s + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith⟩
    have e1 : Φ (Δ.suspDev ((s + 1, t), r)) = 𝒟.Φ ζ (Φ (Δ.suspDev ((s, t), r))) := by rw [H.glue, Δ.suspDev_add_one]
    have h1 := key (q := ((s + 1, t), r)) hs hr
    have h2 := H.leaf_mem_F hG.subset_F (q := ((s + 1, t), r)) hs
    have h3 : Φ (Δ.suspDev ((s, t), r)) ∈ 𝒟.U := by
      have := 𝒟.mem (-ζ) h1
      rwa [e1, ← 𝒟.add, neg_add_cancel, 𝒟.zero] at this
    refine ⟨h3, ?_⟩
    have e3 := Δ.suspPt_add_int 1 s t r
    rw [Int.cast_one] at e3
    rw [← e3, hG.cov_of_apply_mem (Datum.Dom.mk _ h3) (e1 ▸ h2)]
    exact (H.leafHomeo_suspPt hG.isLeafGlue hG.subset_F (q := ((s + 1, t), r)) hs).trans
      (congrArg (cls F P (𝒟.Φ ζ)) (Subtype.ext e1))

/-- **The reading in the charts of the space**: near every regular parameter `q₀`, `s₀ ∈ [0, 1[`, a chart of the space reads
`[[E s, t], r]` as `k' π(Φ (r (cos t p + sin t w(s))))` for one `k' ∈ G₋₁`. -/
theorem lineChart_reads {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq₀ : q₀.1.1 ∈ Ico (0 : ℝ) 1)
    (hr₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) {e : OpenPartialHomeomorph (LeafQuot F P (𝒟.Φ ζ)) (kModel (-1) 2)}
    (he : e ∈ (hG.spaceStr hU).atlas) (hqe : hG.lineChart H (Δ.suspPt q₀) ∈ e.source) :
    ∃ k' : kGroup (-1) 2, ∀ᶠ q in 𝓝 q₀, e (hG.lineChart H (Δ.suspPt q)) = k' • adsCover (Φ (Δ.suspDev q)) := by
  have hc : Continuous fun q => Φ (Δ.suspDev q) := H.isOpenEmbedding.continuous.comp Δ.continuous_suspDev
  have hq₁ : q₀.1.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hq₀.1], hq₀.2⟩
  obtain ⟨hw₀, h0⟩ := hG.lineChart_eq_cov H hq₁ hr₀
  obtain ⟨hV₀, hk, hk₀⟩ := hG.isIsoEmbedding_band hw₀
  replace hk := hk.comp (hG.isIsoEmbedding_coe hU)
  set V := band 𝒟 (𝒟.f (Φ (Δ.suspDev q₀)) - ζ / 2) (𝒟.f (Φ (Δ.suspDev q₀)) + ζ / 2)
  have hUk : ∀ᶠ q in 𝓝 q₀, ∃ hV : Φ (Δ.suspDev q) ∈ V,
      hG.lineChart H (Δ.suspPt q) = (Subtype.val ∘ hG.covOn (band_le 𝒟 _ _)) (⟨_, hV⟩ : V) := by
    have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
    have hrc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 :=
      (NNReal.continuous_coe.comp continuous_snd).mul
        (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst.snd))
    filter_upwards [hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds hq₁), hrc.continuousAt.eventually (lt_mem_nhds hr₀),
      hc.continuousAt.eventually (V.isOpen.mem_nhds hV₀)] with q h1 h2 h3
    obtain ⟨h4, h5⟩ := hG.lineChart_eq_cov H h1 h2
    exact ⟨h3, h5⟩
  obtain ⟨hV₁, hk₁⟩ := hUk.self_of_nhds
  have hns : (⟨_, hV₁⟩ : V) ∉ (adsCoverStructure.restrictOpens V).sing := by
    simp [SingularChartStructure.restrictOpens_sing, adsCoverStructure_sing]
  obtain ⟨b, hb, hwb⟩ := (adsCoverStructure.restrictOpens V).exists_chart hns
  obtain ⟨g₂, hg₂⟩ := adsCover_restrictOpens_chart hb hwb
  rw [hk₁] at hqe
  obtain ⟨g₁, hg₁⟩ := hk.exists_smul_eq hns hb hwb he hqe
  refine ⟨g₁ * g₂, ?_⟩
  have h1 := hg₁.and hg₂
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  filter_upwards [hUk, hc.continuousAt.eventually h1] with q ⟨hV, h2⟩ h3
  obtain ⟨h4, h5⟩ := h3 ⟨_, hV⟩ rfl
  rw [h2, h4, h5, mul_smul]

/-- **The line chart is an isomorphism of singular AdS structures** from the whole of `e(𝔢(L))` onto the neighbourhood
`GX.glueNhd` of the line. -/
theorem isIso_lineChart : (Δ.liftedSusp.kSuspStructure (-1)).IsIso (hG.spaceStr hU) (hG.lineChart H) := by
  haveI : Nonempty L := C.nonempty
  have hs : ∀ z, hG.lineChart H z ∈ (hG.spaceStr hU).sing ↔ z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    fun z => by rw [hG.spaceStr_sing hU, Δ.kSuspStructure_sing_eq]; exact H.leafHomeo_mem_iff _ _ z
  refine ⟨fun z _ => hs z, ?_⟩
  rintro z - hz e he hze e' he' hze'
  obtain ⟨q₀, hq₀, rfl⟩ := Δ.exists_suspPt_Ico z
  have hr₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2 := by
    refine lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg q₀) fun h0 => hz ?_
    rw [← hs, hG.spaceStr_sing hU]
    refine ⟨_, ?_, (H.leafHomeo_suspPt hG.isLeafGlue hG.subset_F (Ico_subset_Icc_self hq₀)).symm⟩
    refine (H.axis _).2 ?_
    rw [Δ.suspDev_of_eq_zero h0.symm]
    exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩
  have hr : 0 < q₀.2 := by
    rcases eq_or_ne q₀.2 0 with h0 | h0
    · rw [h0] at hr₀; simp at hr₀
    · exact pos_iff_ne_zero.2 h0
  have hsin : 0 < Real.sin q₀.1.2 := (mul_pos_iff_of_pos_left (NNReal.coe_pos.2 hr)).1 hr₀
  have ht : 0 < (q₀.1.2 : ℝ) := lt_of_le_of_ne q₀.1.2.2.1 fun h0 => by rw [← h0, Real.sin_zero] at hsin; exact lt_irrefl _ hsin
  have ht' : (q₀.1.2 : ℝ) < π := lt_of_le_of_ne q₀.1.2.2.2 fun h0 => by rw [h0, Real.sin_pi] at hsin; exact lt_irrefl _ hsin
  obtain ⟨k', hk'⟩ := hG.lineChart_reads hU H hq₀ hr₀ he' hze'
  obtain ⟨B, hB⟩ := GammaLinkCircle.DevData.eventually_kChart_lift (Δ := Δ) he (X := (ℝ × Icc (0 : ℝ) π) × ℝ≥0)
    (ŝ := fun q => q.1.1) (τ := fun q => q.1.2) (ρ := fun q => q.2) (x₀ := q₀) continuous_fst.fst hze
  obtain ⟨k₀, hk₀⟩ := H.covers
  refine ⟨k' * k₀ * kLinGroup (-1) 2 ((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2), ?_⟩
  rw [Δ.nhds_suspPt hr ht ht', eventually_map]
  filter_upwards [hk', hB] with q h1 h2
  rw [h1]
  refine Subtype.ext ?_
  show (k' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCover (Φ (Δ.suspDev q)) : KAmb 2) =
    (k' : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((k₀ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (e (Δ.suspPt q) : KAmb 2)))
  have h2' : (e (Δ.suspPt q) : KAmb 2) = kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kStraight (-1) (Δ.suspDev q)) := h2
  rw [hk₀, h2', GammaLinkCircle.DevData.kLin_gammaP_inv_apply]

include H in
/-- **Every point of the line covered by `Φ` is a singular-line point with link `𝔢(L)`.** -/
theorem isSingLinePointVia {x : LeafQuot F P (𝒟.Φ ζ)} (hx : x ∈ cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ})
    (hx' : x ∈ glueNhd F P (𝒟.Φ ζ) Φ) : (hG.spaceStr hU).IsSingLinePointVia x Δ :=
  (hG.isIso_lineChart hU H).symm.isSingLinePointVia (by
    rw [OpenPartialHomeomorph.symm_source, lineChart, H.leafChart_target]; exact hx') ((hG.spaceStr_sing hU).symm ▸ hx)

/-- **The assembly**: if every point of the image of `Λ` is in the image of a cone chart, the glued slab with `spaceStr` is a singular
AdS spacetime, in the centred and in the literal form too; every point of the image of `Λ` is a singular-line point and is not
regular in fact; no point is an interaction; and a structure in which the regular part embeds, or for which the two gluing
maps are embeddings, is `spaceStr`, with the same singular set. -/
theorem singular_of_lines (hl : ∀ x ∈ cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ}, ∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2), Δ.IsGlueLine F P Λ (𝒟.Φ ζ) Φ ∧
        x ∈ glueNhd F P (𝒟.Φ ζ) Φ) :
    let A := hG.spaceStr hU
    let ℓ := cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ}
    (IsSingularAdSSpacetime (LeafQuot F P (𝒟.Φ ζ)) A ∧ IsSingularKSpacetimeCentred (-1) (LeafQuot F P (𝒟.Φ ζ)) A ∧
      IsSingularKSpacetimeLiteral (-1) (LeafQuot F P (𝒟.Φ ζ)) A) ∧
    (∀ x ∈ ℓ, A.IsSingLinePoint x ∧ ¬ A.IsRegularInFact x) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    ∀ S : SingularKStructure (-1) (LeafQuot F P (𝒟.Φ ζ)), hG.regStr.IsIsoEmbedding S Subtype.val →
      S.sing = ℓ ∧ A.IsIso S (OpenPartialHomeomorph.refl _) := by
  intro A ℓ
  have hs : A.sing = ℓ := hG.spaceStr_sing hU
  have hm : IsTopologicalManifold 3 (LeafQuot F P (𝒟.Φ ζ)) := by
    refine ⟨hG.isLeafGlue.t2Space, fun x => ?_⟩
    by_cases hx : x ∈ ℓ
    · obtain ⟨L, _, C, Δ, Φ, H, hx'⟩ := hl x hx
      refine ⟨(hG.lineChart H).symm.trans (suspHomeoR3 (BiSusp.homeomorphSph2
        (Classical.choice C.isCircle))).toOpenPartialHomeomorph, ?_⟩
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, lineChart, H.leafChart_target]
      exact ⟨hx', trivial⟩
    · obtain ⟨w, hw⟩ := hG.surjective_cov ⟨x, hx⟩
      obtain ⟨hV, h1, h2⟩ := hG.isIsoEmbedding_band w.pt_mem
      obtain ⟨e, he⟩ := exists_chart_of_isIsoEmbedding (h1.comp (hG.isIsoEmbedding_coe hU)) ⟨w.pt, hV⟩
      refine ⟨e, ?_⟩
      rw [Function.comp_apply, h2] at he
      have h3 : hG.cov (Datum.Dom.mk w.pt w.pt_mem) = ⟨x, hx⟩ := hw
      rwa [h3] at he
  have hv : ∀ x ∈ ℓ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      A.IsSingLinePointVia x Δ ∧ Δ.hol ≠ 1 := fun x hx => by
    obtain ⟨L, _, C, Δ, Φ, H, hx'⟩ := hl x hx
    exact ⟨L, inferInstance, C, Δ, hG.isSingLinePointVia hU H hx hx', hG.hol_ne_one H⟩
  have hp : ∀ x ∈ ℓ, A.IsSingLinePoint x := fun x hx => by
    obtain ⟨L, _, C, Δ, h, -⟩ := hv x hx
    exact ⟨hs.symm ▸ hx, L, inferInstance, C, Δ, h⟩
  have hn : ∀ x ∈ ℓ, ¬ A.IsRegularInFact x := fun x hx => by
    obtain ⟨L, _, C, Δ, h, h'⟩ := hv x hx
    exact h.no_regular_extension h'
  have hc : IsSingularKSpacetimeCentred (-1) (LeafQuot F P (𝒟.Φ ζ)) A := by
    refine ⟨hm, fun x hx => ?_⟩
    obtain ⟨L, _, C, Δ, ⟨φ, h1, h2, h3⟩, -⟩ := hv x (hs ▸ hx)
    exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩
  refine ⟨⟨hc.isSingularKSpacetime, hc, hm, fun x (hx : x ∈ A.sing) => ?_⟩, fun x hx => ⟨hp x hx, hn x hx⟩, fun x => ?_,
    fun S hS => hG.spaceStr_unique hU hn hS⟩
  · obtain ⟨L, _, C, Δ, Φ, H, hx'⟩ := hl x (hs.subset hx)
    refine ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, (hG.lineChart H).symm, ?_, rfl,
      (hG.isIso_lineChart hU H).symm⟩
    rw [OpenPartialHomeomorph.symm_source, lineChart, H.leafChart_target]; exact hx'
  · rw [SingularChartStructure.isInteraction_iff]
    exact fun ⟨hx, h⟩ => h (hp x (hs ▸ hx))

end WedgeGlue.IsSlabGlue

/-! ## 3. The degree-`0` circle of an arc glued along its ends -/

/-- **The circle of an arc of directions glued along its ends**: at `p` with `Q(p) ≥ 0`, for `t₀ < t₁ < t₀ + 1` and `ρ ∈ Γ_p` that sends
the direction of `t₀` to that of `t₁`. There is a circle at `p` with a lifted developing pair `(D, f)`, where `f` lifts `ρ`, has a fixed
point and is not `1`, and `t₀` is a value of `D`: so its degree is `0`. It has developing data that begin at the direction of `t₀`, of holonomy `ρ`, and others that
begin at that of `t₁`, of holonomy `ρ⁻¹`; over the period `[0, 1]` both are injective, with image the directions of `[t₀, t₁]`. -/
theorem exists_arc_devData {p : HS 2} (hp : 0 ≤ Causal.Flat.minkQ (p : 𝕄)) (θ : TpHS p ≃ₗ[ℝ] ℂ) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (h10 : t₁ < t₀ + 1) {ρ : GammaP p} (hρ : ρ • linkCover p θ t₀ = linkCover p θ t₁) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
      ((GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D f ∧ (∃ x, f x = x) ∧ f ≠ 1 ∧
        (∀ t, linkCover p θ (f t) = ρ • linkCover p θ t) ∧ t₀ ∈ range D) ∧
      (∃ Δ : (GammaLinkCircle.mk p cs hcs hL).DevData, Δ.d 0 = linkCover p θ t₀ ∧ Δ.hol = ρ ∧ InjOn Δ.d (Icc 0 1) ∧
        Δ.d '' Icc 0 1 = linkCover p θ '' Icc t₀ t₁) ∧
      ∃ Δ : (GammaLinkCircle.mk p cs hcs hL).DevData, Δ.d 0 = linkCover p θ t₁ ∧ Δ.hol = ρ⁻¹ ∧ InjOn Δ.d (Icc 0 1) ∧
        Δ.d '' Icc 0 1 = linkCover p θ '' Icc t₀ t₁ := by
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed hp θ ρ
  have hg0 : g t₀ = t₁ := by
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p θ).1 ((hg t₀).trans hρ)
    have h1 := GTilde.sub_one_lt_apply_of_fixed hfix t₀
    have h2 := GTilde.apply_lt_delta_of_fixed hfix t₀
    rw [GTilde.delta_apply] at h2
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have : (-1 : ℤ) < n := by exact_mod_cast e1
    have : n < (1 : ℤ) := by exact_mod_cast e2
    have : n = 0 := by omega
    rw [this] at hn; simp at hn; exact hn.symm
  have hlt : t₀ < g t₀ := hg0 ▸ h01
  obtain ⟨L, i, cs, hcs, hL, E, D, hE, hDc, hDm, hDr, hDf, hdev⟩ :=
    exists_gammaLinkCircle_quotient_of_lt_apply p (isCoveringMap_linkCover p θ).isLocalHomeomorph hlt hg
  have hmem : t₀ ∈ range D := by rw [hDr]; exact mem_connectedComponentIn (show t₀ ∈ {x | x < g x} from hlt)
  refine ⟨L, i, cs, hcs, hL, E, D, g, ⟨⟨hE, hDc, hDm, hdev, hDf⟩, hfix, fun h => ?_, hg, hmem⟩, ?_⟩
  · rw [h, GTilde.one_apply] at hlt; exact lt_irrefl _ hlt
  obtain ⟨s₀, hs₀⟩ := hmem
  have hD1 : D (s₀ + 1) = t₁ := by rw [hDf, hs₀, hg0]
  have hh : ∀ s, linkCover p θ (D (s + 1)) = ρ • linkCover p θ (D s) := fun s => by rw [hDf]; exact hg _
  have hinj : InjOn (linkCover p θ) (Icc t₀ t₁) := by
    intro x hx y hy e
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p θ).1 e
    have e1 : (-1 : ℝ) < n := by linarith [hx.2, hy.1]
    have e2 : (n : ℝ) < 1 := by linarith [hx.1, hy.2]
    have h0 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [hn, h0]; simp
  have main : ∀ (ψ : ℝ ≃ₜ ℝ) (τ : GammaP p), IsPeriodicCover (E ∘ ψ) →
      (∀ s, linkCover p θ (D (ψ (s + 1))) = τ • linkCover p θ (D (ψ s))) → (D ∘ ψ) '' Icc 0 1 = Icc t₀ t₁ →
      ∃ Δ : (GammaLinkCircle.mk p cs hcs hL).DevData, Δ.d 0 = linkCover p θ (D (ψ 0)) ∧ Δ.hol = τ ∧ InjOn Δ.d (Icc 0 1) ∧
        Δ.d '' Icc 0 1 = linkCover p θ '' Icc t₀ t₁ := by
    intro ψ τ hE' hτ hI
    obtain ⟨Δ, -, hΔd, hΔh⟩ := DSApex.exists_devData (GammaLinkCircle.mk p cs hcs hL) hE'
      (hdev.comp_reparam ψ.continuous) (ρ := τ) hτ
    have hd : Δ.d = linkCover p θ ∘ (D ∘ ψ) := hΔd
    refine ⟨Δ, by rw [hd]; rfl, hΔh, ?_, by rw [hd, image_comp, hI]⟩
    intro x hx y hy e
    rw [hd] at e
    exact ψ.injective (hDm.injective (hinj (hI ▸ mem_image_of_mem _ hx) (hI ▸ mem_image_of_mem _ hy) e))
  have hIcc : D '' Icc s₀ (s₀ + 1) = Icc t₀ t₁ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨hs₀ ▸ hDm.monotone hs.1, hD1 ▸ hDm.monotone hs.2⟩
    · rw [← hs₀, ← hD1]
      exact intermediate_value_Icc (by linarith) hDc.continuousOn
  constructor
  · have A1 : IsPeriodicCover (E ∘ Homeomorph.addLeft s₀) := by
      refine ⟨hE.isCoveringMap.comp_homeomorph _, hE.surjective.comp (Homeomorph.addLeft s₀).surjective, fun s => ?_,
        fun s t hst => ?_⟩
      · show E (s₀ + (s + 1)) = E (s₀ + s)
        rw [← add_assoc, hE.add_one]
      · obtain ⟨m, hm⟩ := hE.fiber _ _ hst
        change s₀ + t = s₀ + s + m at hm
        exact ⟨m, by linarith⟩
    have A2 : ∀ s, linkCover p θ (D (Homeomorph.addLeft s₀ (s + 1))) = ρ • linkCover p θ (D (Homeomorph.addLeft s₀ s)) :=
      fun s => by
        show linkCover p θ (D (s₀ + (s + 1))) = ρ • linkCover p θ (D (s₀ + s))
        rw [← add_assoc, hh]
    have A3 : (D ∘ Homeomorph.addLeft s₀) '' Icc 0 1 = Icc t₀ t₁ := by
      rw [image_comp, ← hIcc]
      congr 1
      show (fun x => s₀ + x) '' Icc 0 1 = _
      rw [image_const_add_Icc, add_zero]
    obtain ⟨Δ, h1, h2⟩ := main _ ρ A1 A2 A3
    exact ⟨Δ, by rw [h1]; simp [hs₀], h2⟩
  · have A1 : IsPeriodicCover (E ∘ Homeomorph.subLeft (s₀ + 1)) := by
      refine ⟨hE.isCoveringMap.comp_homeomorph _, hE.surjective.comp (Homeomorph.subLeft (s₀ + 1)).surjective,
        fun s => ?_, fun s t hst => ?_⟩
      · show E (s₀ + 1 - (s + 1)) = E (s₀ + 1 - s)
        rw [← hE.add_one, show s₀ + 1 - (s + 1) + 1 = s₀ + 1 - s by ring]
      · obtain ⟨m, hm⟩ := hE.fiber _ _ hst
        change s₀ + 1 - t = s₀ + 1 - s + m at hm
        exact ⟨-m, by push_cast; linarith⟩
    have A2 : ∀ s, linkCover p θ (D (Homeomorph.subLeft (s₀ + 1) (s + 1))) =
        ρ⁻¹ • linkCover p θ (D (Homeomorph.subLeft (s₀ + 1) s)) := fun s => by
      show linkCover p θ (D (s₀ + 1 - (s + 1))) = ρ⁻¹ • linkCover p θ (D (s₀ + 1 - s))
      rw [eq_inv_smul_iff, ← hh, show s₀ + 1 - (s + 1) + 1 = s₀ + 1 - s by ring]
    have A3 : (D ∘ Homeomorph.subLeft (s₀ + 1)) '' Icc 0 1 = Icc t₀ t₁ := by
      rw [image_comp, ← hIcc]
      congr 1
      show (fun x => s₀ + 1 - x) '' Icc 0 1 = _
      rw [image_const_sub_Icc, sub_zero, add_sub_cancel_right]
    obtain ⟨Δ, h1, h2⟩ := main _ ρ⁻¹ A1 A2 A3
    exact ⟨Δ, by rw [h1]; simp [hD1], h2⟩

/-! ## 4. The Misner gluing: the closed wedge `closure V`, `S₁` glued to `S₂` by the boost -/

namespace MisnerWedge

/-- The direction `p = (0; 1, 0)` of `c̃` at `p₀`, `GX.SingularHSStructure.isoBasePt`. -/
local notation "p₁" => SingularHSStructure.isoBasePt

open WedgeGlue SpacelikeWedge

/-- **The space `𝒱`**: the quotient of `closure V`, `V = I⁺(S_a) ∩ I⁻(S_{a+ζ})`, by `p ∼ Φ_ζ p`, `p ∈ S_a`, `Φ_ζ` the boost of rapidity
`ζ`; the quotient topology. -/
abbrev Space (a ζ : ℝ) : Type := LeafQuot (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ)

/-- The class map `closure V → 𝒱`. -/
abbrev mk (a ζ : ℝ) : closure (misnerWedge a (a + ζ)) → Space a ζ := cls _ _ _

/-- **The line `c`** of `𝒱`: the classes of the points of `c̃`. -/
def line (a ζ : ℝ) : Set (Space a ζ) := mk a ζ '' {p | (p : AdSCover 2) ∈ adsInstLift}

theorem nonempty_domain : (misner.U : Set (AdSCover 2)).Nonempty := ⟨_, misnerPoint.pt_mem⟩

variable {a ζ : ℝ} (hζ : 0 < ζ) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **The singular AdS structure of `𝒱`**, of record by DEC-372 (b): the glued regular structure of `𝒱 ∖ c`, `GX.WedgeGlue.IsSlabGlue.regStr`, carried by the
inclusion; the points of `c` have no chart. -/
def str (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : SingularKStructure (-1) (Space a ζ) :=
  (isSlabGlue_misner a hζ).spaceStr nonempty_domain

/-- **Its singular set is `c`.** -/
theorem str_sing : (str a hζ).sing = line a ζ := (isSlabGlue_misner a hζ).spaceStr_sing _

/-! ### The circle of the line -/

/-- **`Δ` is developing data of the link of `c` in `𝒱`, read in the chart `GX.adsConeLift 1`**: the circle is at the direction `p` of `c̃`, of
type `.misner`; the period begins at the direction of `S_a`, covers the directions of the `S_x`, `a ≤ x ≤ a + ζ`, once, and the holonomy
is the boost of rapidity `ζ`, which glues `S_a` to `S_{a+ζ}`; and `Δ` reads the quotient (`GX.GammaLinkCircle.DevData.IsGlueLine`). -/
structure IsLine {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (a ζ : ℝ) : Prop where
  pt_eq : C.pt = p₁
  type : C.HasType .misner
  zero : Δ.d 0 = dirOf C.pt (spaceVec a)
  image : Δ.d '' Icc 0 1 = (fun x => dirOf C.pt (spaceVec x)) '' Icc a (a + ζ)
  hol : ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 ζ
  glue : Δ.IsGlueLine (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) adsInstLift (misner.Φ ζ) (adsConeLift 1)

/-- `closure V` in the chart: the axis, and the directions of the `S_x`, `a ≤ x ≤ a + ζ`. -/
theorem coneLift_mem_closure_iff (a : ℝ) (hζ : 0 < ζ) {u : 𝕄} (hu : tpMk p₁ u ≠ 0) :
    adsConeLift 1 u ∈ closure (misnerWedge a (a + ζ)) ↔ dirOf p₁ u ∈ spaceDir '' Icc a (a + ζ) := by
  rw [mem_closure_misnerWedge_iff (by linarith), or_iff_left fun h => hu ((coneLift_mem_line_iff u).1 h)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, ((coneLift_mem_halfPlane_iff _ u).1 ⟨h1, rfl⟩).2.symm⟩
  · rintro ⟨x, hx, e⟩
    obtain ⟨h1, h2⟩ := (coneLift_mem_halfPlane_iff x u).2 ⟨hu, e.symm⟩
    exact ⟨h1, h2 ▸ hx⟩

/-- **The circle of the line exists**, for all `a` and all `ζ > 0`. -/
theorem exists_isLine (a : ℝ) (hζ : 0 < ζ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), IsLine Δ a ζ := by
  have hp : p₁ ∈ HS.piece 2 .deSitter := SingularHSStructure.isoBasePt_mem
  have hq : 0 < Causal.Flat.minkQ (p₁ : 𝕄) := hp
  have hr := HS.region_eq_of_mem hp
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p₁
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictMono_lift_spaceDir hθ
  have haζ : a < a + ζ := by linarith
  obtain ⟨L, i, cs, hcs, hL, E, D, f, ⟨hD, hfix, hf1, hf, t, ht⟩, ⟨Δ, d1, d2, d3, d4⟩, -⟩ :=
    exists_arc_devData hq.le θ (hT haζ) (hlt _ _) (ρ := boostGammaP ζ) (by rw [hd, hd, boost_smul_spaceDir])
  have himg : linkCover p₁ θ '' Icc (T a) (T (a + ζ)) = spaceDir '' Icc a (a + ζ) := by
    ext σ
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc haζ.le hTc.continuousOn ht
      exact ⟨x, hx, (hd x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, ⟨hT.monotone hx.1, hT.monotone hx.2⟩, hd x⟩
  have hh : GTilde.IsHyperbolic f := (isHyperbolic_iff_ne_one_of_lift hp hf hfix).2 hf1
  have hσ : spaceDir a ∈ linkCover p₁ θ '' range D := ⟨_, ⟨t, ht⟩, hd a⟩
  have hty : (GammaLinkCircle.mk p₁ cs hcs hL).HasType .misner := by
    refine ⟨θ, hθ, E, D, f, hD, hr, hh, hfix, ?_⟩
    rcases GammaLinkCircle.IsLiftedDev.spacelike_degree_zero (C := ⟨p₁, cs, hcs, hL⟩) hθ hD hp hh hfix with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact (iPlus_not_spacelike_ds hr _ (h.subset hσ) (spaceDir_spacelike a)).elim
    · exact (iMinus_not_spacelike_ds hr _ (h.subset hσ) (spaceDir_spacelike a)).elim
    · exact h
  refine ⟨L, i, _, Δ, rfl, hty, d1.trans (hd a), d4.trans himg, by rw [d2]; rfl, ?_, ⟨1, fun u => ?_⟩, coneLift_mem_line_iff, d3,
    fun u hu => ?_, fun u => ?_, fun u => ?_⟩
  · exact (isOpen_adsConeSheet 1).isOpenEmbedding_subtypeVal.comp (adsConeHomeo (Or.inl rfl)).isOpenEmbedding
  · rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl
  · rw [d4, himg]; exact coneLift_mem_closure_iff a hζ hu
  · rw [coneLift_mem_halfPlane_iff, d1, hd]
  · rw [d2]; exact adsBoost_coneLift ζ u

/-- **`closure V` lies in the image of the chart**: there `x₀ > 0` and `|θ| < π/2`. -/
theorem closure_subset_range (a : ℝ) (hζ : 0 < ζ) : closure (misnerWedge a (a + ζ)) ⊆ range (adsConeLift 1) := by
  intro w hw
  have hθ : -(π / 2) < w.angle ∧ w.angle < π / 2 := by
    rcases (mem_closure_misnerWedge_iff (by linarith) w).1 hw with ⟨h, -⟩ | h
    · exact ⟨h.1, h.2.1⟩
    · rw [(mem_adsInstLift_iff.1 h).1]; constructor <;> linarith [Real.pi_pos]
  have h1 : w ∈ adsConeSheet 1 := by
    refine ⟨?_, ?_⟩
    · rw [Real.arccos_one, sub_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]
    · have : 0 < adsRad w.space * Real.cos w.angle := mul_pos (adsRad_pos _) (Real.cos_pos_of_mem_Ioo hθ)
      change -1 < 1 * (adsRad w.space * Real.cos w.angle)
      linarith
  exact ⟨(adsConeHomeo (Or.inl rfl)).symm ⟨w, h1⟩, congrArg Subtype.val ((adsConeHomeo (Or.inl rfl)).apply_symm_apply ⟨w, h1⟩)⟩

theorem glueNhd_eq_univ (a : ℝ) (hζ : 0 < ζ) :
    glueNhd (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ) (adsConeLift 1) = univ :=
  eq_univ_of_forall fun z => by
    obtain ⟨p, rfl⟩ := isQuotientMap_cls.surjective z
    exact ⟨p, closure_subset_range a hζ p.2, rfl⟩

/-- **The cone chart of `𝒱` along `c`**: `[[E s, t], r] ↦` the class of the point of `ũAdS₃` over `Ξ(r (cos t p + sin t w(s)))`, for `s` in the
period `[0, 1]`. -/
def lineChart (h : IsLine Δ a ζ) : OpenPartialHomeomorph (Susp (BiSusp L)) (Space a ζ) :=
  (isSlabGlue_misner a hζ).lineChart h.glue

/-- **`𝒱` is `e(𝔢(L))`**: the cone chart is an isomorphism of singular AdS structures from the whole of `e(𝔢(L))` onto the whole of `𝒱`. -/
theorem isIso_lineChart (h : IsLine Δ a ζ) :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIso (str a hζ) (lineChart hζ h) ∧ (lineChart hζ h).source = univ ∧
      (lineChart hζ h).target = univ :=
  ⟨(isSlabGlue_misner a hζ).isIso_lineChart _ h.glue, rfl, by
    rw [lineChart, IsSlabGlue.lineChart, h.glue.leafChart_target]; exact glueNhd_eq_univ a hζ⟩

theorem isSingLinePointVia (h : IsLine Δ a ζ) {x : Space a ζ} (hx : x ∈ line a ζ) : (str a hζ).IsSingLinePointVia x Δ :=
  (isSlabGlue_misner a hζ).isSingLinePointVia _ h.glue hx (glueNhd_eq_univ a hζ ▸ mem_univ x)

/-- **The type of every link** of a point of `c`, whatever the circle and the local model: Misner. -/
theorem linkType_eq {x : Space a ζ} (hx : x ∈ line a ζ) (h : (str a hζ).IsSingLinePointVia x Δ) : C.linkType = .misner := by
  obtain ⟨L', _, C', Δ', h'⟩ := exists_isLine a hζ
  have e : C'.linkType = .misner := GammaLinkCircle.hasType_iff.1 h'.type
  rcases (isSingLinePointVia hζ h' hx).linkType_eq_or_antipode h with h1 | h1
  · exact h1.trans e
  · rw [h1, e]; rfl

/-- **`c` is a closed embedded line** of `𝒱`. -/
theorem isClosedEmbedding_line (a : ℝ) (hζ : 0 < ζ) : ∃ hF : ∀ b, adsGeodPt b ∈ closure (misnerWedge a (a + ζ)),
    IsClosedEmbedding (fun b => mk a ζ ⟨adsGeodPt b, hF b⟩) ∧ range (fun b => mk a ζ ⟨adsGeodPt b, hF b⟩) = line a ζ := by
  have hG := isSlabGlue_misner a hζ
  have hc : ∀ b, adsGeodPt b ∈ adsInstLift := fun b => by rw [adsInstLift_eq_range]; exact ⟨b, rfl⟩
  refine ⟨fun b => hG.subset_F (hc b), hG.isLeafGlue.isClosedEmbedding_cls_comp
    (AdSTachyonSpace.isClosedEmbedding_linePt 0) _ (fun b h => hG.disj _ (hc b) h.1)
    fun b h => hG.disj _ (hc b) ((hG.mem_image_P _).1 h).1, ?_⟩
  ext z
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨_, hc b, rfl⟩
  · rintro ⟨⟨w, hw⟩, hwc, rfl⟩
    obtain ⟨b, rfl⟩ : w ∈ range adsGeodPt := adsInstLift_eq_range ▸ hwc
    exact ⟨b, rfl⟩

/-- `V` as an open set. -/
theorem mem_band_iff {a : ℝ} (hζ : 0 < ζ) {w : AdSCover 2} : w ∈ band misner a (a + ζ) ↔ w ∈ misnerWedge a (a + ζ) :=
  (mem_misnerWedge_iff (by linarith)).symm

/-- **`𝒱` is homeomorphic to `ℝ³`.** -/
theorem nonempty_homeo_R3 (a : ℝ) (hζ : 0 < ζ) : Nonempty (Space a ζ ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isLine a hζ
  obtain ⟨-, h1, h2⟩ := isIso_lineChart hζ h
  exact ⟨((lineChart hζ h).toHomeomorphOfSourceEqUnivTargetEqUniv h1 h2).symm.trans
    (suspHomeoR3 (BiSusp.homeomorphSph2 (Classical.choice C.isCircle)))⟩

/-- Every point of `c` is in the image of a cone chart. -/
theorem exists_glueLine (a : ℝ) (hζ : 0 < ζ) (x : Space a ζ) (_ : x ∈ line a ζ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2),
      Δ.IsGlueLine (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) adsInstLift (misner.Φ ζ) Φ ∧
        x ∈ glueNhd (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ) Φ := by
  obtain ⟨L, i, C, Δ, h⟩ := exists_isLine a hζ
  exact ⟨L, i, C, Δ, _, h.glue, glueNhd_eq_univ a hζ ▸ mem_univ x⟩

/-- **No point of `c` is regular in fact**: the holonomy of its links is not `1`. -/
theorem no_regular_extension {x : Space a ζ} (hx : x ∈ line a ζ) : ¬ (str a hζ).IsRegularInFact x :=
  (((isSlabGlue_misner a hζ).singular_of_lines nonempty_domain (exists_glueLine a hζ)).2.1 x hx).2

/-- **The structure is determined by the gluing**: a structure `S` on `𝒱` for which the class map on `V`, and on one strip `|x − a| < δ`,
`δ ≤ ζ/2`, around `S_a` the map `k`, `k w = [w]` at rapidity `x ≥ a` and `k w = [Φ_ζ w]` at rapidity `x ≤ a`, are embeddings has singular set
exactly `c`, and is `GX.MisnerWedge.str` up to the identity. That the points of `c` are singular for `S` is not a hypothesis. -/
theorem str_unique_of_glue {S : SingularKStructure (-1) (Space a ζ)} {δ : ℝ} (hδ : 0 < δ) (hδζ : δ ≤ ζ / 2)
    {i : band misner a (a + ζ) → Space a ζ} {k : band misner (a - δ) (a + δ) → Space a ζ}
    (hi : ∀ w, ∃ hw, i w = mk a ζ ⟨w, hw⟩)
    (hk : ∀ w : band misner (a - δ) (a + δ), a ≤ misnerRapidity w → ∃ hw, k w = mk a ζ ⟨w, hw⟩)
    (hk' : ∀ w : band misner (a - δ) (a + δ), misnerRapidity w ≤ a → ∃ hw, k w = mk a ζ ⟨adsBoost ζ w, hw⟩)
    (h₁ : (adsCoverStructure.restrictOpens (band misner a (a + ζ))).IsIsoEmbedding S i)
    (h₂ : (adsCoverStructure.restrictOpens (band misner (a - δ) (a + δ))).IsIsoEmbedding S k) :
    S.sing = line a ζ ∧ (str a hζ).IsIso S (OpenPartialHomeomorph.refl _) :=
  (isSlabGlue_misner a hζ).spaceStr_unique_of_glue _ (fun _ hx => no_regular_extension hζ hx) hδ hδζ hi hk hk' h₁ h₂

/-- **BBS § 3.7, l.1351–1355 and footnote (l.1357–1358): the Misner gluing**, at the space-like geodesic of record `c̃`, on the side `|t| < y₂`:
`S₁ = S_a`, `S₂ = S_{a+ζ}`, for all `a` and all `ζ > 0`. `𝒱 = GX.MisnerWedge.Space a ζ` is `closure V` with `S₁` glued to `S₂` by the boost `Φ_ζ`, and
`A = GX.MisnerWedge.str a hζ`.

* The singular set of `A` is `c`, a closed embedded line; `𝒱 ∖ c` with the glued regular structure embeds in `(𝒱, A)` by the inclusion, and so
  does `V ⊂ ũAdS₃` by `w ↦ [w]`.
* `(𝒱, A)` is a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred and in the literal form.
* `c` is a singular line, every singular line lies in it, and no point is an interaction.
* There are circles `L` with data `GX.MisnerWedge.IsLine`, and for each of them the cone chart is an isomorphism from the whole of `e(𝔢(L))` onto
  the whole of `𝒱`.
* At every point of `c`, the line type is `.misner`, and every link, in any local model, has type `.misner`, degree `0`, and
  `i⁺(L) = i⁻(L) = ∅` (l.876–878).
* No point of `c` is regular in fact; and every structure on `𝒱` in which `𝒱 ∖ c`, with the glued structure, embeds by the inclusion has
  singular set `c`, and is `A` up to the identity.
* Every point of `𝒱 ∖ c` is on a closed time-like curve of `(𝒱, A)`, and every neighbourhood of a point of `c` contains one. -/
theorem misnerWedge_singular (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let A := str a hζ
    (A.sing = line a ζ ∧ IsClosed (line a ζ) ∧ Nonempty (ℝ ≃ₜ line a ζ)) ∧
    ((isSlabGlue_misner a hζ).regStr.IsIsoEmbedding A Subtype.val ∧
      (adsCoverStructure.restrictOpens (band misner a (a + ζ))).IsIsoEmbedding A
        fun w => mk a ζ ⟨w, subset_closure ((mem_band_iff hζ).1 w.2)⟩) ∧
    (IsSingularAdSSpacetime (Space a ζ) A ∧ IsSingularKSpacetimeCentred (-1) (Space a ζ) A ∧
      IsSingularKSpacetimeLiteral (-1) (Space a ζ) A) ∧
    (A.IsSingularLine (line a ζ) ∧ ∀ l, A.IsSingularLine l → l ⊆ line a ζ) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    ((∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), IsLine Δ a ζ) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (h : IsLine Δ a ζ),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso A (lineChart hζ h) ∧ (lineChart hζ h).source = univ ∧
          (lineChart hζ h).target = univ) ∧
    (∀ x ∈ line a ζ, (A.IsSingLinePoint x ∧ A.HasLineType x .misner) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        C.HasType .misner ∧ C.linkType.degree = 0 ∧ C.iPlusL = ∅ ∧ C.iMinusL = ∅) ∧
    ((∀ x ∈ line a ζ, ¬ A.IsRegularInFact x) ∧
      ∀ S : SingularKStructure (-1) (Space a ζ), (isSlabGlue_misner a hζ).regStr.IsIsoEmbedding S Subtype.val →
        S.sing = line a ζ ∧ A.IsIso S (OpenPartialHomeomorph.refl _)) ∧
    (∀ z ∉ line a ζ, ∃ γ, A.IsClosedCurve (KLt (-1)) γ ∧ γ 0 = z) ∧
    ∀ x ∈ line a ζ, ∀ N ∈ 𝓝 x, ∃ γ, A.IsClosedCurve (KLt (-1)) γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N := by
  intro A
  have hG := isSlabGlue_misner a hζ
  obtain ⟨h1, h2, h3, h4⟩ := hG.singular_of_lines nonempty_domain (exists_glueLine a hζ)
  obtain ⟨hF, k1, k2⟩ := isClosedEmbedding_line a hζ
  have hs : A.sing = line a ζ := str_sing hζ
  obtain ⟨-, -, -, -, c1, c2⟩ := misner_glue_printed a hζ
  refine ⟨⟨hs, k2 ▸ k1.isClosed_range, ⟨k1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr k2)⟩⟩,
    ⟨hG.isIsoEmbedding_coe _, ?_⟩, h1, ⟨⟨k2 ▸ isConnected_range k1.continuous, hs.symm.subset, fun x hx => (h2 x hx).1⟩,
      fun l hl => hs ▸ hl.2.1⟩, h3, ⟨exists_isLine a hζ, fun L _ C Δ h => isIso_lineChart hζ h⟩, fun x hx => ⟨⟨(h2 x hx).1, ?_⟩,
      fun L _ C Δ h => ?_⟩, ⟨fun x hx => (h2 x hx).2, h4⟩, fun z hz => ?_, ?_⟩
  · exact hG.isIsoEmbedding_wedge _ fun w => ⟨_, rfl⟩
  · obtain ⟨L, _, C, Δ, h⟩ := exists_isLine a hζ
    exact ⟨L, inferInstance, C, Δ, isSingLinePointVia hζ h hx, by rw [GammaLinkCircle.hasType_iff.1 h.type]; rfl⟩
  · have e := linkType_eq hζ hx h
    have e' : C.HasType .misner := GammaLinkCircle.hasType_iff.2 e
    exact ⟨e', by rw [e]; rfl, GammaLinkCircle.HasType.iPlusL_iMinusL.2.2.1 e'⟩
  · obtain ⟨γ, h, h0⟩ := c1 ⟨z, hz⟩
    exact ⟨_, hG.isClosedCurve_coe _ (isKInvariant_klt (-1)) h, congrArg Subtype.val h0⟩
  · rintro _ ⟨q, hq, rfl⟩ N hN
    obtain ⟨γ, h, h0⟩ := c2 q hq N hN
    exact ⟨_, hG.isClosedCurve_coe _ (isKInvariant_klt (-1)) h, h0⟩

/-- **Instance** (`a = 0`, `ζ = 1`). `𝒱` is a singular AdS spacetime. The class of the point `(θ, y) = (0, 2e₁)` of `c̃` is singular, not regular in
fact, with a link of type `.misner`, of degree `0`. The point `u = (0, e₂)` of `S₀` and its image `v = Φ₁ u ≠ u` on `S₁` have one class, a
regular point, which is on a closed time-like curve; the point `Φ_{1/2} u` is in `V`, its class is regular and is alone. -/
theorem misnerWedge_instance :
    let A := str 0 one_pos
    let F := closure (misnerWedge 0 (0 + 1))
    let m := mk 0 1
    IsSingularAdSSpacetime (Space 0 1) A ∧
    (∃ x : F, (x : AdSCover 2) = AdSCover.mk 0 ((2 : ℝ) • eSp 0) ∧ m x ∈ A.sing ∧ ¬ A.IsRegularInFact (m x) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia (m x) Δ ∧
        C.HasType .misner ∧ C.linkType.degree = 0) ∧
    ∃ u v w : F, (u : AdSCover 2) = misnerPoint.pt ∧ (v : AdSCover 2) = adsBoost 1 u ∧ (w : AdSCover 2) = adsBoost (1 / 2) u ∧
      (u : AdSCover 2) ∈ misnerHalfPlane 0 ∧ (v : AdSCover 2) ∈ misnerHalfPlane 1 ∧ (w : AdSCover 2) ∈ misnerWedge 0 1 ∧
      u ≠ v ∧ m u = m v ∧ (∀ q, m w = m q ↔ w = q) ∧ m u ∉ A.sing ∧ m w ∉ A.sing ∧
      ∃ γ, A.IsClosedCurve (KLt (-1)) γ ∧ γ 0 = m u := by
  intro A F m
  have hG := isSlabGlue_misner 0 one_pos
  obtain ⟨⟨hs, -⟩, -, ⟨hA, -⟩, -, -, -, hl, ⟨hn, -⟩, hc, -⟩ := misnerWedge_singular 0 one_pos
  obtain ⟨⟨u, v, w, eu, ev, ew, hu, hv, huv, huv', hur, hw, hwr, hw', -⟩, -⟩ := misner_glue_instance
  have hx : (AdSCover.mk 0 ((2 : ℝ) • eSp 0) : AdSCover 2) ∈ adsInstLift := by rw [adsInstLift_eq_range]; exact ⟨2, rfl⟩
  have hns : ∀ q : F, (q : AdSCover 2) ∈ misnerDomain → m q ∉ line 0 1 := fun q hq => (hG.cls_mem_reg_iff q).2 hq
  refine ⟨hA, ⟨⟨_, hG.subset_F hx⟩, rfl, hs.symm.subset ⟨_, hx, rfl⟩, hn _ ⟨_, hx, rfl⟩, ?_⟩, u, v, w, eu, ev, ew, hu, hv, hw, huv,
    huv', hw', ?_, ?_, hc _ (hns u hu.1)⟩
  · obtain ⟨⟨⟨-, L, _, C, Δ, h⟩, -⟩, h'⟩ := hl (m ⟨_, hG.subset_F hx⟩) ⟨_, hx, rfl⟩
    obtain ⟨h3, h4, -⟩ := h' L _ C Δ h
    exact ⟨L, inferInstance, C, Δ, h, h3, h4⟩
  · rw [hs]; exact hns u hu.1
  · rw [hs]; exact hns w ((mem_misnerWedge_iff one_pos).1 hw).1

end MisnerWedge

end GX
