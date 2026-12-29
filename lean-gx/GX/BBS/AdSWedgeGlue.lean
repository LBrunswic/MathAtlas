import GX.BBS.AdSShiftQuotient
import GX.BBS.AdSPhotonSpace
import GX.BBS.CTCMisnerLine

/-!
# The glued wedges are the quotients (BBS § 3.7): for the light-like gluing of `W` and the Misner gluing of `V`, the closure of the wedge glued along its faces, less the lines, is isomorphic to `E/⟨U_ζ⟩`, resp. `U/⟨Φ_ζ⟩`; one theorem for every `GX.ShiftQuotient.Datum`

Target `T-bbs-ads-wedge-glue-quotient` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, § 3.7, l.1351–1358 and l.1450–1454. No label is marked. 0 `sorry`, standard axioms only.

> Now, instead of removing the intersection $V$ between the future of $S_1$ and the past of $S_2$, keep it and remove the
> other part (the main part!) of $\uAdS_3$. Glue its two boundary components $S_1$, $S_2$ by an AdS-isometry fixing $c$
> pointwise. (l.1352–1354) […] they are surrounded by CTC (footnote, l.1358)
>
> As a matter of fact, when we glue the wedge $W$ between $P_1$ and $P_2$ we obtain a (static) extreme BTZ black-holes as
> described in \cite{BTZ} (l.1451–1452)

## Main declarations (namespace `GX.WedgeGlue`)

* **(0) General.** `IsSlabGlue 𝒟 Λ F P a ζ`: `𝒟` a datum `(U, Φ_s, f)`, `ζ > 0`, `F = {w ∈ U | a ≤ f w ≤ a + ζ} ∪ Λ` closed in `ũAdS₃`,
  `P = {f = a}`, `Λ` disjoint from `U` and fixed pointwise by `Φ_ζ`. That `Λ` is closed and `closure P ⊆ P ∪ Λ` follow
  (`isClosed_Λ`, `closure_P`). **`IsSlabGlue.glue_printed`**: the hypotheses of `GX.AdSPhotonSpace.IsLeafGlue` hold, so the classes of
  `p ∼ Φ_ζ p` on `P`, the class map closed and proper, the quotient Hausdorff and locally compact; off the image of `Λ`, an open set
  `reg`, `[p] ↦` the orbit of `p` is a homeomorphism `homeo` onto `U/⟨Φ_ζ⟩`; the structure `regStr`, carried from
  `GX.ShiftQuotient.Datum.quot`, is regular; the class map on `{a < f < a + ζ}` and the map across the face (`w ↦ [w]` for `f w ≥ a`,
  `[Φ_ζ w]` for `f w ≤ a`, on `|f − a| < δ ≤ ζ/2`) embed in it; and it is the only such structure, up to the identity. So `regStr` is the
  structure obtained by gluing.
* **(1) Light-like.** `closure_wedge_eq`: `closure W = W ∪ P₁ ∪ P₂ ∪ c ∪ c₊`. **`line_printed`**: for the data `(c, Q, U)` of any light-like
  geodesic, the glued `closure W` less `c ∪ c₊` is isomorphic to `E/⟨U_ζ⟩`, `E = I⁺(c) ∩ I⁻(c₊)`. **`photon_glue_printed`**: at the geodesic of
  record, it is homeomorphic to an open annulus times the line, and its metric is `GX.btzMetric 0 0 1 r` on the whole of it.
* **(2) Misner.** `mem_closure_misnerWedge_iff`, **`misner_glue_printed`**: `closure V = V ∪ S₁ ∪ S₂ ∪ c̃`; the glued `closure V` less `c̃` is
  isomorphic to `U/⟨Φ_ζ⟩`; each of its points is on a closed time-like curve of it, and every neighbourhood of a point of `c̃` in the glued
  space contains such a curve.
* **(3)** `isSlabGlue_static`: the closed wedge of the space-like geodesic is a slab too, so (0) holds for it.
* **Instances** `photon_glue_instance`, `misner_glue_instance`: `ζ = 1`, `a = 0`.

## Hypothesis checklist

| BBS | here |
|---|---|
| `W` « between `P₁` and `P₂` » (l.1451) | ✓ `GX.adsLineWedge c Q a (a + ζ)`, `P₁ = P_a`, `P₂ = P_{a+ζ}`, every light-like `c`, every `a`, every `ζ > 0` |
| « we glue the wedge `W` » (l.1451) | ⚠ reading: the quotient of `closure W`, which contains `c` and `c₊`, by `p ∼ U_ζ p` on `P₁`, of record by DEC-372 (a) |
| « a (static) extreme BTZ black-holes » (l.1452) | ⚠ reading: formula (2) of [BTZ] with `M = 0`, `J = 0`, `l = 1`, on the glued space less its two lines; at the geodesic of record |
| « two space-like half-planes with common boundary » `c` (l.1351) | ⚠ `S_a`, `S_{a+ζ}` of `GX.ShiftQuotient.misnerHalfPlane`, `c̃` of record: SCOPE (c) |
| `V`, future of `S₁` and past of `S₂` (l.1352–1353) | ✓ `misnerWedge a (a + ζ)`, by definition `I⁺(S₁) ∩ I⁻(S₂)` in `ũAdS₃` |
| « Glue its two boundary components » (l.1353) | ⚠ the same reading, of record by DEC-372 (a): the quotient of `closure V`, which contains `c` |
| « an AdS-isometry fixing `c` pointwise » (l.1354) | ✓ the boost `Φ_ζ`, which carries `S₁` onto `S₂` |
| « surrounded by CTC » (l.1358) | ✓ near every point of `c̃`, and through every point off `c̃` |

## SCOPE (disclosed)

* **(a) Off the lines only.** « the resulting spacetime contains a space-like line of degree `0`, i.e. what we have called a Misner singular
  line » (l.1354–1355) is not here, nor any structure on a whole quotient: that `c̃` is a Misner line of degree `0` and the glued `closure V` a
  singular AdS spacetime is `GX.MisnerWedge.misnerWedge_singular` (`GX.BBS.AdSMisnerSingular`). For `c`, `c₊` in the glued `W`, « extreme
  BTZ-like singularities » (l.1450), it is `GX.ExtremeWedge.extremeWedge_singular` (`GX.BBS.AdSExtremeSingular`). No sign is stated.
* **(b) The mass.** `M = J = 0` is what `GX.BBS.AdSShiftQuotient`, SCOPE (b), discusses: [BTZ] calls it the vacuum state, and the metric has
  no horizon on `r > 0`. Nothing is said of `|J| = Ml`, `M > 0`. The comparison is with the glued space less its lines.
* **(c) Normalisation.** `line_printed` is for every light-like geodesic; the annulus and the metric, and all of (2), are at the geodesics of
  record. Not stated: that `S_a` is space-like, that every pair of half-planes as in l.1351 is one of these up to an isometry, and that the
  isometry of l.1354 is `Φ_ζ` (the only one in `G₋₁`, `GX.SpacelikeWedge.glue_unique`; by hand, the only other one that fixes `c̃` pointwise and carries `S₁` onto `S₂` reverses the time, and is
  equal to `Φ_ζ` on `S₁`, so the gluing is the same).
* **(d)** Of l.1334–1336 (degree `2k`), l.1357–1363 (the name, Minkowski, the 3+1 analogue), and l.1443–1447 (the cut along `L⁺`, its degree and
  its sign: `GX.BBS.AdSPhotonCut`) nothing is here. « Non extreme » is `GX.BBS.AdSBTZRegularPart` for the regular part; (3) is not compared with it.
* **(e) Closed curves** are those of `GX.SingularChartStructure.IsClosedCurve`, `R = KLt (−1)`. « Surrounded » is read as in l.1059–1060,
  « any neighborhood of such a point contains closed time-like curves »; that the curves go round `c̃` is not stated (by hand: once).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `IsQuotientMap.lift`, `LocallyFinite.isClosed_iUnion`,
`IsCompact.eventually_forall_of_forall_eventually`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real

namespace GX

open AdSCover

namespace WedgeGlue

open ShiftQuotient ShiftQuotient.Datum AdSPhotonSpace

/-! ## 1. The slab `{a ≤ f ≤ a + ζ}` glued along its faces, for a datum `𝒟` -/

/-- **The gluing of the slab of a datum along its two faces.** `𝒟` is an open set `U` of `ũAdS₃` with a one-parameter group `Φ_s` of
isometries and a function `f`, `f ∘ Φ_s = f + s` (`GX.ShiftQuotient.Datum`). `F = {w ∈ U | a ≤ f w ≤ a + ζ} ∪ Λ` is closed in `ũAdS₃`,
`P = {w ∈ U | f w = a}` is the lower face, and `Λ` misses `U` and is fixed pointwise by `Φ_ζ`. -/
structure IsSlabGlue (𝒟 : Datum) (Λ F P : Set (AdSCover 2)) (a ζ : ℝ) : Prop where
  pos : 0 < ζ
  mem_F : ∀ w, w ∈ F ↔ (w ∈ 𝒟.U ∧ 𝒟.f w ∈ Icc a (a + ζ)) ∨ w ∈ Λ
  mem_P : ∀ w, w ∈ P ↔ w ∈ 𝒟.U ∧ 𝒟.f w = a
  isClosed : IsClosed F
  disj : ∀ w ∈ Λ, w ∉ 𝒟.U
  fix : ∀ w ∈ Λ, 𝒟.Φ ζ w = w

namespace IsSlabGlue

variable {𝒟 : Datum} {Λ F P : Set (AdSCover 2)} {a ζ : ℝ} (h : IsSlabGlue 𝒟 Λ F P a ζ)
include h

theorem ne : ζ ≠ 0 := h.pos.ne'

theorem mem_F_of_mem {w : AdSCover 2} (hw : w ∈ 𝒟.U) (hf : 𝒟.f w ∈ Icc a (a + ζ)) : w ∈ F :=
  (h.mem_F w).2 (Or.inl ⟨hw, hf⟩)

theorem f_mem {w : AdSCover 2} (hF : w ∈ F) (hw : w ∈ 𝒟.U) : 𝒟.f w ∈ Icc a (a + ζ) :=
  ((h.mem_F w).1 hF).elim (·.2) fun h1 => absurd hw (h.disj w h1)

/-- **The points of `F` off `U` are those of `Λ`.** -/
theorem notMem_iff {w : AdSCover 2} (hF : w ∈ F) : w ∉ 𝒟.U ↔ w ∈ Λ :=
  ⟨fun h1 => ((h.mem_F w).1 hF).resolve_left fun h2 => h1 h2.1, h.disj w⟩

/-- `Λ` is closed. -/
theorem isClosed_Λ : IsClosed Λ := by
  have e : Λ = F ∩ (𝒟.U : Set (AdSCover 2))ᶜ := by
    ext w
    exact ⟨fun hw => ⟨(h.mem_F w).2 (Or.inr hw), h.disj w hw⟩, fun hw => (h.notMem_iff hw.1).1 hw.2⟩
  rw [e]; exact h.isClosed.inter 𝒟.U.isOpen.isClosed_compl

/-- **`closure P ⊆ P ∪ Λ`**: nothing else is adherent to the face, since `F` is closed and `f` continuous on `U`. -/
theorem closure_P : closure P ⊆ P ∪ Λ := by
  intro w hw
  have hF : w ∈ F := closure_minimal (fun v hv => by
    obtain ⟨h1, h2⟩ := (h.mem_P v).1 hv
    exact h.mem_F_of_mem h1 ⟨h2.ge, by linarith [h.pos]⟩) h.isClosed hw
  by_cases hU : w ∈ 𝒟.U
  · refine Or.inl ((h.mem_P w).2 ⟨hU, ?_⟩)
    by_contra hne
    obtain ⟨v, h1, h2⟩ := mem_closure_iff.1 hw _
      (𝒟.cont.isOpen_inter_preimage 𝒟.U.isOpen (isOpen_compl_singleton (x := a))) ⟨hU, hne⟩
    exact h1.2 ((h.mem_P v).1 h2).2
  · exact Or.inr ((h.notMem_iff hF).1 hU)

/-- **The hypotheses of `GX.AdSPhotonSpace.IsLeafGlue` hold.** -/
theorem isLeafGlue : IsLeafGlue F P (𝒟.Φ ζ) where
  isClosed := h.isClosed
  subset w hw := by
    obtain ⟨h1, h2⟩ := (h.mem_P w).1 hw
    exact h.mem_F_of_mem h1 ⟨h2.ge, by linarith [h.pos]⟩
  image w hw := by
    obtain ⟨h1, h2⟩ := (h.mem_P w).1 hw
    exact h.mem_F_of_mem (𝒟.mem _ h1) (by rw [𝒟.shift _ _ h1, h2]; exact ⟨by linarith [h.pos], le_rfl⟩)
  disj w hw hw' := by
    obtain ⟨h1, h2⟩ := (h.mem_P w).1 hw
    have := ((h.mem_P _).1 hw').2
    rw [𝒟.shift _ _ h1, h2] at this
    linarith [h.pos]
  fix w hw hw' := h.fix w ((h.closure_P hw).resolve_left hw')

/-- **`Φ_ζ P` is the upper face `{f = a + ζ}`.** -/
theorem mem_image_P (w : AdSCover 2) : w ∈ 𝒟.Φ ζ '' P ↔ w ∈ 𝒟.U ∧ 𝒟.f w = a + ζ := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := (h.mem_P v).1 hv
    exact ⟨𝒟.mem _ h1, by rw [𝒟.shift _ _ h1, h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨𝒟.Φ (-ζ) w, (h.mem_P _).2 ⟨𝒟.mem _ h1, by rw [𝒟.shift _ _ h1, h2]; ring⟩, ?_⟩
    rw [← 𝒟.add, add_neg_cancel, 𝒟.zero]

/-- A point of `Λ` is alone in its class. -/
theorem cls_eq_iff_of_mem_Λ {p : F} (hp : (p : AdSCover 2) ∈ Λ) (q : F) :
    cls F P (𝒟.Φ ζ) p = cls F P (𝒟.Φ ζ) q ↔ p = q :=
  h.isLeafGlue.cls_eq_iff_of_notMem (fun h1 => h.disj _ hp ((h.mem_P _).1 h1).1)
    (fun h1 => h.disj _ hp ((h.mem_image_P _).1 h1).1) q

/-- The image of `Λ` in the quotient is closed. -/
theorem isClosed_cls_Λ : IsClosed (cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ}) :=
  h.isLeafGlue.isClosedMap_cls _ (h.isClosed_Λ.preimage continuous_subtype_val)

/-- **The complement of the image of `Λ`** in `F/(p ∼ Φ_ζ p)`, an open set. -/
def reg : Opens (LeafQuot F P (𝒟.Φ ζ)) :=
  ⟨(cls F P (𝒟.Φ ζ) '' {p | (p : AdSCover 2) ∈ Λ})ᶜ, h.isClosed_cls_Λ.isOpen_compl⟩

/-- **`[p]` is off the image of `Λ` iff `p ∈ U`.** -/
theorem cls_mem_reg_iff (p : F) : cls F P (𝒟.Φ ζ) p ∈ h.reg ↔ (p : AdSCover 2) ∈ 𝒟.U := by
  rw [← not_iff_not, h.notMem_iff p.2]
  change ¬ ¬ _ ↔ _
  rw [not_not]
  constructor
  · rintro ⟨q, hq, e⟩
    exact (h.cls_eq_iff_of_mem_Λ hq p).1 e ▸ hq
  · exact fun hp => ⟨p, hp, rfl⟩

/-! ### The homeomorphism with the orbit space -/

/-- The slab `F ∩ U`, as the part of `F` over `reg`. -/
abbrev Slab : Type := (cls F P (𝒟.Φ ζ) ⁻¹' (h.reg : Set (LeafQuot F P (𝒟.Φ ζ))) : Set F)

theorem slab_mem (x : h.Slab) : ((x : F) : AdSCover 2) ∈ 𝒟.U := (h.cls_mem_reg_iff _).1 x.2

/-- The class map on the slab. -/
def slabCls (x : h.Slab) : h.reg := ⟨cls F P (𝒟.Φ ζ) x, x.2⟩

/-- The orbit map on the slab. -/
def slabOrb (x : h.Slab) : Orbits (Multiplicative ℤ) (𝒟.Dom ζ) :=
  orbitMk (Multiplicative ℤ) (Dom.mk ((x : F) : AdSCover 2) (h.slab_mem x))

theorem isQuotientMap_slabCls : IsQuotientMap h.slabCls :=
  isQuotientMap_cls.restrictPreimage_isOpen h.reg.isOpen

theorem continuous_slabOrb : Continuous h.slabOrb :=
  continuous_quot_mk.comp (Dom.continuous_mk (continuous_subtype_val.comp continuous_subtype_val) h.slab_mem)

/-- **Two points of the slab have one class iff they are on one orbit.** -/
theorem slabCls_eq_iff (x y : h.Slab) : h.slabCls x = h.slabCls y ↔ h.slabOrb x = h.slabOrb y := by
  have key : ∀ x y : h.Slab, ((y : F) : AdSCover 2) = 𝒟.Φ ζ ((x : F) : AdSCover 2) → h.slabOrb x = h.slabOrb y :=
    fun x y e => by
      rw [slabOrb, slabOrb, ← orbitMk_smul (Multiplicative.ofAdd (1 : ℤ)) (Dom.mk _ (h.slab_mem x))]
      refine congrArg _ (Dom.ext ?_)
      rw [Datum.pt_smul, toAdd_ofAdd, Int.cast_one, one_mul]; exact e.symm
  constructor
  · intro e
    rcases (h.isLeafGlue.cls_eq_iff _ _).1 (congrArg Subtype.val e) with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [Subtype.ext e]
    · exact key x y e
    · exact (key y x e).symm
  · intro e
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (Γ := Multiplicative ℤ) e
    have h1 := Datum.f_smul n (Dom.mk ((x : F) : AdSCover 2) (h.slab_mem x) : 𝒟.Dom ζ)
    have h2 := Datum.pt_smul n (Dom.mk ((x : F) : AdSCover 2) (h.slab_mem x) : 𝒟.Dom ζ)
    rw [hn] at h1 h2
    simp only [Dom.pt_mk] at h1 h2
    obtain ⟨x1, x2⟩ := h.f_mem x.1.2 (h.slab_mem x)
    obtain ⟨y1, y2⟩ := h.f_mem y.1.2 (h.slab_mem y)
    have hz := h.pos
    have b1 : (-1 : ℤ) ≤ n.toAdd := by
      by_contra hc
      have : (n.toAdd : ℝ) ≤ -2 := by exact_mod_cast (by omega : n.toAdd ≤ -2)
      nlinarith
    have b2 : n.toAdd ≤ (1 : ℤ) := by
      by_contra hc
      have : (2 : ℝ) ≤ n.toAdd := by exact_mod_cast (by omega : 2 ≤ n.toAdd)
      nlinarith
    refine Subtype.ext ((h.isLeafGlue.cls_eq_iff _ _).2 ?_)
    obtain h3 | h3 | h3 : n.toAdd = -1 ∨ n.toAdd = 0 ∨ n.toAdd = 1 := by omega
    · rw [h3] at h1 h2
      push_cast at h1 h2
      refine Or.inr (Or.inr ⟨(h.mem_P _).2 ⟨h.slab_mem y, by linarith⟩, ?_⟩)
      rw [h2, ← 𝒟.add, show ζ + -1 * ζ = 0 by ring, 𝒟.zero]
    · rw [h3, Int.cast_zero, zero_mul, 𝒟.zero] at h2
      exact Or.inl (Subtype.ext h2.symm)
    · rw [h3] at h1 h2
      push_cast at h1 h2
      rw [one_mul] at h1 h2
      exact Or.inr (Or.inl ⟨(h.mem_P _).2 ⟨h.slab_mem x, by linarith⟩, h2⟩)

theorem surjective_slabOrb : Function.Surjective h.slabOrb := by
  intro o
  obtain ⟨w, rfl⟩ := Quotient.exists_rep o
  obtain ⟨n, hn, -⟩ := Datum.existsUnique_smul_mem h.ne a w
  rw [abs_of_pos h.pos] at hn
  have h1 := h.mem_F_of_mem (n • w).pt_mem ⟨hn.1.le, hn.2⟩
  exact ⟨⟨⟨_, h1⟩, (h.cls_mem_reg_iff _).2 (n • w).pt_mem⟩, orbitMk_smul n w⟩

/-- **The orbit map of the slab is closed**: the translates of a set closed in the slab are locally finite in `U`. -/
theorem isClosedMap_slabOrb : IsClosedMap h.slabOrb := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := isClosed_induced_iff.1 hA
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hB
  have hq : IsQuotientMap (orbitMk (Multiplicative ℤ) : 𝒟.Dom ζ → _) := isQuotientMap_quot_mk
  rw [← hq.isClosed_preimage]
  have e : orbitMk (Multiplicative ℤ) ⁻¹' (h.slabOrb '' {x : h.Slab | ((x : F) : AdSCover 2) ∈ C}) =
      ⋃ n : Multiplicative ℤ, {w : 𝒟.Dom ζ | (n • w).pt ∈ C ∩ F} := by
    ext w
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (Γ := Multiplicative ℤ) e.symm
      exact ⟨n, by rw [mem_setOf_eq, hn]; exact ⟨hx, x.1.2⟩⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨⟨⟨_, h2⟩, (h.cls_mem_reg_iff _).2 (n • w).pt_mem⟩, h1, orbitMk_smul n w⟩
  refine Eq.mpr (congrArg IsClosed e) ?_
  refine LocallyFinite.isClosed_iUnion (fun w => ?_) fun n =>
    (hC.inter h.isClosed).preimage (Dom.continuous_pt.comp (continuous_const_smul n))
  refine ⟨{v | |𝒟.f v.pt - 𝒟.f w.pt| < 1}, (isOpen_lt (Datum.continuous_f.sub continuous_const).abs
    continuous_const).mem_nhds (by simp), ?_⟩
  refine ((Set.finite_Icc ⌊(a - 𝒟.f w.pt - 1) / ζ⌋ ⌈(a + ζ - 𝒟.f w.pt + 1) / ζ⌉).preimage
    (Multiplicative.toAdd (α := ℤ)).injective.injOn).subset ?_
  rintro n ⟨v, ⟨-, hv⟩, hvw⟩
  have h1 := h.f_mem hv (n • v).pt_mem
  rw [Datum.f_smul] at h1
  have h2 := abs_lt.1 (show |𝒟.f v.pt - 𝒟.f w.pt| < 1 from hvw)
  have hz := h.pos
  constructor
  · have : (a - 𝒟.f w.pt - 1) / ζ ≤ n.toAdd := by rw [div_le_iff₀ hz]; linarith [h1.1]
    exact_mod_cast (Int.floor_le _).trans this
  · have : (n.toAdd : ℝ) ≤ (a + ζ - 𝒟.f w.pt + 1) / ζ := by rw [le_div_iff₀ hz]; linarith [h1.2]
    exact_mod_cast this.trans (Int.le_ceil _)

theorem isQuotientMap_slabOrb : IsQuotientMap h.slabOrb :=
  h.isClosedMap_slabOrb.isQuotientMap h.continuous_slabOrb h.surjective_slabOrb

/-- `[p] ↦` the orbit of `p`, a continuous map. -/
def toOrb : C(h.reg, Orbits (Multiplicative ℤ) (𝒟.Dom ζ)) :=
  IsQuotientMap.lift (f := ⟨h.slabCls, h.isQuotientMap_slabCls.continuous⟩) h.isQuotientMap_slabCls
    ⟨h.slabOrb, h.continuous_slabOrb⟩ fun x y => (h.slabCls_eq_iff x y).1

/-- The orbit of `p ↦ [p]`, `p` in the slab, a continuous map. -/
def ofOrb : C(Orbits (Multiplicative ℤ) (𝒟.Dom ζ), h.reg) :=
  IsQuotientMap.lift (f := ⟨h.slabOrb, h.continuous_slabOrb⟩) h.isQuotientMap_slabOrb
    ⟨h.slabCls, h.isQuotientMap_slabCls.continuous⟩ fun x y => (h.slabCls_eq_iff x y).2

theorem toOrb_slabCls (x : h.Slab) : h.toOrb (h.slabCls x) = h.slabOrb x :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨h.slabCls, h.isQuotientMap_slabCls.continuous⟩)
    h.isQuotientMap_slabCls ⟨h.slabOrb, h.continuous_slabOrb⟩ fun x y => (h.slabCls_eq_iff x y).1) x

theorem ofOrb_slabOrb (x : h.Slab) : h.ofOrb (h.slabOrb x) = h.slabCls x :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨h.slabOrb, h.continuous_slabOrb⟩)
    h.isQuotientMap_slabOrb ⟨h.slabCls, h.isQuotientMap_slabCls.continuous⟩ fun x y => (h.slabCls_eq_iff x y).2) x

/-- **The homeomorphism `𝒽`** of the glued slab less `Λ` onto `U/⟨Φ_ζ⟩`, `[w] ↦` the orbit of `w`. -/
def homeo : h.reg ≃ₜ Orbits (Multiplicative ℤ) (𝒟.Dom ζ) where
  toFun := h.toOrb
  invFun := h.ofOrb
  left_inv z := by
    obtain ⟨x, rfl⟩ := h.isQuotientMap_slabCls.surjective z
    rw [toOrb_slabCls, ofOrb_slabOrb]
  right_inv z := by
    obtain ⟨x, rfl⟩ := h.isQuotientMap_slabOrb.surjective z
    rw [ofOrb_slabOrb, toOrb_slabCls]
  continuous_toFun := h.toOrb.continuous
  continuous_invFun := h.ofOrb.continuous

/-- **`𝒽 [p] = ` the orbit of `p`**, `p ∈ F ∩ U`. -/
theorem homeo_cls (p : F) (hp : (p : AdSCover 2) ∈ 𝒟.U) (hr : cls F P (𝒟.Φ ζ) p ∈ h.reg) :
    h.homeo ⟨_, hr⟩ = orbitMk (Multiplicative ℤ) (Dom.mk (p : AdSCover 2) hp) :=
  h.toOrb_slabCls ⟨p, hr⟩

/-! ### The structure -/

/-- **The regular AdS structure on the glued slab less `Λ`**: that of `U/⟨Φ_ζ⟩`, carried by `𝒽⁻¹`. -/
def regStr : SingularKStructure (-1) h.reg :=
  (𝒟.quot h.ne).carry h.homeo.symm.toOpenPartialHomeomorph

/-- **`𝒽` is an isomorphism** onto the quotient. -/
theorem isIso_homeo : h.regStr.IsIso (𝒟.quot h.ne) h.homeo.toOpenPartialHomeomorph :=
  (SingularChartStructure.isIso_carry (𝒟.quot h.ne) h.homeo.symm.toOpenPartialHomeomorph).symm_homeo

/-- **The structure is regular.** -/
theorem regStr_sing : h.regStr.sing = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have := (h.isIso_homeo.1 z trivial).2 hz
  rw [Datum.quot_sing] at this
  exact this

/-- **The map `𝒸 : U → F/(p ∼ Φ_ζ p)`**, `w ↦ 𝒽⁻¹` of the orbit of `w`: `𝒸 w = [w]` if `a ≤ f w ≤ a + ζ`, and `𝒸 w = [Φ_ζ w]` if
`a − ζ ≤ f w ≤ a`. -/
def cov (w : 𝒟.Dom ζ) : h.reg := h.homeo.symm (orbitMk (Multiplicative ℤ) w)

theorem cov_of_mem (w : 𝒟.Dom ζ) (hw : w.pt ∈ F) :
    (h.cov w : LeafQuot F P (𝒟.Φ ζ)) = cls F P (𝒟.Φ ζ) ⟨w.pt, hw⟩ := by
  have hr := (h.cls_mem_reg_iff ⟨w.pt, hw⟩).2 w.pt_mem
  have : h.cov w = ⟨_, hr⟩ := h.homeo.symm_apply_eq.2 (h.homeo_cls ⟨w.pt, hw⟩ w.pt_mem hr).symm
  rw [this]

theorem cov_smul (n : Multiplicative ℤ) (w : 𝒟.Dom ζ) : h.cov (n • w) = h.cov w :=
  congrArg h.homeo.symm (orbitMk_smul n w)

theorem cov_of_apply_mem (w : 𝒟.Dom ζ) (hw : 𝒟.Φ ζ w.pt ∈ F) :
    (h.cov w : LeafQuot F P (𝒟.Φ ζ)) = cls F P (𝒟.Φ ζ) ⟨𝒟.Φ ζ w.pt, hw⟩ := by
  have e : (Multiplicative.ofAdd (1 : ℤ) • w).pt = 𝒟.Φ ζ w.pt := by
    rw [Datum.pt_smul, toAdd_ofAdd, Int.cast_one, one_mul]
  rw [← h.cov_smul (Multiplicative.ofAdd (1 : ℤ)) w, h.cov_of_mem _ (e ▸ hw)]
  exact congrArg _ (Subtype.ext e)

theorem continuous_cov : Continuous h.cov := h.homeo.symm.continuous.comp continuous_quot_mk

theorem surjective_cov : Function.Surjective h.cov := fun z => by
  obtain ⟨w, hw⟩ := Quotient.exists_rep (h.homeo z)
  exact ⟨w, h.homeo.symm_apply_eq.2 hw⟩

/-- `𝒸` on an open set `V ⊆ U`. -/
def covOn {V : Opens (AdSCover 2)} (hV : V ≤ 𝒟.U) (v : V) : h.reg := h.cov (Dom.mk (v : AdSCover 2) (hV v.2))

/-- **`𝒸` is an embedding of structures on every open set of `U` where `f` varies by less than `ζ`.** -/
theorem isIsoEmbedding_covOn {V : Opens (AdSCover 2)} (hV : V ≤ 𝒟.U) [Nonempty V]
    (hf : ∀ v ∈ V, ∀ w ∈ V, 𝒟.f v < 𝒟.f w + ζ) :
    (adsCoverStructure.restrictOpens V).IsIsoEmbedding h.regStr (h.covOn hV) := by
  have hi : IsOpenEmbedding fun v : V => (Dom.mk (v : AdSCover 2) (hV v.2) : 𝒟.Dom ζ) := isOpenEmbedding_opensIncl hV
  have h1 : (adsCoverStructure.restrictOpens V).IsIsoEmbedding (𝒟.quot h.ne)
      fun v => orbitMk (Multiplicative ℤ) (Dom.mk (v : AdSCover 2) (hV v.2) : 𝒟.Dom ζ) := by
    refine SingularChartStructure.isIsoEmbedding_of_forall
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_quot_mk.comp hi.continuous)
        (fun v w e => ?_) ((isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := 𝒟.Dom ζ)).comp
          hi.isOpenMap)) (fun v => ?_) fun v _ b hb hvb e he hve => ?_
    · obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (Γ := Multiplicative ℤ) e
      have h2 := Datum.f_smul n (Dom.mk (v : AdSCover 2) (hV v.2) : 𝒟.Dom ζ)
      rw [hn, Dom.pt_mk, Dom.pt_mk] at h2
      have h3 := hf v v.2 w w.2
      have h4 := hf w w.2 v v.2
      have hz := h.pos
      have b1 : (-1 : ℤ) < n.toAdd := by
        by_contra hc
        have : (n.toAdd : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hc
        nlinarith
      have b2 : n.toAdd < (1 : ℤ) := by
        by_contra hc
        have : (1 : ℝ) ≤ n.toAdd := by exact_mod_cast not_lt.1 hc
        nlinarith
      have h5 : n = 1 := toAdd_eq_zero.1 (by omega)
      rw [h5, one_smul] at hn
      exact Subtype.ext (congrArg Dom.pt hn)
    · simp [SingularChartStructure.restrictOpens_sing, adsCoverStructure_sing]
    · obtain ⟨g₁, hg₁⟩ := adsCover_restrictOpens_chart hb hvb
      obtain ⟨g₂, hg₂⟩ := Datum.exists_chart_orbitMk_eq h.ne _ he hve
      refine ⟨g₂ * g₁⁻¹, ?_⟩
      filter_upwards [hg₁, hi.continuous.continuousAt.eventually hg₂] with y k1 k2
      rw [k1, mul_smul, inv_smul_smul]
      exact k2.2
  exact h1.comp ⟨h.homeo.symm.toOpenPartialHomeomorph, rfl, rfl, SingularChartStructure.isIso_carry _ _⟩

end IsSlabGlue

/-- **The open set `{lo < f < hi}`** of `U`: the wedge for `(a, a + ζ)`, a strip around the face for `(a − δ, a + δ)`. -/
def band (𝒟 : Datum) (lo hi : ℝ) : Opens (AdSCover 2) :=
  ⟨𝒟.U ∩ 𝒟.f ⁻¹' Ioo lo hi, 𝒟.cont.isOpen_inter_preimage 𝒟.U.isOpen isOpen_Ioo⟩

theorem band_le (𝒟 : Datum) (lo hi : ℝ) : band 𝒟 lo hi ≤ 𝒟.U := fun _ hw => hw.1

theorem nonempty_band {𝒟 : Datum} (hU : (𝒟.U : Set (AdSCover 2)).Nonempty) {lo hi : ℝ} (h : lo < hi) :
    Nonempty (band 𝒟 lo hi) := by
  obtain ⟨w, hw⟩ := hU
  refine ⟨⟨𝒟.Φ ((lo + hi) / 2 - 𝒟.f w) w, 𝒟.mem _ hw, ?_⟩⟩
  rw [mem_preimage, 𝒟.shift _ _ hw]
  constructor <;> linarith

namespace IsSlabGlue

variable {𝒟 : Datum} {Λ F P : Set (AdSCover 2)} {a ζ : ℝ} (h : IsSlabGlue 𝒟 Λ F P a ζ)
include h

/-- The wedge and a strip cover the glued space less `Λ`. -/
theorem cover {δ : ℝ} (hδ : 0 < δ) (z : h.reg) :
    (∃ x, h.covOn (band_le 𝒟 a (a + ζ)) x = z) ∨ ∃ y, h.covOn (band_le 𝒟 (a - δ) (a + δ)) y = z := by
  obtain ⟨x, rfl⟩ := h.isQuotientMap_slabCls.surjective z
  have hU := h.slab_mem x
  have hc : h.cov (Dom.mk _ hU) = h.slabCls x := Subtype.ext (h.cov_of_mem (Dom.mk _ hU) x.1.2)
  obtain ⟨h1, h2⟩ := h.f_mem x.1.2 hU
  rcases h1.eq_or_lt with h1 | h1
  · exact Or.inr ⟨⟨_, hU, by rw [mem_preimage, ← h1]; constructor <;> linarith⟩, hc⟩
  · rcases h2.eq_or_lt with h2 | h2
    · obtain ⟨v, hv, e⟩ := (h.mem_image_P _).2 ⟨hU, h2⟩
      obtain ⟨k1, k2⟩ := (h.mem_P v).1 hv
      refine Or.inr ⟨⟨v, k1, by rw [mem_preimage, k2]; constructor <;> linarith⟩, Subtype.ext ?_⟩
      have h3 : 𝒟.Φ ζ (Dom.mk v k1 : 𝒟.Dom ζ).pt ∈ F := by rw [Dom.pt_mk, e]; exact x.1.2
      exact (h.cov_of_apply_mem (Dom.mk v k1) h3).trans (congrArg _ (Subtype.ext e))
    · exact Or.inl ⟨⟨_, hU, h1, h2⟩, hc⟩

/-- **The gluing of a slab (0)**, for every datum `𝒟` and every slab of it closed in `ũAdS₃` by a set `Λ` that `Φ_ζ` fixes pointwise.
Write `[p]` for the class of `p ∈ F` in the quotient of `F` by the relation generated by `p ∼ Φ_ζ p`, `p ∈ P`.

* The classes are `{p, Φ_ζ p}`, `p ∈ P`, and single points; the class map is a closed proper quotient map; the quotient is Hausdorff
  and locally compact; `[p]` is off the image of `Λ` iff `p ∈ U`.
* `𝒽 [p] =` the orbit of `p` defines a homeomorphism of the quotient less the image of `Λ` onto `U/⟨Φ_ζ⟩`, and an isomorphism of
  `regStr` with the structure `𝒟.quot`; `regStr` is regular.
* The class map on the wedge `{a < f < a + ζ}` is an embedding of structures. On the strip `|f − a| < δ`, `δ ≤ ζ/2`, so is the map
  `w ↦ [w]` for `f w ≥ a`, `w ↦ [Φ_ζ w]` for `f w ≤ a`. A structure on the quotient less the image of `Λ` for which these two maps are
  embeddings, for one `δ`, is `regStr`, the identity being an isomorphism. -/
theorem glue_printed (hU : (𝒟.U : Set (AdSCover 2)).Nonempty) :
    ((∀ p q, cls F P (𝒟.Φ ζ) p = cls F P (𝒟.Φ ζ) q ↔ p = q ∨ ((p : AdSCover 2) ∈ P ∧ (q : AdSCover 2) = 𝒟.Φ ζ p) ∨
        ((q : AdSCover 2) ∈ P ∧ (p : AdSCover 2) = 𝒟.Φ ζ q)) ∧
      IsQuotientMap (cls F P (𝒟.Φ ζ)) ∧ IsClosedMap (cls F P (𝒟.Φ ζ)) ∧ IsProperMap (cls F P (𝒟.Φ ζ)) ∧
      T2Space (LeafQuot F P (𝒟.Φ ζ)) ∧ LocallyCompactSpace (LeafQuot F P (𝒟.Φ ζ)) ∧
      ∀ p, cls F P (𝒟.Φ ζ) p ∈ h.reg ↔ (p : AdSCover 2) ∈ 𝒟.U) ∧
    ((∀ (p : F) (hp : (p : AdSCover 2) ∈ 𝒟.U) (hr : cls F P (𝒟.Φ ζ) p ∈ h.reg),
        h.homeo ⟨_, hr⟩ = orbitMk (Multiplicative ℤ) (Dom.mk (p : AdSCover 2) hp)) ∧
      h.regStr.IsIso (𝒟.quot h.ne) h.homeo.toOpenPartialHomeomorph ∧ h.regStr.sing = ∅) ∧
    ∃ i : band 𝒟 a (a + ζ) → h.reg,
      (∀ w, ∃ hw, (i w : LeafQuot F P (𝒟.Φ ζ)) = cls F P (𝒟.Φ ζ) ⟨w, hw⟩) ∧
      (adsCoverStructure.restrictOpens (band 𝒟 a (a + ζ))).IsIsoEmbedding h.regStr i ∧
      ∀ δ, 0 < δ → δ ≤ ζ / 2 → ∃ k : band 𝒟 (a - δ) (a + δ) → h.reg,
        (∀ w : band 𝒟 (a - δ) (a + δ), a ≤ 𝒟.f w → ∃ hw, (k w : LeafQuot F P (𝒟.Φ ζ)) = cls F P (𝒟.Φ ζ) ⟨w, hw⟩) ∧
        (∀ w : band 𝒟 (a - δ) (a + δ), 𝒟.f w ≤ a → ∃ hw, (k w : LeafQuot F P (𝒟.Φ ζ)) = cls F P (𝒟.Φ ζ) ⟨𝒟.Φ ζ w, hw⟩) ∧
        (∀ z, (∃ w, i w = z) ∨ ∃ w, k w = z) ∧
        (adsCoverStructure.restrictOpens (band 𝒟 (a - δ) (a + δ))).IsIsoEmbedding h.regStr k ∧
        ∀ S : SingularKStructure (-1) h.reg,
          (adsCoverStructure.restrictOpens (band 𝒟 a (a + ζ))).IsIsoEmbedding S i →
          (adsCoverStructure.restrictOpens (band 𝒟 (a - δ) (a + δ))).IsIsoEmbedding S k →
          h.regStr.IsIso S (OpenPartialHomeomorph.refl _) := by
  have hL := h.isLeafGlue
  have hz := h.pos
  haveI : LocallyCompactSpace (AdSCover 2) := toProd.isClosedEmbedding.locallyCompactSpace
  haveI := nonempty_band (𝒟 := 𝒟) hU (show a < a + ζ by linarith)
  have e₁ := h.isIsoEmbedding_covOn (band_le 𝒟 a (a + ζ)) fun v hv w hw => by
    have h1 := hv.2.2; have h2 := hw.2.1; linarith
  refine ⟨⟨hL.cls_eq_iff, isQuotientMap_cls, hL.isClosedMap_cls, hL.isProperMap_cls, hL.t2Space, hL.locallyCompactSpace,
    h.cls_mem_reg_iff⟩, ⟨h.homeo_cls, h.isIso_homeo, h.regStr_sing⟩, h.covOn (band_le 𝒟 a (a + ζ)), fun w => ?_, e₁, fun δ hδ hδζ => ?_⟩
  · exact ⟨_, h.cov_of_mem (Dom.mk _ _) (h.mem_F_of_mem w.2.1 ⟨w.2.2.1.le, w.2.2.2.le⟩)⟩
  haveI := nonempty_band (𝒟 := 𝒟) hU (show a - δ < a + δ by linarith)
  have e₂ := h.isIsoEmbedding_covOn (band_le 𝒟 (a - δ) (a + δ)) fun v hv w hw => by
    have h1 := hv.2.2; have h2 := hw.2.1; linarith
  refine ⟨h.covOn (band_le 𝒟 (a - δ) (a + δ)), fun w hw => ?_, fun w hw => ?_, h.cover hδ, e₂, fun S h₁ h₂ =>
    isIso_refl_of_cover e₁ e₂ h₁ h₂ (h.cover hδ)⟩
  · have h1 := w.2.2.2
    exact ⟨_, h.cov_of_mem (Dom.mk _ _) (h.mem_F_of_mem w.2.1 ⟨hw, by rw [Dom.pt_mk]; linarith⟩)⟩
  · have h1 := w.2.2.1
    exact ⟨_, h.cov_of_apply_mem (Dom.mk _ _) (h.mem_F_of_mem (𝒟.mem _ w.2.1) (by
      rw [Dom.pt_mk, 𝒟.shift _ _ w.2.1]; constructor <;> linarith))⟩

end IsSlabGlue

/-! ## 2. The light-like case: the wedge `W` between `P₁` and `P₂` (l.1450–1453) -/

section Lightlike

variable {c : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2}

/-- **The datum of a light-like geodesic `c`**: `E = I⁺(c) ∩ I⁻(c₊)`, the parabolic group `U_s`, the slope. -/
def lineDatum (h : IsAdsPhotonData c Q U) : Datum where
  U := betweenOpens h
  γ s := h.lift.choose * adsPhotonGamma s * h.lift.choose⁻¹
  Φ := U
  f := slope c Q
  lift := h.lift.choose_spec
  add := h.add
  image s := Subset.antisymm (image_subset_iff.2 fun w hw => (apply_mem_between h s hw).1) fun w hw =>
    ⟨(U s).symm w, by rw [symm_eq h]; exact (apply_mem_between h _ hw).1, (U s).apply_symm_apply w⟩
  cont := continuousOn_slope h
  shift s w hw := (apply_mem_between h s hw).2

/-- **`closure W = W ∪ P_{a₁} ∪ P_{a₂} ∪ c ∪ c₊`**, `a₁ < a₂`, in `ũAdS₃`. -/
theorem closure_wedge_eq (h : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    closure (adsLineWedge c Q a₁ a₂) = adsLineWedge c Q a₁ a₂ ∪ adsLineLeaf c (Q a₁) ∪ adsLineLeaf c (Q a₂) ∪
      (c ∪ adsConjGeod c) := by
  refine Subset.antisymm (fun w hw => ?_) ?_
  · have h1 : w ∉ adsLineRest c Q a₁ a₂ := fun h1 => by
      obtain ⟨v, h2, h3⟩ := mem_closure_iff.1 hw _ (h.rest a₁ a₂ h12).1 h1
      exact h2.2 h3
    by_cases h2 : w ∈ adsLineCut c (Q a₁) (Q a₂)
    · rw [adsLineCut, h.closure_leaf, h.closure_leaf] at h2
      simp only [mem_union] at h2 ⊢; tauto
    · by_cases h3 : w ∈ adsLineWedge c Q a₁ a₂
      · exact Or.inl (Or.inl (Or.inl h3))
      · exact absurd ⟨h2, h3⟩ h1
  · have h0 : ∀ w, U 0 w = w := fun w => (U 0).injective (by rw [← h.add, add_zero])
    -- a point of `P_a` is the limit of its images by `U_t`, `t → 0`
    have ht : ∀ w, Tendsto (fun t => U t w) (𝓝 0) (𝓝 w) := fun w => by
      have := (h.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun t : ℝ => U t w).tendsto 0
      rw [show 𝓝 w = 𝓝 (U 0 w) by rw [h0]]; exact this
    rintro w (((hw | hw) | hw) | hw)
    · exact subset_closure hw
    · refine mem_closure_of_tendsto ((ht w).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 h12))] with t (h1 : 0 < t)
        (h2 : t < a₂ - a₁)
      obtain ⟨h3, h4⟩ := (mem_leaf_iff h _ w).1 hw
      obtain ⟨h5, h6⟩ := apply_mem_between h t h3
      exact (mem_wedge_iff h _ _ _).2 ⟨h5, by rw [h6, h4]; constructor <;> linarith⟩
    · refine mem_closure_of_tendsto ((ht w).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.2 h12))] with t (h1 : t < 0)
        (h2 : a₁ - a₂ < t)
      obtain ⟨h3, h4⟩ := (mem_leaf_iff h _ w).1 hw
      obtain ⟨h5, h6⟩ := apply_mem_between h t h3
      exact (mem_wedge_iff h _ _ _).2 ⟨h5, by rw [h6, h4]; constructor <;> linarith⟩
    · have h1 : adsLineLeaf c (Q ((a₁ + a₂) / 2)) ⊆ adsLineWedge c Q a₁ a₂ := fun v hv =>
        (mem_wedge_iff h _ _ _).2 ⟨hv.2, by rw [((mem_leaf_iff h _ v).1 hv).2]; constructor <;> linarith⟩
      refine closure_mono h1 ?_
      rw [h.closure_leaf]; exact Or.inr hw

/-- `closure W`, read with the slope. -/
theorem mem_closure_wedge_iff (h : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) (w : AdSCover 2) :
    w ∈ closure (adsLineWedge c Q a₁ a₂) ↔ (w ∈ adsBetween c ∧ slope c Q w ∈ Icc a₁ a₂) ∨ w ∈ c ∪ adsConjGeod c := by
  rw [closure_wedge_eq h h12, mem_union, mem_union, mem_union, mem_wedge_iff h, mem_leaf_iff h, mem_leaf_iff h,
    ← and_or_left, ← and_or_left]
  refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
  rw [← Ioc_insert_left h12.le, ← Ioo_insert_right h12]
  simp only [mem_insert_iff]; tauto

/-- **The closed wedge of a light-like geodesic is a slab.** -/
theorem isSlabGlue_line (h : IsAdsPhotonData c Q U) (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsSlabGlue (lineDatum h) (c ∪ adsConjGeod c) (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) a ζ where
  pos := hζ
  mem_F := mem_closure_wedge_iff h (by linarith)
  mem_P := mem_leaf_iff h a
  isClosed := isClosed_closure
  disj _ hw := Set.disjoint_left.1 h.disjoint_lines hw
  fix w hw := hw.elim (h.fix _ w) (h.fix_conj _ w)

/-- **The closed wedge of the light-like geodesic of record `c̃` is a slab of `GX.ShiftQuotient.photon`.** -/
theorem isSlabGlue_photon (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsSlabGlue photon (adsPhotonGeod ∪ adsConjGeod adsPhotonGeod)
      (closure (adsLineWedge adsPhotonGeod adsPhotonPlane a (a + ζ))) (adsLineLeaf adsPhotonGeod (adsPhotonPlane a)) a ζ where
  pos := hζ
  mem_F w := by
    rw [mem_closure_wedge_iff isAdsPhotonData_record (by linarith)]
    refine or_congr (and_congr_right fun hw => ?_) Iff.rfl
    rw [slope_record hw]; rfl
  mem_P _ := mem_adsLineLeaf_photon
  isClosed := isClosed_closure
  disj _ hw := Set.disjoint_left.1 isAdsPhotonData_record.disjoint_lines hw
  fix w hw := hw.elim (isAdsPhotonData_record.fix _ w) (isAdsPhotonData_record.fix_conj _ w)

/-- **BBS § 3.7, l.1450–1453, the gluing of `W`**, for the data `(c, Q, U)` of any light-like geodesic `c` of `ũAdS₃`, `P₁ = P_a`,
`P₂ = P_{a+ζ}`, `ζ > 0`.

* `closure W = W ∪ P₁ ∪ P₂ ∪ c ∪ c₊`; `U_ζ` is an isometry of `ũAdS₃` that fixes `c ∪ c₊` pointwise and carries `P₁` onto `P₂`.
* The quotient `𝒲` of `closure W` by `p ∼ U_ζ p`, `p ∈ P₁`, is Hausdorff and locally compact; `[p]` is off the two lines iff
  `p ∈ E = I⁺(c) ∩ I⁻(c₊)`.
* `[p] ↦` the orbit of `p` is a homeomorphism of `𝒲` less its two lines onto `E/⟨U_ζ⟩`, and an isomorphism of the glued structure, which is
  regular, with that of the quotient.

The two embeddings that determine the glued structure are in `GX.WedgeGlue.IsSlabGlue.glue_printed`. -/
theorem line_printed (h : IsAdsPhotonData c Q U) (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    closure (adsLineWedge c Q a (a + ζ)) = adsLineWedge c Q a (a + ζ) ∪ adsLineLeaf c (Q a) ∪ adsLineLeaf c (Q (a + ζ)) ∪
      (c ∪ adsConjGeod c) ∧
    ((lineDatum h).Φ ζ = U ζ ∧ (∃ g : kGroup (-1) 2, IsAdsLift g (U ζ)) ∧ (∀ w ∈ c ∪ adsConjGeod c, U ζ w = w) ∧
      U ζ '' adsLineLeaf c (Q a) = adsLineLeaf c (Q (a + ζ))) ∧
    (T2Space (LeafQuot (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) ((lineDatum h).Φ ζ)) ∧
      LocallyCompactSpace (LeafQuot (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) ((lineDatum h).Φ ζ)) ∧
      ∀ p : closure (adsLineWedge c Q a (a + ζ)),
        cls _ (adsLineLeaf c (Q a)) ((lineDatum h).Φ ζ) p ∈ (isSlabGlue_line h a hζ).reg ↔ (p : AdSCover 2) ∈ adsBetween c) ∧
    (∀ (p : closure (adsLineWedge c Q a (a + ζ))) (hp : (p : AdSCover 2) ∈ adsBetween c)
      (hr : cls _ (adsLineLeaf c (Q a)) ((lineDatum h).Φ ζ) p ∈ (isSlabGlue_line h a hζ).reg),
        (isSlabGlue_line h a hζ).homeo ⟨_, hr⟩ =
          orbitMk (Multiplicative ℤ) (Dom.mk (p : AdSCover 2) hp : (lineDatum h).Dom ζ)) ∧
    (isSlabGlue_line h a hζ).regStr.IsIso ((lineDatum h).quot hζ.ne')
      (isSlabGlue_line h a hζ).homeo.toOpenPartialHomeomorph ∧
    (isSlabGlue_line h a hζ).regStr.sing = ∅ := by
  have hG := isSlabGlue_line h a hζ
  haveI : LocallyCompactSpace (AdSCover 2) := toProd.isClosedEmbedding.locallyCompactSpace
  exact ⟨closure_wedge_eq h (by linarith), ⟨rfl, AdSPhotonSpace.exists_isAdsLift h ζ, hG.fix, h.image_leaf ζ a⟩,
    ⟨hG.isLeafGlue.t2Space, hG.isLeafGlue.locallyCompactSpace, hG.cls_mem_reg_iff⟩, hG.homeo_cls, hG.isIso_homeo, hG.regStr_sing⟩

/-- **The coordinates `(τ, r, φ mod 2π)` on `𝒲` less its two lines**: `𝒽⁻¹ ∘ Θ`, `Θ = GX.ShiftQuotient.photonChart`. -/
def gluedChart (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    OpenPartialHomeomorph (ℝ × ℝ × AddCircle (2 * π)) (isSlabGlue_photon a hζ).reg :=
  (photonChart hζ.ne').trans (isSlabGlue_photon a hζ).homeo.symm.toOpenPartialHomeomorph

/-- **BBS § 3.7, l.1450–1453, « a (static) extreme BTZ black-holes »**, at the light-like geodesic of record `c̃`, `ζ > 0`: `𝒲` is `closure W`,
`W` between `P_a` and `P_{a+ζ}`, glued by `U_ζ`. `𝒲` less its two lines is homeomorphic to an open annulus times the line. The coordinates
`(τ, r, φ mod 2π)`, `r > 0`, are a homeomorphism of `{r > 0}` onto the whole of it; `[w]` has the coordinates `(τ, r, φ)` when `w` is over
`Ψ(τ, r, φ)`; and in every chart of the glued structure, at every point, the metric is formula (2) of [BTZ] with `M = 0`, `J = 0`, `l = 1`. -/
theorem photon_glue_printed (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    Nonempty ((isSlabGlue_photon a hζ).reg ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ) ∧
    (gluedChart a hζ).source = {p | 0 < p.2.1} ∧ (gluedChart a hζ).target = univ ∧
    (∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → ∀ (w : closure (adsLineWedge adsPhotonGeod adsPhotonPlane a (a + ζ)))
      (_ : (w : AdSCover 2) ∈ adsBetween adsPhotonGeod), (adsCover (w : AdSCover 2) : KAmb 2) = photonPsi ζ p →
        (gluedChart a hζ (p.1, p.2.1, (p.2.2 : AddCircle (2 * π)))).1 = cls _ _ _ w) ∧
    ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → ∀ e ∈ (isSlabGlue_photon a hζ).regStr.atlas,
      gluedChart a hζ (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))) ∈ e.source →
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ =>
        (e (gluedChart a hζ (q.1, q.2.1, (q.2.2 : AddCircle (2 * π)))) : KAmb 2)) p ∧
      ∀ v, kMetric (-1) (fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
        (e (gluedChart a hζ (q.1, q.2.1, (q.2.2 : AddCircle (2 * π)))) : KAmb 2)) p v) = btzMetric 0 0 1 p.2.1 v := by
  have hG := isSlabGlue_photon a hζ
  obtain ⟨-, -, ⟨-, ⟨H⟩⟩, k1, k2, k3, k4⟩ := photon_printed hζ.ne'
  refine ⟨⟨hG.homeo.trans H⟩, ?_, ?_, fun p hp w hw e => ?_, fun p hp e he hs => ?_⟩
  · rw [gluedChart, OpenPartialHomeomorph.trans_source, k1]; simp
  · rw [gluedChart, OpenPartialHomeomorph.trans_target, k2]; simp
  · have h1 := (k3 p hp).2 (Dom.mk (w : AdSCover 2) hw) e
    change (hG.homeo.symm (photonChart hζ.ne' (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))))).1 = _
    rw [h1]
    exact hG.cov_of_mem (Dom.mk (w : AdSCover 2) hw) w.2
  · obtain ⟨b, hb, rfl⟩ := he
    have key : ∀ x, (hG.homeo.symm.toOpenPartialHomeomorph.symm.trans b) (gluedChart a hζ x) = b (photonChart hζ.ne' x) := fun x =>
      congrArg b (hG.homeo.apply_symm_apply (photonChart hζ.ne' x))
    have hs' : photonChart hζ.ne' (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))) ∈ b.source := by
      rw [OpenPartialHomeomorph.trans_source] at hs
      have h2 : hG.homeo (hG.homeo.symm (photonChart hζ.ne' (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))))) ∈ b.source := hs.2
      rwa [Homeomorph.apply_symm_apply] at h2
    simp only [key]
    exact k4 p hp b hb hs'

end Lightlike

/-! ## 3. The Misner case: the wedge `V = I⁺(S₁) ∩ I⁻(S₂)` (l.1351–1355) -/

section Misner

variable {ζ : ℝ}

/-- `c̃ = {θ = 0, y₂ = 0}`. -/
theorem mem_adsInstLift_iff {w : AdSCover 2} : w ∈ adsInstLift ↔ w.angle = 0 ∧ w.space 1 = 0 := by
  rw [adsInstLift_eq_range]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨rfl, adsPhoton_smul_one b⟩
  · rintro ⟨h1, h2⟩; exact ⟨w.space 0, ext_iff'.2 ⟨h1.symm, (adsBTZ_space_eq h2).symm⟩⟩

/-- **The wedge `V`**, the intersection of the future of `S_a` and the past of `S_b` (l.1352–1353). -/
def misnerWedge (a b : ℝ) : Set (AdSCover 2) :=
  adsCoverCausality.Iplus ⊤ (misnerHalfPlane a) ∩ adsCoverCausality.Iminus ⊤ (misnerHalfPlane b)

/-- `V` is the part `{a < f < b}` of `U`. -/
theorem mem_misnerWedge_iff {a b : ℝ} (hab : a < b) {w : AdSCover 2} :
    w ∈ misnerWedge a b ↔ w ∈ misnerDomain ∧ misnerRapidity w ∈ Ioo a b := by
  rw [misnerWedge, ← misnerWedge_eq hab]; rfl

theorem notMem_misnerDomain_of_line {w : AdSCover 2} (hw : w ∈ adsInstLift) : w ∉ misnerDomain := fun h => by
  have h1 := (abs_nonneg _).trans_lt h.2.2
  linarith [(mem_adsInstLift_iff.1 hw).2]

/-- `{w ∈ U | a ≤ f w ≤ b} ∪ c̃` is cut out of `ũAdS₃` by `|θ| ≤ π/2`, `y₂ ≥ 0` and `y₂ sinh a ≤ t cosh a`, `t cosh b ≤ y₂ sinh b`. -/
theorem misnerHull_iff (a b : ℝ) (w : AdSCover 2) :
    (w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a b) ∨ w ∈ adsInstLift ↔
    -(π / 2) ≤ w.angle ∧ w.angle ≤ π / 2 ∧ 0 ≤ w.space 1 ∧ w.space 1 * Real.sinh a ≤ (adsCoverMap w).2.1 * Real.cosh a ∧
      (adsCoverMap w).2.1 * Real.cosh b ≤ w.space 1 * Real.sinh b := by
  have hpi := pi_pos
  have hr := adsRad_pos w.space
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  constructor
  · rintro (⟨hw, h1, h2⟩ | hw)
    · obtain ⟨-, hρ, -, h4, h5⟩ := misner_spec hw
      refine ⟨hw.1.le, hw.2.1.le, (abs_nonneg _).trans hw.2.2.le, ?_, ?_⟩
      · have := mul_nonneg hρ.le (Real.sinh_nonneg_iff.2 (sub_nonneg.2 h1))
        rw [Real.sinh_sub] at this
        rw [h4]; nth_rw 1 [h5]; linarith
      · have := mul_nonneg hρ.le (Real.sinh_nonneg_iff.2 (sub_nonneg.2 h2))
        rw [Real.sinh_sub] at this
        rw [h4]; nth_rw 1 [h5]; linarith
    · obtain ⟨h1, h2⟩ := mem_adsInstLift_iff.1 hw
      rw [ht, h1, h2, Real.sin_zero]
      refine ⟨by linarith, by linarith, le_rfl, by simp, by simp⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have ca := Real.cosh_pos a
    have cb := Real.cosh_pos b
    rcases h3.eq_or_lt with h3 | h3
    · right
      rw [← h3, zero_mul] at h4 h5
      have h6 : (adsCoverMap w).2.1 = 0 := le_antisymm (by nlinarith) (by nlinarith)
      rw [ht] at h6
      exact mem_adsInstLift_iff.2 ⟨(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1
        ((mul_eq_zero.1 h6).resolve_left hr.ne'), h3.symm⟩
    · left
      have k1 : (adsCoverMap w).2.1 < w.space 1 := by
        have := mul_lt_mul_of_pos_left (Real.sinh_lt_cosh b) h3
        exact lt_of_mul_lt_mul_right (h5.trans_lt this) cb.le
      have k2 : -w.space 1 < (adsCoverMap w).2.1 := by
        have h7 : -Real.cosh a < Real.sinh a := by
          have := Real.exp_pos a; rw [← Real.cosh_add_sinh] at this; linarith
        have := mul_lt_mul_of_pos_left h7 h3
        exact lt_of_mul_lt_mul_right (a := Real.cosh a) (by linarith) ca.le
      have hy : w.space 1 < adsRad w.space := by
        have h8 := adsRad_sq_two w.space
        nlinarith [sq_nonneg (w.space 0)]
      have hU : w ∈ misnerDomain := by
        refine ⟨h1.lt_of_ne fun e => ?_, h2.lt_of_ne fun e => ?_, abs_lt.2 ⟨k2, k1⟩⟩
        · rw [ht, ← e, Real.sin_neg, Real.sin_pi_div_two] at k2; linarith
        · rw [ht, e, Real.sin_pi_div_two] at k1; linarith
      obtain ⟨-, hρ, -, m4, m5⟩ := misner_spec hU
      refine ⟨hU, ?_, ?_⟩
      · rw [m4] at h4; nth_rw 1 [m5] at h4
        rw [← sub_nonneg, ← Real.sinh_nonneg_iff, Real.sinh_sub]
        refine (mul_nonneg_iff_of_pos_left hρ).1 ?_
        linarith
      · rw [m4] at h5; nth_rw 1 [m5] at h5
        rw [← sub_nonneg, ← Real.sinh_nonneg_iff, Real.sinh_sub]
        refine (mul_nonneg_iff_of_pos_left hρ).1 ?_
        linarith

theorem isClosed_misnerHull (a b : ℝ) :
    IsClosed {w | (w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a b) ∨ w ∈ adsInstLift} := by
  simp only [misnerHull_iff]
  have hy := continuous_space_apply 1
  have ht := continuous_snd.fst.comp (continuous_adsCoverMap (d := 2))
  exact (isClosed_le continuous_const continuous_angle).inter ((isClosed_le continuous_angle continuous_const).inter
    ((isClosed_le continuous_const hy).inter ((isClosed_le (hy.mul continuous_const) (ht.mul continuous_const)).inter
      (isClosed_le (ht.mul continuous_const) (hy.mul continuous_const)))))

/-- The orbits of the boosts in `U` are continuous. -/
theorem continuous_adsBoost_orbit {w : AdSCover 2} (hw : w ∈ misnerDomain) : Continuous fun s : ℝ => adsBoost s w :=
  Dom.continuous_pt.comp (Datum.Coord.continuous_flow (ζ := 1) ShiftQuotient.misnerCoord (Dom.mk w hw))

/-- **`closure V = {w ∈ U | a₁ ≤ f w ≤ a₂} ∪ c̃`**, `a₁ < a₂`, in `ũAdS₃`. -/
theorem mem_closure_misnerWedge_iff {a₁ a₂ : ℝ} (h12 : a₁ < a₂) (w : AdSCover 2) :
    w ∈ closure (misnerWedge a₁ a₂) ↔ (w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂) ∨ w ∈ adsInstLift := by
  rw [misnerWedge, ← misnerWedge_eq h12]
  constructor
  · exact fun hw => closure_minimal (fun v hv => Or.inl ⟨hv.1, hv.2.1.le, hv.2.2.le⟩) (isClosed_misnerHull a₁ a₂) hw
  · rintro (⟨hw, h1, h2⟩ | hw)
    · have ht : Tendsto (fun s : ℝ => adsBoost s w) (𝓝 0) (𝓝 w) := by
        have := (continuous_adsBoost_orbit hw).tendsto 0
        rwa [show adsBoost 0 w = w by rw [adsBoost_zero]; rfl] at this
      rcases h1.eq_or_lt with h1 | h1
      · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 h12))] with s (k1 : 0 < s)
          (k2 : s < a₂ - a₁)
        exact ⟨adsBoost_mem_misner s hw, by rw [misnerRapidity_adsBoost s hw]; constructor <;> linarith⟩
      · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.2 h1))] with s (k1 : s < 0)
          (k2 : a₁ - misnerRapidity w < s)
        exact ⟨adsBoost_mem_misner s hw, by rw [misnerRapidity_adsBoost s hw]; constructor <;> linarith⟩
    · have hs : misnerHalfPlane ((a₁ + a₂) / 2) ⊆ {v | v ∈ misnerDomain ∧ misnerRapidity v ∈ Ioo a₁ a₂} :=
        fun v hv => ⟨hv.1, by rw [hv.2]; constructor <;> linarith⟩
      refine closure_mono hs ?_
      rw [(closure_misnerHalfPlane _).1]; exact Or.inr hw

/-- **The closed wedge `closure V` is a slab of `GX.ShiftQuotient.misner`.** -/
theorem isSlabGlue_misner (a : ℝ) (hζ : 0 < ζ) :
    IsSlabGlue misner adsInstLift (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) a ζ where
  pos := hζ
  mem_F := mem_closure_misnerWedge_iff (by linarith)
  mem_P _ := Iff.rfl
  isClosed := isClosed_closure
  disj _ hw := notMem_misnerDomain_of_line hw
  fix _ hw := adsBoost_line ζ (Or.inl hw)

/-- **The orbits are closed time-like curves of the glued space**: `s ↦ 𝒸 (Φ_{sζ} w)`, `w ∈ U`. -/
theorem isClosedCurve_glued (a : ℝ) (hζ : 0 < ζ) (w : misner.Dom ζ) :
    (isSlabGlue_misner a hζ).regStr.IsClosedCurve (KLt (-1)) fun s =>
      (isSlabGlue_misner a hζ).cov (Dom.mk (adsBoost (s * ζ) w.pt) (adsBoost_mem_misner _ w.pt_mem)) := by
  have h1 := isClosedCurve_misner hζ.ne' w
  simp only [abs_of_pos hζ] at h1
  exact (SingularChartStructure.isIso_carry (misner.quot hζ.ne')
    (isSlabGlue_misner a hζ).homeo.symm.toOpenPartialHomeomorph).isClosedCurve (isKInvariant_klt (-1)) h1 fun _ _ => trivial

/-- `(w, s) ↦ Φ_s w` in the coordinates of the sheet `x₀ > 0`, `|θ| < π/2`. -/
def boostSheet (z : AdSCover 2 × ℝ) : AdSCover 2 :=
  mk (Real.arctan ((Real.cosh z.2 * (adsCoverMap z.1).2.1 + Real.sinh z.2 * z.1.space 1) / (adsCoverMap z.1).1))
    (WithLp.toLp 2 ![z.1.space 0, Real.cosh z.2 * z.1.space 1 + Real.sinh z.2 * (adsCoverMap z.1).2.1])

theorem continuousAt_boostSheet {z : AdSCover 2 × ℝ} (hx : (adsCoverMap z.1).1 ≠ 0) : ContinuousAt boostSheet z := by
  have cm := continuous_adsCoverMap (d := 2)
  have c0 : Continuous fun z : AdSCover 2 × ℝ => (adsCoverMap z.1).1 := (cm.comp continuous_fst).fst
  have c1 : Continuous fun z : AdSCover 2 × ℝ => (adsCoverMap z.1).2.1 := (cm.comp continuous_fst).snd.fst
  have c2 : Continuous fun z : AdSCover 2 × ℝ => z.1.space 1 := (continuous_space_apply 1).comp continuous_fst
  have c3 : Continuous fun z : AdSCover 2 × ℝ => z.1.space 0 := (continuous_space_apply 0).comp continuous_fst
  have c4 : Continuous fun z : AdSCover 2 × ℝ => Real.cosh z.2 := Real.continuous_cosh.comp continuous_snd
  have c5 : Continuous fun z : AdSCover 2 × ℝ => Real.sinh z.2 := Real.continuous_sinh.comp continuous_snd
  have cv : Continuous fun z : AdSCover 2 × ℝ =>
      (WithLp.toLp 2 ![z.1.space 0, Real.cosh z.2 * z.1.space 1 + Real.sinh z.2 * (adsCoverMap z.1).2.1] :
        EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact c3
    · exact (c4.mul c2).add (c5.mul c1)
  have ca : ContinuousAt (fun z : AdSCover 2 × ℝ =>
      Real.arctan ((Real.cosh z.2 * (adsCoverMap z.1).2.1 + Real.sinh z.2 * z.1.space 1) / (adsCoverMap z.1).1)) z :=
    Real.continuous_arctan.continuousAt.comp (((c4.mul c1).add (c5.mul c2)).continuousAt.div c0.continuousAt hx)
  exact AdSCover.continuous_mk.continuousAt.comp (ca.prodMk cv.continuousAt)

theorem boostSheet_line {q : AdSCover 2} (hq : q ∈ adsInstLift) (s : ℝ) : boostSheet (q, s) = q := by
  obtain ⟨h1, h2⟩ := mem_adsInstLift_iff.1 hq
  have ht : (adsCoverMap q).2.1 = 0 := by
    change adsRad q.space * Real.sin q.angle = 0
    rw [h1, Real.sin_zero, mul_zero]
  refine ext_iff'.2 ⟨?_, ?_⟩
  · simp only [boostSheet, angle_mk]; rw [ht, h2, h1]; simp
  · simp only [boostSheet, space_mk]
    ext i; fin_cases i <;> simp [h2, ht]

theorem boostSheet_eq {w : AdSCover 2} (hw : w ∈ misnerDomain) (s : ℝ) : adsBoost s w = boostSheet (w, s) := by
  have hb := adsBoost_mem_misner s hw
  obtain ⟨b0, b1, b2, b3⟩ := adsBoost_coords s w
  have key : ∀ v : AdSCover 2, v ∈ misnerDomain → Real.arctan ((adsCoverMap v).2.1 / (adsCoverMap v).1) = v.angle := by
    intro v hv
    change Real.arctan (adsRad v.space * Real.sin v.angle / (adsRad v.space * Real.cos v.angle)) = _
    rw [mul_div_mul_left _ _ (adsRad_pos _).ne', ← Real.tan_eq_sin_div_cos, Real.arctan_tan hv.1 hv.2.1]
  refine ext_iff'.2 ⟨?_, ?_⟩
  · simp only [boostSheet, angle_mk]
    rw [← key _ hb, b0, b1]
  · simp only [boostSheet, space_mk]
    ext i; fin_cases i
    · exact b2
    · exact b3

/-- **Near a point `q` of `c̃` the orbits stay near `q`**: for an open `O ∋ q`, the points `w ∈ U` near `q` have `Φ_{sζ} w ∈ O` for all
`s ∈ [0, 1]`. -/
theorem eventually_adsBoost_mem {q : AdSCover 2} (hq : q ∈ adsInstLift) (ζ : ℝ) {O : Set (AdSCover 2)} (hO : IsOpen O)
    (hqO : q ∈ O) : ∀ᶠ w in 𝓝 q, w ∈ misnerDomain → ∀ s ∈ Icc (0 : ℝ) 1, adsBoost (s * ζ) w ∈ O := by
  have hx : (adsCoverMap q).1 ≠ 0 := by
    change adsRad q.space * Real.cos q.angle ≠ 0
    rw [(mem_adsInstLift_iff.1 hq).1, Real.cos_zero, mul_one]; exact (adsRad_pos _).ne'
  have h1 : ∀ᶠ w in 𝓝 q, ∀ s ∈ Icc (0 : ℝ) 1, boostSheet (w, s * ζ) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h2 : ContinuousAt (fun z : AdSCover 2 × ℝ => boostSheet (z.1, z.2 * ζ)) (q, s) :=
      ContinuousAt.comp (g := boostSheet) (f := fun z : AdSCover 2 × ℝ => (z.1, z.2 * ζ)) (continuousAt_boostSheet hx)
        (by fun_prop)
    exact h2.eventually (hO.mem_nhds (show boostSheet (q, s * ζ) ∈ O by rw [boostSheet_line hq]; exact hqO))
  filter_upwards [h1] with w hw hU s hs
  rw [boostSheet_eq hU]; exact hw s hs

/-- **BBS § 3.7, l.1351–1355 and footnote, the gluing of `V`**, at the space-like geodesic of record `c̃`: `S₁ = S_a`, `S₂ = S_{a+ζ}`,
`ζ > 0`, `V = I⁺(S₁) ∩ I⁻(S₂)`.

* `closure V = V ∪ S₁ ∪ S₂ ∪ c̃` in `ũAdS₃`; the boost `Φ_ζ` fixes `c̃` pointwise and carries `S₁` onto `S₂`.
* The quotient `𝒱` of `closure V` by `p ∼ Φ_ζ p`, `p ∈ S₁`, is Hausdorff and locally compact, and `[p]` is off `c̃` iff `p ∉ c̃`.
* `[p] ↦` the orbit of `p` is a homeomorphism of `𝒱` less `c̃` onto `U/⟨Φ_ζ⟩`, `U = {|θ| < π/2, |t| < y₂}`, and an isomorphism of the glued
  structure, which is regular, with that of the quotient; `𝒱` less `c̃` is homeomorphic to an open annulus times the line.
* « Surrounded by CTC »: every point of `𝒱` less `c̃` is on a closed time-like curve of `𝒱` less `c̃`; and every neighbourhood in `𝒱`
  of a point of `c̃` contains one. -/
theorem misner_glue_printed (a : ℝ) (hζ : 0 < ζ) :
    (closure (misnerWedge a (a + ζ)) = misnerWedge a (a + ζ) ∪ misnerHalfPlane a ∪ misnerHalfPlane (a + ζ) ∪ adsInstLift ∧
      misner.Φ ζ = adsBoost ζ ∧ IsAdsLift (adsBTZGamma ζ) (adsBoost ζ) ∧ (∀ w ∈ adsInstLift, adsBoost ζ w = w) ∧
      adsBoost ζ '' misnerHalfPlane a = misnerHalfPlane (a + ζ)) ∧
    (T2Space (LeafQuot (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ)) ∧
      LocallyCompactSpace (LeafQuot (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ)) ∧
      ∀ p, cls _ _ _ p ∈ (isSlabGlue_misner a hζ).reg ↔ (p : AdSCover 2) ∉ adsInstLift) ∧
    (∀ (p : closure (misnerWedge a (a + ζ))) (hp : (p : AdSCover 2) ∈ misnerDomain) (hr : cls _ _ _ p ∈ (isSlabGlue_misner a hζ).reg),
      (isSlabGlue_misner a hζ).homeo ⟨_, hr⟩ = orbitMk (Multiplicative ℤ) (Dom.mk (p : AdSCover 2) hp : misner.Dom ζ)) ∧
    ((isSlabGlue_misner a hζ).regStr.IsIso (misner.quot hζ.ne') (isSlabGlue_misner a hζ).homeo.toOpenPartialHomeomorph ∧
      (isSlabGlue_misner a hζ).regStr.sing = ∅ ∧
      Nonempty ((isSlabGlue_misner a hζ).reg ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ)) ∧
    (∀ z, ∃ γ, (isSlabGlue_misner a hζ).regStr.IsClosedCurve (KLt (-1)) γ ∧ γ 0 = z) ∧
    ∀ q : closure (misnerWedge a (a + ζ)), (q : AdSCover 2) ∈ adsInstLift →
      ∀ N ∈ 𝓝 (cls _ (misnerHalfPlane a) (misner.Φ ζ) q),
        ∃ γ, (isSlabGlue_misner a hζ).regStr.IsClosedCurve (KLt (-1)) γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 ∈ N := by
  have hG := isSlabGlue_misner a hζ
  haveI : LocallyCompactSpace (AdSCover 2) := toProd.isClosedEmbedding.locallyCompactSpace
  obtain ⟨-, -, ⟨-, ⟨H⟩⟩, -, -⟩ := misner_printed hζ.ne'
  have h12 : a < a + ζ := by linarith
  refine ⟨⟨?_, rfl, isAdsLift_adsBoost ζ, hG.fix, adsBoost_image_misnerHalfPlane ζ a⟩,
    ⟨hG.isLeafGlue.t2Space, hG.isLeafGlue.locallyCompactSpace, fun p => ?_⟩, hG.homeo_cls,
    ⟨hG.isIso_homeo, hG.regStr_sing, ⟨hG.homeo.trans H⟩⟩, fun z => ?_, fun q hq N hN => ?_⟩
  · ext w
    rw [mem_closure_misnerWedge_iff h12, ← Ioc_insert_left h12.le, ← Ioo_insert_right h12]
    simp only [mem_misnerWedge_iff h12, mem_union, mem_insert_iff, mem_setOf_eq, misnerHalfPlane]
    tauto
  · rw [hG.cls_mem_reg_iff, ← not_iff_not, not_not, hG.notMem_iff p.2]
  · obtain ⟨w, rfl⟩ := hG.surjective_cov z
    refine ⟨_, isClosedCurve_glued a hζ w, congrArg hG.cov (Dom.ext ?_)⟩
    change adsBoost (0 * ζ) w.pt = w.pt
    rw [zero_mul, adsBoost_zero]; rfl
  · obtain ⟨N', hN', hNo, hqN⟩ := mem_nhds_iff.1 hN
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hNo.preimage isQuotientMap_cls.continuous)
    have hqO : (q : AdSCover 2) ∈ O := by
      change q ∈ ((↑) : closure (misnerWedge a (a + ζ)) → AdSCover 2) ⁻¹' O
      rw [hOe]; exact hqN
    have hcl : (q : AdSCover 2) ∈ closure (misnerHalfPlane a) := by
      rw [(closure_misnerHalfPlane a).1]; exact Or.inr hq
    obtain ⟨w, hw, hwS⟩ := mem_closure_iff_nhds.1 hcl _ (eventually_adsBoost_mem hq ζ hO hqO)
    refine ⟨_, isClosedCurve_glued a hζ (Dom.mk w hwS.1), fun s hs => hN' ?_⟩
    have h1 := hw hwS.1 s hs
    have h2 : adsBoost (s * ζ) w ∈ closure (misnerWedge a (a + ζ)) := hG.mem_F_of_mem (adsBoost_mem_misner _ hwS.1) (by
      change misnerRapidity _ ∈ _
      rw [misnerRapidity_adsBoost _ hwS.1, hwS.2]
      constructor <;> nlinarith [hs.1, hs.2])
    have h3 := hG.cov_of_mem (Dom.mk (adsBoost (s * ζ) w) (adsBoost_mem_misner _ hwS.1)) h2
    have h4 : (⟨adsBoost (s * ζ) w, h2⟩ : closure (misnerWedge a (a + ζ))) ∈ ((↑) : closure (misnerWedge a (a + ζ)) → AdSCover 2) ⁻¹' O := h1
    rw [hOe] at h4
    exact h3.symm ▸ h4

end Misner

/-! ## 4. The third datum: the wedge of a space-like geodesic -/

/-- **The closed wedge `closure W` of the space-like geodesic of record is a slab of `GX.ShiftQuotient.static`**, so
`GX.WedgeGlue.IsSlabGlue.glue_printed` holds for it too: no strip width is chosen, unlike in `GX.BBS.AdSBTZRegularPart`. -/
theorem isSlabGlue_static (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsSlabGlue static (adsInstLift ∪ adsConjGeod adsInstLift) (closure (adsBTZW φ₁ ζ)) (adsBTZHalfPlane φ₁) φ₁ ζ where
  pos := hζ
  mem_F w := by
    have h1 : w ∈ closure (adsBTZW φ₁ ζ) ↔ w ∈ adsBTZW φ₁ ζ ∨ w ∈ adsBTZCut φ₁ ζ := by
      constructor
      · intro hw
        by_cases hW : w ∈ adsBTZW φ₁ ζ
        · exact Or.inl hW
        · rw [closure_adsBTZW_eq_hull φ₁ hζ] at hw
          exact Or.inr (adsBTZWHull_diff_subset φ₁ ζ ⟨hw, hW⟩)
      · exact fun hw => hw.elim (fun h => subset_closure h) fun h => adsBTZCut_subset_closure φ₁ hζ h
    rw [h1]
    change _ ↔ (w ∈ adsGeodDomain ∧ adsRapidity w ∈ Icc φ₁ (φ₁ + ζ)) ∨ _
    rw [← Ioc_insert_left (by linarith : φ₁ ≤ φ₁ + ζ), ← Ioo_insert_right (by linarith : φ₁ < φ₁ + ζ)]
    simp only [adsBTZW, adsBTZCut, adsBTZHalfPlane, mem_union, mem_setOf_eq, mem_insert_iff]
    tauto
  mem_P _ := Iff.rfl
  isClosed := isClosed_closure
  disj _ hw hw' := adsGeodDomain_notMem_lines hw' hw
  fix _ hw := adsBoost_line ζ hw

/-! ## 5. Instances: `ζ = 1`, `a = 0` -/

/-- **Instance of (1)**, `ζ = 1`, `a = 0`, at `c̃` of record. The point `p` of coordinates `(x₀, n, a) = (0, 1, 0)`, over `(0, 1, 0, 0)`, is on
`P₀`, and its image `U₁ p ≠ p` on `P₁`: they have one class, off the lines. The point `(0, 1, 1/2)` is in `W`, alone in its class, off the
lines. The point `c̃(2)` of `c̃` and `c̃(2)⁺` of `c̃₊` are alone in their classes, on the lines. The glued structure is regular, isomorphic
to `E/⟨U₁⟩`, and the coordinates `(τ, r, φ)` of `[p]` are `(0, 1/2π, 0)`. -/
theorem photon_glue_instance :
    let F := closure (adsLineWedge adsPhotonGeod adsPhotonPlane 0 (0 + 1))
    let m : F → LeafQuot F (adsLineLeaf adsPhotonGeod (adsPhotonPlane 0)) (photon.Φ 1) := cls _ _ _
    let hG := isSlabGlue_photon 0 one_pos
    (∃ p q : F, (p : AdSCover 2) = photonPoint.pt ∧ (q : AdSCover 2) = adsPhotonU 1 p ∧
      (p : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) ∧
      (q : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) ∧ p ≠ q ∧ m p = m q ∧ m p ∈ hG.reg ∧
      (gluedChart 0 one_pos (0, 1 / (2 * π), ((0 : ℝ) : AddCircle (2 * π)))).1 = m p) ∧
    (∃ w : F, (w : AdSCover 2) = adsPhotonLift (0, 1, 1 / 2) ∧
      (w : AdSCover 2) ∈ adsLineWedge adsPhotonGeod adsPhotonPlane 0 1 ∧ m w ∈ hG.reg ∧ ∀ q, m w = m q ↔ w = q) ∧
    (∃ x y : F, (x : AdSCover 2) = adsPhotonPt 2 ∧ (y : AdSCover 2) = adsNegLift (adsPhotonPt 2) ∧ m x ∉ hG.reg ∧
      m y ∉ hG.reg ∧ (∀ q, m x = m q ↔ x = q) ∧ (∀ q, m y = m q ↔ y = q) ∧ x ≠ y) ∧
    hG.regStr.IsIso (photon.quot one_ne_zero) hG.homeo.toOpenPartialHomeomorph ∧ hG.regStr.sing = ∅ := by
  intro F m hG
  have h := isAdsPhotonData_record
  obtain ⟨⟨h0, hP⟩, -, -, -, -, -, -⟩ := photon_instance
  obtain ⟨hwE, -, -, hwa⟩ := adsPhotonLift_spec (p := (0, 1, 1 / 2)) one_pos
  have hQ : adsPhotonU 1 photonPoint.pt ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) := by
    have := mem_image_of_mem (adsPhotonU 1) hP
    rwa [h.image_leaf, zero_add] at this
  have hPQ : photonPoint.pt ≠ adsPhotonU 1 photonPoint.pt := fun e =>
    hG.isLeafGlue.disj _ hP (by change adsPhotonU 1 _ ∈ _; rw [← e]; exact hP)
  have hx : adsPhotonPt 2 ∈ adsPhotonGeod := mem_range_self 2
  have hy : adsNegLift (adsPhotonPt 2) ∈ adsConjGeod adsPhotonGeod := mem_image_of_mem _ hx
  have hΛ : ∀ w ∈ adsPhotonGeod ∪ adsConjGeod adsPhotonGeod, w ∈ F := fun w hw => (hG.mem_F w).2 (Or.inr hw)
  have hw01 : adsPhotonLift (0, 1, 1 / 2) ∈ adsLineWedge adsPhotonGeod adsPhotonPlane 0 1 :=
    mem_adsLineWedge_photon.2 ⟨hwE, by rw [hwa]; constructor <;> norm_num⟩
  have hwF : adsPhotonLift (0, 1, 1 / 2) ∈ F := subset_closure (by rw [zero_add]; exact hw01)
  have hpF := hG.isLeafGlue.subset hP
  refine ⟨⟨⟨_, hpF⟩, ⟨_, hG.isLeafGlue.image _ hP⟩, rfl, rfl, hP, hQ, fun e => hPQ (congrArg Subtype.val e),
      (hG.isLeafGlue.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨hP, rfl⟩)), (hG.cls_mem_reg_iff _).2 hP.2, ?_⟩,
    ⟨⟨_, hwF⟩, rfl, hw01, (hG.cls_mem_reg_iff _).2 hwE, hG.isLeafGlue.cls_eq_iff_of_notMem (fun h1 => ?_) fun h1 => ?_⟩,
    ⟨⟨_, hΛ _ (Or.inl hx)⟩, ⟨_, hΛ _ (Or.inr hy)⟩, rfl, rfl,
      fun h1 => hG.disj _ (Or.inl hx) ((hG.cls_mem_reg_iff _).1 h1), fun h1 => hG.disj _ (Or.inr hy) ((hG.cls_mem_reg_iff _).1 h1),
      hG.cls_eq_iff_of_mem_Λ (Or.inl hx), hG.cls_eq_iff_of_mem_Λ (Or.inr hy), fun e => ?_⟩, hG.isIso_homeo, hG.regStr_sing⟩
  · refine (photon_glue_printed 0 one_pos).2.2.2.1 (0, 1 / (2 * π), 0) (by positivity) ⟨_, hpF⟩ hP.2 ?_
    rw [coe_adsCover, h0]
    refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [photonPsi, adsPhotonAmb, rate]
  · have := (mem_adsLineLeaf_photon.1 h1).2
    rw [hwa] at this; norm_num at this
  · have := ((hG.mem_image_P _).1 h1).2
    change adsPhotonSlope _ = _ at this
    rw [hwa] at this; norm_num at this
  · exact Set.disjoint_left.1 h.geod.exists_param.2 hx (by
      rw [show adsPhotonPt 2 = adsNegLift (adsPhotonPt 2) from congrArg Subtype.val e]; exact hy)

/-- **Instance of (2)**, `ζ = 1`, `a = 0`, at `c̃` of record. The point `p` with `t = 0`, `y₂ = 1`, `x₀ = √2`, `y₁ = 0` is on `S₀`, and its image
`Φ₁ p ≠ p` on `S₁`: they have one class, off `c̃`. The point `Φ_{1/2} p` is in `V`, alone in its class. The point `(θ, y) = (0, 0)` of `c̃` is
alone in its class, on `c̃`; it is not in `V`, `S₀` or `S₁`. The curve `s ↦ 𝒸 (Φ_s p)` is a closed time-like curve of the glued space
through `[p]` and `[Φ_{1/2} p]`. The glued structure is regular, isomorphic to `U/⟨Φ₁⟩`. -/
theorem misner_glue_instance :
    let F := closure (misnerWedge 0 (0 + 1))
    let m : F → LeafQuot F (misnerHalfPlane 0) (misner.Φ 1) := cls _ _ _
    let hG := isSlabGlue_misner 0 one_pos
    (∃ p q v : F, (p : AdSCover 2) = misnerPoint.pt ∧ (q : AdSCover 2) = adsBoost 1 p ∧ (v : AdSCover 2) = adsBoost (1 / 2) p ∧
      (p : AdSCover 2) ∈ misnerHalfPlane 0 ∧ (q : AdSCover 2) ∈ misnerHalfPlane 1 ∧ p ≠ q ∧ m p = m q ∧ m p ∈ hG.reg ∧
      (v : AdSCover 2) ∈ misnerWedge 0 1 ∧ m v ∈ hG.reg ∧ (∀ x, m v = m x ↔ v = x) ∧
      ∃ γ, hG.regStr.IsClosedCurve (KLt (-1)) γ ∧ (γ 0).1 = m p ∧ (γ (1 / 2)).1 = m v) ∧
    (∃ x : F, (x : AdSCover 2) = AdSCover.mk 0 0 ∧ (x : AdSCover 2) ∈ adsInstLift ∧
      (x : AdSCover 2) ∉ misnerWedge 0 1 ∪ misnerHalfPlane 0 ∪ misnerHalfPlane 1 ∧ m x ∉ hG.reg ∧ ∀ q, m x = m q ↔ x = q) ∧
    hG.regStr.IsIso (misner.quot one_ne_zero) hG.homeo.toOpenPartialHomeomorph ∧ hG.regStr.sing = ∅ := by
  intro F m hG
  obtain ⟨⟨-, hP⟩, -, -, -, -, -⟩ := misner_instance
  have hb : ∀ s, misnerRapidity (adsBoost s misnerPoint.pt) = s := fun s => by
    rw [misnerRapidity_adsBoost s hP.1, hP.2, zero_add]
  have hQ : adsBoost 1 misnerPoint.pt ∈ misnerHalfPlane 1 := ⟨adsBoost_mem_misner 1 hP.1, hb 1⟩
  have hvU : adsBoost (1 / 2) misnerPoint.pt ∈ misnerDomain := adsBoost_mem_misner _ hP.1
  have hv : adsBoost (1 / 2) misnerPoint.pt ∈ misnerWedge 0 1 :=
    (mem_misnerWedge_iff one_pos).2 ⟨hvU, by rw [hb]; constructor <;> norm_num⟩
  have hvF : adsBoost (1 / 2) misnerPoint.pt ∈ F := subset_closure (by rw [zero_add]; exact hv)
  have hx : (AdSCover.mk 0 0 : AdSCover 2) ∈ adsInstLift := mem_adsInstLift_iff.2 ⟨rfl, by simp⟩
  have hxU := notMem_misnerDomain_of_line hx
  have hpF := hG.isLeafGlue.subset hP
  refine ⟨⟨⟨_, hpF⟩, ⟨_, hG.isLeafGlue.image _ hP⟩, ⟨_, hvF⟩, rfl, rfl, rfl, hP, hQ, fun e => ?_,
      (hG.isLeafGlue.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨hP, rfl⟩)), (hG.cls_mem_reg_iff _).2 hP.1, hv,
      (hG.cls_mem_reg_iff _).2 hvU, hG.isLeafGlue.cls_eq_iff_of_notMem (fun h1 => ?_) fun h1 => ?_, _,
      isClosedCurve_glued 0 one_pos misnerPoint, ?_, ?_⟩,
    ⟨⟨_, (hG.mem_F _).2 (Or.inr hx)⟩, rfl, hx, ?_, fun h1 => hxU ((hG.cls_mem_reg_iff _).1 h1), hG.cls_eq_iff_of_mem_Λ hx⟩,
    hG.isIso_homeo, hG.regStr_sing⟩
  · have h1 : misnerPoint.pt = adsBoost 1 misnerPoint.pt := congrArg Subtype.val e
    have h2 := hb 1
    rw [← h1, hP.2] at h2
    exact zero_ne_one h2
  · have h2 := h1.2.symm.trans (hb (1 / 2))
    norm_num at h2
  · have h2 := ((hG.mem_image_P _).1 h1).2.symm.trans (hb (1 / 2))
    norm_num at h2
  · refine (hG.cov_of_mem _ ?_).trans (congrArg _ (Subtype.ext ?_))
    · change adsBoost (0 * 1) misnerPoint.pt ∈ F
      rw [zero_mul, adsBoost_zero]; exact hpF
    · change adsBoost (0 * 1) misnerPoint.pt = misnerPoint.pt
      rw [zero_mul, adsBoost_zero]; rfl
  · refine (hG.cov_of_mem _ ?_).trans (congrArg _ (Subtype.ext ?_))
    · change adsBoost (1 / 2 * 1) misnerPoint.pt ∈ F
      rw [mul_one]; exact hvF
    · change adsBoost (1 / 2 * 1) misnerPoint.pt = adsBoost (1 / 2) misnerPoint.pt
      rw [mul_one]
  · rintro ((h1 | h1) | h1)
    · exact hxU ((mem_misnerWedge_iff one_pos).1 h1).1
    · exact hxU h1.1
    · exact hxU h1.1

end WedgeGlue

end GX
