import GX.BBS.AdSPhotonSpace
import GX.BBS.AdSPhotonLine

/-!
# The cone charts of the space `𝒩` of the light-like lines along `c` and `c₊` (BBS § 3.7): each line has an open neighbourhood homeomorphic to the suspension `e(𝔢(L))` of a light-like circle `L` of degree 2, the link of the wedge of `W` glued by `U_{a₂ − a₁}`

Target `T-bbs-ads-photon-space`, part (2) (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own; DEC-214,
DEC-232, DEC-250 (a)–(b)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1425–1429. No label is marked. 0 `sorry`, standard
axioms only.

> Glue the boundaries $P_1$ and $P_2$ of the component $D$ of $\uAdS_3 \setminus (P_1 \cup P_2)$ containing the future of
> $c$ by an isometry of $\uAdS_3$ fixing every point in $c$ (and in $c_+$): the resulting space is a singular
> AdS-spacetime, containing two singular lines, abusely denoted by $c$, $c_+$. As in the case of tachyons, we can see that
> these singular lines have degree $2$, but they are light-like instead of space-like. (l.1425–1429)

## Main declarations

Everything is for the data `(c, Q, U)` of any light-like geodesic `c` of `ũAdS₃` (`GX.IsAdsPhotonData`; every `c` has some:
`GX.IsAdsLightlikeGeod.exists_data`), all `a₁ < a₂`, and `ℓ = c` or `ℓ = c₊`; `P_a`, `W`, `D` as in `GX.BBS.AdSPhotonData`,
`𝒩 = GX.AdSPhotonSpace.Space c Q U a₁ a₂` as in `GX.BBS.AdSPhotonSpace`. `Ξ = kStraight (−1)` is the cone map at `p₀ = (1; 0)`.

* **One statement**: **`GX.adsPhoton_lineChart`**. There are a circle `L` at a light-like point `p`, a chart
  `Φ : ℝ^{1,2} → ũAdS₃` over `k ∘ Ξ`, `k ∈ G₋₁`, and an open embedding `H : e(𝔢(L)) → 𝒩`, `[[E s, t], r] ↦ [Φ (r (cos t p + sin t w(s)))]`
  for `s ∈ [0, 1]`; its image contains the whole line `ℓ` and no point of the other line; the singular line goes onto `ℓ`,
  `b ↦ [Φ (b p)]`, and only it goes to `c ∪ c₊`; `L` is a link of `W` at `ℓ` in the sense of `GX.BBS.AdSPhotonLine`, of type
  `.lightlike true false 2`, degree `2`, `IsPositiveGlue` and not `IsPositive`.
* **The homeomorphism**: `GX.GammaLinkCircle.DevData.IsPhotonLine.lineHomeo` for every circle with data `Δ.IsPhotonLine`, with
  `…nhd_spec`, `…lineHomeo_suspPt`, `…lineHomeo_singLine`, `…lineHomeo_mem_line_iff`, `…lineHomeo_image_singLine`. Such data exist for
  **every** link of `W` at `ℓ` (**`GX.GammaLinkCircle.IsPhotonLineLink.exists_isPhotonLine`**), and the links exist for **every** datum
  `(Q, U)` of `c` (**`GX.IsAdsPhotonData.exists_isPhotonLineLink`**): two data of one `c` differ by `a ↦ λ a + μ`, `λ ≠ 0`
  (**`GX.IsAdsPhotonData.exists_affine`**).
* **At the geodesic of record** `Φ` is `GX.adsConeLift η`, `η = 1` at `c̃`, `η = −1` at `c̃₊` (`GX.exists_isPhotonLine_record`).
  **Instance**: `GX.adsPhoton_lineChart_instance` (`a₁ = 0`, `a₂ = 1`, both lines, with a point of the line, one of `P₀ ∼ P₁`, one of
  `D ∖ E`).
* **General**, for the quotient `F/(p ∼ σ p)` of `GX.AdSPhotonSpace.IsSlopeGlue` in `ũAdS₃`, `Λ` the fixed set:
  `GX.GammaLinkCircle.DevData.IsGlueLine` (developing data that read a line in a chart `Φ`), **`….lineHomeo`**, and the two readings
  off the line in the pieces of the glued structure, **`….lineHomeo_reads_inD`** (inside the period, in `D`) and
  **`….lineHomeo_reads_inE`** (across the glued face, in `E`). `GX.GammaLinkCircle.IsWedgeLink.exists_devData`: the link of a wedge with no
  fixed direction, `Q(p) ≥ 0`, has developing data that begin at either end of the wedge.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `c`, `c₊`, `P₁`, `P₂`, `D`, the gluing isometry (l.1409–1427) | ⚠ the readings of `GX.BBS.AdSPhotonData` and `GX.BBS.AdSPhotonSpace`, `a₁ < a₂` a naming |
| « the resulting space » (l.1427) | ⚠ reading of record (DEC-370 (a)): the quotient of `closure D`, `GX.AdSPhotonSpace.Space` |
| the roadmap: « along each line a homeomorphism from `e(𝔢(L))`, `L` the link of T-bbs-ads-photon-lines, onto an open neighbourhood of the whole line that misses the other line » | ✓ |
| the roadmap: « at the data of record » | ✓ strengthened: every datum of every light-like geodesic |
| « degree `2` », « light-like » (l.1428–1429) | ✓ for these links; for every link of a point of the lines, `GX.BBS.AdSPhotonSingular` |
| « instance `a₁ = 0`, `a₂ = 1` » | ✓ |

## SCOPE (disclosed)

* **(a)** Not here: the singular structure on `𝒩`, and that `lineHomeo` is an isomorphism for it: part (3),
  `GX.BBS.AdSPhotonSingular`.
* **(b)** The word « positive » is given in both conventions; which one the paper means is asked in OQ-179, and nothing here
  takes a side. The last sentence of l.1429 (OQ-187) is not treated here.
* **(c)** `Δ.IsPhotonLine` begins the period at the direction of `P_{a₁}`, so its holonomy is `U_{a₂ − a₁}` read in `Φ`; the
  parametrisation that begins at `P_{a₂}` is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `IsClosedMap.isQuotientMap`,
`IsQuotientMap.restrictPreimage_isOpen`, `AddMonoidHom.toRealLinearMap`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSPhotonSpace

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The cone chart of a glued space along a line of its fixed set -/

section Generic

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The deck translation `s ↦ s + 1` acts on the developed vectors by the holonomy. -/
theorem GammaLinkCircle.DevData.suspDev_add_one (Δ : C.DevData) (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0) :
    Δ.suspDev ((s + 1, t), r) =
      ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.suspDev ((s, t), r)) := by
  have hp : ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := Δ.hol.2
  rw [Δ.suspDev_eq, Δ.suspDev_eq, map_add, map_smul, map_smul, hp, Δ.vlift_add_one]

/-- **The developing data `Δ` read a line of the quotient of `F` by `p ∼ σ p`, `p ∈ P`, in the chart `Φ`** of `ũAdS₃`
(`Λ` is the fixed set, `closure P ∖ P ⊆ Λ`). `Φ : ℝ^{1,2} → ũAdS₃` is an open embedding over the cone map `Ξ` at `p₀`
followed by an element of `G₋₁`; `Λ` is the axis `ℝ C.pt`; over one period `[0, 1]` the developing map is injective and
its image is the set of the directions of `F`; the period begins at the direction of the face `P`, and the holonomy is
`σ` read in `Φ`. -/
structure GammaLinkCircle.DevData.IsGlueLine (Δ : C.DevData) (F P Λ : Set (AdSCover 2))
    (σ : AdSCover 2 ≃ₜ AdSCover 2) (Φ : 𝕄 → AdSCover 2) : Prop where
  isOpenEmbedding : IsOpenEmbedding Φ
  covers : ∃ k : kGroup (-1) 2, ∀ u, (adsCover (Φ u) : KAmb 2) = (k : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kStraight (-1) u)
  axis : ∀ u, Φ u ∈ Λ ↔ tpMk C.pt u = 0
  injOn : InjOn Δ.d (Icc 0 1)
  image : ∀ u, tpMk C.pt u ≠ 0 → (Φ u ∈ F ↔ dirOf C.pt u ∈ Δ.d '' Icc 0 1)
  face : ∀ u, Φ u ∈ P ↔ tpMk C.pt u ≠ 0 ∧ dirOf C.pt u = Δ.d 0
  glue : ∀ u, σ (Φ u) = Φ (((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) u)

/-- **The neighbourhood of a line covered by the chart `Φ`**: the classes of the points of `F` in the image of `Φ`. -/
def glueNhd (F P : Set (AdSCover 2)) (σ : AdSCover 2 ≃ₜ AdSCover 2) (Φ : 𝕄 → AdSCover 2) : Set (LeafQuot F P σ) :=
  cls F P σ '' {p | (p : AdSCover 2) ∈ range Φ}

namespace GammaLinkCircle.DevData.IsGlueLine

variable {Δ : C.DevData} {D E : Opens (AdSCover 2)} {F P Λ : Set (AdSCover 2)} {f : AdSCover 2 → ℝ}
  {σ : AdSCover 2 ≃ₜ AdSCover 2} {Φ : 𝕄 → AdSCover 2} {a s : ℝ}
  (H : Δ.IsGlueLine F P Λ σ Φ) (hG : IsSlopeGlue D E Λ F P f σ a s)

include H hG in
theorem mem_F {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) : Φ (Δ.suspDev q) ∈ F := by
  rcases (suspDev_nonneg q).lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev h
    exact (H.image _ h1).2 (h2 ▸ mem_image_of_mem _ hq)
  · refine (hG.mem_F _).2 (Or.inr (Or.inr ((H.axis _).2 ?_)))
    rw [Δ.suspDev_of_eq_zero h.symm]
    exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩

include H in
/-- Every vector of a point of `F` is developed over the period. -/
theorem exists_suspDev_eq {u : 𝕄} (hu : Φ u ∈ F) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0), Δ.suspDev ((s, t), r) = u := by
  by_cases h0 : tpMk C.pt u = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Δ.exists_suspDev_eq_of_dirOf fun h1 => absurd h0 h1⟩
  · obtain ⟨s, hs, e⟩ := (H.image u h0).1 hu
    exact ⟨s, hs, Δ.exists_suspDev_eq_of_dirOf fun _ => e.symm⟩

/-- **The class of the developed point** of a parameter of the period. -/
def pt {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) : LeafQuot F P σ :=
  cls F P σ ⟨Φ (Δ.suspDev q), H.mem_F hG hq⟩

theorem zero_mem_period : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem one_mem_period : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The two ends of the period have one class. -/
theorem pt_ends (t : Icc (0 : ℝ) π) (r : ℝ≥0) :
    H.pt hG (q := ((0, t), r)) zero_mem_period = H.pt hG (q := ((1, t), r)) one_mem_period := by
  rcases (suspDev_nonneg (((0 : ℝ), t), r)).lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev (q := ((0, t), r)) h
    refine (hG.isLeafGlue.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨(H.face _).2 ⟨h1, h2⟩, ?_⟩))
    show Φ (Δ.suspDev ((1, t), r)) = σ (Φ _)
    rw [H.glue, ← Δ.suspDev_add_one, zero_add]
  · refine congrArg (cls F P σ) (Subtype.ext (congrArg Φ ?_))
    rw [Δ.suspDev_of_eq_zero (q := (((0 : ℝ), t), r)) h.symm, Δ.suspDev_of_eq_zero (q := (((1 : ℝ), t), r)) h.symm]

/-- **The fibres over a period**: two points of the period have the same coordinates in `e(𝔢(L))` iff their developed
points have one class. -/
theorem suspPt_eq_iff_pt {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1)
    (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1) : Δ.suspPt q = Δ.suspPt q' ↔ H.pt hG hq = H.pt hG hq' := by
  have hpt : ∀ {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1),
      q = q' → H.pt hG hq = H.pt hG hq' := by rintro q _ - - rfl; rfl
  have hdev : ∀ {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1),
      Δ.suspDev q = Δ.suspDev q' → H.pt hG hq = H.pt hG hq' := fun _ _ e =>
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
        subst hs hs'; exact (H.pt_ends hG t r).symm
      · refine hpt _ _ ?_; rw [hn]; simp
      · have hs : s = 0 := by push_cast at hn; linarith [hq.1, hq'.2]
        have hs' : s' = 1 := by push_cast at hn; linarith [hq.1, hq'.2]
        subst hs hs'; exact H.pt_ends hG t r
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
    rcases (hG.isLeafGlue.cls_eq_iff _ _).1 e with e | ⟨h1, e⟩ | ⟨h1, e⟩
    · exact Δ.suspPt_eq_of_suspDev_eq_of_injOn H.injOn hq hq' (H.isOpenEmbedding.injective (congrArg Subtype.val e))
    · exact key hq hq' h1 e
    · exact (key hq' hq h1 e).symm

include H in
theorem apply_mem_range_iff (w : AdSCover 2) : σ w ∈ range Φ ↔ w ∈ range Φ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄).symm u, σ.injective ?_⟩
    rw [H.glue, LinearEquiv.apply_symm_apply, hu]
  · rintro ⟨u, rfl⟩
    exact ⟨_, (H.glue u).symm⟩

include H hG in
theorem cls_mem_nhd_iff (p : F) : cls F P σ p ∈ glueNhd F P σ Φ ↔ (p : AdSCover 2) ∈ range Φ := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases (hG.isLeafGlue.cls_eq_iff _ _).1 h with rfl | ⟨-, e⟩ | ⟨-, e⟩
    · exact hq
    · rw [e, H.apply_mem_range_iff]; exact hq
    · change (q : AdSCover 2) ∈ range Φ at hq
      rwa [e, H.apply_mem_range_iff] at hq
  · exact fun h => ⟨p, h, rfl⟩

include H hG in
/-- The neighbourhood is open. -/
theorem isOpen_nhd : IsOpen (glueNhd F P σ Φ) := by
  rw [← isQuotientMap_cls.isOpen_preimage,
    show cls F P σ ⁻¹' glueNhd F P σ Φ = Subtype.val ⁻¹' range Φ from Set.ext (H.cls_mem_nhd_iff hG)]
  exact H.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

/-- The map of one period to the points of `F` in the image of `Φ`. -/
def toClosure (q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0) : (cls F P σ ⁻¹' glueNhd F P σ Φ) :=
  ⟨⟨Φ (Δ.suspDev (periodIncl 0 q)), H.mem_F hG ⟨q.1.1.2.1, q.1.1.2.2.trans_eq (zero_add 1)⟩⟩,
    (H.cls_mem_nhd_iff hG _).2 (mem_range_self _)⟩

/-- **One period is a quotient map onto the points of `F` in the image of `Φ`.** -/
theorem isQuotientMap_toClosure : IsQuotientMap (H.toClosure hG) := by
  have hp := Δ.isProperMap_suspDev_period 0
  have hc : Continuous (H.toClosure hG) :=
    ((H.isOpenEmbedding.continuous.comp hp.continuous).subtype_mk _).subtype_mk _
  let e : 𝕄 ≃ₜ range Φ := H.isOpenEmbedding.isEmbedding.toHomeomorph
  let j : (cls F P σ ⁻¹' glueNhd F P σ Φ) → range Φ := fun w =>
    ⟨((w : F) : AdSCover 2), (H.cls_mem_nhd_iff hG _).1 w.2⟩
  have hjc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun w w' e =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : range Φ → AdSCover 2) e))
  have hcl : IsClosedMap (j ∘ H.toClosure hG) := by
    have : j ∘ H.toClosure hG = e ∘ (Δ.suspDev ∘ periodIncl 0) := rfl
    rw [this]
    exact e.isClosedMap.comp hp.isClosedMap
  refine IsClosedMap.isQuotientMap (fun A hA => ?_) hc ?_
  · have : H.toClosure hG '' A = j ⁻¹' ((j ∘ H.toClosure hG) '' A) := by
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

theorem isQuotientMap_toSpace :
    IsQuotientMap ((glueNhd F P σ Φ).restrictPreimage (cls F P σ) ∘ H.toClosure hG) :=
  (isQuotientMap_cls.restrictPreimage_isOpen (H.isOpen_nhd hG)).comp (H.isQuotientMap_toClosure hG)

theorem toSpace_eq_iff (q q' : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.suspPt (periodIncl 0 q) = Δ.suspPt (periodIncl 0 q') ↔
      ((glueNhd F P σ Φ).restrictPreimage (cls F P σ) ∘ H.toClosure hG) q =
        ((glueNhd F P σ Φ).restrictPreimage (cls F P σ) ∘ H.toClosure hG) q' := by
  have hm : ∀ q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0, (periodIncl 0 q).1.1 ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨q.1.1.2.1, q.1.1.2.2.trans_eq (zero_add 1)⟩
  rw [H.suspPt_eq_iff_pt hG (hm q) (hm q'), Subtype.ext_iff]
  exact Iff.rfl

/-- **The cone chart of the glued space along the line**: `e(𝔢(L))` is homeomorphic to the open neighbourhood
`GX.glueNhd F P σ Φ`, `[[E s, t], r] ↦ [Φ (r (cos t p + sin t w(s)))]` for `s` in the period `[0, 1]`. -/
def lineHomeo : Susp (BiSusp L) ≃ₜ glueNhd F P σ Φ :=
  Δ.periodHomeo 0 (H.isQuotientMap_toSpace hG) (H.toSpace_eq_iff hG)

/-- **The formula**, for `s` in the period `[0, 1]`. -/
theorem lineHomeo_suspPt {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) :
    (H.lineHomeo hG (Δ.suspPt q) : LeafQuot F P σ) = H.pt hG hq :=
  congrArg Subtype.val (Δ.periodHomeo_suspPt 0 (H.isQuotientMap_toSpace hG) (H.toSpace_eq_iff hG)
    ((⟨q.1.1, by rwa [zero_add]⟩, q.1.2), q.2))

/-- The coordinates of the points of the singular line of `e(𝔢(L))`. -/
theorem _root_.GX.GammaLinkCircle.DevData.exists_suspPt_eq_singLine (Δ : C.DevData) (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0), Δ.suspPt ((0, t), r) = singLine L b ∧ (r : ℝ) * Real.sin t = 0 ∧
      (r : ℝ) * Real.cos t = b := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨s, hs⟩ := Δ.periodic.surjective (Classical.arbitrary L)
  unfold singLine
  split_ifs with hb
  · refine ⟨⟨π, Real.pi_pos.le, le_rfl⟩, Real.toNNReal (-b), ?_, ?_, ?_⟩
    · refine ((Δ.suspPt_eq_iff ((0, ⟨π, Real.pi_pos.le, le_rfl⟩), Real.toNNReal (-b))
        ((s, ⟨π, Real.pi_pos.le, le_rfl⟩), Real.toNNReal (-b))).2
        (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)).trans ?_
      show Susp.mk (BiSusp.mk (Δ.E s) _, _) = _
      rw [hs]; rfl
    · simp only [Real.sin_pi, mul_zero]
    · simp only [Real.cos_pi]; rw [Real.coe_toNNReal _ (by linarith)]; ring
  · refine ⟨⟨0, le_rfl, Real.pi_pos.le⟩, Real.toNNReal b, ?_, ?_, ?_⟩
    · refine ((Δ.suspPt_eq_iff ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), Real.toNNReal b)
        ((s, ⟨0, le_rfl, Real.pi_pos.le⟩), Real.toNNReal b)).2
        (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)).trans ?_
      show Susp.mk (BiSusp.mk (Δ.E s) _, _) = _
      rw [hs]; rfl
    · simp only [Real.sin_zero, mul_zero]
    · simp only [Real.cos_zero, mul_one]; rw [Real.coe_toNNReal _ (by linarith)]

include H hG in
theorem axis_mem_F (b : ℝ) : Φ (b • (C.pt : 𝕄)) ∈ F :=
  (hG.mem_F _).2 (Or.inr (Or.inr ((H.axis _).2 ((tpMk_eq_zero_iff C.pt).2 ⟨b, rfl⟩))))

/-- **The singular line of `e(𝔢(L))` goes to the line, point by point**: abscissa `b` to the class of `Φ (b p)`. -/
theorem lineHomeo_singLine (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    (H.lineHomeo hG (singLine L b) : LeafQuot F P σ) = cls F P σ ⟨_, H.axis_mem_F hG b⟩ := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨t, r, h1, h2, h3⟩ := Δ.exists_suspPt_eq_singLine b
  rw [← h1, H.lineHomeo_suspPt hG (q := ((0, t), r)) zero_mem_period]
  refine congrArg (cls F P σ) (Subtype.ext (congrArg Φ ?_))
  rw [Δ.suspDev_of_eq_zero h2, h3]

/-- A point of `e(𝔢(L))` has a parameter in `[0, 1[`. -/
theorem _root_.GX.GammaLinkCircle.DevData.exists_param_Ico (Δ : C.DevData) (s : ℝ) :
    ∃ s' ∈ Ico (0 : ℝ) 1, Δ.E s' = Δ.E s := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos s 0
  rw [zero_add] at hm
  exact ⟨_, hm, by rw [show s + m • (1 : ℝ) = s + m by simp, Δ.periodic.add_int]⟩

theorem _root_.GX.GammaLinkCircle.DevData.exists_suspPt_Ico (Δ : C.DevData) (x : Susp (BiSusp L)) :
    ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Ico (0 : ℝ) 1 ∧ Δ.suspPt q = x := by
  obtain ⟨q, rfl⟩ := (Δ.isQuotientMap_suspPt_period 0).surjective x
  obtain ⟨s', hs', e⟩ := Δ.exists_param_Ico (periodIncl 0 q).1.1
  exact ⟨((s', q.1.2), q.2), hs', by unfold suspPt; simp only [e]; rfl⟩

/-- **Only the singular line goes to the fixed set.** -/
theorem lineHomeo_mem_iff (x : Susp (BiSusp L)) :
    haveI : Nonempty L := C.nonempty
    (H.lineHomeo hG x : LeafQuot F P σ) ∈ cls F P σ '' {p | (p : AdSCover 2) ∈ Λ} ↔ x ∈ range (singLine L) := by
  haveI : Nonempty L := C.nonempty
  constructor
  · obtain ⟨q, hq, rfl⟩ := Δ.exists_suspPt_Ico x
    have hq' := Ico_subset_Icc_self hq
    rw [H.lineHomeo_suspPt hG hq']
    rintro ⟨p, hp, e⟩
    have h1 : p = _ := (hG.cls_eq_iff_of_mem_L hp _).1 e
    rw [mem_setOf_eq, h1, H.axis] at hp
    have h2 : (q.2 : ℝ) * Real.sin q.1.2 = 0 := by
      by_contra hne
      exact (Δ.dirOf_suspDev (lt_of_le_of_ne (suspDev_nonneg q) (Ne.symm hne))).1 hp
    refine ⟨(q.2 : ℝ) * Real.cos q.1.2, (H.lineHomeo hG).injective (Subtype.ext ?_)⟩
    rw [H.lineHomeo_singLine hG, H.lineHomeo_suspPt hG hq']
    exact congrArg (cls F P σ) (Subtype.ext (congrArg Φ (Δ.suspDev_of_eq_zero h2).symm))
  · rintro ⟨b, rfl⟩
    rw [H.lineHomeo_singLine hG]
    exact ⟨_, (H.axis _).2 ((tpMk_eq_zero_iff C.pt).2 ⟨b, rfl⟩), rfl⟩

/-- The class of `Φ u ∈ F` is in the image of the chart; it is on the singular line iff `u` is a multiple of `p`. -/
theorem exists_lineHomeo_eq {u : 𝕄} (hu : Φ u ∈ F) :
    haveI : Nonempty L := C.nonempty
    ∃ x : Susp (BiSusp L), (H.lineHomeo hG x : LeafQuot F P σ) = cls F P σ ⟨Φ u, hu⟩ ∧
      (x ∈ range (singLine L) ↔ tpMk C.pt u = 0) := by
  haveI : Nonempty L := C.nonempty
  refine ⟨(H.lineHomeo hG).symm ⟨_, (H.cls_mem_nhd_iff hG ⟨Φ u, hu⟩).2 (mem_range_self u)⟩, by simp, ?_⟩
  rw [← H.lineHomeo_mem_iff hG, Homeomorph.apply_symm_apply, ← H.axis]
  constructor
  · rintro ⟨p, hp, e⟩
    have h1 : p = _ := (hG.cls_eq_iff_of_mem_L hp _).1 e
    rw [h1] at hp; exact hp
  · exact fun h => ⟨_, h, rfl⟩

/-- **The reading inside the period**: for `0 < s < 1`, `r > 0`, `0 < t < π`, the point `[[E s, t], r]` goes to the class
of the point `Φ (r (cos t p + sin t w(s)))` of `D`. -/
theorem lineHomeo_reads_inD {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < (q.2 : ℝ) * Real.sin q.1.2) : ∃ hD : Φ (Δ.suspDev q) ∈ D,
      (H.lineHomeo hG (Δ.suspPt q) : LeafQuot F P σ) = (hG.inD ⟨_, hD⟩ : LeafQuot F P σ) := by
  have hq' := Ioo_subset_Icc_self hq
  obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev hr
  have hD : Φ (Δ.suspDev q) ∈ D := by
    rcases (hG.mem_F _).1 (H.mem_F hG hq') with h | ⟨h3, h4 | h4⟩ | h
    · exact h
    · have h5 := (H.face _).1 ((hG.mem_P _).2 ⟨h3, h4⟩)
      exact absurd (H.injOn hq' zero_mem_period (h2.symm.trans h5.2)) hq.1.ne'
    · obtain ⟨w, hw, e⟩ := (hG.mem_image_P _).2 ⟨h3, h4⟩
      obtain ⟨u, rfl⟩ := (H.apply_mem_range_iff w).1 (e ▸ mem_range_self _)
      obtain ⟨h5, h6⟩ := (H.face _).1 hw
      rw [H.glue] at e
      have e' := H.isOpenEmbedding.injective e
      have h7 : dirOf C.pt (Δ.suspDev q) = Δ.d 1 := by
        rw [← e', dirOf_gammaP C.pt Δ.hol h5, h6, ← Δ.d_add_one, zero_add]
      exact absurd (H.injOn hq' one_mem_period (h2.symm.trans h7)) hq.2.ne
    · exact absurd ((H.axis _).1 h) h1
  exact ⟨hD, H.lineHomeo_suspPt hG hq'⟩

/-- **The reading across the glued face**: at a regular point of parameter `0`, for every `q` near `((0, t₀), r₀)`, on both
sides of `s = 0`, the point `[[E s, t], r]` is the image of the point `Φ (r (cos t p + sin t w(s)))` of `E` by the piece
`inE : E → F/(p ∼ σ p)` of `GX.AdSPhotonSpace.IsSlopeGlue`. -/
theorem lineHomeo_reads_inE {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq₀ : q₀.1.1 = 0)
    (hr₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) : ∀ᶠ q in 𝓝 q₀, ∃ hE : Φ (Δ.suspDev q) ∈ E,
      (H.lineHomeo hG (Δ.suspPt q) : LeafQuot F P σ) = (hG.inE ⟨_, hE⟩ : LeafQuot F P σ) := by
  have hP : Φ (Δ.suspDev q₀) ∈ P := by
    obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev hr₀
    exact (H.face _).2 ⟨h1, by rw [h2, hq₀]⟩
  obtain ⟨hE₀, hf₀⟩ := (hG.mem_P _).1 hP
  have hc : Continuous fun q => Φ (Δ.suspDev q) := H.isOpenEmbedding.continuous.comp Δ.continuous_suspDev
  have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
  have hs := hG.pos
  filter_upwards [hc.continuousAt.eventually ((hG.isOpen_lt (a + s)).mem_nhds ⟨hE₀, by linarith⟩),
    hc.continuousAt.eventually ((hG.isOpen_gt (a - s)).mem_nhds ⟨hE₀, by linarith⟩),
    hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds (show q₀.1.1 ∈ Ioo (-1 : ℝ) 1 by rw [hq₀]; constructor <;> norm_num))]
    with q h1 h2 h3
  refine ⟨h1.1, ?_⟩
  rcases le_or_gt 0 q.1.1 with h0 | h0
  · have hq : q.1.1 ∈ Icc (0 : ℝ) 1 := ⟨h0, h3.2.le⟩
    rw [H.lineHomeo_suspPt hG hq]
    exact (hG.coe_inE_of_le ⟨_, h1.1⟩
      ((hG.le_or_ge h1.1 (H.mem_F hG hq)).resolve_right (not_le.2 h1.2))).symm
  · obtain ⟨⟨s', t⟩, r⟩ := q
    simp only at h0 h3
    have hq : s' + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h3.1], by linarith⟩
    have e3 := Δ.suspPt_add_int 1 s' t r
    rw [Int.cast_one] at e3
    have e4 : Φ (Δ.suspDev ((s' + 1, t), r)) = σ (Φ (Δ.suspDev ((s', t), r))) := by
      rw [H.glue, Δ.suspDev_add_one]
    rw [← e3, H.lineHomeo_suspPt hG (q := ((s' + 1, t), r)) hq]
    have h5 := H.mem_F hG (q := ((s' + 1, t), r)) hq
    rw [e4] at h5
    have h6 : a ≤ f (Φ (Δ.suspDev ((s', t), r))) := by
      rcases hG.le_or_ge (hG.maps _ h1.1) h5 with h7 | h7 <;> rw [hG.shift _ h1.1] at h7
      · linarith [h2.2]
      · linarith
    exact (congrArg (cls F P σ) (Subtype.ext e4)).trans (hG.coe_inE_of_ge ⟨_, h1.1⟩ h6).symm

end GammaLinkCircle.DevData.IsGlueLine

end Generic

/-! ## 2. The circles of the two light-like lines -/

section Photon

open HSCheminsing

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Developing data of a wedge link, beginning at either end**: for the link of the wedge `[a, b]` removed and glued by
`h`, with no direction of `[a, b]` fixed by `h`, at a point `p` with `Q(p) ≥ 0`, there are developing data that begin at the
direction of `b` with holonomy `h`, and others that begin at the direction of `a` with holonomy `h⁻¹`; over the period `[0, 1]`
both are injective with image the directions off `]a, b[`. -/
theorem GammaLinkCircle.IsWedgeLink.exists_devData {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {a b : ℝ} {h : GammaP C.pt}
    (hw : C.IsWedgeLink θ a b h) (hq : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) (hab : a < b)
    (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t) :
    (∃ Δ : C.DevData, Δ.d 0 = linkCover C.pt θ b ∧ Δ.hol = h ∧ InjOn Δ.d (Icc 0 1) ∧
      Δ.d '' Icc 0 1 = (linkCover C.pt θ '' Ioo a b)ᶜ) ∧
    ∃ Δ : C.DevData, Δ.d 0 = linkCover C.pt θ a ∧ Δ.hol = h⁻¹ ∧ InjOn Δ.d (Icc 0 1) ∧
      Δ.d '' Icc 0 1 = (linkCover C.pt θ '' Ioo a b)ᶜ := by
  obtain ⟨-, E, D, f, hLD, hf, hfb⟩ := hw
  obtain ⟨hba, g, hfg, hfix, -⟩ := wedge_factor hq hf hab hfb hnf
  have hsurj : range D = univ := hLD.range_eq_univ two_ne_zero hfix hfg
  obtain ⟨s₀, hs₀⟩ := hsurj.symm.subset (mem_univ b)
  obtain ⟨hE, hDc, hDm, hdev, hDf⟩ := hLD
  have hD1 : D (s₀ + 1) = a + 2 := by rw [hDf, hs₀, hfb]
  have ha2 : linkCover C.pt θ (a + 2) = linkCover C.pt θ a := by
    have := linkCover_add_two_mul C.pt θ a 1
    rwa [Int.cast_one, mul_one] at this
  have hh : ∀ s, linkCover C.pt θ (D (s + 1)) = h • linkCover C.pt θ (D s) := fun s => by rw [hDf]; exact hf _
  have hinj : InjOn (linkCover C.pt θ) (Icc b (a + 2)) := by
    intro x hx y hy e
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 e
    have e1 : (-1 : ℝ) < n := by linarith [hx.2, hy.1]
    have e2 : (n : ℝ) < 1 := by linarith [hx.1, hy.2]
    have h0 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [hn, h0]; simp
  have himg : linkCover C.pt θ '' Icc b (a + 2) = (linkCover C.pt θ '' Ioo a b)ᶜ := by
    ext τ
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 e
      have e1 : (0 : ℝ) < n := by linarith [hx.1, hy.2]
      have e2 : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
      have : (0 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    · intro hτ
      obtain ⟨t₀, rfl⟩ := linkCover_surjective C.pt θ τ
      obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ a t₀
      rcases h1.eq_or_lt with h5 | h5
      · exact ⟨a + 2, ⟨by linarith, le_rfl⟩, by rw [h3, ← h5, ha2]⟩
      · refine ⟨_, ⟨?_, h2.le⟩, h3.symm⟩
        by_contra h4
        exact hτ ⟨_, ⟨h5, not_le.1 h4⟩, h3.symm⟩
  -- the two reparametrisations
  have main : ∀ (ψ : ℝ ≃ₜ ℝ) (ρ : GammaP C.pt), IsPeriodicCover (E ∘ ψ) →
      (∀ s, linkCover C.pt θ (D (ψ (s + 1))) = ρ • linkCover C.pt θ (D (ψ s))) →
      (D ∘ ψ) '' Icc 0 1 = Icc b (a + 2) →
      ∃ Δ : C.DevData, Δ.d 0 = linkCover C.pt θ (D (ψ 0)) ∧ Δ.hol = ρ ∧ InjOn Δ.d (Icc 0 1) ∧
        Δ.d '' Icc 0 1 = (linkCover C.pt θ '' Ioo a b)ᶜ := by
    intro ψ ρ hE' hρ hI
    obtain ⟨Δ, -, hΔd, hΔh⟩ := DSApex.exists_devData C hE' (hdev.comp_reparam ψ.continuous) (ρ := ρ) hρ
    have hd : Δ.d = linkCover C.pt θ ∘ (D ∘ ψ) := hΔd
    refine ⟨Δ, by rw [hd]; rfl, hΔh, ?_, by rw [hd, image_comp, hI, himg]⟩
    intro x hx y hy e
    rw [hd] at e
    exact ψ.injective (hDm.injective (hinj (hI ▸ mem_image_of_mem _ hx) (hI ▸ mem_image_of_mem _ hy) e))
  have hIcc : D '' Icc s₀ (s₀ + 1) = Icc b (a + 2) := by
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
    have A2 : ∀ s, linkCover C.pt θ (D (Homeomorph.addLeft s₀ (s + 1))) =
        h • linkCover C.pt θ (D (Homeomorph.addLeft s₀ s)) := fun s => by
      show linkCover C.pt θ (D (s₀ + (s + 1))) = h • linkCover C.pt θ (D (s₀ + s))
      rw [← add_assoc, hh]
    have A3 : (D ∘ Homeomorph.addLeft s₀) '' Icc 0 1 = Icc b (a + 2) := by
      rw [image_comp, ← hIcc]
      congr 1
      show (fun x => s₀ + x) '' Icc 0 1 = _
      rw [image_const_add_Icc, add_zero]
    obtain ⟨Δ, h1, h2⟩ := main _ h A1 A2 A3
    exact ⟨Δ, by rw [h1]; simp [hs₀], h2⟩
  · have A1 : IsPeriodicCover (E ∘ Homeomorph.subLeft (s₀ + 1)) := by
      refine ⟨hE.isCoveringMap.comp_homeomorph _, hE.surjective.comp (Homeomorph.subLeft (s₀ + 1)).surjective,
        fun s => ?_, fun s t hst => ?_⟩
      · show E (s₀ + 1 - (s + 1)) = E (s₀ + 1 - s)
        rw [← hE.add_one, show s₀ + 1 - (s + 1) + 1 = s₀ + 1 - s by ring]
      · obtain ⟨m, hm⟩ := hE.fiber _ _ hst
        change s₀ + 1 - t = s₀ + 1 - s + m at hm
        exact ⟨-m, by push_cast; linarith⟩
    have A2 : ∀ s, linkCover C.pt θ (D (Homeomorph.subLeft (s₀ + 1) (s + 1))) =
        h⁻¹ • linkCover C.pt θ (D (Homeomorph.subLeft (s₀ + 1) s)) := fun s => by
      show linkCover C.pt θ (D (s₀ + 1 - (s + 1))) = h⁻¹ • linkCover C.pt θ (D (s₀ + 1 - s))
      rw [eq_inv_smul_iff, ← hh, show s₀ + 1 - (s + 1) + 1 = s₀ + 1 - s by ring]
    have A3 : (D ∘ Homeomorph.subLeft (s₀ + 1)) '' Icc 0 1 = Icc b (a + 2) := by
      rw [image_comp, ← hIcc]
      congr 1
      show (fun x => s₀ + 1 - x) '' Icc 0 1 = _
      rw [image_const_sub_Icc, sub_zero, add_sub_cancel_right]
    obtain ⟨Δ, h1, h2⟩ := main _ h⁻¹ A1 A2 A3
    exact ⟨Δ, by rw [h1]; simp [hD1, ha2], h2⟩

variable {c ℓ : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} {a₁ a₂ : ℝ}
  {Φ : 𝕄 → AdSCover 2}

/-- **`Δ` is developing data of the link of the line `ℓ` (`c` or `c₊`) of `𝒩`, read in the chart `Φ`**: the circle is the link of
the wedge of `W` (`GX.GammaLinkCircle.IsPhotonLineLink`), and `Δ` reads the quotient of `closure D`
(`GX.GammaLinkCircle.DevData.IsGlueLine`). -/
structure GammaLinkCircle.DevData.IsPhotonLine (Δ : C.DevData) (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2))
    (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a₁ a₂ : ℝ) (ℓ : Set (AdSCover 2)) (Φ : 𝕄 → AdSCover 2) : Prop where
  line : ℓ = c ∨ ℓ = adsConjGeod c
  link : C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ
  glue : Δ.IsGlueLine (closure (adsLineRest c Q a₁ a₂)) (adsLineLeaf c (Q a₁)) (c ∪ adsConjGeod c) (U (a₂ - a₁)) Φ

/-- **Every link of `W` at `c` or `c₊` has such data.** -/
theorem GammaLinkCircle.IsPhotonLineLink.exists_isPhotonLine (hC : C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ)
    (hd : IsAdsPhotonData c Q U) (h12 : a₁ < a₂) (hℓ : ℓ = c ∨ ℓ = adsConjGeod c) :
    ∃ Δ : C.DevData, Δ.IsPhotonLine c Q U a₁ a₂ ℓ Φ := by
  obtain ⟨θ, a, b, h, a', a'', hab, hb2, hw, ha, hW, hb', ha', hD, hU⟩ := hC.wedge
  have hℓ' : ℓ ⊆ c ∪ adsConjGeod c := by
    rcases hℓ with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hG := isSlopeGlue hd h12
  have hne : a' ≠ a'' := by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12.ne; exact h12.ne']
  -- the slopes of the directions of `[a, b]`
  have hslope : ∀ u, tpMk C.pt u ≠ 0 → dirOf C.pt u ∈ linkCover C.pt θ '' Icc a b →
      Φ u ∈ adsBetween c ∧ slope c Q (Φ u) ∈ Icc a₁ a₂ := by
    rintro u hu ⟨t, ht, e⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1
      obtain ⟨h2, h3⟩ := (mem_leaf_iff hd _ _).1 ((ha' u).2 ⟨hu, e.symm⟩)
      refine ⟨h2, ?_⟩
      rw [h3]; rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
    · rcases ht.2.eq_or_lt with h2 | h2
      · subst h2
        obtain ⟨h2, h3⟩ := (mem_leaf_iff hd _ _).1 ((hb' u).2 ⟨hu, e.symm⟩)
        refine ⟨h2, ?_⟩
        rw [h3]; rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
      · obtain ⟨h3, h4⟩ := (mem_wedge_iff hd _ _ _).1 ((hW u).2 ⟨hu, t, ⟨h1, h2⟩, e⟩)
        exact ⟨h3, Ioo_subset_Icc_self h4⟩
  have hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t := by
    intro t ht e
    set u := liftT C.pt (linkCover C.pt θ t) with hu
    have hu1 : dirOf C.pt u = linkCover C.pt θ t := dirOf_eq C.pt (tpMk_liftT C.pt _)
    have hu0 : tpMk C.pt u ≠ 0 := by rw [hu, tpMk_liftT]; exact raySphere_ne_zero _
    set w := ((h : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) u with hw'
    have hw1 : dirOf C.pt w = linkCover C.pt θ t := by rw [hw', dirOf_gammaP C.pt h hu0, hu1, e]
    have hw0 : tpMk C.pt w ≠ 0 := tpMk_gammaP_ne_zero _ hu0
    obtain ⟨h1, h2⟩ := hslope u hu0 (hu1 ▸ mem_image_of_mem _ ht)
    obtain ⟨-, h3⟩ := hslope w hw0 (hw1 ▸ mem_image_of_mem _ ht)
    have h4 := (apply_mem_between hd (a'' - a') h1).2
    rw [hU, ← hw'] at h4
    -- the direction of `w` is that of `u`: one leaf or both in the wedge
    rcases ht.1.eq_or_lt with h5 | h5
    · subst h5
      have h6 := ((mem_leaf_iff hd _ _).1 ((ha' u).2 ⟨hu0, hu1⟩)).2
      have h7 := ((mem_leaf_iff hd _ _).1 ((ha' w).2 ⟨hw0, hw1⟩)).2
      exact hne (by linarith)
    · rcases ht.2.eq_or_lt with h5' | h5'
      · subst h5'
        have h6 := ((mem_leaf_iff hd _ _).1 ((hb' u).2 ⟨hu0, hu1⟩)).2
        have h7 := ((mem_leaf_iff hd _ _).1 ((hb' w).2 ⟨hw0, hw1⟩)).2
        exact hne (by linarith)
      · have h6 := ((mem_wedge_iff hd _ _ _).1 ((hW u).2 ⟨hu0, t, ⟨h5, h5'⟩, hu1.symm⟩)).2
        have h7 := ((mem_wedge_iff hd _ _ _).1 ((hW w).2 ⟨hw0, t, ⟨h5, h5'⟩, hw1.symm⟩)).2
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hwo := (hd.wedge a₁ a₂ h12).1
  -- `closure D = Wᶜ`
  have hF : ∀ w, w ∈ closure (adsLineRest c Q a₁ a₂) ↔ w ∉ adsLineWedge c Q a₁ a₂ := by
    intro w
    constructor
    · intro h1 h2
      obtain ⟨v, h3, h4⟩ := mem_closure_iff.1 h1 _ hwo h2
      exact h4.2 h3
    · intro h1
      rw [closure_rest_eq hd h12]
      by_cases h2 : w ∈ adsLineCut c (Q a₁) (Q a₂)
      · rw [adsLineCut, hd.closure_leaf, hd.closure_leaf] at h2
        rcases h2 with (h2 | h2) | (h2 | h2)
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inr h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h2
      · exact Or.inl (Or.inl (Or.inl ⟨h2, h1⟩))
  have haxis : ∀ u, Φ u ∈ c ∪ adsConjGeod c ↔ tpMk C.pt u = 0 := by
    refine fun u => ⟨fun h1 => ?_, fun h1 => hℓ' ((hC.line u).2 h1)⟩
    by_contra h0
    by_cases h2 : dirOf C.pt u ∈ linkCover C.pt θ '' Icc a b
    · exact Set.disjoint_left.1 hd.disjoint_lines h1 (hslope u h0 h2).1
    · exact lines_notMem_rest hd a₁ a₂ h1 ((hD u).2 ⟨h0, h2⟩)
  have himage : ∀ {Δ : C.DevData}, Δ.d '' Icc 0 1 = (linkCover C.pt θ '' Ioo a b)ᶜ → ∀ u, tpMk C.pt u ≠ 0 →
      (Φ u ∈ closure (adsLineRest c Q a₁ a₂) ↔ dirOf C.pt u ∈ Δ.d '' Icc 0 1) := by
    intro Δ e u hu
    rw [e, hF, hW, mem_compl_iff]
    tauto
  have hq : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := hC.pt_mem.1.ge
  obtain ⟨⟨Δ, d1, d2, d3, d4⟩, Δ', d1', d2', d3', d4'⟩ := hw.exists_devData hq hab hnf
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Δ, hℓ, hC, hC.isOpenEmbedding, hC.covers, haxis, d3, himage d4, fun u => by rw [hb', d1],
      fun u => by rw [hU, d2]⟩
  · refine ⟨Δ', hℓ, hC, hC.isOpenEmbedding, hC.covers, haxis, d3', himage d4', fun u => by rw [ha', d1'], fun u => ?_⟩
    have h1 := hU ((((h⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) u)
    rw [gammaP_coe_apply_inv] at h1
    rw [d2', ← h1, ← hd.add, show a' - a'' + (a'' - a') = 0 by ring]
    exact (U 0).injective (by rw [← hd.add, add_zero])

end Photon

/-! ## 3. Two data of one geodesic, and the links for every datum -/

section Compare

variable {c : Set (AdSCover 2)} {Q Q' : ℝ → Submodule ℝ (KAmb 2)} {U U' : ℝ → AdSCover 2 ≃ₜ AdSCover 2}

/-- **Two data of one light-like geodesic differ by an affine change of the parameter**: `Q_a = Q'_{λ a + μ}` and
`U_s = U'_{λ s}`, `λ ≠ 0`. (By hand `λ > 0`: in `SL₂ × SL₂` the `U_s` are the pairs `(n_s, n_s)`, and what preserves `c`
conjugates them by upper triangular matrices, `s ↦ ρ² s`. This is not proved and not used.) -/
theorem IsAdsPhotonData.exists_affine (h : IsAdsPhotonData c Q U) (h' : IsAdsPhotonData c Q' U') :
    ∃ l m : ℝ, l ≠ 0 ∧ (∀ a, Q a = Q' (l * a + m)) ∧ ∀ s, U s = U' (l * s) := by
  choose φ hφ _ using fun a => h'.plane_unique (Q a) (h.plane a).1 (h.plane a).2.2.1 (h.plane a).2.2.2
  have hst : ∀ s, ∃ t, U s = U' t := fun s => by
    obtain ⟨g, hg⟩ := AdSPhotonSpace.exists_isAdsLift h s
    exact (h'.stab g (U s) hg (h.fix s)).exists
  choose ψ hψ using hst
  have hleaf : ∀ x y, adsLineLeaf c (Q' x) = adsLineLeaf c (Q' y) → x = y := fun x y e => by
    by_contra hne
    obtain ⟨w, hw⟩ := h'.leaf_nonempty x
    exact Set.disjoint_left.1 (h'.disjoint_leaf x y hne) hw (e ▸ hw)
  have hφψ : ∀ a s, φ (a + s) = φ a + ψ s := fun a s => by
    refine hleaf _ _ ?_
    rw [← hφ, ← h.image_leaf, hψ, hφ a, h'.image_leaf]
  have hadd : ∀ s t, ψ (s + t) = ψ s + ψ t := fun s t => by
    have h1 := hφψ 0 (s + t)
    have h2 := hφψ (0 + s) t
    have h3 := hφψ 0 s
    rw [add_assoc] at h2
    linarith
  have hc : Continuous ψ := by
    obtain ⟨w, hw⟩ := h'.leaf_nonempty 0
    have hw := hw.2
    have h1 : ∀ s, ψ s = slope c Q' (U s w) - slope c Q' w := fun s => by
      rw [hψ, (apply_mem_between h' _ hw).2]; ring
    have h2 : Continuous fun s => U s w := h.continuous.comp (continuous_id.prodMk continuous_const)
    rw [show ψ = fun s => slope c Q' (U s w) - slope c Q' w from funext h1]
    exact ((continuousOn_slope h').comp_continuous h2 fun s => (apply_mem_between h s hw).1).sub continuous_const
  let A : ℝ →L[ℝ] ℝ := (AddMonoidHom.mk' ψ hadd).toRealLinearMap hc
  have hlin : ∀ s, ψ s = ψ 1 * s := fun s => by
    have : A (s • 1) = s • A 1 := map_smul _ _ _
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    exact this.trans (mul_comm _ _)
  have hf : ∀ a, φ a = ψ 1 * a + φ 0 := fun a => by
    have := hφψ 0 a
    rw [zero_add, hlin] at this; linarith
  refine ⟨ψ 1, φ 0, fun h0 => ?_, fun a => by rw [← hf]; exact hφ a, fun s => by rw [← hlin]; exact hψ s⟩
  have h1 := hf 1
  rw [h0, zero_mul, zero_add] at h1
  have h2 : Q 0 = Q 1 := by rw [hφ 0, hφ 1, h1]
  obtain ⟨w, hw⟩ := h.leaf_nonempty 0
  exact Set.disjoint_left.1 (h.disjoint_leaf 0 1 zero_ne_one) hw (h2 ▸ hw)

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {ℓ : Set (AdSCover 2)} {Φ : 𝕄 → AdSCover 2}

/-- A link for one datum of `c` is a link for every other datum of `c`, with the parameters changed. -/
theorem GammaLinkCircle.IsPhotonLineLink.of_affine {l m a₁ a₂ b₁ b₂ : ℝ} (hl : l ≠ 0)
    (hQ : ∀ a, Q a = Q' (l * a + m)) (hU : ∀ s, U s = U' (l * s))
    (hb : (b₁ = l * a₁ + m ∧ b₂ = l * a₂ + m) ∨ (b₁ = l * a₂ + m ∧ b₂ = l * a₁ + m)) (h12 : a₁ < a₂) (hb12 : b₁ < b₂)
    (hC : C.IsPhotonLineLink c Q' U' b₁ b₂ ℓ Φ) : C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ := by
  have hW : adsLineWedge c Q a₁ a₂ = adsLineWedge c Q' b₁ b₂ := by
    ext w
    simp only [adsLineWedge, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hw⟩
      refine ⟨l * x + m, ?_, hQ x ▸ hw⟩
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hl0 : 0 < l := by by_contra h0; nlinarith [not_lt.1 h0]
        constructor <;> nlinarith [hx.1, hx.2]
      · have hl0 : l < 0 := by by_contra h0; nlinarith [not_lt.1 h0]
        constructor <;> nlinarith [hx.1, hx.2]
    · rintro ⟨y, hy, hw⟩
      have hy' : l * ((y - m) / l) + m = y := by rw [mul_div_cancel₀ _ hl]; ring
      refine ⟨(y - m) / l, ?_, by rw [hQ, hy']; exact hw⟩
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hl0 : 0 < l := by by_contra h0; nlinarith [not_lt.1 h0]
        rw [← hy'] at hy
        constructor
        · by_contra h0; nlinarith [hy.1, not_lt.1 h0]
        · by_contra h0; nlinarith [hy.2, not_lt.1 h0]
      · have hl0 : l < 0 := by by_contra h0; nlinarith [not_lt.1 h0]
        rw [← hy'] at hy
        constructor
        · by_contra h0; nlinarith [hy.2, not_lt.1 h0]
        · by_contra h0; nlinarith [hy.1, not_lt.1 h0]
  have hR : adsLineRest c Q a₁ a₂ = adsLineRest c Q' b₁ b₂ := by
    rw [adsLineRest, adsLineRest, hW]
    congr 2
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hQ, hQ]
    · rw [hQ, hQ, adsLineCut, adsLineCut, union_comm]
  obtain ⟨θ, a, b, h, a', a'', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hC.wedge
  have key : ∃ x' x'', ((x' = a₁ ∧ x'' = a₂) ∨ (x' = a₂ ∧ x'' = a₁)) ∧ a' = l * x' + m ∧ a'' = l * x'' + m := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a₁, a₂, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨a₂, a₁, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨a₂, a₁, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨a₁, a₂, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨x', x'', hx, rfl, rfl⟩ := key
  exact ⟨hC.pt_mem, hC.isOpenEmbedding, hC.covers, hC.subset_range, hC.line, θ, a, b, h, x', x'', h1, h2, h3, hx,
    hW ▸ h5, by rw [hQ]; exact h6, by rw [hQ]; exact h7, hR ▸ h8, fun u => by
      rw [hU, show l * (x'' - x') = l * x'' + m - (l * x' + m) by ring]; exact h9 u⟩

/-- **The two links exist for every datum of every light-like geodesic**, and all `a₁ < a₂`. -/
theorem IsAdsPhotonData.exists_isPhotonLineLink (h : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂)
    (hℓ : ℓ = c ∨ ℓ = adsConjGeod c) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
      C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ := by
  obtain ⟨Q', U', h', hex⟩ := h.geod.exists_links
  obtain ⟨l, m, hl, hQ, hU⟩ := h.exists_affine h'
  have key : ∃ b₁ b₂, b₁ < b₂ ∧
      ((b₁ = l * a₁ + m ∧ b₂ = l * a₂ + m) ∨ (b₁ = l * a₂ + m ∧ b₂ = l * a₁ + m)) := by
    rcases lt_or_gt_of_ne hl with h0 | h0
    · exact ⟨_, _, by nlinarith, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, by nlinarith, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨b₁, b₂, hb12, hb⟩ := key
  obtain ⟨⟨L, i, C, Φ, hC⟩, L', i', C', Φ', hC'⟩ := hex b₁ b₂ hb12
  rcases hℓ with rfl | rfl
  · exact ⟨L, i, C, Φ, hC.of_affine hl hQ hU hb h12 hb12⟩
  · exact ⟨L', i', C', Φ', hC'.of_affine hl hQ hU hb h12 hb12⟩

/-- **The data `Δ` of the two lines exist**, for every datum of every light-like geodesic and all `a₁ < a₂`. -/
theorem IsAdsPhotonData.exists_isPhotonLine (h : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂)
    (hℓ : ℓ = c ∨ ℓ = adsConjGeod c) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2),
      Δ.IsPhotonLine c Q U a₁ a₂ ℓ Φ := by
  obtain ⟨L, i, C, Φ, hC⟩ := h.exists_isPhotonLineLink h12 hℓ
  obtain ⟨Δ, hΔ⟩ := hC.exists_isPhotonLine h h12 hℓ
  exact ⟨L, i, C, Δ, Φ, hΔ⟩

end Compare

/-! ## 4. The cone charts of `𝒩` along `c` and along `c₊` -/

section Lines

/-- The classes in `𝒩` of the points of a line `ℓ`: `pastLine` for `ℓ = c`, `futureLine` for `ℓ = c₊`, by definition. -/
def photonLineIn (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2)
    (a₁ a₂ : ℝ) (ℓ : Set (AdSCover 2)) : Set (Space c Q U a₁ a₂) := mk c Q U a₁ a₂ '' {p | (p : AdSCover 2) ∈ ℓ}

/-- The neighbourhood of a line of `𝒩` covered by the chart `Φ`: the classes of the points of `closure D` in the image of
`Φ`. -/
abbrev photonNhd (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2)
    (a₁ a₂ : ℝ) (Φ : 𝕄 → AdSCover 2) : Set (Space c Q U a₁ a₂) := glueNhd _ _ _ Φ

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
  {c ℓ : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} {a₁ a₂ : ℝ}
  {Φ : 𝕄 → AdSCover 2}

theorem photonLineIn_past : photonLineIn c Q U a₁ a₂ c = pastLine c Q U a₁ a₂ := rfl

theorem photonLineIn_future : photonLineIn c Q U a₁ a₂ (adsConjGeod c) = futureLine c Q U a₁ a₂ := rfl

namespace GammaLinkCircle.DevData.IsPhotonLine

variable (h : Δ.IsPhotonLine c Q U a₁ a₂ ℓ Φ) (hd : IsAdsPhotonData c Q U) (h12 : a₁ < a₂)

include h in
theorem line_subset : ℓ ⊆ c ∪ adsConjGeod c := by
  rcases h.line with e | e <;> rw [e]
  exacts [subset_union_left, subset_union_right]

/-- **The cone chart of `𝒩` along the line `ℓ`**, `ℓ = c` or `ℓ = c₊`: a homeomorphism of `e(𝔢(L))` onto the open
neighbourhood `GX.photonNhd` of the line. -/
def lineHomeo : Susp (BiSusp L) ≃ₜ photonNhd c Q U a₁ a₂ Φ := h.glue.lineHomeo (isSlopeGlue hd h12)

include h hd h12 in
/-- The neighbourhood is open, contains the whole line, and does not meet the other line. -/
theorem nhd_spec : IsOpen (photonNhd c Q U a₁ a₂ Φ) ∧ photonLineIn c Q U a₁ a₂ ℓ ⊆ photonNhd c Q U a₁ a₂ Φ ∧
    ∀ ℓ', ℓ' = c ∨ ℓ' = adsConjGeod c → ℓ' ≠ ℓ → Disjoint (photonLineIn c Q U a₁ a₂ ℓ') (photonNhd c Q U a₁ a₂ Φ) := by
  have hG := isSlopeGlue hd h12
  refine ⟨h.glue.isOpen_nhd hG, ?_, fun ℓ' hℓ' hne => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, h.link.subset_range hp, rfl⟩
  · have hdis : Disjoint ℓ' ℓ := by
      have h1 := hd.geod.exists_param.2
      rcases hℓ' with rfl | rfl <;> rcases h.line with e | e
      · exact absurd e.symm hne
      · rw [e]; exact h1
      · rw [e]; exact h1.symm
      · exact absurd e.symm hne
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hz
    obtain ⟨u, hu⟩ := (h.glue.cls_mem_nhd_iff hG p).1 hz
    have h2 : Φ u ∈ c ∪ adsConjGeod c := by
      rw [hu]; rcases hℓ' with rfl | rfl <;> [exact Or.inl hp; exact Or.inr hp]
    exact Set.disjoint_left.1 hdis hp (hu ▸ (h.link.line u).2 ((h.glue.axis u).1 h2))

/-- **The formula**, for `s` in the period `[0, 1]`. -/
theorem lineHomeo_suspPt {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1) :
    (h.lineHomeo hd h12 (Δ.suspPt q) : Space c Q U a₁ a₂) =
      AdSPhotonSpace.mk c Q U a₁ a₂ ⟨Φ (Δ.suspDev q), h.glue.mem_F (isSlopeGlue hd h12) hq⟩ :=
  h.glue.lineHomeo_suspPt (isSlopeGlue hd h12) hq

/-- **The singular line goes to the line, point by point.** -/
theorem lineHomeo_singLine (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    (h.lineHomeo hd h12 (singLine L b) : Space c Q U a₁ a₂) =
      AdSPhotonSpace.mk c Q U a₁ a₂ ⟨Φ (b • (C.pt : 𝕄)), h.glue.axis_mem_F (isSlopeGlue hd h12) b⟩ :=
  h.glue.lineHomeo_singLine (isSlopeGlue hd h12) b

/-- **Only the singular line goes to the two lines, and it goes into the line `ℓ`.** -/
theorem lineHomeo_mem_line_iff (x : Susp (BiSusp L)) :
    haveI : Nonempty L := C.nonempty
    ((h.lineHomeo hd h12 x : Space c Q U a₁ a₂) ∈ photonLineIn c Q U a₁ a₂ ℓ ↔ x ∈ range (singLine L)) ∧
    ((h.lineHomeo hd h12 x : Space c Q U a₁ a₂) ∈ pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂ ↔
      x ∈ range (singLine L)) := by
  haveI : Nonempty L := C.nonempty
  have h1 := h.glue.lineHomeo_mem_iff (isSlopeGlue hd h12) x
  have h2 : (h.lineHomeo hd h12 x : Space c Q U a₁ a₂) ∈ pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂ ↔
      x ∈ range (singLine L) := by
    rw [← h1, pastLine, futureLine, ← image_union]; exact Iff.rfl
  refine ⟨⟨fun ⟨p, hp, e⟩ => h1.1 ⟨p, h.line_subset hp, e⟩, ?_⟩, h2⟩
  rintro ⟨b, rfl⟩
  rw [h.lineHomeo_singLine hd h12]
  exact ⟨_, (h.link.line _).2 ((tpMk_eq_zero_iff C.pt).2 ⟨b, rfl⟩), rfl⟩

/-- **The singular line goes onto the whole line `ℓ`.** -/
theorem lineHomeo_image_singLine :
    haveI : Nonempty L := C.nonempty
    (fun x => (h.lineHomeo hd h12 x : Space c Q U a₁ a₂)) '' range (singLine L) = photonLineIn c Q U a₁ a₂ ℓ := by
  haveI : Nonempty L := C.nonempty
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.lineHomeo_mem_line_iff hd h12 x).1.2 hx
  · intro hz
    refine ⟨(h.lineHomeo hd h12).symm ⟨z, (h.nhd_spec hd h12).2.1 hz⟩, ?_, by simp⟩
    rw [← (h.lineHomeo_mem_line_iff hd h12 _).1]
    simpa using hz

end GammaLinkCircle.DevData.IsPhotonLine

/-- **BBS § 3.7, l.1425–1428: the cone charts of `𝒩` along its two lines**, for the data `(c, Q, U)` of any light-like geodesic
`c` of `ũAdS₃`, all `a₁ < a₂`, and `ℓ = c` or `ℓ = c₊`. There are a circle `L` at a light-like point `p = C.pt`, a chart `Φ` of
`ũAdS₃` over `k ∘ Ξ`, `k ∈ G₋₁`, and an open embedding `H : e(𝔢(L)) → 𝒩` such that

* the image of `H` contains the whole line `ℓ` and no point of the other line;
* for `s` in the period `[0, 1]`, `H [[E s, t], r]` is the class of `Φ (r (cos t p + sin t w(s)))`;
* the point of abscissa `b` of the singular line goes to the class of `Φ (b p)`; the singular line goes onto the whole line
  `ℓ`, and only it goes to `c ∪ c₊`;
* `L` is the link of the wedge of `W`, removed and glued by `U_{a₂ − a₁}` (`GX.GammaLinkCircle.IsPhotonLineLink`); its type is
  `.lightlike true false 2`, so its degree is `2`; it is `IsPositiveGlue` and not `IsPositive`. -/
theorem adsPhoton_lineChart {c ℓ : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)}
    {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} (hd : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂)
    (hℓ : ℓ = c ∨ ℓ = adsConjGeod c) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (Φ : 𝕄 → AdSCover 2) (H : Susp (BiSusp L) → Space c Q U a₁ a₂),
      Δ.IsPhotonLine c Q U a₁ a₂ ℓ Φ ∧
      (IsOpenEmbedding H ∧ range H = photonNhd c Q U a₁ a₂ Φ ∧ photonLineIn c Q U a₁ a₂ ℓ ⊆ range H ∧
        ∀ ℓ', ℓ' = c ∨ ℓ' = adsConjGeod c → ℓ' ≠ ℓ → Disjoint (photonLineIn c Q U a₁ a₂ ℓ') (range H)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : Icc (0 : ℝ) π) (r : ℝ≥0), ∃ z : closure (adsLineRest c Q a₁ a₂),
        (z : AdSCover 2) = Φ ((r : ℝ) • arcVec C.pt (Δ.vlift s) t) ∧
          H (Susp.mk (BiSusp.mk (Δ.E s) t, r)) = mk c Q U a₁ a₂ z) ∧
      ((∀ b : ℝ, ∃ z : closure (adsLineRest c Q a₁ a₂), (z : AdSCover 2) = Φ (b • (C.pt : 𝕄)) ∧
          H (singLine L b) = mk c Q U a₁ a₂ z) ∧
        H '' range (singLine L) = photonLineIn c Q U a₁ a₂ ℓ ∧
        ∀ x, H x ∈ pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂ ↔ x ∈ range (singLine L)) ∧
      C.HasType (.lightlike true false 2) ∧ C.linkType.degree = 2 ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive := by
  obtain ⟨L, i, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  obtain ⟨ho, h1, h2⟩ := h.nhd_spec hd h12
  have hr : range (fun x => (h.lineHomeo hd h12 x : Space c Q U a₁ a₂)) = photonNhd c Q U a₁ a₂ Φ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact (h.lineHomeo hd h12 x).2
    · intro hz; exact ⟨(h.lineHomeo hd h12).symm ⟨z, hz⟩, by simp⟩
  obtain ⟨s1, s2, -, ⟨s3, -⟩, ⟨s4, -⟩, -⟩ := h.link.signs hd h12
  exact ⟨L, i, C.nonempty, C, Δ, Φ, fun x => h.lineHomeo hd h12 x, h,
    ⟨ho.isOpenEmbedding_subtypeVal.comp (h.lineHomeo hd h12).isOpenEmbedding, hr, by rw [hr]; exact h1,
      by rw [hr]; exact h2⟩,
    fun s hs t r => ⟨_, rfl, h.lineHomeo_suspPt hd h12 (q := ((s, t), r)) hs⟩,
    ⟨fun b => ⟨⟨Φ (b • (C.pt : 𝕄)), h.glue.axis_mem_F (isSlopeGlue hd h12) b⟩, rfl, h.lineHomeo_singLine hd h12 b⟩, h.lineHomeo_image_singLine hd h12,
      fun x => (h.lineHomeo_mem_line_iff hd h12 x).2⟩, s1, s2, s3, s4⟩

/-- **At the geodesic of record** the chart `Φ` can be taken to be `GX.adsConeLift η`, `η = 1` for `c̃` and `η = −1` for `c̃₊`, and
the circle at `p = [(1; 1, 0)]`. -/
theorem exists_isPhotonLine_record {η : ℝ} (hη : η = 1 ∨ η = -1) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.pt = adsPhotonRay ∧
      Δ.IsPhotonLine adsPhotonGeod adsPhotonPlane adsPhotonU a₁ a₂ (adsPhotonEdge η) (adsConeLift η) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent adsPhotonRay
  obtain ⟨L, i, cs, hcs, hL, a, b, -, h⟩ := exists_isPhotonLineLink_record hη h12 hθ
  obtain ⟨Δ, hΔ⟩ := h.exists_isPhotonLine isAdsPhotonData_record h12 (by
    rcases hη with rfl | rfl
    · exact Or.inl adsPhotonEdge_one
    · exact Or.inr adsPhotonEdge_neg_one)
  exact ⟨L, i, _, Δ, rfl, hΔ⟩

/-- **Instance** (`c̃`, `a₁ = 0`, `a₂ = 1`, both lines: `η = 1` for `c̃`, `η = −1` for `c̃₊`). There are data `Δ` for the line of
`η`, whose link is positive in the convention of record and not in the literal one. The point of abscissa `2` of the
singular line goes to the class of `c̃(2)`, resp. `c̃(2)⁺`; a point off the singular line goes to the class of the point `w` of `P₀`
over `(3η/5; 4/5; 0, 0)`, which is also the class of the other point `U₁ w` of `P₁`; and another goes to the class of a point
`v` of `D`, outside `I⁺(c̃) ∩ I⁻(c̃₊)`. -/
theorem adsPhoton_lineChart_instance {η : ℝ} (hη : η = 1 ∨ η = -1) :
    let F := closure (adsLineRest adsPhotonGeod adsPhotonPlane 0 1)
    let m := mk adsPhotonGeod adsPhotonPlane adsPhotonU 0 1
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (h : Δ.IsPhotonLine adsPhotonGeod adsPhotonPlane adsPhotonU 0 1 (adsPhotonEdge η) (adsConeLift η)),
      (C.pt = adsPhotonRay ∧ C.HasType (.lightlike true false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
      (∃ p : F, (p : AdSCover 2) = (if η = 1 then adsPhotonPt 2 else adsNegLift (adsPhotonPt 2)) ∧
        h.lineHomeo isAdsPhotonData_record one_pos (singLine L 2) = m p) ∧
      (∃ x ∉ range (singLine L), ∃ w w' : F, adsCoverMap (w : AdSCover 2) = (3 * η / 5, mink3 (4 / 5) 0 0) ∧
        (w : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) ∧ (w' : AdSCover 2) = adsPhotonU 1 w ∧
        (w' : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) ∧ w ≠ w' ∧
        h.lineHomeo isAdsPhotonData_record one_pos x = m w ∧ h.lineHomeo isAdsPhotonData_record one_pos x = m w') ∧
      ∃ x ∉ range (singLine L), ∃ v : F, (v : AdSCover 2) ∈ adsLineRest adsPhotonGeod adsPhotonPlane 0 1 ∧
        (v : AdSCover 2) ∉ adsBetween adsPhotonGeod ∧ h.lineHomeo isAdsPhotonData_record one_pos x = m v := by
  intro F m
  have hd := isAdsPhotonData_record
  have hG := isSlopeGlue hd one_pos
  obtain ⟨L, i, C, Δ, hp, h⟩ := exists_isPhotonLine_record hη one_pos
  haveI := C.nonempty
  obtain ⟨s1, -, -, ⟨s3, -⟩, ⟨s4, -⟩, -⟩ := h.link.signs hd one_pos
  obtain ⟨e0, h0, -, -, h4, -⟩ := adsPhoton_lines_instance hη
  have hv := tpMk_adsSlopeVec_ne hη 0
  have hv' : tpMk adsPhotonRay (-adsSlopeVec η 0) ≠ 0 := by
    show (ℝ ∙ (adsPhotonRay : 𝕄)).mkQ _ ≠ 0
    rw [map_neg]; exact neg_ne_zero.2 hv
  refine ⟨L, i, inferInstance, C, Δ, h, ⟨hp, s1, s3, s4⟩, ⟨⟨adsConeLift η ((2 : ℝ) • (C.pt : 𝕄)), h.glue.axis_mem_F hG 2⟩, ?_,
    h.lineHomeo_singLine hd one_pos 2⟩, ?_, ?_⟩
  · show adsConeLift η ((2 : ℝ) • (C.pt : 𝕄)) = _
    rw [hp, adsConeLift_smul_ray hη]
  · have hwF := hG.isLeafGlue.subset h0
    obtain ⟨x, hx, hx'⟩ := h.glue.exists_lineHomeo_eq hG hwF
    have e1 : adsPhotonU (1 - 0) = adsPhotonU 1 := by rw [sub_zero]
    have hw' : adsPhotonU 1 (adsConeLift η (adsSlopeVec η 0)) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) := by
      have := hd.image_leaf 1 0
      rw [zero_add] at this
      exact this ▸ mem_image_of_mem _ h0
    have hw'F : adsPhotonU 1 (adsConeLift η (adsSlopeVec η 0)) ∈ F := e1 ▸ hG.isLeafGlue.image _ h0
    refine ⟨x, fun h1 => hv (hp ▸ hx'.1 h1), ⟨_, hwF⟩, ⟨_, hw'F⟩, e0, h0, rfl, hw', fun e => ?_, hx, hx.trans ?_⟩
    · refine Set.disjoint_left.1 (hd.disjoint_leaf 0 1 zero_ne_one) h0 ?_
      have e' : adsConeLift η (adsSlopeVec η 0) = adsPhotonU 1 (adsConeLift η (adsSlopeVec η 0)) := congrArg Subtype.val e
      rw [e']; exact hw'
    · exact (hG.isLeafGlue.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨h0, by rw [e1]⟩))
  · obtain ⟨x, hx, hx'⟩ := h.glue.exists_lineHomeo_eq hG (subset_closure h4)
    refine ⟨x, fun h1 => hv' (hp ▸ hx'.1 h1), ⟨_, subset_closure h4⟩, h4, fun h1 => ?_, hx⟩
    have h2 := (adsConeLift_mem_between_iff hη _).1 h1
    have h3 : adsVecN (-adsSlopeVec η 0) = -η := by simp [adsVecN, adsSlopeVec]
    rw [h3] at h2
    linarith [adsBTZ_sign_mul_self hη]

end Lines

end GX
