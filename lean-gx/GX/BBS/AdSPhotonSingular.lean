import GX.BBS.AdSPhotonChart
import GX.BBS.VertexGermRigidityAll

/-!
# The space `𝒩` of the light-like lines is a singular AdS spacetime (BBS § 3.7): its two singular lines are `c` and `c₊`, light-like of degree 2, no point is an interaction, and no point of the lines is regular in fact

Target `T-bbs-ads-photon-space`, part (3) (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own; DEC-214,
DEC-232, DEC-250 (b), DEC-253 (b), DEC-254). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1425–1429. No label is marked.
0 `sorry`, standard axioms only.

> Glue the boundaries $P_1$ and $P_2$ of the component $D$ of $\uAdS_3 \setminus (P_1 \cup P_2)$ containing the future of
> $c$ by an isometry of $\uAdS_3$ fixing every point in $c$ (and in $c_+$): the resulting space is a singular
> AdS-spacetime, containing two singular lines, abusely denoted by $c$, $c_+$. As in the case of tachyons, we can see that
> these singular lines have degree $2$, but they are light-like instead of space-like. The line $c$ is called
> \textit{positive,} and $c_+$ is \textit{negative.} (l.1425–1429)

## Main declarations

Everything is for the data `(c, Q, U)` of any light-like geodesic `c` of `ũAdS₃` (`GX.IsAdsPhotonData`) and all `a₁ < a₂`;
`𝒩 = GX.AdSPhotonSpace.Space c Q U a₁ a₂`.

* **The structure** `GX.adsPhotonSpaceStructure`: the glued regular structure `GX.AdSPhotonSpace.regStr` of `𝒩 ∖ (c ∪ c₊)`, carried by the
  inclusion. Its singular set is exactly `c ∪ c₊` (`GX.adsPhotonSpaceStructure_sing`).
* **In one theorem**: **`GX.adsPhotonSpace_singular`**. `𝒩` is a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), in the centred and in
  the literal form too, so a 3-manifold also at the lines; `c` and `c₊` are singular lines, every singular line lies in one of
  them, no point is an interaction. **Every** link of a point of the lines, in any local model, has type `.lightlike b false 2`,
  degree `2`, is `IsPositiveGlue`, is not `IsPositive` and is not regular (**`GX.signs_adsPhotonLine`**; the class of DEC-254 is
  `GX.hasLineClass_adsPhotonLine`).
* **The cone charts of `GX.BBS.AdSPhotonChart` are isomorphisms** from the whole of `e(𝔢(L))`:
  **`GX.GammaLinkCircle.DevData.IsPhotonLine.isIso_lineChart`**.
* **No point of the lines is regular in fact**: **`GX.adsPhotonLine_no_regular_extension`**. `GX.SingularChartStructure.IsRegularInFact A x`
  says that a neighbourhood of `x` has a map to `X_κ` that reads as an element of `G_κ` in the charts of `A` off its singular set. It
  is read on the link: **`GX.SingularChartStructure.IsSingLinePointVia.no_regular_extension`**, for any `κ`, any singular κ-structure and any
  point with a link of holonomy `≠ 1`.
* **Hence that the points of the lines are singular is no choice**: a structure on `𝒩` in which the regular part embeds by the inclusion
  (**`GX.adsPhotonSpaceStructure_unique`**), or for which `w ↦ [w]` on `D` and the gluing map on one strip around `P_{a₁}` are embeddings
  (**`GX.adsPhotonSpaceStructure_unique_of_glue`**), has singular set `c ∪ c₊` and is this one, up to the identity.
* **Instance**: `GX.adsPhotonSpace_singular_instance` (`c̃`, `a₁ = 0`, `a₂ = 1`): a point on each line, one of `P₀ ∼ P₁`, one of `D`.
* **General**: the structure, its uniqueness and `isIso_lineChart` for `GX.AdSPhotonSpace.IsSlopeGlue` in `ũAdS₃`.

## The signs

`false` in `.lightlike b false 2` is the sign in the literal convention (`g x ≤ x`, `g` the factor of the holonomy of the developing
map); in the convention of record (DEC-232, `IsPositiveGlue`: the gluing map, `g⁻¹`) the same circles are positive. `b` is the
time orientation of the direction from which the line is read. The author means the convention of record (OQ-179, DEC-388): both
lines are positive, and « negative », l.1429, is to be corrected (OQ-187).

## Hypothesis checklist: l.1425–1429, sentence by sentence

| BBS | here |
|---|---|
| « Glue the boundaries `P₁` and `P₂` of the component `D` … containing the future of `c` » | ⚠ readings of `GX.BBS.AdSPhotonData`, `GX.BBS.AdSPhotonSpace`: the quotient of `closure D`; `c₊` is the geodesic of the first conjugate points of `c` (the paper has a limit, l.1420; that it is this geodesic is argued); `D` is the component that contains `I⁻(c)` and `I⁺(c₊)`, none contains `I⁺(c)` |
| « by an isometry of `ũAdS₃` fixing every point in `c` (and in `c₊`) » | ⚠ reading of `GX.BBS.AdSPhotonData`: a lift of an element of `G₋₁`; it is then `U_{a₂ − a₁}`, unique (`GX.IsAdsPhotonData.stab`, `GX.IsAdsPhotonData.existsUnique_glue`). An isometry that reverses the orientation identifies `P₁` with `P₂` in the same way (argued, SCOPE (b) of `GX.BBS.AdSPhotonLine`) |
| « the resulting space is a singular AdS-spacetime » (def. l.957–961) | ✓ `IsSingularAdSSpacetime`, and its literal form |
| « containing two singular lines » (def. l.969–975) | ✓ `IsSingularLine`; « two »: SCOPE (a) |
| « these singular lines have degree `2` » | ✓ every link |
| « light-like instead of space-like » | ✓ the type of every link |
| « `c` is called positive, and `c₊` is negative » | ✗ not as a pair: both lines have the same sign, in each convention; exactly one half of the sentence holds in each (`GX.adsPhoton_printed_pair`) |

## SCOPE (disclosed)

* **(a)** « Two singular lines »: every connected non-empty subset of a singular line is one (l.971–973), so « two » is read as: `c` and
  `c₊` are singular lines, disjoint and closed, and every singular line lies in one of them.
* **(b)** The structure is defined by its regular part; it is the one of record (DEC-370 (b)).
* **(c)** Not here: a time orientation or a causality on `𝒩`, its global causal properties, its homeomorphism type, second countability,
  the dependence of `𝒩` on `a₁`, `a₂`, `Q`, `U`. « 3-manifold » is `GX.IsTopologicalManifold` (Hausdorff, charts to `ℝ³`).
* **(d)** Two links of one point have the same type up to `b`; that they are isomorphic circles is not stated.
* **(e)** The other gluing, of `W` (l.1450–1453), is `GX.ExtremeWedge.extremeWedge_singular` (`GX.BBS.AdSExtremeSingular`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `isPreconnected_iff_subset_of_disjoint_closed`,
`IsClopen.eq_univ`. The proof of `no_regular_extension` follows that of `GX.GammaLinkCircle.DevData.vertex_reading`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSPhotonSpace

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A singular-line point whose link has a non-trivial holonomy is not regular in fact -/

section Extension

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **`x` is regular in fact for the structure `A`**, whether `A` declares it singular or not: on a neighbourhood `V` of `x`
there is a map `φ` to `X_κ` which reads, near every regular point of `V` and in every chart of `A`, as an element of `G_κ`. (Any
chart around `x` compatible with those of `A` gives such a `φ`; nothing is asked of `φ` on the singular set, not even
that it be continuous there.)

It is weaker than « a chart around `x` is compatible with `A` » (`IsRemovable`, in `GX.Singular.Compare`), since `φ` need not
be injective. On a singular line it says that the holonomy is `1`, and `IsRemovable` that the link is the link of a regular
point (`isRegularInFact_iff`, `isRemovable_iff`, in `GX.BBS.SingularCompare`): on the line of angle `4π` every point is regular
in fact, and is singular for the maximal atlas. So « not regular in fact » is the strong statement: such a marked point is
singular for the maximal atlas (`GX.IsSingularKSpacetime.subset_sing`). -/
def SingularChartStructure.IsRegularInFact (A : SingularKStructure κ M) (x : M) : Prop :=
  ∃ V ∈ 𝓝 x, ∃ φ : M → kModel κ 2, ∀ y ∈ V, y ∉ A.sing → ∀ e ∈ A.atlas, y ∈ e.source →
    ∃ g : kGroup κ 2, ∀ᶠ z in 𝓝 y, φ z = g • e z

/-- A regular point is regular in fact. -/
theorem SingularChartStructure.isRegularInFact_of_notMem {A : SingularKStructure κ M} {x : M} (hx : x ∉ A.sing) :
    A.IsRegularInFact x := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  exact ⟨e.source, e.open_source.mem_nhds hxe, e, fun y hy _ e' he' hye' =>
    eventually_smul_eq_of_mem_gxGroupoid (A.compatible e' he' e he) hye' hy⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **Read on the link**: a point that has a link whose holonomy is not `1` is not regular in fact. Near the singular line the
map `φ` would be one `g ∈ G_κ` followed by the development, on the connected covering of the regular part; one turn around the
line does not change `φ` and changes the development by the holonomy. -/
theorem SingularChartStructure.IsSingLinePointVia.no_regular_extension {A : SingularKStructure κ M} {x₀ : M}
    (h : A.IsSingLinePointVia x₀ Δ) (hhol : Δ.hol ≠ 1) : ¬ A.IsRegularInFact x₀ := by
  rintro ⟨V, hV, φ, hφ⟩
  obtain ⟨χ, hx₀, hO, hχ⟩ := h
  have hψ := hχ.symm
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
  -- 1. the region `ℝ × ]0, π[ × ]0, δ[`
  obtain ⟨ε, hε, hεU⟩ := Susp.exists_ball_subset_of_isOpen (χ.symm.isOpen_inter_preimage hV'o) hO
    ⟨χ.map_source hx₀, by rw [mem_preimage, χ.left_inv hx₀]; exact hxV'⟩
  set δ : ℝ := (ε : ℝ)
  have hδ : 0 < δ := NNReal.coe_pos.2 hε
  set R := vRegion δ with hR_def
  have hR : R = (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Ioo 0 Real.pi ∩
      (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Ioo 0 δ := by
    ext x; simp [R, vRegion, and_assoc]
  have hconv : Convex ℝ R := by
    rw [hR]; exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  set xb : ℝ × ℝ × ℝ := (0, Real.pi / 2, δ / 2)
  have hxb : xb ∈ R := by
    show 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧ 0 < δ / 2 ∧ δ / 2 < δ
    exact ⟨by positivity, by linarith [Real.pi_pos], by positivity, by linarith⟩
  have hRo : IsOpen R := by
    rw [hR]
    exact (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _)).inter
      (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _))
  haveI : PreconnectedSpace R := Subtype.preconnectedSpace hconv.isPreconnected
  have hsrc : ∀ x ∈ R, Δ.kPt x ∈ χ.target ∧ χ.symm (Δ.kPt x) ∈ V' := fun x hx => hεU (by
    show (Δ.kPt x).r < ε
    rw [Δ.r_kPt]
    exact (Real.toNNReal_lt_iff_lt_coe hx.2.2.1.le).2 hx.2.2.2)
  have hreg : ∀ x ∈ R, Δ.kPt x ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun x hx =>
    Δ.kPt_notMem_sing κ hx.1 hx.2.1 hx.2.2.1
  set N : R → Susp (BiSusp L) := fun x => Δ.kPt x
  have hNc : Continuous N := Δ.continuous_kPt.comp continuous_subtype_val
  -- 2. the local readings
  have hdevA : ∀ x₁ : R, ∃ e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas, ∃ B : GammaP C.pt,
      N x₁ ∈ e.source ∧ ∀ᶠ x in 𝓝 x₁, N x ∈ e.source ∧
        (e (N x) : KAmb 2) = kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) := by
    intro x₁
    obtain ⟨e, he, hxe⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart (hreg x₁ x₁.2)
    obtain ⟨B, hB⟩ := GammaLinkCircle.DevData.eventually_kChart_lift (Δ := Δ) he
      (ŝ := fun x : R => (x : ℝ × ℝ × ℝ).1)
      (τ := fun x : R => projIcc 0 Real.pi Real.pi_pos.le (x : ℝ × ℝ × ℝ).2.1)
      (ρ := fun x : R => (x : ℝ × ℝ × ℝ).2.2.toNNReal) (x₀ := x₁)
      (continuous_fst.comp continuous_subtype_val) hxe
    refine ⟨e, he, B, hxe, (show ∀ᶠ x in 𝓝 x₁, N x ∈ e.source from
      hNc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)).and ?_⟩
    filter_upwards [hB] with x hx
    have hx' := x.2
    rw [← Δ.kStraight_kPt_eq κ hx'.1.le hx'.2.1.le hx'.2.2.1.le]
    exact hx
  set Z : R → kModel κ 2 := fun x => φ (χ.symm (N x))
  have hloc : ∀ x₁ : R, ∃ g : kGroup κ 2, ∀ᶠ x in 𝓝 x₁,
      (Z x : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) := by
    intro x₁
    obtain ⟨e, he, B, hxe, hB⟩ := hdevA x₁
    obtain ⟨h1, h2⟩ := hsrc x₁ x₁.2
    have h3 : χ.symm (N x₁) ∉ A.sing := fun h4 => hreg x₁ x₁.2 ((hψ.1 _ h1).1 h4)
    obtain ⟨e', he', hxe'⟩ := A.exists_chart h3
    obtain ⟨g₀, hg₀⟩ := hψ.2 (N x₁) h1 (hreg x₁ x₁.2) e he hxe e' he' hxe'
    obtain ⟨g, hg⟩ := hφ _ (hV'V h2) h3 e' he' hxe'
    have h5 : ContinuousAt (fun x => χ.symm (N x)) x₁ := ContinuousAt.comp (f := N) (g := χ.symm) (χ.symm.continuousAt h1) hNc.continuousAt
    refine ⟨g * g₀ * kLinGroup κ 2 (B : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hB, hNc.continuousAt.eventually hg₀, h5.eventually hg] with x k1 k2 k3
    have k4 : (Z x : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g₀ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (e (N x) : KAmb 2)) := by
      show ((φ (χ.symm (N x)) : kModel κ 2) : KAmb 2) = _
      rw [k3, k2]; rfl
    rw [k4, k1.2]; rfl
  -- 3. uniqueness of a reading
  have huniq : ∀ (x₁ : R) (g₁ g₂ : kGroup κ 2), (∀ᶠ x : R in 𝓝 x₁,
      (g₁ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) = (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x)) →
      g₁ = g₂ := by
    intro x₁ g₁ g₂ hg
    obtain ⟨e, he, B, hxe, hB⟩ := hdevA x₁
    obtain ⟨O, hO, hOo, hx₁O⟩ := mem_nhds_iff.1 (hg.and hB)
    have hO'o : IsOpen (((↑) : R → ℝ × ℝ × ℝ) '' O) := hRo.isOpenMap_subtype_val _ hOo
    set W := Δ.kPt '' (((↑) : R → ℝ × ℝ × ℝ) '' O)
    have hWo : IsOpen W := Δ.isOpen_image_kPt hO'o (by
      rintro _ ⟨x, -, rfl⟩; exact ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩)
    have hWs : W ⊆ e.source := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hO hx).2.1
    have hVo : IsOpen (e '' W) := e.isOpen_image_of_subset_source hWo hWs
    set B' := kLinGroup κ 2 ((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2)
    have key : ∀ q ∈ e '' W, (g₁ * B') • q = (g₂ * B') • q := by
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨h1, -, h2⟩ := hO hx
      apply Subtype.ext
      show (g₁ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (e (N x) : KAmb 2)) =
        (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (e (N x) : KAmb 2))
      rw [h2, GammaLinkCircle.DevData.kLin_gammaP_inv_apply]; exact h1
    have hq : e (N x₁) ∈ e '' W := ⟨N x₁, ⟨_, ⟨x₁, hx₁O, rfl⟩, rfl⟩, rfl⟩
    have hqE : -1 < (e (N x₁) : KAmb 2).1 := by
      rw [hB.self_of_nhds.2, kLin_apply]; exact (Δ.kDev_mem_kE κ x₁).2
    exact mul_right_cancel (kGroup_eq_of_eqOn hVo hq hqE key)
  -- 4. one reading on the connected region
  obtain ⟨g, hg⟩ := hloc ⟨xb, hxb⟩
  have hglob : ∀ x : R, (Z x : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) := by
    set U : Set R := {x | ∀ᶠ y in 𝓝 x, (Z y : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ y)}
    have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
    have hUc : IsClosed U := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨gx, hgx⟩ := hloc x
      filter_upwards [eventually_eventually_nhds.2 hgx] with y hy hyU
      apply hx
      have hyU' : ∀ᶠ z in 𝓝 y, (Z z : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ z) := hyU
      have : gx = g := huniq y gx g (by filter_upwards [hy, hyU'] with z h1 h2; rw [← h1, ← h2])
      show ∀ᶠ y in 𝓝 x, _
      rw [← this]; exact hgx
    have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨⟨xb, hxb⟩, hg⟩
    intro x
    have hx : x ∈ U := hU ▸ trivial
    exact hx.self_of_nhds
  -- 5. one turn
  have hequiv : g * kLinGroup κ 2 ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = g := by
    refine huniq ⟨xb, hxb⟩ _ _ (Eventually.of_forall fun x => ?_)
    show (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (Δ.kDev κ x)) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x)
    rw [← Δ.kDev_add_one, ← hglob x]
    refine (hglob ⟨((x : ℝ × ℝ × ℝ).1 + 1, (x : ℝ × ℝ × ℝ).2), x.2⟩).symm.trans ?_
    show ((φ (χ.symm (Δ.kPt _)) : kModel κ 2) : KAmb 2) = (φ (χ.symm (Δ.kPt _)) : kModel κ 2)
    rw [Δ.kPt_add_one]
  refine hhol (gammaP_eq_one_of_kLin fun q => ?_)
  have h1 := mul_eq_left.1 hequiv
  exact congrArg (fun k : kGroup κ 2 => (k : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) h1

end Extension

/-! ## 2. The structure on a glued space with singular set the fixed set, and its cone charts -/

section Generic

variable {D E : Opens (AdSCover 2)} {F P Λ : Set (AdSCover 2)} {f : AdSCover 2 → ℝ}
  {σ : AdSCover 2 ≃ₜ AdSCover 2} {a s : ℝ} {g : kGroup (-1) 2}

namespace AdSPhotonSpace.IsSlopeGlue

variable (h : IsSlopeGlue D E Λ F P f σ a s) (hσ : IsAdsLift g σ)

include h in
theorem nonempty_reg : Nonempty h.reg := ⟨h.inD h.nonempty_D.some⟩

/-- **The structure on `F/(p ∼ σ p)`**: the regular structure of the complement of the fixed set, carried by the inclusion. -/
def spaceStructure : SingularKStructure (-1) (LeafQuot F P σ) :=
  (h.regStructure hσ).carry (h.reg.openPartialHomeomorphSubtypeCoe h.nonempty_reg)

/-- **Its singular set is exactly the image of the fixed set.** -/
theorem spaceStructure_sing : (h.spaceStructure hσ).sing = cls F P σ '' {p | (p : AdSCover 2) ∈ Λ} := by
  rw [spaceStructure, SingularChartStructure.carry_sing, h.regStructure_sing, compl_empty, inter_univ, compl_eq_comm]
  simp only [Opens.openPartialHomeomorphSubtypeCoe_source, Opens.openPartialHomeomorphSubtypeCoe_coe, image_univ]
  exact Subtype.range_coe.symm

/-- The regular part embeds in it. -/
theorem isIsoEmbedding_coe : (h.regStructure hσ).IsIsoEmbedding (h.spaceStructure hσ) Subtype.val :=
  ⟨_, Opens.openPartialHomeomorphSubtypeCoe_source _ _, rfl, SingularChartStructure.isIso_carry _ _⟩

/-- **The class map on `D`, and the map of `E` across the glued face, are embeddings of structures in the whole space.** -/
theorem isIsoEmbedding_pieces :
    (adsCoverStructure.restrictOpens D).IsIsoEmbedding (h.spaceStructure hσ) (Subtype.val ∘ h.inD) ∧
      (adsCoverStructure.restrictOpens E).IsIsoEmbedding (h.spaceStructure hσ) (Subtype.val ∘ h.inE) :=
  ⟨(h.isIsoEmbedding_regStructure hσ).1.comp (h.isIsoEmbedding_coe hσ),
    (h.isIsoEmbedding_regStructure hσ).2.comp (h.isIsoEmbedding_coe hσ)⟩

/-- **The singular set and the structure are determined by the two pieces**, when no point of the fixed set is regular in
fact: every structure `S` on the space for which the class map on `D` and the map of an open `V`, `P ⊆ V ⊆ E`, are embeddings
of structures has singular set the image of the fixed set, and is isomorphic to `spaceStructure` by the identity. -/
theorem spaceStructure_unique (hreg : ∀ x ∈ cls F P σ '' {p | (p : AdSCover 2) ∈ Λ}, ¬ (h.spaceStructure hσ).IsRegularInFact x)
    {S : SingularKStructure (-1) (LeafQuot F P σ)} {V : Opens (AdSCover 2)} (hV : V ≤ E) (hPV : P ⊆ V)
    (h₁ : (adsCoverStructure.restrictOpens D).IsIsoEmbedding S (Subtype.val ∘ h.inD))
    (h₂ : (adsCoverStructure.restrictOpens V).IsIsoEmbedding S (Subtype.val ∘ h.inE ∘ opensIncl hV)) :
    S.sing = cls F P σ '' {p | (p : AdSCover 2) ∈ Λ} ∧ (h.spaceStructure hσ).IsIso S (OpenPartialHomeomorph.refl _) := by
  haveI : Nonempty V := ⟨⟨_, hPV h.nonempty.some_mem⟩⟩
  obtain ⟨e₁, e₂⟩ := h.isIsoEmbedding_pieces hσ
  have e₂' : (adsCoverStructure.restrictOpens V).IsIsoEmbedding (h.spaceStructure hσ)
      (Subtype.val ∘ h.inE ∘ opensIncl hV) := (adsCoverStructure.isIsoEmbedding_opensIncl hV).comp e₂
  -- near every point off the fixed set the identity is an isomorphism
  have hloc : ∀ x ∉ (h.spaceStructure hσ).sing, ∃ ψ : OpenPartialHomeomorph (LeafQuot F P σ) (LeafQuot F P σ),
      x ∈ ψ.source ∧ (∀ᶠ y in 𝓝 x, y = ψ y) ∧ (h.spaceStructure hσ).IsIso S ψ := by
    intro x hx
    rw [h.spaceStructure_sing hσ] at hx
    have hcov : (∃ w, (Subtype.val ∘ h.inD) w = x) ∨ ∃ w, (Subtype.val ∘ h.inE ∘ opensIncl hV) w = x := by
      rcases h.cover ⟨x, hx⟩ with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact Or.inl ⟨w, congrArg Subtype.val hw⟩
      · by_cases hf : f w = a
        · exact Or.inr ⟨⟨w, hPV ((h.mem_P _).2 ⟨w.2, hf⟩)⟩, congrArg Subtype.val hw⟩
        · have hl : (w : AdSCover 2) ∈ h.lap := (lt_or_gt_of_ne hf).imp (fun h1 => ⟨w.2, h1⟩) fun h1 => ⟨w.2, h1⟩
          exact Or.inl ⟨h.lapMap ⟨w, hl⟩, congrArg Subtype.val ((h.inD_lapMap ⟨w, hl⟩).trans hw)⟩
    rcases hcov with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨χ, k1, k2, k3⟩ := h₁
      exact e₁.exists_isIso_eventually_eq (f := id) (k1 ▸ mem_univ w) k3 fun w' => by rw [k2]; rfl
    · obtain ⟨χ, k1, k2, k3⟩ := h₂
      exact e₂'.exists_isIso_eventually_eq (f := id) (k1 ▸ mem_univ w) k3 fun w' => by rw [k2]; rfl
  have hs : S.sing = cls F P σ '' {p | (p : AdSCover 2) ∈ Λ} := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · by_contra hx'
      obtain ⟨ψ, k1, k2, k3⟩ := hloc x (by rwa [h.spaceStructure_sing hσ])
      have k4 := k2.self_of_nhds
      rw [← h.spaceStructure_sing hσ] at hx'
      exact hx' ((k3.1 x k1).1 (k4 ▸ hx))
    · by_contra hx'
      obtain ⟨e, he, hxe⟩ := S.exists_chart hx'
      refine hreg x hx ⟨e.source, e.open_source.mem_nhds hxe, e, fun y hy hys e' he' hye' => ?_⟩
      obtain ⟨ψ, k1, k2, k3⟩ := hloc y hys
      have k4 := k2.self_of_nhds
      obtain ⟨k, hk⟩ := k3.2 y k1 hys e' he' hye' e he (k4 ▸ hy)
      exact ⟨k, (k2.and hk).mono fun z hz => by rw [← hz.2, ← hz.1]⟩
  refine ⟨hs, SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => hloc x hx⟩
  rw [hs, h.spaceStructure_sing hσ]; rfl

end AdSPhotonSpace.IsSlopeGlue

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {Φ : 𝕄 → AdSCover 2}

namespace GammaLinkCircle.DevData.IsGlueLine

variable (H : Δ.IsGlueLine F P Λ σ Φ) (hG : IsSlopeGlue D E Λ F P f σ a s) (hσ : IsAdsLift g σ)

include H hG in
/-- The holonomy of the line is not `1`: `σ` moves the points of the face. -/
theorem hol_ne_one : Δ.hol ≠ 1 := by
  intro h1
  have h2 : Φ (Δ.vlift 0) ∈ P := (H.face _).2 ⟨Δ.tpMk_vlift_ne 0, Δ.dirOf_vlift 0⟩
  refine hG.isLeafGlue.disj _ h2 ?_
  rw [H.glue, h1]; exact h2

/-- **The line chart as an open partial homeomorphism** `e(𝔢(L)) ⇀ F/(p ∼ σ p)`, everywhere defined. -/
def lineChart : OpenPartialHomeomorph (Susp (BiSusp L)) (LeafQuot F P σ) :=
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (Susp (BiSusp L)) := ⟨singLine L 0⟩
  ((H.isOpen_nhd hG).isOpenEmbedding_subtypeVal.comp (H.lineHomeo hG).isOpenEmbedding).toOpenPartialHomeomorph _

theorem lineChart_apply (z : Susp (BiSusp L)) : H.lineChart hG z = (H.lineHomeo hG z : LeafQuot F P σ) := rfl

theorem lineChart_source : (H.lineChart hG).source = univ := rfl

theorem lineChart_target : (H.lineChart hG).target = glueNhd F P σ Φ := by
  rw [← (H.lineChart hG).image_source_eq_target, lineChart_source, image_univ]
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact (H.lineHomeo hG x).2
  · intro hz
    exact ⟨(H.lineHomeo hG).symm ⟨z, hz⟩, by rw [lineChart_apply]; simp⟩

/-- **The reading in the charts of the space**: near every regular parameter `q₀`, `s₀ ∈ [0, 1[`, a chart of the space reads
`[[E s, t], r]` as `k' π(Φ (r (cos t p + sin t w(s))))` for one `k' ∈ G₋₁`. -/
theorem lineChart_reads {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq₀ : q₀.1.1 ∈ Ico (0 : ℝ) 1)
    (hr₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) {e : OpenPartialHomeomorph (LeafQuot F P σ) (kModel (-1) 2)}
    (he : e ∈ (hG.spaceStructure hσ).atlas) (hqe : H.lineChart hG (Δ.suspPt q₀) ∈ e.source) :
    ∃ k' : kGroup (-1) 2, ∀ᶠ q in 𝓝 q₀, e (H.lineChart hG (Δ.suspPt q)) = k' • adsCover (Φ (Δ.suspDev q)) := by
  have hc : Continuous fun q => Φ (Δ.suspDev q) := H.isOpenEmbedding.continuous.comp Δ.continuous_suspDev
  -- the piece
  obtain ⟨U, k, hk, hUk⟩ : ∃ (U : Opens (AdSCover 2)) (k : U → LeafQuot F P σ),
      (adsCoverStructure.restrictOpens U).IsIsoEmbedding (hG.spaceStructure hσ) k ∧
      ∀ᶠ q in 𝓝 q₀, ∃ hU : Φ (Δ.suspDev q) ∈ U, H.lineChart hG (Δ.suspPt q) = k ⟨_, hU⟩ := by
    obtain ⟨e₁, e₂⟩ := hG.isIsoEmbedding_pieces hσ
    rcases hq₀.1.eq_or_lt with h0 | h0
    · exact ⟨E, _, e₂, H.lineHomeo_reads_inE hG h0.symm hr₀⟩
    · refine ⟨D, _, e₁, ?_⟩
      have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
      have hrc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 :=
        (NNReal.continuous_coe.comp continuous_snd).mul
          (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst.snd))
      filter_upwards [hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨h0, hq₀.2⟩),
        hrc.continuousAt.eventually (lt_mem_nhds hr₀)] with q h1 h2
      exact H.lineHomeo_reads_inD hG h1 h2
  obtain ⟨hU₀, hk₀⟩ := hUk.self_of_nhds
  have hns : (⟨_, hU₀⟩ : U) ∉ (adsCoverStructure.restrictOpens U).sing := by
    simp [SingularChartStructure.restrictOpens_sing, adsCoverStructure_sing]
  obtain ⟨b, hb, hwb⟩ := (adsCoverStructure.restrictOpens U).exists_chart hns
  obtain ⟨g₂, hg₂⟩ := adsCover_restrictOpens_chart hb hwb
  rw [hk₀] at hqe
  obtain ⟨g₁, hg₁⟩ := hk.exists_smul_eq hns hb hwb he hqe
  refine ⟨g₁ * g₂, ?_⟩
  have h1 := hg₁.and hg₂
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  filter_upwards [hUk, hc.continuousAt.eventually h1] with q ⟨hU, h2⟩ h3
  obtain ⟨h4, h5⟩ := h3 ⟨_, hU⟩ rfl
  rw [h2, h4, h5, mul_smul]

/-- **The line chart is an isomorphism of singular AdS structures** from the whole of `e(𝔢(L))` onto the neighbourhood
`GX.glueNhd F P σ Φ` of the line. -/
theorem isIso_lineChart : (Δ.liftedSusp.kSuspStructure (-1)).IsIso (hG.spaceStructure hσ) (H.lineChart hG) := by
  haveI : Nonempty L := C.nonempty
  have hs : ∀ z, H.lineChart hG z ∈ (hG.spaceStructure hσ).sing ↔ z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    fun z => by rw [hG.spaceStructure_sing hσ, Δ.kSuspStructure_sing_eq]; exact H.lineHomeo_mem_iff hG z
  refine ⟨fun z _ => hs z, ?_⟩
  rintro z - hz e he hze e' he' hze'
  obtain ⟨q₀, hq₀, rfl⟩ := Δ.exists_suspPt_Ico z
  have hr₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2 := by
    refine lt_of_le_of_ne (suspDev_nonneg q₀) fun h0 => hz ?_
    rw [← hs, hG.spaceStructure_sing hσ, lineChart_apply, H.lineHomeo_suspPt hG (Ico_subset_Icc_self hq₀)]
    refine ⟨_, (H.axis _).2 ?_, rfl⟩
    rw [Δ.suspDev_of_eq_zero h0.symm]
    exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩
  have hr : 0 < q₀.2 := by
    rcases eq_or_ne q₀.2 0 with h0 | h0
    · rw [h0] at hr₀; simp at hr₀
    · exact pos_iff_ne_zero.2 h0
  have hsin : 0 < Real.sin q₀.1.2 := (mul_pos_iff_of_pos_left (NNReal.coe_pos.2 hr)).1 hr₀
  have ht : 0 < (q₀.1.2 : ℝ) := lt_of_le_of_ne q₀.1.2.2.1 fun h0 => by rw [← h0, Real.sin_zero] at hsin; exact lt_irrefl _ hsin
  have ht' : (q₀.1.2 : ℝ) < π := lt_of_le_of_ne q₀.1.2.2.2 fun h0 => by rw [h0, Real.sin_pi] at hsin; exact lt_irrefl _ hsin
  obtain ⟨k', hk'⟩ := H.lineChart_reads hG hσ hq₀ hr₀ he' hze'
  obtain ⟨B, hB⟩ := eventually_kChart_lift (Δ := Δ) he (X := (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (ŝ := fun q => q.1.1)
    (τ := fun q => q.1.2) (ρ := fun q => q.2) (x₀ := q₀) continuous_fst.fst hze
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
  rw [hk₀, h2', kLin_gammaP_inv_apply]

end GammaLinkCircle.DevData.IsGlueLine

end Generic

/-! ## 3. The singular AdS structure of `𝒩` -/

section Photon

/-- The class of a light-like type of degree `k`: the two time orientations, one sign. -/
theorem antiClass_lightlike (b t : Bool) (k : ℤ) :
    (LinkType.lightlike b t k).antiClass = {.lightlike true t k, .lightlike false t k} := by
  cases b <;> simp [LinkType.antiClass, LinkType.antipode, pair_comm]

/-- A light-like circle that is negative in the literal convention is not positive in it. -/
theorem GammaLinkCircle.IsLightlikeNegative.compl_isPositive {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : C.IsLightlikeNegative) : ¬ C.IsLightlikePositive ∧ ¬ C.IsPositive := by
  have h0 := h
  obtain ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hpar, hfg, -⟩ := h
  have hnp : ¬ C.IsLightlikePositive := fun hpos =>
    (GammaLinkCircle.IsLiftedDev.lightlike_dichotomy hθ hD hp hk hfix hpar hfg).2 ⟨hpos, h0⟩
  exact ⟨hnp, fun hP => hnp (hP.isLightlikePositive hp hθ hD hk hfix hpar hfg)⟩

variable {c ℓ : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} {a₁ a₂ : ℝ}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {Φ : 𝕄 → AdSCover 2}
  (hd : IsAdsPhotonData c Q U) (h12 : a₁ < a₂)

/-- **The singular AdS structure of `𝒩`**: the regular structure `GX.AdSPhotonSpace.regStr` of the complement of the two lines,
carried by the inclusion; the points of `c` and `c₊` have no chart. -/
def adsPhotonSpaceStructure : SingularKStructure (-1) (Space c Q U a₁ a₂) :=
  (isSlopeGlue hd h12).spaceStructure (AdSPhotonSpace.exists_isAdsLift hd (a₂ - a₁)).choose_spec

/-- **Its singular set is exactly `c ∪ c₊`.** -/
theorem adsPhotonSpaceStructure_sing :
    (adsPhotonSpaceStructure hd h12).sing = pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂ := by
  rw [adsPhotonSpaceStructure, IsSlopeGlue.spaceStructure_sing, pastLine, futureLine, ← image_union]; rfl

/-- **`𝒩 ∖ (c ∪ c₊)`, with the regular structure `GX.AdSPhotonSpace.regStr`, embeds in it by the inclusion.** -/
theorem isIsoEmbedding_adsPhotonSpace_coe :
    (regStr hd h12).IsIsoEmbedding (adsPhotonSpaceStructure hd h12) Subtype.val :=
  (isSlopeGlue hd h12).isIsoEmbedding_coe _

theorem mem_adsPhotonSpaceStructure_sing_iff (x : Space c Q U a₁ a₂) :
    x ∈ (adsPhotonSpaceStructure hd h12).sing ↔
      ∃ ℓ, (ℓ = c ∨ ℓ = adsConjGeod c) ∧ x ∈ photonLineIn c Q U a₁ a₂ ℓ := by
  rw [adsPhotonSpaceStructure_sing]
  constructor
  · rintro (h | h)
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  · rintro ⟨ℓ, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h

namespace GammaLinkCircle.DevData.IsPhotonLine

variable (h : Δ.IsPhotonLine c Q U a₁ a₂ ℓ Φ)

/-- The cone chart `GX.GammaLinkCircle.DevData.IsPhotonLine.lineHomeo` as an open partial homeomorphism `e(𝔢(L)) ⇀ 𝒩`,
everywhere defined, with image `GX.photonNhd`. -/
def lineChart : OpenPartialHomeomorph (Susp (BiSusp L)) (Space c Q U a₁ a₂) := h.glue.lineChart (isSlopeGlue hd h12)

theorem lineChart_apply (z : Susp (BiSusp L)) :
    h.lineChart hd h12 z = (h.lineHomeo hd h12 z : Space c Q U a₁ a₂) := rfl

theorem lineChart_spec : (h.lineChart hd h12).source = univ ∧ (h.lineChart hd h12).target = photonNhd c Q U a₁ a₂ Φ :=
  ⟨rfl, h.glue.lineChart_target _⟩

/-- **The cone chart along a line is an isomorphism of singular AdS structures** from the whole of `e(𝔢(L))` onto an open
neighbourhood of the whole line. -/
theorem isIso_lineChart : (Δ.liftedSusp.kSuspStructure (-1)).IsIso (adsPhotonSpaceStructure hd h12) (h.lineChart hd h12) :=
  h.glue.isIso_lineChart _ _

/-- **Every point of the line is a singular-line point with link `𝔢(L)`.** -/
theorem isSingLinePointVia (h : Δ.IsPhotonLine c Q U a₁ a₂ ℓ Φ) {x : Space c Q U a₁ a₂} (hx : x ∈ photonLineIn c Q U a₁ a₂ ℓ) :
    (adsPhotonSpaceStructure hd h12).IsSingLinePointVia x Δ := by
  refine (h.isIso_lineChart hd h12).symm.isSingLinePointVia ?_
    ((mem_adsPhotonSpaceStructure_sing_iff hd h12 x).2 ⟨ℓ, h.line, hx⟩)
  rw [OpenPartialHomeomorph.symm_source, (h.lineChart_spec hd h12).2]
  exact (h.nhd_spec hd h12).2.1 hx

end GammaLinkCircle.DevData.IsPhotonLine

include hd h12 in
/-- **`𝒩` is a topological 3-manifold**, at the points of the two lines too. -/
theorem isTopologicalManifold_adsPhotonSpace : IsTopologicalManifold 3 (Space c Q U a₁ a₂) := by
  have hG := isSlopeGlue hd h12
  refine ⟨hG.isLeafGlue.t2Space, fun x => ?_⟩
  by_cases hx : x ∈ (adsPhotonSpaceStructure hd h12).sing
  · obtain ⟨ℓ, hℓ, hx⟩ := (mem_adsPhotonSpaceStructure_sing_iff hd h12 x).1 hx
    obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
    refine ⟨(h.lineChart hd h12).symm.trans (suspHomeoR3 (BiSusp.homeomorphSph2
      (Classical.choice C.isCircle))).toOpenPartialHomeomorph, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, (h.lineChart_spec hd h12).2]
    exact ⟨(h.nhd_spec hd h12).2.1 hx, trivial⟩
  · rw [adsPhotonSpaceStructure_sing, ← mem_compl_iff, ← coe_regPart hd h12] at hx
    obtain ⟨e₁, e₂⟩ := hG.isIsoEmbedding_pieces (AdSPhotonSpace.exists_isAdsLift hd (a₂ - a₁)).choose_spec
    rcases hG.cover ⟨x, hx⟩ with ⟨w, hw⟩ | ⟨w, hw⟩
    · obtain ⟨e, he⟩ := exists_chart_of_isIsoEmbedding e₁ w
      exact ⟨e, by rwa [Function.comp_apply, hw] at he⟩
    · obtain ⟨e, he⟩ := exists_chart_of_isIsoEmbedding e₂ w
      exact ⟨e, by rwa [Function.comp_apply, hw] at he⟩

/-- **`𝒩` is a singular AdS spacetime, in the printed words of l.959–960**: every point of `c ∪ c₊` has a neighbourhood
isomorphic to the whole of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeLiteral_adsPhotonSpace :
    IsSingularKSpacetimeLiteral (-1) (Space c Q U a₁ a₂) (adsPhotonSpaceStructure hd h12) := by
  refine ⟨isTopologicalManifold_adsPhotonSpace hd h12, fun x hx => ?_⟩
  obtain ⟨ℓ, hℓ, hx⟩ := (mem_adsPhotonSpaceStructure_sing_iff hd h12 x).1 hx
  obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  refine ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, (h.lineChart hd h12).symm, ?_, rfl,
    (h.isIso_lineChart hd h12).symm⟩
  rw [OpenPartialHomeomorph.symm_source, (h.lineChart_spec hd h12).2]
  exact (h.nhd_spec hd h12).2.1 hx

/-- The centred form: every singular point goes to the vertex of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeCentred_adsPhotonSpace :
    IsSingularKSpacetimeCentred (-1) (Space c Q U a₁ a₂) (adsPhotonSpaceStructure hd h12) := by
  refine ⟨isTopologicalManifold_adsPhotonSpace hd h12, fun x hx => ?_⟩
  obtain ⟨ℓ, hℓ, hx⟩ := (mem_adsPhotonSpaceStructure_sing_iff hd h12 x).1 hx
  obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  obtain ⟨φ, h1, h2, h3⟩ := h.isSingLinePointVia hd h12 hx
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩

theorem isSingLinePoint_adsPhotonSpace {x : Space c Q U a₁ a₂} (hx : x ∈ (adsPhotonSpaceStructure hd h12).sing) :
    (adsPhotonSpaceStructure hd h12).IsSingLinePoint x := by
  obtain ⟨ℓ, hℓ, hx'⟩ := (mem_adsPhotonSpaceStructure_sing_iff hd h12 x).1 hx
  obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  exact ⟨hx, L, inferInstance, C, Δ, h.isSingLinePointVia hd h12 hx'⟩

/-- **`𝒩` has no interaction.** -/
theorem adsPhotonSpace_no_interaction (x : Space c Q U a₁ a₂) :
    ¬ (adsPhotonSpaceStructure hd h12).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  exact fun ⟨hx, h⟩ => h (isSingLinePoint_adsPhotonSpace hd h12 hx)

/-- **`c` and `c₊` are singular lines of `𝒩`.** -/
theorem isSingularLine_adsPhotonLine (hℓ : ℓ = c ∨ ℓ = adsConjGeod c) :
    (adsPhotonSpaceStructure hd h12).IsSingularLine (photonLineIn c Q U a₁ a₂ ℓ) := by
  have hs : photonLineIn c Q U a₁ a₂ ℓ ⊆ (adsPhotonSpaceStructure hd h12).sing := fun x hx =>
    (mem_adsPhotonSpaceStructure_sing_iff hd h12 x).2 ⟨ℓ, hℓ, hx⟩
  refine ⟨?_, hs, fun x hx => isSingLinePoint_adsPhotonSpace hd h12 (hs hx)⟩
  obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  haveI : Nonempty L := C.nonempty
  rw [← h.lineHomeo_image_singLine hd h12]
  exact (isConnected_range (continuous_singLine L)).image _
    (continuous_subtype_val.comp (h.lineHomeo hd h12).continuous).continuousOn

include hd h12 in
theorem isClosed_adsPhotonLines : IsClosed (pastLine c Q U a₁ a₂) ∧ IsClosed (futureLine c Q U a₁ a₂) ∧
    Disjoint (pastLine c Q U a₁ a₂) (futureLine c Q U a₁ a₂) := by
  obtain ⟨γ, h₁, h₂, -, -, -, -, k1, k2, k3, k4, k5⟩ := lines_printed hd h12
  exact ⟨k2 ▸ k1.isClosed_range, k4 ▸ k3.isClosed_range, k5⟩

/-- **They are the only two maximal ones**: every singular line of `𝒩` lies in `c` or in `c₊`. -/
theorem isSingularLine_subset_adsPhotonSpace {l : Set (Space c Q U a₁ a₂)}
    (hl : (adsPhotonSpaceStructure hd h12).IsSingularLine l) :
    l ⊆ pastLine c Q U a₁ a₂ ∨ l ⊆ futureLine c Q U a₁ a₂ := by
  have hs := hl.2.1
  rw [adsPhotonSpaceStructure_sing] at hs
  obtain ⟨h1, h2, h3⟩ := isClosed_adsPhotonLines hd h12
  exact isPreconnected_iff_subset_of_disjoint_closed.1 hl.1.isPreconnected _ _ h1 h2 hs
    (by rw [h3.inter_eq, inter_empty])

/-- **The class of the points of the lines** (DEC-254): that of the light-like circles of degree `2` and flag `false`. -/
theorem hasLineClass_adsPhotonLine {x : Space c Q U a₁ a₂} (hx : x ∈ pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂) :
    (adsPhotonSpaceStructure hd h12).HasLineClass x {.lightlike true false 2, .lightlike false false 2} := by
  rw [← adsPhotonSpaceStructure_sing hd h12, mem_adsPhotonSpaceStructure_sing_iff] at hx
  obtain ⟨ℓ, hℓ, hx⟩ := hx
  obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  refine ⟨L, inferInstance, C, Δ, h.isSingLinePointVia hd h12 hx, ?_⟩
  rw [GammaLinkCircle.hasType_iff.1 (h.link.signs hd h12).1, antiClass_lightlike]

/-- **The type, the degree and the signs of every link**: at a point of `c` or of `c₊`, whatever the circle `L` and the local
model used, `L` has type `.lightlike b false 2`, `b` the time orientation of the direction from which the line is read; its
degree is `2`; it is positive in the convention of record (`GX.GammaLinkCircle.IsPositiveGlue`, DEC-232), not positive in the
literal one (`GX.GammaLinkCircle.IsPositive`), and not regular. -/
theorem signs_adsPhotonLine {x : Space c Q U a₁ a₂} (hx : x ∈ pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂)
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    (h : (adsPhotonSpaceStructure hd h12).IsSingLinePointVia x Δ) :
    (∃ b, C.HasType (.lightlike b false 2)) ∧ C.linkType.degree = 2 ∧
      (C.IsPositiveGlue ∧ C.IsLightlikePositiveGlue ∧ ¬ C.IsLightlikeNegativeGlue) ∧
      (¬ C.IsPositive ∧ ¬ C.IsLightlikePositive ∧ C.IsLightlikeNegative) ∧ ¬ C.IsRegular := by
  have h1 := (hasLineClass_adsPhotonLine hd h12 hx).unique ⟨L, inferInstance, C, Δ, h, rfl⟩
  have h2 : C.linkType ∈ ({.lightlike true false 2, .lightlike false false 2} : Set LinkType) := by
    rw [h1]; exact C.linkType.mem_antiClass_self
  obtain ⟨b, hb⟩ : ∃ b, C.HasType (.lightlike b false 2) := by
    rcases h2 with h2 | h2
    · exact ⟨true, GammaLinkCircle.hasType_iff.2 h2⟩
    · exact ⟨false, GammaLinkCircle.hasType_iff.2 h2⟩
  have hneg := hb.isLightlikeNegative
  obtain ⟨hnp, hnP⟩ := hneg.compl_isPositive
  exact ⟨⟨b, hb⟩, by rw [GammaLinkCircle.hasType_iff.1 hb]; rfl,
    ⟨hneg.isPositiveGlue, GammaLinkCircle.isLightlikePositiveGlue_iff.2 hneg,
      fun h' => hnp (GammaLinkCircle.isLightlikeNegativeGlue_iff.1 h')⟩, ⟨hnP, hnp, hneg⟩, fun hr => hnP hr.isPositive⟩

/-- **No point of `c` or `c₊` is regular in fact**: on no neighbourhood of it is there a map to `AdS₃` that reads as an element
of `G₋₁` in the charts of `𝒩` off the lines. Read on the links: their holonomy is not `1`. -/
theorem adsPhotonLine_no_regular_extension {x : Space c Q U a₁ a₂}
    (hx : x ∈ pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂) :
    ¬ (adsPhotonSpaceStructure hd h12).IsRegularInFact x := by
  rw [← adsPhotonSpaceStructure_sing hd h12, mem_adsPhotonSpaceStructure_sing_iff] at hx
  obtain ⟨ℓ, hℓ, hx⟩ := hx
  obtain ⟨L, _, C, Δ, Φ, h⟩ := hd.exists_isPhotonLine h12 hℓ
  exact (h.isSingLinePointVia hd h12 hx).no_regular_extension (h.glue.hol_ne_one (isSlopeGlue hd h12))

/-- **The structure is determined by its regular part**: a structure `S` on `𝒩` in which `𝒩 ∖ (c ∪ c₊)`, with
`GX.AdSPhotonSpace.regStr`, embeds by the inclusion has singular set exactly `c ∪ c₊`, and is `adsPhotonSpaceStructure` up to the
identity. The hypothesis says that `S` has no singular point off the lines, `regStr` having none; that every point of the lines is singular
for `S` is not a hypothesis, and comes from `adsPhotonLine_no_regular_extension`. -/
theorem adsPhotonSpaceStructure_unique {S : SingularKStructure (-1) (Space c Q U a₁ a₂)}
    (hS : (regStr hd h12).IsIsoEmbedding S Subtype.val) :
    S.sing = pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂ ∧
      (adsPhotonSpaceStructure hd h12).IsIso S (OpenPartialHomeomorph.refl _) := by
  have hG := isSlopeGlue hd h12
  obtain ⟨e₁, e₂⟩ := hG.isIsoEmbedding_regStructure (AdSPhotonSpace.exists_isAdsLift hd (a₂ - a₁)).choose_spec
  haveI := hG.nonempty_E
  have := hG.spaceStructure_unique (AdSPhotonSpace.exists_isAdsLift hd (a₂ - a₁)).choose_spec (S := S) (V := betweenOpens hd)
    (fun x hx => adsPhotonLine_no_regular_extension hd h12 (by rw [pastLine, futureLine, ← image_union]; exact hx))
    le_rfl (fun w hw => hw.2) (e₁.comp hS) (((adsCoverStructure.isIsoEmbedding_opensIncl le_rfl).comp e₂).comp hS)
  rw [pastLine, futureLine, ← image_union]
  exact this

/-- **The structure is determined by the gluing**: for one `δ > 0`, a structure `S` on `𝒩` for which `w ↦ [w]` on `D`, and on the
strip `|a − a₁| < δ` around `P_{a₁}` the map `k`, `k w = [w]` for `w ∈ P_a`, `a ≤ a₁`, and `k w = [U_{a₂ − a₁} w]` for `w ∈ P_a`,
`a ≥ a₁`, are embeddings of structures, has singular set exactly `c ∪ c₊`, and is `adsPhotonSpaceStructure` up to the
identity. -/
theorem adsPhotonSpaceStructure_unique_of_glue {S : SingularKStructure (-1) (Space c Q U a₁ a₂)} {δ : ℝ} (hδ : 0 < δ)
    (h₁ : (adsCoverStructure.restrictOpens (restOpens hd h12)).IsIsoEmbedding S
      fun w => mk c Q U a₁ a₂ ⟨w, subset_closure w.2⟩)
    {k : strip hd (a₁ := a₁) hδ → Space c Q U a₁ a₂}
    (h₂ : (adsCoverStructure.restrictOpens (strip hd (a₁ := a₁) hδ)).IsIsoEmbedding S k)
    (hlo : ∀ w : strip hd (a₁ := a₁) hδ, ∀ a ≤ a₁, (w : AdSCover 2) ∈ adsLineLeaf c (Q a) →
      ∃ hw, k w = mk c Q U a₁ a₂ ⟨w, hw⟩)
    (hhi : ∀ w : strip hd (a₁ := a₁) hδ, ∀ a ≥ a₁, (w : AdSCover 2) ∈ adsLineLeaf c (Q a) →
      ∃ hw, k w = mk c Q U a₁ a₂ ⟨U (a₂ - a₁) w, hw⟩) :
    S.sing = pastLine c Q U a₁ a₂ ∪ futureLine c Q U a₁ a₂ ∧
      (adsPhotonSpaceStructure hd h12).IsIso S (OpenPartialHomeomorph.refl _) := by
  have hG := isSlopeGlue hd h12
  have hk : k = Subtype.val ∘ hG.inE ∘ opensIncl (strip_le hd hδ) := by
    funext w
    have hwE := strip_le hd hδ w.2
    have hw := (mem_leaf_iff hd _ _).2 ⟨hwE, rfl⟩
    rcases le_total (slope c Q w) a₁ with h | h
    · obtain ⟨hw', e⟩ := hlo w _ h hw
      rw [e]; exact (hG.coe_inE_of_le ⟨w, hwE⟩ h).symm
    · obtain ⟨hw', e⟩ := hhi w _ h hw
      rw [e]; exact (hG.coe_inE_of_ge ⟨w, hwE⟩ h).symm
  have := hG.spaceStructure_unique (AdSPhotonSpace.exists_isAdsLift hd (a₂ - a₁)).choose_spec (S := S)
    (fun x hx => adsPhotonLine_no_regular_extension hd h12 (by rw [pastLine, futureLine, ← image_union]; exact hx))
    (strip_le hd hδ) (fun w hw => (mem_wedge_iff hd _ _ w).2 ⟨hw.2, by
      rw [((mem_leaf_iff hd _ w).1 hw).2]; constructor <;> linarith⟩) h₁ (hk ▸ h₂)
  rw [pastLine, futureLine, ← image_union]
  exact this

/-- **BBS § 3.7, l.1425–1429: `𝒩` is a singular AdS spacetime with the two singular lines `c` and `c₊`**, for the data
`(c, Q, U)` of any light-like geodesic `c` of `ũAdS₃` and all `a₁ < a₂`. The structure `A = GX.adsPhotonSpaceStructure` satisfies:

* its singular set is `c ∪ c₊`, a disjoint union of two closed sets;
* `𝒩 ∖ (c ∪ c₊)` with the glued regular structure embeds in `(𝒩, A)`, and so does `D ⊂ ũAdS₃` by `w ↦ [w]`;
* `(𝒩, A)` is a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred form and in the literal one;
* `c` and `c₊` are singular lines, every singular line lies in one of them, and no point is an interaction;
* at every point of `c` and of `c₊`, every link, in any local model, has type `.lightlike b false 2`, so degree `2`, is positive
  in the convention of record and not in the literal one, and is not regular; such links exist;
* no point of `c` or `c₊` is regular in fact, and every structure on `𝒩` in which the regular part embeds is `A` up to the
  identity, with the same singular set. -/
theorem adsPhotonSpace_singular {c : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2}
    (hd : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    let A := adsPhotonSpaceStructure hd h12
    let p := pastLine c Q U a₁ a₂
    let q := futureLine c Q U a₁ a₂
    (A.sing = p ∪ q ∧ IsClosed p ∧ IsClosed q ∧ Disjoint p q) ∧
    ((regStr hd h12).IsIsoEmbedding A Subtype.val ∧
      (adsCoverStructure.restrictOpens (restOpens hd h12)).IsIsoEmbedding A
        fun w => mk c Q U a₁ a₂ ⟨w, subset_closure w.2⟩) ∧
    (IsSingularAdSSpacetime (Space c Q U a₁ a₂) A ∧ IsSingularKSpacetimeCentred (-1) (Space c Q U a₁ a₂) A ∧
      IsSingularKSpacetimeLiteral (-1) (Space c Q U a₁ a₂) A) ∧
    (A.IsSingularLine p ∧ A.IsSingularLine q ∧ ∀ l, A.IsSingularLine l → l ⊆ p ∨ l ⊆ q) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (∀ x ∈ p ∪ q, A.IsSingLinePoint x ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        (∃ b, C.HasType (.lightlike b false 2)) ∧ C.linkType.degree = 2 ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive ∧
          ¬ C.IsRegular) ∧
    (∀ x ∈ p ∪ q, ¬ A.IsRegularInFact x) ∧
    ∀ S : SingularKStructure (-1) (Space c Q U a₁ a₂), (regStr hd h12).IsIsoEmbedding S Subtype.val →
      S.sing = p ∪ q ∧ A.IsIso S (OpenPartialHomeomorph.refl _) := by
  intro A p q
  have hC := isSingularKSpacetimeCentred_adsPhotonSpace hd h12
  refine ⟨⟨adsPhotonSpaceStructure_sing hd h12, isClosed_adsPhotonLines hd h12⟩,
    ⟨isIsoEmbedding_adsPhotonSpace_coe hd h12, ((isSlopeGlue hd h12).isIsoEmbedding_pieces _).1⟩,
    ⟨hC.isSingularKSpacetime, hC, isSingularKSpacetimeLiteral_adsPhotonSpace hd h12⟩,
    ⟨isSingularLine_adsPhotonLine hd h12 (Or.inl rfl), isSingularLine_adsPhotonLine hd h12 (Or.inr rfl),
      fun l hl => isSingularLine_subset_adsPhotonSpace hd h12 hl⟩, adsPhotonSpace_no_interaction hd h12,
    fun x hx => ⟨isSingLinePoint_adsPhotonSpace hd h12 (adsPhotonSpaceStructure_sing hd h12 ▸ hx), fun L _ C Δ h => ?_⟩,
    fun x hx => adsPhotonLine_no_regular_extension hd h12 hx, fun S hS => adsPhotonSpaceStructure_unique hd h12 hS⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := signs_adsPhotonLine hd h12 hx h
  exact ⟨h1, h2, h3.1, h4.1, h5⟩

/-- **Instance** (`c̃` of record, `a₁ = 0`, `a₂ = 1`). `𝒩` with its structure `A` is a singular AdS spacetime. The classes of
`c̃(2)`, on `c̃`, and of `c̃(2)⁺`, on `c̃₊`, are distinct singular points, neither of them regular in fact, each with a link of degree
`2`, positive in the convention of record and not in the literal one. The point `u = (π/2, 0)` of `P₀` and its image
`v = U₁ u ≠ u`, on `P₁`, have one class, and it is a regular point, in the source of a chart; so is the class of the point
`(4, 0)` of `D`. -/
theorem adsPhotonSpace_singular_instance :
    let A := adsPhotonSpaceStructure isAdsPhotonData_record one_pos
    let F := closure (adsLineRest adsPhotonGeod adsPhotonPlane 0 1)
    let m := mk adsPhotonGeod adsPhotonPlane adsPhotonU 0 1
    IsSingularAdSSpacetime (Space adsPhotonGeod adsPhotonPlane adsPhotonU 0 1) A ∧
    (∃ x y : F, (x : AdSCover 2) = adsPhotonPt 2 ∧ (y : AdSCover 2) = adsNegLift (adsPhotonPt 2) ∧ m x ≠ m y ∧
      ∀ z, (z = m x ∨ z = m y) → z ∈ A.sing ∧ ¬ A.IsRegularInFact z ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          A.IsSingLinePointVia z Δ ∧ C.linkType.degree = 2 ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
    ∃ u v w : F, (u : AdSCover 2) = AdSCover.mk (π / 2) 0 ∧ (v : AdSCover 2) = adsPhotonU 1 u ∧ u ≠ v ∧ m u = m v ∧
      (u : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) ∧
      (v : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) ∧
      (w : AdSCover 2) = AdSCover.mk 4 0 ∧ (w : AdSCover 2) ∈ adsLineRest adsPhotonGeod adsPhotonPlane 0 1 ∧
      ∀ z, (z = m u ∨ z = m w) → z ∉ A.sing ∧ ∃ e ∈ A.atlas, z ∈ e.source := by
  intro A F m
  have hd := isAdsPhotonData_record
  obtain ⟨⟨hs, -⟩, -, ⟨hA, -, -⟩, -, -, hl, hn, -⟩ := adsPhotonSpace_singular hd one_pos
  obtain ⟨⟨x, y, ex, ey, hx, hy, hxy, -, -⟩, ⟨u, v, eu, ev, hu, hv, huv, huv', hur⟩, ⟨w, ew, hw, -, hwr, -⟩, -, -⟩ :=
    space_instance
  refine ⟨hA, ⟨x, y, ex, ey, hxy, ?_⟩, u, v, w, eu, ev, huv, huv', hu, hv, ew, hw, ?_⟩
  · intro z hz
    have hz' : z ∈ pastLine adsPhotonGeod adsPhotonPlane adsPhotonU 0 1 ∪
        futureLine adsPhotonGeod adsPhotonPlane adsPhotonU 0 1 := by
      rcases hz with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy
    obtain ⟨⟨h1, L, _, C, Δ, h2⟩, h3⟩ := hl z hz'
    obtain ⟨-, h4, h5, h6, -⟩ := h3 L _ C Δ h2
    exact ⟨h1, hn z hz', L, inferInstance, C, Δ, h2, h4, h5, h6⟩
  · intro z hz
    have hz' : z ∉ A.sing := by
      have h1 : z ∈ regPart hd one_pos := by rcases hz with rfl | rfl <;> assumption
      rw [← SetLike.mem_coe, coe_regPart] at h1
      rw [hs]; exact h1
    exact ⟨hz', A.exists_chart hz'⟩

end Photon

end GX
