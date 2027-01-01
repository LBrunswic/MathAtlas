import GX.BBS.HSPosposGlue
import GX.BBS.BiSuspQuotient
import GX.BBS.HSLinkRemarks

/-!
# The link at the photon `x` of the pospos surgery: `ℝ/⟨δ² g⟩` with `g` parabolic, of light-like type of degree `2` with an explicit flag for both signs, and a cut-open cone chart of `𝔢(L)` onto `HS² ∖ closure ℓ`

Research target `T-bbs-pospos-link` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N57 § 3),
piece (c1) of T-bbs-pospos-surgery: the link at `x` of the surgery of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171), read on the data of
`GX.BBS.HSPosposGlue` (DEC-296: « x and y are added by links in a later step »). No label is
marked: `bbsrem:pospos` (`colI_v1.tex:2160`) claims the surgered surface and its causality, not
this piece. 0 `sorry`, standard axioms only.

> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, and let $L$ be
> the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in the future to a
> point $y$ in the future boundary component. Cut along $L$, and glue back by a parabolic isometry
> fixing $x$ and $y$. The main argument in the proof above is that if this surgery is performed in
> the positive way, so that $x$ and $y$ become positive tachyons, then the resulting spacetime still
> admits two CCC, leaves of the foliation $\cF_{2}$. (l.2165–2169)

## Main declarations (namespace `GX.PosposLink`, all proved)

* **(1) The shape of the link** at a light-like `x` (`x ∈ ∂ℍ²_b`), `γ ∈ Γ_x ∖ {1}`, `θ` oriented,
  `g` the lift of `γ` with a fixed point, `(E, D)` a lifted developing pair of lifted holonomy
  `δ² g` (the circle `ℝ/⟨δ² g⟩`, `GX.PosposLink.exists_link`): **`GX.PosposLink.link_shape`** —
  `g` is parabolic, fixes every lift of each tangent direction (`GX.PosposLink.fixed_of_tangent`),
  and the circle has type `.lightlike b true 2` or `.lightlike b false 2`, not both; never a
  space-like type (`GX.PosposLink.hasType_spacelike_absurd`).
* **(2) The flag, for both signs.** `γ = nullBoost s` (`s ≠ 0`):
  **`GX.PosposLink.hasType_true_iff`** — on `∂ℍ²₊` the type is `.lightlike true true 2` iff `s > 0`,
  on `∂ℍ²₋` it is `.lightlike false true 2` iff `s < 0` (the flag depends on `b`); uniformly
  `GX.PosposLink.hasType_true_iff_mul` (`↔ 0 < s x₀`); every `γ ≠ 1` is such a `nullBoost`
  (`GX.PosposLink.exists_nullBoost_flag`). The criterion behind it: the sign of
  `vol3 x T (γ T)`, `T` the time unit (`GX.PosposLink.flag_of_vol3`,
  `GX.PosposLink.hasType_iff_vol3`, `GX.PosposLink.vol3_nullBoost`: `vol3 x T (N_s T) = s x₀`).
* **(3) The cut-open chart.** For `σ₀` tangent and `D s₀` a lift of it:
  **`GX.PosposLink.cut_open_chart`** — `D` maps `]s₀, s₀ + 1[` onto `]D s₀, D s₀ + 2[`, the chart
  `GX.PosposLink.cutChart` (`E s ↦ linkCover (D s)` there) lies in `C.maxAtlas` with source
  `L ∖ {E s₀}` and target `ℓ(x) ∖ {σ₀}`, and for every developing data `Δ` the cone chart
  `Δ.cone c` is a chart of `Δ.suspAtlas` with source `𝔢(L)` minus the closed meridian
  `GX.PosposLink.meridian (E s₀)` and target `HS² ∖ 𝔢(σ₀)`. The chart part holds for any circle
  and any `s₀` with `f (D s₀) = D s₀ + 2` (`GX.PosposLink.cone_cutChart`).
* **(4) The pospos data.** `x = −u₀` (`GX.PosposLink.xPt`, `u₀ = PosposGlue.baseU`);
  `P_λ = PosposGlue.parab λ` fixes the vector of `x` (`GX.PosposLink.parab_fix`), read in `Γ_x` as
  `GX.PosposLink.gammaPar λ = nullBoost (2λ)` (`GX.PosposLink.gammaPar_eq_nullBoost`); the cut
  direction `GX.PosposLink.cutDir u` (the direction of the leaf at `x`) is tangent and
  `𝔢(σ₀) = closure (leaf u)` for every `u ∈ ∂ℍ²₊` (`GX.PosposLink.suspSeg_cutDir`).
  **`GX.PosposLink.pospos_link`**: for `λ ≠ 0` the type at `x` is `.lightlike false true 2` iff
  `λ < 0` and `.lightlike false false 2` iff `λ > 0`; at the antipodal apex (`y = u₀`) it is
  `.lightlike true true 2` iff `λ < 0`, `.lightlike true false 2` iff `λ > 0` (the flag is kept);
  the cone chart over the cut-open chart is onto `HS² ∖ closure (leaf u₀)`.
* **Instance** (`GX.PosposLink.five_link_instance`): `λ = 5` and `λ = −5` give opposite flags at
  `x` and at `y`; for `λ = 5` the point `y₁ = [(1, 0, 1)] ∉ closure ℓ` (`GX.PosposLink.yOne_notMem`)
  lies in the target of the cone chart, with its preimage `[c⁻¹(dirOf x y₁), t]` off the meridian.

## Hypothesis checklist

| roadmap / N57 § 3 / l.2165–2169 | here |
|---|---|
| `x` light-like, `HS.region x = bdPiece b` | ✓ `hx`, `hb` |
| `γ ∈ Γ_x` (the vector stabiliser), `γ ≠ 1` | ✓ `hA` (for the flag: `γ = nullBoost s`, `s ≠ 0`, no loss: `exists_nullBoost_flag`) |
| `σ₀ ∈ tangentDirs x`, fixed by `γ` | ⚠ weakened: `σ₀` tangent only (`γ` fixes every tangent direction, `smul_eq_of_null`) |
| `θ` oriented | ✓ for the types; the fixed-lift and chart statements hold for every `θ` |
| `L = ℝ/⟨δ² g⟩` | ⚠ weakened: any circle with a lifted developing pair of lifted holonomy `δ² g` (the quotient is one, `exists_link`) |
| `D(s₀) = t₀` | ✓ `exists_cut` (`D` onto, `range_eq_univ`); the chart lemmas assume only `f (D s₀) = D s₀ + 2` |
| `Δ` any developing data | ✓ every `Δ` |
| (4) `u₀ = baseU`, `x = −u₀`, `γ = parab λ`, `λ ≠ 0` | ✓ (`suspSeg_cutDir` for every `u ∈ ∂ℍ²₊`) |
| « glue back by a parabolic isometry fixing `x` and `y` » (l.2167) | ✓ `P_λ` fixes the vectors `±u₀`, so it is in `Γ_x` |
| « positive way », « negative way » (l.2168–2169) | ⚠ not read: both signs are stated (SCOPE (b)) |

## SCOPE (disclosed)

* **(a) Not here.** Attaching the link to the surgered surface (DEC-296's `Space` glued with a
  neighbourhood of the meridian, T-bbs-pospos-complete); which side of the cut is glued by `P_λ`
  and hence whether the link's lifted holonomy is `δ² g` for the lift of `P_λ` or of `P_λ⁻¹` in
  `HSPosposGlue`'s convention (N57 § 4); the foliations and the return map.
* **(b) The sign.** The printed « positive way » (l.2168) is the flag `false`, the « negative way »
  (l.2169) the flag `true` (the author, OQ-179, DEC-388 (h)). In the library's convention `.lightlike b true` is « library-positive », i.e.
  negative in the convention of record (DEC-232; lean-gx kb 0303,
  `GX.GammaLinkCircle.HasType.spacelike_true_not_isPositiveGlue`).
* **(c) Terminology (imprecise, not refuted).** l.2168 says `x` and `y` « become positive
  tachyons »; the paper calls tachyons the space-like singularities of degree `2` (l.537, l.1370),
  while the link at the photon `x` is light-like of degree `2` and never space-like
  (`hasType_spacelike_absurd`). The reading taken: « tachyons » there means the light-like
  singularities of degree `2` (l.1407: « similar to that of space-like singularities of degree `2`
  (tachyons) »).
* **(d)** `x` and `y` carry the same flag (`HasType.antipode` keeps the sign), consistent with
  l.2168's one sign for both points.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsOpenEmbedding.of_continuous_injective_isOpenMap`, `IsOpenEmbedding.toOpenPartialHomeomorph`,
`intermediate_value_Ioo`, `Real.sin_eq_sqrt_one_sub_cos_sq`, `Real.cos_arccos`; builds on the strict
`GX.BBS.HSPosposGlue`, `GX.BBS.BiSuspQuotient` and `GX.BBS.HSLinkRemarks` (and through them
`GX.BBS.HSClassification`, `GX.BBS.HSAntipodal`, `GX.BBS.HSRemarkReadings`, `GX.BBS.HSDegree`,
`GX.BBS.HSSuspension`, `GX.BBS.PhotonCircles`, `GX.BBS.GammaPElements`); lean-causal only through
them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposLink

section Chart

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

theorem D_add_one (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    D (s₀ + 1) = D s₀ + 2 := by rw [h.2.2.2.2 s₀, hs₀]

theorem image_Ioo (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    D '' Ioo s₀ (s₀ + 1) = Ioo (D s₀) (D s₀ + 2) := by
  have h1 := D_add_one h hs₀
  apply subset_antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h.2.2.1 hs.1, h1 ▸ h.2.2.1 hs.2⟩
  · have := intermediate_value_Ioo (show s₀ ≤ s₀ + 1 by linarith) h.2.1.continuousOn (f := D)
    rwa [h1] at this

theorem E_injOn (h : C.IsLiftedDev θ E D f) (s₀ : ℝ) : InjOn E (Ico s₀ (s₀ + 1)) := by
  intro a ha b hb hab
  obtain ⟨n, hn⟩ := h.1.fiber a b hab
  have h1 : (n : ℝ) < 1 := by linarith [ha.1, hb.2]
  have h2 : (-1 : ℝ) < n := by linarith [ha.2, hb.1]
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  rw [hn, this]; simp

theorem exists_Ico (h : C.IsLiftedDev θ E D f) (s₀ : ℝ) (z : L) :
    ∃ s ∈ Ico s₀ (s₀ + 1), E s = z := by
  obtain ⟨r, rfl⟩ := h.1.surjective z
  refine ⟨r - ⌊r - s₀⌋, ⟨?_, ?_⟩, ?_⟩
  · linarith [Int.floor_le (r - s₀)]
  · linarith [Int.lt_floor_add_one (r - s₀)]
  · have := h.1.add_int (r - ⌊r - s₀⌋) ⌊r - s₀⌋
    rw [sub_add_cancel] at this
    exact this.symm

local instance nonempty_period (s₀ : ℝ) : Nonempty (Ioo s₀ (s₀ + 1)) :=
  ⟨⟨s₀ + 1 / 2, by linarith, by linarith⟩⟩

/-- `E` on the open period. -/
def eI (E : ℝ → L) (s₀ : ℝ) (s : Ioo s₀ (s₀ + 1)) : L := E s

/-- The developing map on the open period. -/
def dI (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D : ℝ → ℝ) (s₀ : ℝ) (s : Ioo s₀ (s₀ + 1)) : Link C.pt :=
  linkCover C.pt θ (D s)

theorem isOpenEmbedding_eI (h : C.IsLiftedDev θ E D f) (s₀ : ℝ) :
    IsOpenEmbedding (eI E s₀) := by
  refine .of_continuous_injective_isOpenMap
    (h.1.isCoveringMap.continuous.comp continuous_subtype_val) ?_ ?_
  · intro a b hab
    exact Subtype.ext (E_injOn h s₀ (Ioo_subset_Ico_self a.2) (Ioo_subset_Ico_self b.2) hab)
  · exact h.1.isCoveringMap.isLocalHomeomorph.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val

theorem range_eI (h : C.IsLiftedDev θ E D f) (s₀ : ℝ) : range (eI E s₀) = {E s₀}ᶜ := by
  ext z
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩ he
    have := E_injOn h s₀ (Ioo_subset_Ico_self s.2) ⟨le_rfl, by linarith⟩ he
    exact (s.2.1.ne' this)
  · intro hz
    obtain ⟨s, hs, rfl⟩ := exists_Ico h s₀ z
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · exact absurd (by rw [h0]) hz
    · exact ⟨⟨s, h0, hs.2⟩, rfl⟩

theorem isOpenEmbedding_dI (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    IsOpenEmbedding (dI (C := C) θ D s₀) := by
  have hI := image_Ioo h hs₀
  refine .of_continuous_injective_isOpenMap
    ((isCoveringMap_linkCover C.pt θ).continuous.comp (h.2.1.comp continuous_subtype_val)) ?_ ?_
  · intro a b hab
    have ha : D a ∈ Ioo (D s₀) (D s₀ + 2) := hI ▸ ⟨a, a.2, rfl⟩
    have hb : D b ∈ Ioo (D s₀) (D s₀ + 2) := hI ▸ ⟨b, b.2, rfl⟩
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 hab
    have h1 : (2 * n : ℝ) < 2 := by linarith [ha.1, hb.2]
    have h2 : (-2 : ℝ) < 2 * n := by linarith [ha.2, hb.1]
    have : n = 0 := by
      have : (2 * n : ℤ) < 2 := by exact_mod_cast h1
      have : (-2 : ℤ) < 2 * n := by exact_mod_cast h2
      omega
    rw [this] at hn
    simp only [Int.cast_zero, mul_zero, add_zero] at hn
    exact Subtype.ext (h.2.2.1.injective hn.symm)
  · exact (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph.isOpenMap.comp
      (h.isLocalHomeomorph.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val)

theorem range_dI (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    range (dI (C := C) θ D s₀) = {linkCover C.pt θ (D s₀)}ᶜ := by
  have hI := image_Ioo h hs₀
  ext σ
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩ he
    have hs : D s ∈ Ioo (D s₀) (D s₀ + 2) := hI ▸ ⟨s, s.2, rfl⟩
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 he
    have h1 : (2 * n : ℝ) < 0 := by linarith [hs.1]
    have h2 : (-2 : ℝ) < 2 * n := by linarith [hs.2]
    have : (2 * n : ℤ) < 0 := by exact_mod_cast h1
    have : (-2 : ℤ) < 2 * n := by exact_mod_cast h2
    omega
  · intro hσ
    obtain ⟨t, rfl⟩ := linkCover_surjective C.pt θ σ
    -- move `t` into `[D s₀, D s₀ + 2)`
    set m := ⌊(t - D s₀) / 2⌋ with hm
    set t' := t - 2 * m with ht'
    have hle : D s₀ ≤ t' := by
      have := Int.floor_le ((t - D s₀) / 2); rw [← hm] at this; linarith
    have hlt : t' < D s₀ + 2 := by
      have := Int.lt_floor_add_one ((t - D s₀) / 2); rw [← hm] at this; linarith
    have hcov : linkCover C.pt θ t' = linkCover C.pt θ t := by
      rw [ht', show t - 2 * (m : ℝ) = t + 2 * ((-m : ℤ) : ℝ) by push_cast; ring,
        linkCover_add_two_mul]
    rcases eq_or_lt_of_le hle with h0 | h0
    · exact absurd (by rw [← hcov, ← h0]) hσ
    · obtain ⟨s, hs, hsD⟩ := hI.symm ▸ (show t' ∈ Ioo (D s₀) (D s₀ + 2) from ⟨h0, hlt⟩)
      exact ⟨⟨s, hs⟩, by rw [dI, hsD, hcov]⟩

/-- **The cut-open chart** of `L` at `E s₀`: `E s ↦ linkCover (D s)` on the open period
`]s₀, s₀ + 1[`. -/
def cutChart (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    OpenPartialHomeomorph L (Link C.pt) :=
  ((isOpenEmbedding_eI h s₀).toOpenPartialHomeomorph _).symm.trans
    ((isOpenEmbedding_dI h hs₀).toOpenPartialHomeomorph _)

theorem cutChart_source (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    (cutChart h hs₀).source = {E s₀}ᶜ := by
  rw [cutChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, range_eI h]

theorem cutChart_target (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    (cutChart h hs₀).target = {linkCover C.pt θ (D s₀)}ᶜ := by
  rw [cutChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, range_dI h hs₀]

theorem cutChart_apply (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) {s : ℝ}
    (hs : s ∈ Ioo s₀ (s₀ + 1)) : cutChart h hs₀ (E s) = linkCover C.pt θ (D s) := by
  have he := isOpenEmbedding_eI h s₀
  have hsrc : ((he.toOpenPartialHomeomorph _).symm (E s)) = ⟨s, hs⟩ := by
    have := (he.toOpenPartialHomeomorph (eI E s₀)).left_inv (x := ⟨s, hs⟩)
      (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  rw [cutChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsrc,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rfl

/-- **The cut-open chart is a chart of the maximal atlas** of `L`. -/
theorem cutChart_mem_maxAtlas (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2) :
    cutChart h hs₀ ∈ C.maxAtlas := by
  letI := C.atlas
  haveI := C.hasGroupoid
  show cutChart h hs₀ ∈ (gxGroupoid (GammaP C.pt) (Link C.pt)).maximalAtlas L
  rw [mem_maximalAtlas_iff_eventually]
  intro z hz
  have he := isOpenEmbedding_eI h s₀
  set φ := he.toOpenPartialHomeomorph (eI E s₀) with hφ
  have hzt : z ∈ φ.target := by
    rw [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_target, range_eI h]
    rwa [cutChart_source] at hz
  set q := φ.symm z with hq
  have hEq : E (q : ℝ) = z := by
    have := φ.right_inv hzt
    rwa [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  obtain ⟨A, hA⟩ := h.2.2.2.1 (q : ℝ)
  refine ⟨A, ?_⟩
  have hτ : Tendsto (fun z' => ((φ.symm z' : Ioo s₀ (s₀ + 1)) : ℝ)) (𝓝 z) (𝓝 (q : ℝ)) :=
    (continuous_subtype_val.continuousAt.comp (φ.continuousAt_symm hzt))
  filter_upwards [hτ.eventually hA, φ.open_target.mem_nhds hzt] with z' h1 h2
  have hE' : E ((φ.symm z' : Ioo s₀ (s₀ + 1)) : ℝ) = z' := by
    have := φ.right_inv h2
    rwa [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  rw [hEq, hE'] at h1
  conv_lhs => rw [← hE']
  rw [cutChart_apply h hs₀ (φ.symm z').2]
  exact h1

/-- **The closed meridian** of `𝔢(L)` over `σ`: `{[σ, t] | t ∈ [0, π]}`, both apices included. -/
def meridian {S : Type*} [TopologicalSpace S] (σ : S) : Set (BiSusp S) :=
  range fun t : Icc (0 : ℝ) Real.pi => BiSusp.mk σ t

theorem image_regSet_compl {S : Type*} [TopologicalSpace S] (σ : S) :
    BiSusp.mk' '' BiSusp.regSet ({σ}ᶜ : Set S) = (meridian σ)ᶜ := by
  ext x
  obtain ⟨τ, t, rfl⟩ := BiSusp.mk_surjective x
  constructor
  · rintro ⟨q, ⟨hq1, hq2, hq3⟩, hqx⟩ ⟨t', ht'⟩
    rw [← hqx, BiSusp.mk'_eq_mk, BiSusp.mk_eq_mk] at ht'
    rcases ht' with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hq1 h1.symm
    · exact hq2.ne' h2
    · exact hq3.ne h2
  · intro hx
    have h1 : τ ≠ σ := fun he => hx ⟨t, by rw [he]⟩
    have h0 : (t : ℝ) ≠ 0 := fun h0 => hx ⟨t, by
      rw [BiSusp.mk_eq_mk]; exact Or.inr (Or.inl ⟨h0, h0⟩)⟩
    have hπ : (t : ℝ) ≠ Real.pi := fun hπ => hx ⟨t, by
      rw [BiSusp.mk_eq_mk]; exact Or.inr (Or.inr ⟨hπ, hπ⟩)⟩
    exact ⟨(τ, t), ⟨h1, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 hπ⟩, rfl⟩

/-- **The cone chart over the cut-open chart**, for every developing data `Δ`: a chart of the
HS-atlas `suspAtlas Δ` of `𝔢(L)`, with source `𝔢(L)` minus the closed meridian over `E s₀` and
target `HS²` minus the closed half great circle `𝔢(σ₀)`, `σ₀ = linkCover (D s₀)`. -/
theorem cone_cutChart (h : C.IsLiftedDev θ E D f) {s₀ : ℝ} (hs₀ : f (D s₀) = D s₀ + 2)
    (Δ : C.DevData) :
    Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀) ∈ Δ.suspAtlas ∧
      (Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀)).source = (meridian (E s₀))ᶜ ∧
      (Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀)).target =
        (suspSeg C.pt (linkCover C.pt θ (D s₀)))ᶜ := by
  refine ⟨Δ.cone_mem_suspAtlas _, ?_, ?_⟩
  · show BiSusp.mk' '' BiSusp.regSet (cutChart h hs₀).source = _
    rw [cutChart_source, image_regSet_compl]
  · ext y
    show tpMk C.pt (y : 𝕄) ≠ 0 ∧ dirOf C.pt (y : 𝕄) ∈ (cutChart h hs₀).target ↔ _
    rw [cutChart_target, mem_compl_iff, mem_compl_iff, mem_suspSeg_iff, mem_singleton_iff,
      tpMk_ne_zero_iff]
    tauto

end Chart

/-! ## 2. The link at a light-like point: the fixed lift, parabolicity, the flag -/

section Flag

theorem vol3_smul_smul (u v w : 𝕄) (a b : ℝ) : vol3 u (a • v) (b • w) = a * b * vol3 u v w := by
  rw [vol3_eq, vol3_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vol3_add_smul_self (u v : 𝕄) (c : ℝ) : vol3 u v (v + c • u) = 0 := by
  rw [vol3_eq]
  simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd,
    PiLp.smul_apply, smul_eq_mul]
  ring

variable {x : HS 2}

/-- A lift with a fixed point fixes every lift of a direction it fixes (the bounds
`t − 1 < g t < t + 1` leave no room for a shift by `2n`). -/
theorem fixed_of_linkCover_eq' {θ : TpHS x ≃ₗ[ℝ] ℂ} {g : GTilde} (hfix : ∃ y, g y = y) {t : ℝ}
    (h : linkCover x θ (g t) = linkCover x θ t) : g t = t := by
  obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff x θ).1 h.symm
  have h1 := GTilde.sub_one_lt_apply_of_fixed hfix t
  have h2 := GTilde.apply_lt_delta_of_fixed hfix t
  rw [GTilde.delta_apply] at h2
  rw [hn] at h1 h2
  have : n = 0 := by
    have : (-1 : ℤ) < 2 * n := by exact_mod_cast (show (-1 : ℝ) < 2 * n by linarith)
    have : 2 * n < (1 : ℤ) := by exact_mod_cast (show (2 * n : ℝ) < 1 by linarith)
    omega
  rw [hn, this]; simp

/-- **The lift `g` of `γ` with a fixed point fixes every lift of a tangent direction**: `γ` fixes
the tangent directions (`GX.smul_eq_of_null`), and a lift with a fixed point that fixes a direction
fixes its lifts. -/
theorem fixed_of_tangent (hx : Causal.Flat.minkQ (x : 𝕄) = 0) {θ : TpHS x ≃ₗ[ℝ] ℂ}
    {A : GammaP x} {g : GTilde} (hg : ∀ t, linkCover x θ (g t) = A • linkCover x θ t)
    (hfix : ∃ y, g y = y) {t₀ : ℝ} (ht₀ : linkCover x θ t₀ ∈ tangentDirs x) : g t₀ = t₀ :=
  fixed_of_linkCover_eq' hfix (by rw [hg]; exact smul_eq_of_null hx ht₀ A)

/-- `A ≠ 1` gives `g ≠ 1`, hence `g` parabolic, at a light-like point. -/
theorem isParabolic_of_ne_one (hx : Causal.Flat.minkQ (x : 𝕄) = 0) {θ : TpHS x ≃ₗ[ℝ] ℂ}
    {A : GammaP x} (hA : A ≠ 1) {g : GTilde}
    (hg : ∀ t, linkCover x θ (g t) = A • linkCover x θ t) (hfix : ∃ y, g y = y) :
    GTilde.IsParabolic g := by
  refine (isParabolic_iff_ne_one_of_lift hx hg hfix).2 fun h1 => hA ?_
  exact (GammaP.pslMk_gammaToSL_eq_one_iff_of_null hx θ A).1 (by
    rw [← toPSL_eq_of_linkCover hg, h1, map_one])

/-- **The flag from one vector**: if `vol3 x w (A w) > 0` for some `w ∉ ℝx`, the lift `g` of `A`
with a fixed point (`θ` oriented) moves every point up: `∀ y, y ≤ g y`; if `< 0`, down. -/
theorem flag_of_vol3 (hx : Causal.Flat.minkQ (x : 𝕄) = 0) {θ : TpHS x ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent x θ) {A : GammaP x} {g : GTilde}
    (hg : ∀ t, linkCover x θ (g t) = A • linkCover x θ t) (hfix : ∃ y, g y = y) {w : 𝕄}
    (hw : tpMk x w ≠ 0) :
    (0 < vol3 x w (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) → ∀ y, y ≤ g y) ∧
      (vol3 x w (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) < 0 → ∀ y, g y ≤ y) := by
  set Aw := ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w with hAw
  have hAw0 : tpMk x Aw ≠ 0 := tpMk_gammaP_ne_zero A hw
  obtain ⟨t, ht⟩ := linkCover_surjective x θ (dirOf x w)
  set v := ‖tpMk x w‖⁻¹ • w with hv
  set v' := ‖tpMk x Aw‖⁻¹ • Aw with hv'
  have hvt : tpMk x v = ((linkCover x θ t : Link x) : TpHS x) := by
    rw [ht, coe_dirOf x hw, hv]; exact Submodule.Quotient.mk_smul _ _ _
  have hvt' : tpMk x v' = ((A • linkCover x θ t : Link x) : TpHS x) := by
    rw [ht, ← dirOf_gammaP x A hw, coe_dirOf x hAw0, hv']; exact Submodule.Quotient.mk_smul _ _ _
  have hvol : vol3 x v v' = ‖tpMk x w‖⁻¹ * ‖tpMk x Aw‖⁻¹ * vol3 x w Aw := vol3_smul_smul _ _ _ _ _
  have hpos : 0 < ‖tpMk x w‖⁻¹ * ‖tpMk x Aw‖⁻¹ :=
    mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) (inv_pos.2 (norm_pos_iff.2 hAw0))
  have hsgn := CutGlue.sign_of_lift hθ hg hfix hvt hvt'
  -- `g t ≠ t` as soon as the volume is non-zero
  have hne : vol3 x w Aw ≠ 0 → g t ≠ t := fun h0 he => by
    have hσ : A • linkCover x θ t = linkCover x θ t := by rw [← hg, he]
    obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff x).1 (hvt'.trans (by rw [hσ, hvt]))
    apply h0
    have h2 : vol3 x v v' = 0 := by rw [hc]; exact vol3_add_smul_self _ _ _
    rw [hvol] at h2
    exact (mul_eq_zero.1 h2).resolve_left hpos.ne'
  have hA : vol3 x w Aw ≠ 0 → A ≠ 1 := fun h0 h1 => h0 (by
    rw [hAw, h1]
    show vol3 x w w = 0
    rw [vol3_eq]; ring)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpar := isParabolic_of_ne_one hx (hA h.ne') hg hfix
    rcases lt_or_gt_of_ne (hne h.ne') with hl | hl
    · have := hsgn.2 hl
      rw [hvol] at this
      exact absurd this (not_lt.2 (mul_pos hpos h).le)
    · exact hpar.le_apply hfix ⟨t, hl⟩
  · have hpar := isParabolic_of_ne_one hx (hA h.ne) hg hfix
    rcases lt_or_gt_of_ne (hne h.ne) with hl | hl
    · rcases (hpar.le_or_ge hfix).1 with hle | hge
      · exact absurd (hle t) (not_le.2 hl)
      · exact hge
    · have := hsgn.1 hl
      rw [hvol] at this
      exact absurd this (not_lt.2 (mul_neg_of_pos_of_neg hpos h).le)

/-- `x₀² = 1` and `x₁² + x₂² = 1` at a light-like point of `HS²`. -/
theorem coords_of_null (hx : Causal.Flat.minkQ (x : 𝕄) = 0) :
    (x : 𝕄).2 0 ^ 2 + (x : 𝕄).2 1 ^ 2 = 1 ∧ (x : 𝕄).1 ^ 2 = 1 := by
  have h1 : (x : 𝕄).2 0 ^ 2 + (x : 𝕄).2 1 ^ 2 = 1 := by
    rw [← norm_sq_snd_two, norm_snd_of_null hx, one_pow]
  refine ⟨h1, ?_⟩
  have hq : Causal.Flat.minkQ (x : 𝕄) = Causal.Flat.minkB (x : 𝕄) (x : 𝕄) :=
    Causal.Flat.minkQ_eq_minkB _
  rw [minkB_two, hx] at hq
  nlinarith

theorem tpMk_timeUnit_ne (hx : Causal.Flat.minkQ (x : 𝕄) = 0) :
    tpMk x (Causal.Flat.timeUnit 2) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff x).1 h
  have h1 := (coords_of_null hx).1
  rw [timeUnit_eq] at hc
  have e1 : (0 : ℝ) = c * (x : 𝕄).2 0 := by
    have := congrArg (fun v : 𝕄 => v.2 0) hc; simpa using this
  have e2 : (0 : ℝ) = c * (x : 𝕄).2 1 := by
    have := congrArg (fun v : 𝕄 => v.2 1) hc; simpa using this
  have e0 : (1 : ℝ) = c * (x : 𝕄).1 := by
    have := congrArg (fun v : 𝕄 => v.1) hc; simpa using this
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at e0
  have : (x : 𝕄).2 0 = 0 := (mul_eq_zero.1 e1.symm).resolve_left hc0
  have : (x : 𝕄).2 1 = 0 := (mul_eq_zero.1 e2.symm).resolve_left hc0
  nlinarith

/-- **The volume of the null rotation on the time unit**: `vol3 x T (N_s T) = s x₀`. -/
theorem vol3_nullBoost (hx : Causal.Flat.minkQ (x : 𝕄) = 0) (s : ℝ) :
    vol3 x (Causal.Flat.timeUnit 2)
        ((((GammaP.nullBoost hx s : GammaP x) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (Causal.Flat.timeUnit 2)) = s * (x : 𝕄).1 := by
  have h1 := (coords_of_null hx).1
  rw [GammaP.nullBoost_apply, Causal.Flat.nullRotLin_apply, minkB_two, minkB_two, timeUnit_eq,
    vol3_eq]
  simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd,
    PiLp.smul_apply, smul_eq_mul, mink3_fst, mink3_snd_zero, mink3_snd_one, jVec, jRot_zero,
    jRot_one]
  linear_combination s * (x : 𝕄).1 * h1

end Flag

/-! ## 3. The link `ℝ/⟨δ² g⟩` at a light-like point -/

section Link

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **(1) The shape of the link at a light-like `x`**: for `γ ∈ Γ_x ∖ {1}`, its lift `g` with a
fixed point (any `θ`, oriented) is parabolic and fixes every lift of each tangent direction, and a
circle with the lifted developing pair `(E, D)` of lifted holonomy `δ² g` has type
`.lightlike b true 2` or `.lightlike b false 2`, not both. -/
theorem link_shape (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {b : Bool}
    (hb : HS.region C.pt = bdPiece b) {A : GammaP C.pt} (hA : A ≠ 1) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {g : GTilde}
    (hg : ∀ t, linkCover C.pt θ (g t) = A • linkCover C.pt θ t) (hfix : ∃ y, g y = y)
    {E : ℝ → L} {D : ℝ → ℝ} (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) :
    GTilde.IsParabolic g ∧ (∀ t₀, linkCover C.pt θ t₀ ∈ tangentDirs C.pt → g t₀ = t₀) ∧
      (C.HasType (.lightlike b true 2) ∨ C.HasType (.lightlike b false 2)) ∧
      ¬ (C.HasType (.lightlike b true 2) ∧ C.HasType (.lightlike b false 2)) := by
  have hpar := isParabolic_of_ne_one hx hA hg hfix
  refine ⟨hpar, fun t₀ ht₀ => fixed_of_tangent hx hg hfix ht₀, ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rcases (hpar.le_or_ge hfix).1 with hle | hge
    · exact Or.inl ⟨θ, hθ, E, D, _, hl, hb, by norm_num, g, hfix, hpar, rfl, hle⟩
    · exact Or.inr ⟨θ, hθ, E, D, _, hl, hb, by norm_num, g, hfix, hpar, rfl, hge⟩
  · have := h1.unique h2
    simp at this

/-- **The link at a light-like point is never space-like** (in particular never a tachyon in the
sense of l.537, « space-like lines of degree `2` »): the space-like types need `p ∈ dS²`. -/
theorem hasType_spacelike_absurd {b : Bool} (hb : HS.region C.pt = bdPiece b) {c : Bool} {k : ℤ} :
    ¬ C.HasType (.spacelike c k) := by
  rintro ⟨θ, -, E, D, f, -, hp⟩
  cases c <;> cases b <;> simp [PairType, hb, bdPiece] at hp

/-- **(2) The flag of the link, for both signs**: with `γ = nullBoost s` (`s ≠ 0`; every
`γ ∈ Γ_x ∖ {1}` is one, `GX.GammaP.exists_eq_nullBoost`), the link has type `.lightlike b true 2`
iff `0 < s x₀`, `x₀ = ±1` the time coordinate of `x`. -/
theorem hasType_true_iff_mul (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {b : Bool}
    (hb : HS.region C.pt = bdPiece b) {s : ℝ} (hs : s ≠ 0) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {g : GTilde}
    (hg : ∀ t, linkCover C.pt θ (g t) = GammaP.nullBoost hx s • linkCover C.pt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) :
    C.HasType (.lightlike b true 2) ↔ 0 < s * (C.pt : 𝕄).1 := by
  have hflag := flag_of_vol3 hx hθ hg hfix (tpMk_timeUnit_ne hx)
  rw [vol3_nullBoost hx s] at hflag
  have hx0 : (C.pt : 𝕄).1 ≠ 0 := fun h0 => by
    have := (coords_of_null hx).2; rw [h0] at this; norm_num at this
  have hA : GammaP.nullBoost hx s ≠ 1 := fun h1 => by
    have := vol3_nullBoost hx s
    rw [h1] at this
    have h0 : vol3 (C.pt : 𝕄) (Causal.Flat.timeUnit 2) (Causal.Flat.timeUnit 2) = 0 := by
      rw [vol3_eq]; ring
    exact mul_ne_zero hs hx0 (this.symm.trans h0)
  obtain ⟨-, -, -, hnot⟩ := link_shape hx hb hA hθ hg hfix hl
  have hpar := isParabolic_of_ne_one hx hA hg hfix
  refine ⟨fun ht => ?_, fun hn => ⟨θ, hθ, E, D, _, hl, hb, by norm_num, g, hfix, hpar, rfl,
    hflag.1 hn⟩⟩
  by_contra hn
  have hn' : s * (C.pt : 𝕄).1 < 0 :=
    lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero hs hx0)
  exact hnot ⟨ht, ⟨θ, hθ, E, D, _, hl, hb, by norm_num, g, hfix, hpar, rfl, hflag.2 hn'⟩⟩

/-- `x₀ = 1` on `∂ℍ²₊`, `x₀ = −1` on `∂ℍ²₋`. -/
theorem fst_of_region {x : HS 2} {b : Bool} (hb : HS.region x = bdPiece b) :
    (x : 𝕄).1 = if b then 1 else -1 := by
  have hm := HS.mem_piece_iff_region.2 hb
  cases b
  · exact (HS.mem_bdMinus_iff.1 hm).1
  · exact (HS.mem_bdPlus_iff.1 hm).1

/-- **(2) The flag, explicit**: on `∂ℍ²₊` (`b = true`) the link of `nullBoost s` has type
`.lightlike true true 2` iff `s > 0`; on `∂ℍ²₋` (`b = false`), `.lightlike false true 2` iff
`s < 0`. Both signs of `s` occur, and the flag depends on `b`. -/
theorem hasType_true_iff (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {b : Bool}
    (hb : HS.region C.pt = bdPiece b) {s : ℝ} (hs : s ≠ 0) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {g : GTilde}
    (hg : ∀ t, linkCover C.pt θ (g t) = GammaP.nullBoost hx s • linkCover C.pt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) :
    (C.HasType (.lightlike b true 2) ↔ (0 < s ↔ b = true)) ∧
      (C.HasType (.lightlike b false 2) ↔ (s < 0 ↔ b = true)) := by
  have h1 := hasType_true_iff_mul hx hb hs hθ hg hfix hl
  have hA : GammaP.nullBoost hx s ≠ 1 := fun h1 => hs (by
    have := vol3_nullBoost hx s
    rw [h1] at this
    have h0 : vol3 (C.pt : 𝕄) (Causal.Flat.timeUnit 2) (Causal.Flat.timeUnit 2) = 0 := by
      rw [vol3_eq]; ring
    have hx0 : (C.pt : 𝕄).1 ≠ 0 := fun h0 => by
      have := (coords_of_null hx).2; rw [h0] at this; norm_num at this
    exact (mul_eq_zero.1 (this.symm.trans h0)).resolve_right hx0)
  obtain ⟨-, -, hor, hnot⟩ := link_shape hx hb hA hθ hg hfix hl
  have h2 : C.HasType (.lightlike b false 2) ↔ ¬ (0 < s * (C.pt : 𝕄).1) := by
    rw [← h1]
    exact ⟨fun h h' => hnot ⟨h', h⟩, fun h => hor.resolve_left h⟩
  rw [fst_of_region hb] at h1 h2
  rw [h1, h2]
  rcases lt_or_gt_of_ne hs with hs' | hs'
  · have a3 : ¬ 0 < s := by linarith
    cases b <;> simp [a3, hs']
  · have a3 : ¬ s < 0 := by linarith
    cases b <;> simp [a3, hs']

/-- **The flag read on the time unit `T`**, for any `γ ∈ Γ_x` with `vol3 x T (γ T) ≠ 0`: the link
has type `.lightlike b true 2` iff `vol3 x T (γ T) > 0`, and `.lightlike b false 2` iff `< 0`. -/
theorem hasType_iff_vol3 (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {b : Bool}
    (hb : HS.region C.pt = bdPiece b) {A : GammaP C.pt}
    (hv : vol3 C.pt (Causal.Flat.timeUnit 2)
      (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) ≠ 0)
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent C.pt θ) {g : GTilde}
    (hg : ∀ t, linkCover C.pt θ (g t) = A • linkCover C.pt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) :
    (C.HasType (.lightlike b true 2) ↔ 0 < vol3 C.pt (Causal.Flat.timeUnit 2)
      (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2))) ∧
    (C.HasType (.lightlike b false 2) ↔ vol3 C.pt (Causal.Flat.timeUnit 2)
      (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) < 0) := by
  have hflag := flag_of_vol3 hx hθ hg hfix (tpMk_timeUnit_ne hx)
  have hA : A ≠ 1 := fun h1 => hv (by
    rw [h1]
    show vol3 (C.pt : 𝕄) (Causal.Flat.timeUnit 2) (Causal.Flat.timeUnit 2) = 0
    rw [vol3_eq]; ring)
  obtain ⟨-, -, hor, hnot⟩ := link_shape hx hb hA hθ hg hfix hl
  have hpar := isParabolic_of_ne_one hx hA hg hfix
  have ht : 0 < vol3 C.pt (Causal.Flat.timeUnit 2)
      (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) →
      C.HasType (.lightlike b true 2) := fun hn =>
    ⟨θ, hθ, E, D, _, hl, hb, by norm_num, g, hfix, hpar, rfl, hflag.1 hn⟩
  have hf : vol3 C.pt (Causal.Flat.timeUnit 2)
      (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) < 0 →
      C.HasType (.lightlike b false 2) := fun hn =>
    ⟨θ, hθ, E, D, _, hl, hb, by norm_num, g, hfix, hpar, rfl, hflag.2 hn⟩
  rcases lt_or_gt_of_ne hv with hn | hn
  · exact ⟨⟨fun h => absurd ⟨h, hf hn⟩ hnot, fun h => absurd hn (not_lt.2 h.le)⟩,
      ⟨fun _ => hn, fun _ => hf hn⟩⟩
  · exact ⟨⟨fun _ => hn, fun _ => ht hn⟩, ⟨fun h => absurd ⟨ht hn, h⟩ hnot,
      fun h => absurd hn (not_lt.2 h.le)⟩⟩

/-- The type at the antipodal apex `−p̄`, read through `GX.GammaLinkCircle.HasType.antipode`. -/
theorem hasType_antipode_iff {t : LinkType} : C.antipode.HasType t ↔ C.HasType t.antipode := by
  rw [GammaLinkCircle.hasType_iff, GammaLinkCircle.hasType_iff,
    GammaLinkCircle.linkType_antipode]
  constructor
  · intro h; rw [← h, LinkType.antipode_antipode]
  · intro h; rw [h, LinkType.antipode_antipode]

/-- **(2) for every `γ ∈ Γ_x ∖ {1}`**: `γ = nullBoost s` with `s ≠ 0`, and the flag is read off
the sign of `s` as in `GX.PosposLink.hasType_true_iff`. -/
theorem exists_nullBoost_flag (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {b : Bool}
    (hb : HS.region C.pt = bdPiece b) {A : GammaP C.pt} (hA : A ≠ 1) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {g : GTilde}
    (hg : ∀ t, linkCover C.pt θ (g t) = A • linkCover C.pt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) :
    ∃ s : ℝ, s ≠ 0 ∧ A = GammaP.nullBoost hx s ∧
      (C.HasType (.lightlike b true 2) ↔ (0 < s ↔ b = true)) ∧
      (C.HasType (.lightlike b false 2) ↔ (s < 0 ↔ b = true)) := by
  obtain ⟨s, rfl⟩ := GammaP.exists_eq_nullBoost hx A
  have hs : s ≠ 0 := by rintro rfl; exact hA (GammaP.nullBoost_zero hx)
  exact ⟨s, hs, rfl, hasType_true_iff hx hb hs hθ hg hfix hl⟩

/-- **The link exists** (`ℝ/⟨δ² g⟩`, `GX.exists_isLiftedDev_delta_sq_mul`), for every `γ ∈ Γ_x`,
`x` non-time-like, with `θ` oriented and `g` the lift of `γ` with a fixed point. -/
theorem exists_link {x : HS 2} (hx : 0 ≤ Causal.Flat.minkQ (x : 𝕄)) (A : GammaP x) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link x) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L)
      (θ : TpHS x ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), IsOrientedTangent x θ ∧
      (∀ t, linkCover x θ (g t) = A • linkCover x θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk x cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent x
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed hx θ A
  obtain ⟨L, _, cs, hcs, hL, E, D, hl⟩ := exists_isLiftedDev_delta_sq_mul x θ hg hfix
  exact ⟨L, inferInstance, cs, hcs, hL, θ, E, D, g, hθ, hg, hfix, hl⟩

/-- A cut point over a tangent direction: `D s₀` lifts `σ₀`, and `δ² g` moves it by `2`. -/
theorem exists_cut (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    {A : GammaP C.pt} {g : GTilde} (hg : ∀ t, linkCover C.pt θ (g t) = A • linkCover C.pt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) {σ₀ : Link C.pt}
    (hσ₀ : σ₀ ∈ tangentDirs C.pt) :
    ∃ s₀, linkCover C.pt θ (D s₀) = σ₀ ∧ (GTilde.delta ^ (2 : ℤ) * g) (D s₀) = D s₀ + 2 := by
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ σ₀
  have hD := hl.range_eq_univ (k := 2) two_ne_zero hfix rfl
  obtain ⟨s₀, hs₀⟩ : t₀ ∈ range D := hD ▸ mem_univ t₀
  refine ⟨s₀, hs₀ ▸ ht₀, ?_⟩
  rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply,
    fixed_of_tangent hx hg hfix (by rw [hs₀, ht₀]; exact hσ₀)]
  norm_num

/-- **(3) The cut-open chart at a light-like `x`**: for a tangent direction `σ₀` and `D (s₀)`
lifting it, `D` maps `]s₀, s₀ + 1[` onto `]D s₀, D s₀ + 2[`, and `E s ↦ linkCover (D s)` there is a
chart `c` of the maximal atlas of `L` with source `L ∖ {E s₀}` and target `ℓ(x) ∖ {σ₀}`; for every
developing data `Δ` the cone chart over `c` is a chart of the HS-atlas of `𝔢(L)` with source
`𝔢(L)` minus the closed meridian over `E s₀` and target `HS² ∖ 𝔢(σ₀)`. -/
theorem cut_open_chart (hx : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    {A : GammaP C.pt} {g : GTilde} (hg : ∀ t, linkCover C.pt θ (g t) = A • linkCover C.pt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (hl : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) {σ₀ : Link C.pt}
    (hσ₀ : σ₀ ∈ tangentDirs C.pt) :
    ∃ s₀, linkCover C.pt θ (D s₀) = σ₀ ∧ D '' Ioo s₀ (s₀ + 1) = Ioo (D s₀) (D s₀ + 2) ∧
      ∃ (c : OpenPartialHomeomorph L (Link C.pt)) (hc : c ∈ C.maxAtlas),
        c.source = {E s₀}ᶜ ∧ c.target = {σ₀}ᶜ ∧
        (∀ s ∈ Ioo s₀ (s₀ + 1), c (E s) = linkCover C.pt θ (D s)) ∧
        ∀ Δ : C.DevData, Δ.cone c hc ∈ Δ.suspAtlas ∧
          (Δ.cone c hc).source = (meridian (E s₀))ᶜ ∧
          (Δ.cone c hc).target = (suspSeg C.pt σ₀)ᶜ := by
  obtain ⟨s₀, hσ, hs₀⟩ := exists_cut hx hg hfix hl hσ₀
  refine ⟨s₀, hσ, image_Ioo hl hs₀, cutChart hl hs₀, cutChart_mem_maxAtlas hl hs₀,
    cutChart_source hl hs₀, by rw [cutChart_target, hσ], fun s hs => cutChart_apply hl hs₀ hs,
    fun Δ => ?_⟩
  rw [← hσ]
  exact cone_cutChart hl hs₀ Δ

end Link

/-! ## 4. The pospos data: `x = −u₀`, the leaf `ℓ` and the parabolics `P_λ` -/

section Pospos

variable (u : HS.piece 2 .bdPlus)

theorem minkQ_neg_u : Causal.Flat.minkQ ((-(u : HS 2) : HS 2) : 𝕄) = 0 := by
  rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact u.2.1

theorem region_neg_u : HS.region (-(u : HS 2)) = bdPiece false :=
  HS.region_eq_of_mem (HS.neg_mem_bdMinus_iff.2 u.2)

/-- `m = (0, −u₂, u₁)`, the unit normal of the light-like plane of the leaf over `u`. -/
theorem tpMk_leafNormal_ne :
    tpMk (-(u : HS 2)) (leafNormal 1 ((u : HS 2) : 𝕄)) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff _).1 h
  obtain ⟨h1, h2⟩ := bdPlus_coord u.2
  rw [coe_neg_sphere] at hc
  have e0 := congrArg (fun v : 𝕄 => v.1) hc
  have e1 := congrArg (fun v : 𝕄 => v.2 0) hc
  have e2 := congrArg (fun v : 𝕄 => v.2 1) hc
  simp only [leafNormal, mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_neg, Prod.snd_neg, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, h1] at e0 e1 e2
  have hc0 : c = 0 := by linarith
  rw [hc0] at e1 e2
  nlinarith

/-- **The cut direction at `x = −u`**: the direction of the leaf `ℓ = leafOver 1 u` at `x`. -/
def cutDir : Link (-(u : HS 2)) := dirOf (-(u : HS 2)) (leafNormal 1 ((u : HS 2) : 𝕄))

/-- The cut direction is tangent (`B(x, m) = 0`). -/
theorem cutDir_mem_tangentDirs : cutDir u ∈ tangentDirs (-(u : HS 2)) := by
  show nullPairing (-(u : HS 2)) ((cutDir u : Link (-(u : HS 2))) : TpHS (-(u : HS 2))) = 0
  rw [cutDir, coe_dirOf _ (tpMk_leafNormal_ne u), map_smul, nullPairing_mk _ (minkQ_neg_u u),
    minkB_two]
  have e : (((-(u : HS 2) : HS 2)) : 𝕄) = -((u : HS 2) : 𝕄) := coe_neg_sphere _
  simp only [e, leafNormal, mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.fst_neg, Prod.snd_neg,
    PiLp.neg_apply, smul_eq_mul]
  ring

theorem leafCurve_one : leafCurve 1 (one_pow 2) u 1 = u := by
  rw [leafCurve_of_mem (one_pow 2) u ⟨by norm_num, le_rfl⟩]; exact leafPtHS_one (one_pow 2) u

theorem leafCurve_neg_one : leafCurve 1 (one_pow 2) u (-1) = -(u : HS 2) := by
  rw [leafCurve_of_mem (one_pow 2) u ⟨le_rfl, by norm_num⟩]; exact leafPtHS_neg_one (one_pow 2) u

theorem closure_leaf_eq_image :
    closure (PosposGlue.leaf u) = leafCurve 1 (one_pow 2) u '' Icc (-1) 1 := by
  rw [PosposGlue.leaf, closure_leafOver, leafOver_eq_image]
  apply subset_antisymm
  · rintro y (⟨t, ht, rfl⟩ | rfl | rfl)
    · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, leafCurve_one u⟩
    · exact ⟨-1, ⟨le_rfl, by norm_num⟩, leafCurve_neg_one u⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · right; right; rw [← h, leafCurve_neg_one]; rfl
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · right; left; rw [h', leafCurve_one]
      · left; exact ⟨t, ⟨h, h'⟩, rfl⟩

theorem arcPt_eq_leafCurve {τ : ℝ} (hτ : τ ∈ Icc 0 Real.pi) :
    arcPt (-(u : HS 2)) (leafNormal 1 ((u : HS 2) : 𝕄)) τ =
      leafCurve 1 (one_pow 2) u (-Real.cos τ) := by
  have hc : -Real.cos τ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.cos_le_one τ], by linarith [Real.neg_one_le_cos τ]⟩
  have hv : arcVec (-(u : HS 2)) (leafNormal 1 ((u : HS 2) : 𝕄)) τ =
      ((leafCurve 1 (one_pow 2) u (-Real.cos τ) : HS 2) : 𝕄) := by
    rw [leafCurve_of_mem (one_pow 2) u hc, coe_leafPtHS, leafPt_eq (bdPlus_coord u.2).1, arcVec,
      coe_neg_sphere]
    show _ = (-Real.cos τ) • _ + √(1 - (-Real.cos τ) ^ 2) • _
    rw [neg_sq, ← Real.sin_eq_sqrt_one_sub_cos_sq hτ.1 hτ.2, smul_neg, neg_smul]
  rw [arcPt, hv, rayNormalize_raySphere]

/-- **`𝔢(σ₀)` is the closed leaf**: the closed half great circle from `x = −u` to `−x = u` in the
direction of the cut is `closure ℓ = ℓ ∪ {±u}`. -/
theorem suspSeg_cutDir : suspSeg (-(u : HS 2)) (cutDir u) = closure (PosposGlue.leaf u) := by
  rw [cutDir, ← image_arcPt_eq_suspSeg _ (tpMk_leafNormal_ne u), closure_leaf_eq_image]
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨-Real.cos τ, ⟨by linarith [Real.cos_le_one τ], by linarith [Real.neg_one_le_cos τ]⟩,
      (arcPt_eq_leafCurve u hτ).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.arccos (-t), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [arcPt_eq_leafCurve u ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
      Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1]), neg_neg]

end Pospos

section Parab

open PosposGlue

/-- The photon `x = −u₀`, `u₀ = PosposGlue.baseU = [(1, 1, 0)]`. -/
abbrev xPt : HS 2 := -(baseU : HS 2)

theorem coe_baseU : ((baseU : HS 2) : 𝕄) = mink3 1 1 0 := by
  rw [baseU, coe_rp1ToBdPlus, Circle.coe_one, Complex.one_re, Complex.one_im]

theorem coe_xPt : ((xPt : HS 2) : 𝕄) = mink3 (-1) (-1) 0 := by
  rw [xPt, coe_neg_sphere, coe_baseU]
  apply mink3_ext <;> simp

theorem parab_apply (l : ℝ) (v : 𝕄) :
    ((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v =
      mink3 (v.1 * (1 + 2 * l ^ 2) - v.2 0 * (2 * l ^ 2) - v.2 1 * (2 * l))
        (v.1 * (2 * l ^ 2) + v.2 0 * (1 - 2 * l ^ 2) - v.2 1 * (2 * l))
        (-(v.1 * (2 * l)) + v.2 0 * (2 * l) + v.2 1) := by
  rw [PosposGlue.parab, spinLorentz_apply, spinLinL, spinL_apply]
  apply mink3_ext <;> simp [slUpper] <;> ring

/-- **`P_λ` fixes the vector of `x`**, not only its ray: it lies in `Γ_x`. -/
theorem parab_fix (l : ℝ) :
    ((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((xPt : HS 2) : 𝕄) = ((xPt : HS 2) : 𝕄) := by
  rw [parab_apply, coe_xPt]
  apply mink3_ext <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] <;> ring

/-- `P_λ` read in `Γ_x`, `x = −u₀`. -/
def gammaPar (l : ℝ) : GammaP xPt := ⟨PosposGlue.parab l, parab_fix l⟩

/-- **The volume of `P_λ` on the time unit at `x = −u₀`**: `vol3 x T (P_λ T) = −2λ`. -/
theorem vol3_parab (l : ℝ) :
    vol3 (xPt : 𝕄) (Causal.Flat.timeUnit 2)
      ((((gammaPar l : GammaP xPt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (Causal.Flat.timeUnit 2)) = -(2 * l) := by
  show vol3 (xPt : 𝕄) (Causal.Flat.timeUnit 2)
    (((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) = _
  rw [parab_apply, coe_xPt, timeUnit_eq, vol3_eq]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  ring

/-- **`P_λ = nullBoost (2λ)`** in `Γ_x`, `x = −u₀`: the null-rotation parameter of `P_λ` is `2λ`
(read off `vol3 x T (· T)`: `−s` for `nullBoost s`, `−2λ` for `P_λ`). -/
theorem gammaPar_eq_nullBoost (l : ℝ) :
    gammaPar l = GammaP.nullBoost (minkQ_neg_u baseU) (2 * l) := by
  obtain ⟨s, hs⟩ := GammaP.exists_eq_nullBoost (minkQ_neg_u baseU) (gammaPar l)
  have h := vol3_parab l
  rw [hs, vol3_nullBoost, coe_xPt, mink3_fst] at h
  rw [hs, show s = 2 * l by linarith]

end Parab

/-! ## 5. The link at `x = −u₀` of the pospos surgery -/

section PosposLinkMain

open PosposGlue

variable {L : Type*} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}

/-- **(4) The link at `x = −u₀` of the pospos surgery glued back by `P_λ`, `λ ≠ 0`**: with `θ`
oriented, `g` the lift of `P_λ ∈ Γ_x` with a fixed point and `(E, D)` a lifted developing pair of
lifted holonomy `δ² g` of `L`: the type at `x` is `.lightlike false true 2` iff `λ < 0` and
`.lightlike false false 2` iff `λ > 0`; at the antipodal apex `−x̄` (the point `y = u₀`) the type
is `.lightlike true true 2` iff `λ < 0` and `.lightlike true false 2` iff `λ > 0`; and the
cut-open chart over the direction `σ₀` of the leaf `ℓ` at `x` has, for every developing data `Δ`,
the cone chart onto `HS² ∖ closure ℓ`. -/
theorem pospos_link {l : ℝ} (hl0 : l ≠ 0) {θ : TpHS xPt ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent xPt θ)
    {g : GTilde} (hg : ∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t)
    (hfix : ∃ y, g y = y) {E : ℝ → L} {D : ℝ → ℝ}
    (h : (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) :
    ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false true 2) ↔ l < 0) ∧
    ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ↔ 0 < l) ∧
    ((GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true true 2) ↔ l < 0) ∧
    ((GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true false 2) ↔ 0 < l) ∧
    ∃ s₀, linkCover xPt θ (D s₀) = cutDir baseU ∧
      D '' Ioo s₀ (s₀ + 1) = Ioo (D s₀) (D s₀ + 2) ∧
      ∃ (c : OpenPartialHomeomorph L (Link xPt))
        (hc : c ∈ (GammaLinkCircle.mk xPt cs hcs hL).maxAtlas),
        c.source = {E s₀}ᶜ ∧ c.target = {cutDir baseU}ᶜ ∧
        (∀ s ∈ Ioo s₀ (s₀ + 1), c (E s) = linkCover xPt θ (D s)) ∧
        ∀ Δ : (GammaLinkCircle.mk xPt cs hcs hL).DevData, Δ.cone c hc ∈ Δ.suspAtlas ∧
          (Δ.cone c hc).source = (meridian (E s₀))ᶜ ∧
          (Δ.cone c hc).target = (closure (leaf baseU))ᶜ := by
  have hv : vol3 (xPt : 𝕄) (Causal.Flat.timeUnit 2)
      ((((gammaPar l : GammaP xPt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (Causal.Flat.timeUnit 2)) ≠ 0 := by
    rw [vol3_parab]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero hl0)
  obtain ⟨h1, h2⟩ := hasType_iff_vol3 (C := GammaLinkCircle.mk xPt cs hcs hL)
    (minkQ_neg_u baseU) (region_neg_u baseU) hv hθ hg hfix h
  rw [vol3_parab] at h1 h2
  have e1 : (0 < -(2 * l)) ↔ l < 0 := by constructor <;> intro <;> linarith
  have e2 : (-(2 * l) < 0) ↔ 0 < l := by constructor <;> intro <;> linarith
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨s₀, hσ, hI, c, hc, hsrc, htgt, happ, hcone⟩ :=
    cut_open_chart (C := GammaLinkCircle.mk xPt cs hcs hL) (minkQ_neg_u baseU) hg hfix h
      (cutDir_mem_tangentDirs baseU)
  refine ⟨h1, h2, ?_, ?_, s₀, hσ, hI, c, hc, hsrc, htgt, happ, fun Δ => ?_⟩
  · rw [hasType_antipode_iff]; exact h1
  · rw [hasType_antipode_iff]; exact h2
  · obtain ⟨a, b, e⟩ := hcone Δ
    refine ⟨a, b, ?_⟩
    rw [e]
    exact congrArg _ (suspSeg_cutDir baseU)

/-- The link of `P_λ` at `x = −u₀` exists, for every `λ`. -/
theorem exists_pospos_link (l : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (θ : TpHS xPt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), IsOrientedTangent xPt θ ∧
      (∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) :=
  exists_link (minkQ_neg_u baseU).symm.le (gammaPar l)

/-- The point `y₁ = [(1, 0, 1)] ∈ ∂ℍ²₊` (the label `proj (1/4)`). -/
abbrev yOne : HS 2 := (rp1ToBdPlus (RP1.proj (1 / 4)) : HS 2)

theorem coe_yOne : ((yOne : HS 2) : 𝕄) = mink3 1 0 1 := by
  rw [yOne, coe_rp1ToBdPlus, proj_re, proj_im, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `y₁` lies off the closed leaf: `HS² ∖ closure ℓ` is non-empty. -/
theorem yOne_notMem : yOne ∉ closure (leaf baseU) := by
  rw [leaf, closure_leafOver]
  rintro (h | h | h)
  · have h1 := HS.region_eq_of_mem (leafOver_subset_deSitter (one_pow 2) baseU h)
    have h2 := HS.region_eq_of_mem (rp1ToBdPlus (RP1.proj (1 / 4))).2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · have := congrArg (fun v : HS 2 => (v : 𝕄).2 0) h
    simp only [coe_yOne, coe_baseU, mink3_snd_zero] at this
    norm_num at this
  · have := congrArg (fun v : HS 2 => (v : 𝕄).1) h
    simp only [coe_yOne, coe_neg_sphere, coe_baseU, Prod.fst_neg, mink3_fst] at this
    norm_num at this

/-- **Instance** (`λ = 5` and `λ = −5`, `u₀ = baseU`): the two links at `x = −u₀` exist and carry
opposite flags (`.lightlike false false 2` for `λ = 5`, `.lightlike false true 2` for `λ = −5`, and
`.lightlike true false 2`, `.lightlike true true 2` at the antipodal apex); for `λ = 5`, some
developing data `Δ` and the cut-open chart `c`, the point `y₁ = [(1, 0, 1)] ∉ closure ℓ` is in the
target of the cone chart, with preimage `[c⁻¹ (dirOf x y₁), t]` off the cut meridian. -/
theorem five_link_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L),
      (GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true false 2) ∧
      ∃ (E : ℝ → L) (s₀ : ℝ) (c : OpenPartialHomeomorph L (Link xPt))
        (hc : c ∈ (GammaLinkCircle.mk xPt cs hcs hL).maxAtlas)
        (Δ : (GammaLinkCircle.mk xPt cs hcs hL).DevData),
        c.source = {E s₀}ᶜ ∧ c.target = {cutDir baseU}ᶜ ∧
        (Δ.cone c hc).target = (closure (leaf baseU))ᶜ ∧
        yOne ∈ (Δ.cone c hc).target ∧ (Δ.cone c hc).symm yOne ∈ (Δ.cone c hc).source ∧
        (Δ.cone c hc).symm yOne ∉ meridian (E s₀) ∧
        Δ.cone c hc ((Δ.cone c hc).symm yOne) = yOne ∧
        (Δ.cone c hc).symm yOne = BiSusp.mk (c.symm (dirOf xPt (yOne : 𝕄)))
          (projIcc 0 Real.pi Real.pi_pos.le
            (arcAngle xPt yOne (Δ.canLift c (c.symm (dirOf xPt (yOne : 𝕄))))))) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L),
      (GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false true 2) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true true 2)) := by
  constructor
  · obtain ⟨L, _, cs, hcs, hL, θ, E, D, g, hθ, hg, hfix, h⟩ := exists_pospos_link 5
    obtain ⟨-, h2, -, h4, s₀, -, -, c, hc, hsrc, htgt, -, hcone⟩ :=
      pospos_link (by norm_num : (5 : ℝ) ≠ 0) hθ hg hfix h
    obtain ⟨Δ⟩ := (GammaLinkCircle.mk xPt cs hcs hL).nonempty_devData
    obtain ⟨-, hS, hT⟩ := hcone Δ
    have hy : yOne ∈ (Δ.cone c hc).target := by rw [hT]; exact yOne_notMem
    have hs := (Δ.cone c hc).map_target hy
    refine ⟨L, inferInstance, cs, hcs, hL, h2.2 (by norm_num), h4.2 (by norm_num), E, s₀, c, hc, Δ,
      hsrc, htgt, hT, hy, hs, ?_, (Δ.cone c hc).right_inv hy, rfl⟩
    rw [hS] at hs
    exact hs
  · obtain ⟨L, _, cs, hcs, hL, θ, E, D, g, hθ, hg, hfix, h⟩ := exists_pospos_link (-5)
    obtain ⟨h1, -, h3, -⟩ := pospos_link (by norm_num : (-5 : ℝ) ≠ 0) hθ hg hfix h
    exact ⟨L, inferInstance, cs, hcs, hL, h1.2 (by norm_num), h3.2 (by norm_num)⟩

end PosposLinkMain

end PosposLink

end GX
