import GX.BBS.HSPosposLink
import GX.BBS.PositiveEvery
import GX.BBS.HSCausal

/-!
# The pospos surgery completed by its two photons: a compact singular HS-surface whose singular set is `{x̄, ȳ}`, the two apices of the link `ℝ/⟨δ² g⟩` of `P_λ`, light-like of degree `2`; the gluing reads as the identity on the side `F < F₀` and as `P_λ` on the side `F > F₀`

Research target `T-bbs-pospos-complete` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N57 § 4),
piece (c2) of T-bbs-pospos-surgery: the surgered surface of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171) with the photons `x`, `y` added (DEC-296:
« x and y are added by links in a later step »). No label is marked: `bbsrem:pospos`
(`colI_v1.tex:2160`) claims the surgered surface and its causality (l.2167–2171), not this piece.
0 `sorry`, standard axioms only.

> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, and let $L$ be
> the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in the future to a
> point $y$ in the future boundary component. Cut along $L$, and glue back by a parabolic isometry
> fixing $x$ and $y$. (l.2165–2167)

## Main declarations (namespace `GX.PosposComplete`, all proved)

* **The data** (`GX.PosposComplete.CutChart C u₀`): developing data `Δ` of a `(Γ_p, ℓ(p))`-circle
  `L`, a chart `c` of its maximal atlas and `m ∈ L` such that the cone chart `χ = Δ.cone c` has source
  `𝔢(L)` minus the closed meridian over `m` and target `HS² ∖ closure ℓ` (`ℓ = leaf u₀`).
  `GX.PosposComplete.posposCut` builds one at `x = −u₀` from `T-bbs-pospos-link`'s cut-open chart.
* **The completion** (`GX.PosposComplete.CutChart.Space`, `.completed`): the torus minus the closed
  leaf, `M₁` (`GX.PosposGlue.M₁`), glued (`SingularChartStructure.glue`, DEC-281's bridge) with
  the open neighbourhood `N = (χ⁻¹(HS² ∖ band))ᶜ` of the closed meridian in `𝔢(L)`
  (`GX.PosposComplete.CutChart.N`, `band = {σ ∈ Ω : |F σ − F₀| < ζ}`) along `W = N ∖ meridian`, by
  `j₁ = π ∘ χ` and the inclusion. `x̄`, `ȳ` are the apices `p̄`, `−p̄` of `𝔢(L)`.
* **`GX.PosposComplete.CutChart.completed_spec`** (any `CutChart`, `L` of degree `< 4`): compact
  (`.compactSpace`), Hausdorff (`.t2Space`, by `t2Space_glue_iff`: near the meridian `χ` lands near
  `closure ℓ`, whose image `K` is separated from every point of `M₁`), a singular HS-surface
  (`.isSingularHSSurface`) with singular set `{x̄, ȳ}` (`.completed_sing`, `x̄ ≠ ȳ`), `x̄` linked at
  `p̄` by `L` and `ȳ` by `L⁻ = C.antipode` (`.isApexLink_xBar`, `.isApexLink_yBar`, through
  `.isIso_apexChart`), no singularity of degree `≥ 4` (`.noHighDegree`); `ι₁`, `ι₂` embeddings.
* **The twist** (`GX.PosposComplete.twist`): at every point of the open meridian, a cone chart `χ'`
  across it sends the meridian into `ℓ`, and near the point `χ = χ'` where `F (χ' z) < F₀` and
  `χ = A χ'` where `F (χ' z) > F₀`, `A ∈ Γ_x` the element whose lift `g` gives the lifted holonomy
  `δ² g` of `L`. Hence **the link of record is the link of `P_λ` itself** (not of `P_λ⁻¹`): with
  `A = P_λ` the completion reads exactly DEC-296's gluing (the identity on `V₋`, `P_λ` on `V₊`). The
  sign comes from the orientation (`GX.PosposComplete.vol3_cone`: `vol3 x m (χ'[E s, τ]) =
  K sin π(D s − D s₀)`, `K > 0`) and the frame (`GX.PosposComplete.hsTorusF_lt_iff`,
  `GX.PosposComplete.hsTorusY_neg_iff`: on `dS²` with `v₂ > 0`, `F < F₀ ⟺ Y < 0 ⟺ v₀ < v₁`).
* **`GX.PosposComplete.pospos_complete`** (`ζ > 0`, `λ ≠ 0`): the link at `x` of `P_λ` (type
  `.lightlike false true 2` iff `λ < 0`, `.lightlike false false 2` iff `λ > 0`; `L⁻` the same flag
  with `true` first), its cut chart, the completion with all of `completed_spec`, and the twist by
  `P_λ`. **Instance** (`GX.PosposComplete.five_complete_instance`): `ζ = 1`, `λ = 5` and `λ = −5`.

## Hypothesis checklist

| roadmap / N57 § 4 / l.2165–2167 | here |
|---|---|
| `ζ > 0`, `u₀` over the arc `I` (`X > 0`) | ✓ `hζ`, `hu₀` (the core); `u₀ = baseU` for the pospos theorem |
| `P` parabolic fixing `x`, `y` | ✓ `P_λ`, `λ ≠ 0` (`λ = 0` gives the trivial `Γ_x` element, no light-like type) |
| the link of `T-bbs-pospos-link`, its cut-open chart onto `HS² ∖ closure ℓ` | ✓ `posposCut`; the core takes any `CutChart` (⚠ weakened: any circle and chart with that source and target) |
| the pair gluing of DEC-296's `Space` with `N ⊇` closed meridian, along `j₁ : N ∖ {p̄, −p̄} → Space` | ⚠ reading (SCOPE (a)): `M₁` (the torus minus the closed leaf) glued with `N` along `N ∖ meridian` |
| `j₁` = cut-open chart on one side, the chart across the meridian with change in `Γ_x`, `P` on `F > F₀` | ✓ `twist` (the change is `A`; `F > F₀` on the side where it acts) |
| Hausdorff, compact | ✓ `t2Space`, `compactSpace` |
| `IsSingularHSSurface`, `sing = {x, y}` | ✓ `isSingularHSSurface`, `completed_sing` |
| links `IsApexLink` of types `.lightlike false _ 2` at `x`, `.lightlike true _ 2` at `y` | ✓ `isApexLink_xBar` (`L`), `isApexLink_yBar` (`L⁻`), types from `pospos_link` |
| no singularity of degree `≥ 4` | ✓ `noHighDegree` |
| instance `ζ = 1`, `λ = ±5` | ✓ `five_complete_instance` |

## SCOPE (disclosed)

* **(a) Reading (definitional choice under the widened delegation).** The roadmap glues `N` to
  DEC-296's `Space` (the torus minus the closed leaf already glued to a strip `V` about `ℓ`). Here
  `N` is glued to `M₁` directly: `N` itself is a neighbourhood of the cut in the completed surface,
  so the strip is not needed and no chart across the meridian enters the construction. The relation
  with DEC-296 is `twist`: in a chart `χ'` across the open meridian the gluing is the identity on
  `F < F₀` and `P_λ` on `F > F₀`, DEC-296's rule. **Not proved**: a global HS-isomorphism between
  the regular part `completed ∖ {x̄, ȳ}` and DEC-296's `GX.PosposGlue.Space`.
* **(b) P versus P⁻¹: fixed.** The link of record is `ℝ/⟨δ² g⟩` with `g` the lift with a fixed
  point of `P_λ` (`GX.PosposLink.gammaPar λ`), in `HSPosposGlue`'s convention and with `θ` oriented.
* **(c) Not decided.** Which sign of `λ` is the printed « positive way » (l.2167–2168, the author's;
  N56 § 5 (c), N57 § 9); both signs are stated. The foliations, closed leaves and causality of the
  completed surface (l.2167–2171) are not here (T-bbs-pospos-leaf-return, T-bbs-pospos-surgery).
* **(d) Terminology** as in `GX.BBS.HSPosposLink` SCOPE (c): « positive tachyons » (l.2167) read as
  light-like singularities of degree `2`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`normal_exists_closure_subset`, `SeparatedNhds.of_isCompact_isCompact`, `Real.tan_arcsin`,
`Real.strictMonoOn_tan`, `Real.strictMonoOn_arcsin`, `IsOpenEmbedding.of_continuous_injective_isOpenMap`;
builds on the strict `GX.BBS.HSPosposLink` (and through it `GX.BBS.HSPosposGlue`,
`GX.BBS.BiSuspQuotient`, `GX.BBS.KStructureGlue`, `GX.BBS.HSSuspension`, `GX.BBS.HSTorusModel`),
`GX.BBS.PositiveEvery` (`isApexLink_south`, and through it `GX.BBS.HSApexDegree`) and
`GX.BBS.HSCausal`; lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposComplete

open PosposGlue PosposLink

/-! ## 1. The band about the closed leaf -/

section Band

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus}

/-- **The band** `{σ ∈ Ω | |F σ − F₀| < ζ}` about the closed leaf: on it the projection to the
torus is injective. -/
def band (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : Set (HS 2) :=
  (hsTorusOmega : Set (HS 2)) ∩
    hsTorusF ⁻¹' Ioo (hsTorusF (u₀ : HS 2) - ζ) (hsTorusF (u₀ : HS 2) + ζ)

theorem isOpen_band (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : IsOpen (band ζ u₀) :=
  continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen isOpen_Ioo

theorem band_subset_omega : band ζ u₀ ⊆ hsTorusOmega := fun _ h => h.1

theorem closure_leaf_subset_band (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    closure (leaf u₀) ⊆ band ζ u₀ := fun σ hσ =>
  ⟨closure_leaf_subset_omega hu₀ hσ, by
    show hsTorusF σ ∈ Ioo _ _
    rw [hsTorusF_of_mem_closure_leaf hσ]
    exact ⟨by linarith, by linarith⟩⟩

/-- `F` on the band, read in the torus. -/
theorem logF_mk_mem {σ : HS 2} (h : σ ∈ band ζ u₀) :
    |HSTorus.logF (HSTorus.mk ζ σ h.1) - hsTorusF (u₀ : HS 2)| < ζ :=
  abs_lt.2 ⟨by have := h.2.1; simp only [HSTorus.logF, HSTorus.val_mk]; linarith,
    by have := h.2.2; simp only [HSTorus.logF, HSTorus.val_mk]; linarith⟩

/-- **The projection to the torus is injective on the band.** -/
theorem eq_of_orbitMk_eq (hζ : 0 < ζ) {σ τ : HS 2} (hσ : σ ∈ band ζ u₀) (hτ : τ ∈ band ζ u₀)
    (h : orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ hσ.1) =
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ τ hτ.1)) : σ = τ := by
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq h
  have hl := HSTorus.logF_smul n (HSTorus.mk ζ σ hσ.1)
  rw [hn] at hl
  have h1 := abs_lt.1 (logF_mk_mem hσ)
  have h2 := abs_lt.1 (logF_mk_mem hτ)
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  have := congrArg HSTorus.val hn
  simp only [HSTorus.val_mk] at this
  exact this

/-- **A point of the band over the closed leaf `K` is on the closed leaf.** -/
theorem mem_closure_leaf_of_mem_K (hζ : 0 < ζ) {σ : HS 2} (hσ : σ ∈ band ζ u₀)
    (h : orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ hσ.1) ∈ K ζ u₀) : σ ∈ closure (leaf u₀) := by
  obtain ⟨y, hy, hyx⟩ := h
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq hyx
  have hl := HSTorus.logF_smul n y
  rw [hn] at hl
  have hy0 : HSTorus.logF y = hsTorusF (u₀ : HS 2) := hsTorusF_of_mem_closure_leaf hy
  have h1 := abs_lt.1 (logF_mk_mem hσ)
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  rw [hn] at hy
  exact hy

end Band

/-! ## 2. The cut-open cone chart and the neighbourhood `N` of the closed meridian -/

section Cut

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **A cut-open cone chart of `𝔢(L)` onto `HS² ∖ closure ℓ`**: developing data `Δ`, a chart `c`
of the maximal atlas of `L`, and the base `m` of a closed meridian, such that the cone chart
`Δ.cone c` has source `𝔢(L)` minus the closed meridian over `m` and target `HS²` minus the closed
leaf `closure ℓ` (`GX.PosposLink.pospos_link` provides one at `x = −u₀`). -/
structure CutChart (C : GammaLinkCircle L) (u₀ : HS.piece 2 .bdPlus) where
  /-- the developing data -/
  Δ : C.DevData
  /-- the cut-open chart of `L` -/
  c : OpenPartialHomeomorph L (Link C.pt)
  hc : c ∈ C.maxAtlas
  /-- the point of `L` over which `𝔢(L)` is cut -/
  m : L
  source_eq : (Δ.cone c hc).source = (meridian m)ᶜ
  target_eq : (Δ.cone c hc).target = (closure (leaf u₀))ᶜ

namespace CutChart

variable {u₀ : HS.piece 2 .bdPlus} (D : CutChart C u₀)

/-- The cone chart `χ = Δ.cone c`. -/
abbrev χ : OpenPartialHomeomorph (BiSusp L) (HS 2) := D.Δ.cone D.c D.hc

theorem χ_mem : D.χ ∈ D.Δ.suspAtlas := D.Δ.cone_mem_suspAtlas D.hc

/-- `χ.symm` maps a closed set of its target onto a closed set. -/
theorem isClosed_symm_image {F : Set (HS 2)} (hF : IsClosed F) (hFt : F ⊆ D.χ.target) :
    IsClosed (D.χ.symm '' F) := by
  haveI := C.t2Space_susp
  exact ((hF.isCompact).image_of_continuousOn (D.χ.continuousOn_symm.mono hFt)).isClosed

variable {ζ : ℝ} (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))

include hζ hu₀ in
theorem compl_band_subset_target : (band ζ u₀)ᶜ ⊆ D.χ.target := by
  intro σ hσ
  rw [D.target_eq]
  exact fun h => hσ (closure_leaf_subset_band hζ hu₀ h)

/-- **`N`, an open neighbourhood of the closed meridian in `𝔢(L)`**: the complement of
`χ⁻¹(HS² ∖ band)`, closed because `HS² ∖ band` is a compact subset of the target of `χ`. -/
def N : Opens (BiSusp L) :=
  ⟨(D.χ.symm '' (band ζ u₀)ᶜ)ᶜ,
    (D.isClosed_symm_image (isOpen_band ζ u₀).isClosed_compl
      (D.compl_band_subset_target hζ hu₀)).isOpen_compl⟩

theorem mem_N_iff {z : BiSusp L} : z ∈ D.N hζ hu₀ ↔ z ∉ D.χ.symm '' (band ζ u₀)ᶜ := Iff.rfl

/-- The closed meridian lies in `N`. -/
theorem meridian_subset_N : meridian D.m ⊆ D.N hζ hu₀ := by
  rintro z hz ⟨σ, hσ, rfl⟩
  have := D.χ.map_target (D.compl_band_subset_target hζ hu₀ hσ)
  rw [D.source_eq] at this
  exact this hz

/-- **`W = N ∖ meridian`**, the part of `N` in the source of `χ`. -/
def W : Opens (BiSusp L) := D.N hζ hu₀ ⊓ ⟨D.χ.source, D.χ.open_source⟩

theorem W_le_N : D.W hζ hu₀ ≤ D.N hζ hu₀ := inf_le_left

theorem mem_source_of_mem_W {z : BiSusp L} (hz : z ∈ D.W hζ hu₀) : z ∈ D.χ.source := hz.2

/-- `χ` maps `W` into the band. -/
theorem χ_mem_band {z : BiSusp L} (hz : z ∈ D.W hζ hu₀) : D.χ z ∈ band ζ u₀ := by
  by_contra h
  exact hz.1 ⟨D.χ z, h, D.χ.left_inv hz.2⟩

/-- `χ` maps `W` off the closed leaf. -/
theorem χ_notMem_closure {z : BiSusp L} (hz : z ∈ D.W hζ hu₀) : D.χ z ∉ closure (leaf u₀) := by
  have := D.χ.map_source hz.2
  rw [D.target_eq] at this
  exact this

/-- **`Q : W → Ω`**, `z ↦ χ z`. -/
def Q (z : D.W hζ hu₀) : HSTorus ζ := HSTorus.mk ζ (D.χ z) (D.χ_mem_band hζ hu₀ z.2).1

/-- **`π ∘ χ : W → T`.** -/
def piQ (z : D.W hζ hu₀) : Tor ζ := orbitMk (Multiplicative ℤ) (D.Q hζ hu₀ z)

theorem continuous_Q : Continuous (D.Q hζ hu₀) :=
  HSTorus.isEmbedding_val.continuous_iff.2
    (D.χ.continuousOn.comp_continuous continuous_subtype_val fun z => z.2.2)

theorem isOpenMap_Q : IsOpenMap (D.Q hζ hu₀) := by
  intro U hU
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  have hO : IsOpen (D.χ '' (U' ∩ D.W hζ hu₀)) :=
    D.χ.isOpen_image_of_subset_source (hU'.inter (D.W hζ hu₀).isOpen) fun _ h => h.2.2
  have he : D.Q hζ hu₀ '' (Subtype.val ⁻¹' U') = HSTorus.val ⁻¹' (D.χ '' (U' ∩ D.W hζ hu₀)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, z.2⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzW⟩, hzx⟩
      exact ⟨⟨z, hzW⟩, hz, HSTorus.ext hzx⟩
  rw [he]
  exact hO.preimage HSTorus.continuous_val

theorem injective_piQ : Function.Injective (D.piQ hζ hu₀) := by
  intro z z' h
  have := eq_of_orbitMk_eq hζ (D.χ_mem_band hζ hu₀ z.2) (D.χ_mem_band hζ hu₀ z'.2) h
  exact Subtype.ext (D.χ.injOn z.2.2 z'.2.2 this)

theorem isOpenEmbedding_piQ : IsOpenEmbedding (D.piQ hζ hu₀) :=
  .of_continuous_injective_isOpenMap (continuous_quot_mk.comp (D.continuous_Q hζ hu₀))
    (D.injective_piQ hζ hu₀)
    ((isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ)).comp
      (D.isOpenMap_Q hζ hu₀))

theorem piQ_notMem_K (z : D.W hζ hu₀) : D.piQ hζ hu₀ z ∉ K ζ u₀ := fun h =>
  D.χ_notMem_closure hζ hu₀ z.2 (mem_closure_leaf_of_mem_K hζ (D.χ_mem_band hζ hu₀ z.2) h)

/-- **The gluing map `j₁ : W → M₁`** (the torus minus the closed leaf), `π ∘ χ`. -/
def j₁ (z : D.W hζ hu₀) : M₁ hζ hu₀ := ⟨D.piQ hζ hu₀ z, D.piQ_notMem_K hζ hu₀ z⟩

/-- **The gluing map `j₂ : W → N`**, the inclusion. -/
abbrev j₂ : D.W hζ hu₀ → D.N hζ hu₀ := opensIncl (D.W_le_N hζ hu₀)

/-- A point of the band off the closed leaf is `χ` of a point of `W`. -/
theorem symm_mem_W {σ : HS 2} (hσ : σ ∈ band ζ u₀) (hℓ : σ ∉ closure (leaf u₀)) :
    D.χ.symm σ ∈ D.W hζ hu₀ := by
  have ht : σ ∈ D.χ.target := by rw [D.target_eq]; exact hℓ
  refine ⟨?_, D.χ.map_target ht⟩
  rintro ⟨τ, hτ, he⟩
  have hτt := D.compl_band_subset_target hζ hu₀ hτ
  exact hτ (D.χ.symm.injOn hτt ht he ▸ hσ)

theorem nonempty_W : Nonempty (D.W hζ hu₀) := by
  have hm := boost_leafPt0_mem_VMinus hζ hu₀
  have hb : HS.boost (1 : Fin 2) (-(ζ / 4)) • leafPt0 u₀ ∈ band ζ u₀ :=
    ⟨strip_subset_omega _ _ hm, hm.2.2.1, by linarith [hm.2.2.2]⟩
  have hℓ : HS.boost (1 : Fin 2) (-(ζ / 4)) • leafPt0 u₀ ∉ closure (leaf u₀) := fun h =>
    (hm.2.2.2).ne (hsTorusF_of_mem_closure_leaf h)
  exact ⟨⟨_, D.symm_mem_W hζ hu₀ hb hℓ⟩⟩

theorem notMem_poles_of_mem_W {z : BiSusp L} (hz : z ∈ D.W hζ hu₀) : z ∉ BiSusp.poles L :=
  D.Δ.suspStructure.toChart.notMem_sing_of_mem_chartSource D.χ_mem hz.2

theorem isOpenEmbedding_j₁ : IsOpenEmbedding (D.j₁ hζ hu₀) :=
  .of_continuous_injective_isOpenMap ((D.isOpenEmbedding_piQ hζ hu₀).continuous.subtype_mk _)
    (fun _ _ h => D.injective_piQ hζ hu₀ (congrArg Subtype.val h))
    ((D.isOpenEmbedding_piQ hζ hu₀).isOpenMap.codRestrict (s := (M₁ hζ hu₀ : Set (Tor ζ)))
      (D.piQ_notMem_K hζ hu₀))

/-- **`B`**: the structure of `𝔢(L)` restricted to `W`. -/
abbrev B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (D.W hζ hu₀) :=
  D.Δ.suspStructure.toChart.restrictOpens (D.W hζ hu₀)

/-- **`A₂`**: the structure of `𝔢(L)` restricted to `N`. -/
abbrev A₂ : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (D.N hζ hu₀) :=
  D.Δ.suspStructure.toChart.restrictOpens (D.N hζ hu₀)

/-- **`j₁` is an embedding of structures** `B → A₁`: near every point it reads as `π ∘ χ`, and
`π` is a local HS-isomorphism while `χ` is a chart of `𝔢(L)`. -/
theorem isIsoEmbedding_j₁ : (D.B hζ hu₀).IsIsoEmbedding (A₁ hζ hu₀) (D.j₁ hζ hu₀) := by
  haveI := D.nonempty_W hζ hu₀
  haveI : Nonempty (M₁ hζ hu₀) := ⟨D.j₁ hζ hu₀ (Classical.arbitrary _)⟩
  refine SingularChartStructure.IsIsoEmbedding.of_comp (b := Subtype.val)
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (M₁ hζ hu₀)) ?_
    (D.isOpenEmbedding_j₁ hζ hu₀)
  refine SingularChartStructure.isIsoEmbedding_of_forall (j := D.piQ hζ hu₀)
    (D.isOpenEmbedding_piQ hζ hu₀) (fun w => ?_) (fun w _ b hb hwb e he hwe => ?_)
  · have h1 : D.piQ hζ hu₀ w ∉ (hsTorusQuotient hζ).toChart.sing := by
      simp
    have h2 : w ∉ (D.B hζ hu₀).sing := D.notMem_poles_of_mem_W hζ hu₀ w.2
    exact iff_of_false h1 h2
  · obtain ⟨b₀, hb₀, hn, rfl⟩ := hb
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hwb
    obtain ⟨g₀, hg₀⟩ := D.Δ.suspAtlas_eventually_eq_smul D.χ_mem hb₀ ⟨w.2.2, hwb⟩
    obtain ⟨ψ, hxψ, hψ, hiso⟩ := exists_isIso_hsTorusQuotient hζ (D.Q hζ hu₀ w)
    obtain ⟨g, hg⟩ := hiso.2 (D.Q hζ hu₀ w) hxψ (by simp [hsTorusStructure_sing])
      (hsTorusChart ζ (D.Q hζ hu₀ w)) (hsTorusChart_mem ζ _)
      (by rw [hsTorusChart_source]; trivial) e he (by rw [hψ]; exact hwe)
    refine ⟨g * ((g₀ : Causal.Flat.lorentz 2))⁻¹, ?_⟩
    filter_upwards [(D.continuous_Q hζ hu₀).continuousAt.eventually hg,
      continuous_subtype_val.continuousAt.eventually hg₀] with w' h1 h2
    rw [hψ] at h1
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    show _ = (g * ((g₀ : Causal.Flat.lorentz 2))⁻¹) • b₀ (w' : BiSusp L)
    rw [h2, mul_smul]
    change _ = g • (((g₀ : Causal.Flat.lorentz 2))⁻¹ • ((g₀ : Causal.Flat.lorentz 2) • D.χ w'))
    rw [inv_smul_smul]
    exact h1

theorem isIsoEmbedding_j₂ : (D.B hζ hu₀).IsIsoEmbedding (D.A₂ hζ hu₀) (D.j₂ hζ hu₀) :=
  haveI := D.nonempty_W hζ hu₀
  SingularChartStructure.isIsoEmbedding_opensIncl _ (D.W_le_N hζ hu₀)

/-! ### The completed surface -/

/-- **The completed surface**: the torus minus the closed leaf, `M₁`, glued with the neighbourhood
`N` of the closed meridian of `𝔢(L)` along `W = N ∖ meridian`, by `π ∘ χ` and the inclusion. -/
abbrev Space : Type := Causal.Gluing (D.j₁ hζ hu₀) (D.j₂ hζ hu₀)

/-- The glued `(SO₀(1,2), HS²)`-structure. -/
def glued : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (D.Space hζ hu₀) :=
  SingularChartStructure.glue (D.isIsoEmbedding_j₁ hζ hu₀) (D.isIsoEmbedding_j₂ hζ hu₀)

/-- **The completed surgered surface**, read back as a singular HS-structure (DEC-281's bridge). -/
def completed : SingularHSStructure (D.Space hζ hu₀) :=
  SingularHSStructure.ofChart (D.glued hζ hu₀)

theorem mk_zero_mem_meridian (σ : L) :
    BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ ∈ meridian D.m :=
  ⟨⟨0, le_rfl, Real.pi_pos.le⟩, BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem mk_pi_mem_meridian (σ : L) :
    BiSusp.mk σ ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ ∈ meridian D.m :=
  ⟨⟨Real.pi, Real.pi_pos.le, le_rfl⟩, BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

theorem north_mem_N : @BiSusp.north L C.nonempty ∈ D.N hζ hu₀ :=
  D.meridian_subset_N hζ hu₀ (D.mk_zero_mem_meridian _)

theorem south_mem_N : @BiSusp.south L C.nonempty ∈ D.N hζ hu₀ :=
  D.meridian_subset_N hζ hu₀ (D.mk_pi_mem_meridian _)

/-- **`x̄`**: the apex `p̄` of `𝔢(L)` in the completed surface (the photon `x = −u₀`). -/
def xBar : D.Space hζ hu₀ :=
  Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) ⟨@BiSusp.north L C.nonempty, D.north_mem_N hζ hu₀⟩

/-- **`ȳ`**: the apex `−p̄` of `𝔢(L)` in the completed surface (the photon `y = u₀`). -/
def yBar : D.Space hζ hu₀ :=
  Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) ⟨@BiSusp.south L C.nonempty, D.south_mem_N hζ hu₀⟩

/-- **The completed surface is Hausdorff.** -/
theorem t2Space : T2Space (D.Space hζ hu₀) := by
  haveI := t2Space_hsTorusOrbits hζ
  haveI := C.t2Space_susp
  refine (SingularChartStructure.t2Space_glue_iff (D.isIsoEmbedding_j₁ hζ hu₀)
    (D.isIsoEmbedding_j₂ hζ hu₀)).2 ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨-, hy, hn⟩
  -- `y` lies on the closed meridian
  have hyW : (y : BiSusp L) ∉ D.χ.source := by
    intro hys
    rw [(isOpenEmbedding_opensIncl (D.W_le_N hζ hu₀)).isOpen_range.frontier_eq] at hy
    exact hy.2 ⟨⟨y, ⟨y.2, hys⟩⟩, rfl⟩
  -- separate `x` from the closed leaf `K`
  have hxK : (x : Tor ζ) ∉ K ζ u₀ := x.2
  obtain ⟨U, U', hU, hU', hxU, hKU', hd⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton (isCompact_K (ζ := ζ) hu₀) (disjoint_singleton_left.2 hxK)
  set O' : Set (HS 2) := HSTorus.val '' (orbitMk (Multiplicative ℤ) ⁻¹' U') with hO'_def
  have hval : IsOpenMap (HSTorus.val : HSTorus ζ → HS 2) :=
    hsTorusOmega.isOpen.isOpenMap_subtype_val
  have hO' : IsOpen O' := hval _ (hU'.preimage continuous_quot_mk)
  have hℓO' : closure (leaf u₀) ⊆ O' := fun σ hσ =>
    ⟨HSTorus.mk ζ σ (closure_leaf_subset_omega hu₀ hσ), hKU' ⟨_, hσ, rfl⟩, rfl⟩
  have hO't : O'ᶜ ⊆ D.χ.target := by rw [D.target_eq]; exact compl_subset_compl.2 hℓO'
  set N' : Set (BiSusp L) := (D.χ.symm '' O'ᶜ)ᶜ with hN'_def
  have hN' : IsOpen N' := (D.isClosed_symm_image hO'.isClosed_compl hO't).isOpen_compl
  have hyN' : (y : BiSusp L) ∈ N' := by
    rintro ⟨σ, hσ, he⟩
    exact hyW (he ▸ D.χ.map_target (hO't hσ))
  have hV : (Subtype.val : M₁ hζ hu₀ → Tor ζ) ⁻¹' U ∈ 𝓝 x :=
    (hU.preimage continuous_subtype_val).mem_nhds (hxU rfl)
  have hV' : (Subtype.val : D.N hζ hu₀ → BiSusp L) ⁻¹' N' ∈ 𝓝 y :=
    (hN'.preimage continuous_subtype_val).mem_nhds hyN'
  obtain ⟨w, hw1, hw2⟩ := hn _ hV _ hV'
  have hw2' : (w : BiSusp L) ∈ N' := hw2
  have hwO' : D.χ w ∈ O' := by
    by_contra h
    exact hw2' ⟨_, h, D.χ.left_inv w.2.2⟩
  obtain ⟨τ, hτ, hτe⟩ := hwO'
  have hτQ : τ = D.Q hζ hu₀ w := HSTorus.ext hτe
  have : D.piQ hζ hu₀ w ∈ U' := by
    rw [piQ, ← hτQ]; exact hτ
  exact Set.disjoint_left.1 hd hw1 this

/-- **The completed surface is compact.** -/
theorem compactSpace : CompactSpace (D.Space hζ hu₀) := by
  haveI := t2Space_hsTorusOrbits hζ
  haveI := compactSpace_hsTorusOrbits hζ
  haveI := C.t2Space_susp
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  -- an open `O₁` with `closure ℓ ⊆ O₁ ⊆ closure O₁ ⊆ band`
  obtain ⟨O₁, hO₁, hℓO₁, hcl⟩ := normal_exists_closure_subset isClosed_closure
    (isOpen_band ζ u₀) (closure_leaf_subset_band hζ hu₀)
  set U : Set (HS 2) := (closure O₁)ᶜ with hU_def
  have hUt : U ⊆ D.χ.target := by
    rw [D.target_eq]; exact compl_subset_compl.2 (hℓO₁.trans subset_closure)
  have hUo : IsOpen (D.χ.symm '' U) := by
    rw [D.χ.symm_image_eq_source_inter_preimage hUt]
    exact D.χ.isOpen_inter_preimage isClosed_closure.isOpen_compl
  -- the compact piece of `N`
  set KN : Set (BiSusp L) := (D.χ.symm '' U)ᶜ with hKN_def
  have hKN : IsCompact KN := hUo.isClosed_compl.isCompact
  have hKNN : KN ⊆ D.N hζ hu₀ := by
    intro z hz hz'
    apply hz
    obtain ⟨σ, hσ, rfl⟩ := hz'
    exact ⟨σ, fun h => hσ (hcl h), rfl⟩
  -- the compact piece of `M₁`
  set KM : Set (Tor ζ) := (orbitMk (Multiplicative ℤ) '' (HSTorus.val ⁻¹' O₁))ᶜ with hKM_def
  have hKM : IsCompact KM :=
    ((isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ)) _
      (hO₁.preimage HSTorus.continuous_val)).isClosed_compl.isCompact
  have hKMM : KM ⊆ M₁ hζ hu₀ := by
    rintro t ht ⟨y, hy, rfl⟩
    exact ht ⟨y, hℓO₁ hy, rfl⟩
  have hKM' : IsCompact ((Subtype.val : M₁ hζ hu₀ → Tor ζ) ⁻¹' KM) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hKMM)).2 hKM
  have hKN' : IsCompact ((Subtype.val : D.N hζ hu₀ → BiSusp L) ⁻¹' KN) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hKNN)).2 hKN
  refine ⟨?_⟩
  have hcov : (univ : Set (D.Space hζ hu₀)) =
      Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) '' (Subtype.val ⁻¹' KM) ∪
        Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) '' (Subtype.val ⁻¹' KN) := by
    refine (eq_univ_of_forall fun z => ?_).symm
    rcases Causal.Gluing.exists_ι z with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · by_cases hm : (m : Tor ζ) ∈ KM
      · exact Or.inl ⟨m, hm, rfl⟩
      · right
        obtain ⟨τ, hτ, hτm⟩ := not_not.1 hm
        have hσb : τ.val ∈ band ζ u₀ := hcl (subset_closure hτ)
        have hσℓ : τ.val ∉ closure (leaf u₀) := fun h => m.2 (hτm ▸ ⟨τ, h, rfl⟩)
        have hn := D.symm_mem_W hζ hu₀ hσb hσℓ
        have ht : τ.val ∈ D.χ.target := by rw [D.target_eq]; exact hσℓ
        have hnK : D.χ.symm τ.val ∈ KN := by
          rintro ⟨σ', hσ', he⟩
          have := D.χ.symm.injOn (hUt hσ') ht he
          exact hσ' (this ▸ subset_closure hτ)
        refine ⟨⟨_, hKNN hnK⟩, hnK, ?_⟩
        have hj : D.j₁ hζ hu₀ ⟨_, hn⟩ = m := by
          apply Subtype.ext
          show orbitMk (Multiplicative ℤ) (D.Q hζ hu₀ ⟨_, hn⟩) = m
          rw [← hτm]
          congr 1
          exact HSTorus.ext (D.χ.right_inv ht)
        rw [← hj, Causal.Gluing.ι₁_j₁]
    · by_cases hn : (n : BiSusp L) ∈ KN
      · exact Or.inr ⟨n, hn, rfl⟩
      · left
        obtain ⟨σ, hσU, hσn⟩ := not_not.1 hn
        have hnW : (n : BiSusp L) ∈ D.W hζ hu₀ := ⟨n.2, hσn ▸ D.χ.map_target (hUt hσU)⟩
        set w : D.W hζ hu₀ := ⟨n, hnW⟩
        have hχw : D.χ w = σ := by
          show D.χ n = σ
          rw [← hσn, D.χ.right_inv (hUt hσU)]
        refine ⟨D.j₁ hζ hu₀ w, ?_, ?_⟩
        · rintro ⟨τ, hτ, hτe⟩
          have hτb : τ.val ∈ band ζ u₀ := hcl (subset_closure hτ)
          have := eq_of_orbitMk_eq hζ hτb (D.χ_mem_band hζ hu₀ w.2) hτe
          rw [hχw] at this
          exact hσU (this ▸ subset_closure hτ)
        · rw [Causal.Gluing.ι₁_j₁]
          rfl
  rw [hcov]
  exact (hKM'.image Causal.Gluing.continuous_ι₁).union (hKN'.image Causal.Gluing.continuous_ι₂)

/-- **Its singular set is `{x̄, ȳ}`.** -/
theorem completed_sing : (D.completed hζ hu₀).sing = {D.xBar hζ hu₀, D.yBar hζ hu₀} := by
  haveI := C.nonempty
  ext z
  simp only [completed, SingularHSStructure.ofChart_sing, glued,
    SingularChartStructure.glue_sing, SingularChartStructure.restrictOpens_sing,
    SingularHSStructure.toChart_sing, hsTorusQuotient_sing, preimage_empty, image_empty,
    empty_union, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y : BiSusp L) ∈ ({BiSusp.north L, BiSusp.south L} : Set (BiSusp L)) := by
      rw [← BiSusp.poles_eq]; exact hy
    rcases hy' with h | h
    · left; exact congrArg _ (Subtype.ext h)
    · right; exact congrArg _ (Subtype.ext h)
  · have hn : (BiSusp.north L) ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inl rfl
    have hs : (BiSusp.south L) ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inr rfl
    rintro (rfl | rfl)
    · exact ⟨_, hn, rfl⟩
    · exact ⟨_, hs, rfl⟩

theorem xBar_ne_yBar : D.xBar hζ hu₀ ≠ D.yBar hζ hu₀ := by
  haveI := C.nonempty
  intro h
  have := Causal.Gluing.injective_ι₂ (D.isOpenEmbedding_j₁ hζ hu₀).injective
    (isOpenEmbedding_opensIncl (D.W_le_N hζ hu₀)).injective h
  exact BiSusp.north_ne_south (congrArg Subtype.val this)

/-- **The apex chart**: `ι₂⁻¹` followed by the inclusion `N → 𝔢(L)`. -/
def apexChart : OpenPartialHomeomorph (D.Space hζ hu₀) (BiSusp L) :=
  haveI : Nonempty (D.N hζ hu₀) := ⟨⟨_, D.north_mem_N hζ hu₀⟩⟩
  ((SingularChartStructure.isOpenEmbedding_glue_ι₂ (D.isIsoEmbedding_j₁ hζ hu₀)
    (D.isIsoEmbedding_j₂ hζ hu₀)).toOpenPartialHomeomorph _).symm.trans
    ((D.N hζ hu₀).openPartialHomeomorphSubtypeCoe ⟨⟨_, D.north_mem_N hζ hu₀⟩⟩)

theorem mem_apexChart_source (n : D.N hζ hu₀) :
    Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) n ∈ (D.apexChart hζ hu₀).source := by
  rw [apexChart, OpenPartialHomeomorph.trans_source]
  refine ⟨by
    rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self _, ?_⟩
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
  trivial

theorem apexChart_apply (n : D.N hζ hu₀) :
    D.apexChart hζ hu₀ (Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) n) = n := by
  rw [apexChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]

/-- **The apex chart is an HS-isomorphism** onto an open set of `𝔢(L)`. -/
theorem isIso_apexChart : (D.completed hζ hu₀).IsIso D.Δ.suspStructure (D.apexChart hζ hu₀) := by
  haveI : Nonempty (D.N hζ hu₀) := ⟨⟨_, D.north_mem_N hζ hu₀⟩⟩
  have h₂ := SingularChartStructure.isIso_glue_ι₂ (D.isIsoEmbedding_j₁ hζ hu₀)
    (D.isIsoEmbedding_j₂ hζ hu₀)
  have h₂' : (SingularHSStructure.ofChart (D.A₂ hζ hu₀)).IsIso (D.completed hζ hu₀) _ := h₂
  have h₃ := D.Δ.suspStructure.isIso_restrictTo (D.N hζ hu₀) ⟨⟨_, D.north_mem_N hζ hu₀⟩⟩
  exact h₂'.symm.trans h₃

/-- **Transport of an apex link** along an HS-isomorphism. -/
theorem _root_.GX.SingularHSStructure.IsApexLink.of_isIso {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] {A : SingularHSStructure M} {A' : SingularHSStructure M'}
    {φ : OpenPartialHomeomorph M M'} (hφ : A.IsIso A' φ) {x : M} (hx : x ∈ φ.source)
    {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} (h : A'.IsApexLink (φ x) C') :
    A.IsApexLink x C' := by
  obtain ⟨Δ', ψ, hψ, hiso, ht⟩ := h
  exact ⟨Δ', φ.trans ψ, ⟨hx, hψ⟩, hφ.trans hiso, ht⟩

/-- **`x̄` has the link `L` at `p̄`.** -/
theorem isApexLink_xBar : (D.completed hζ hu₀).IsApexLink (D.xBar hζ hu₀) C := by
  haveI := C.nonempty
  refine SingularHSStructure.IsApexLink.of_isIso (D.isIso_apexChart hζ hu₀)
    (D.mem_apexChart_source hζ hu₀ ⟨_, D.north_mem_N hζ hu₀⟩) ?_
  rw [apexChart_apply]
  exact D.Δ.isApexLink_north

/-- **`ȳ` has the link `L⁻` (`C.antipode`) at `p̄`.** -/
theorem isApexLink_yBar : (D.completed hζ hu₀).IsApexLink (D.yBar hζ hu₀) C.antipode := by
  haveI := C.nonempty
  refine SingularHSStructure.IsApexLink.of_isIso (D.isIso_apexChart hζ hu₀)
    (D.mem_apexChart_source hζ hu₀ ⟨_, D.south_mem_N hζ hu₀⟩) ?_
  rw [apexChart_apply]
  exact D.Δ.isApexLink_south

theorem mem_apexChart_source_of_mem_sing {x : D.Space hζ hu₀}
    (hx : x ∈ (D.completed hζ hu₀).sing) : x ∈ (D.apexChart hζ hu₀).source := by
  rw [completed_sing] at hx
  rcases hx with rfl | rfl
  · exact D.mem_apexChart_source hζ hu₀ _
  · exact D.mem_apexChart_source hζ hu₀ _

/-- **A singular HS-surface**: Hausdorff, locally `ℝ²` (an HS-chart at a regular point, the apex
chart at `x̄`, `ȳ`), with the finite singular set `{x̄, ȳ}` and HS-isomorphisms onto
neighbourhoods of the apices of `𝔢(L)`. -/
theorem isSingularHSSurface : IsSingularHSSurface (D.Space hζ hu₀) (D.completed hζ hu₀) := by
  haveI := D.t2Space hζ hu₀
  refine ⟨⟨inferInstance, fun x => ?_⟩, ?_, fun x hx => ⟨L, inferInstance, C, D.Δ,
    D.apexChart hζ hu₀, D.mem_apexChart_source_of_mem_sing hζ hu₀ hx, D.isIso_apexChart hζ hu₀⟩⟩
  · by_cases hx : x ∈ (D.completed hζ hu₀).sing
    · have h1 := D.mem_apexChart_source_of_mem_sing hζ hu₀ hx
      obtain ⟨e₂, h₂⟩ := C.isTopologicalSurface_susp.exists_chart (D.apexChart hζ hu₀ x)
      exact ⟨(D.apexChart hζ hu₀).trans e₂, by
        rw [OpenPartialHomeomorph.trans_source]; exact ⟨h1, h₂⟩⟩
    · obtain ⟨e, -, hxe⟩ := (D.completed hζ hu₀).exists_chart hx
      obtain ⟨e₂, h₂⟩ := isTopologicalSurface_hs2.exists_chart (e x)
      exact ⟨e.trans e₂, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxe, h₂⟩⟩
  · have hfin : (D.completed hζ hu₀).sing.Finite := by
      rw [completed_sing]; exact Set.toFinite _
    haveI := hfin.to_subtype
    infer_instance

/-- **No singularity of degree `≥ 4`** when `L` has degree `< 4`. -/
theorem noHighDegree (h : ¬ C.linkType.IsHighDegree) :
    ∀ x ∈ (D.completed hζ hu₀).sing, ¬ (D.completed hζ hu₀).HasHighDegreeAt x := by
  intro x hx hh
  rw [completed_sing] at hx
  rcases hx with rfl | rfl
  · exact h (hh.forall (D.isApexLink_xBar hζ hu₀))
  · have := hh.forall (D.isApexLink_yBar hζ hu₀)
    rw [GammaLinkCircle.linkType_antipode, LinkType.isHighDegree_iff,
      LinkType.degree_antipode, ← LinkType.isHighDegree_iff] at this
    exact h this

/-- **The completion, all of it**: a compact Hausdorff singular HS-surface whose singular set is the
two points `x̄ ≠ ȳ`, linked at `p̄` by `L` and by `L⁻`; with no singularity of degree `≥ 4` when `L`
has degree `< 4`; `M₁` (the torus minus the closed leaf) and `N` embed by `ι₁`, `ι₂`. -/
theorem completed_spec (h : ¬ C.linkType.IsHighDegree) :
    CompactSpace (D.Space hζ hu₀) ∧ T2Space (D.Space hζ hu₀) ∧
      IsSingularHSSurface (D.Space hζ hu₀) (D.completed hζ hu₀) ∧
      (D.completed hζ hu₀).sing = {D.xBar hζ hu₀, D.yBar hζ hu₀} ∧
      D.xBar hζ hu₀ ≠ D.yBar hζ hu₀ ∧
      (D.completed hζ hu₀).IsApexLink (D.xBar hζ hu₀) C ∧
      (D.completed hζ hu₀).IsApexLink (D.yBar hζ hu₀) C.antipode ∧
      (∀ x ∈ (D.completed hζ hu₀).sing, ¬ (D.completed hζ hu₀).HasHighDegreeAt x) ∧
      (A₁ hζ hu₀).IsIsoEmbedding (D.glued hζ hu₀)
        (Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀)) ∧
      (D.A₂ hζ hu₀).IsIsoEmbedding (D.glued hζ hu₀)
        (Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀)) := by
  haveI := D.nonempty_W hζ hu₀
  haveI : Nonempty (M₁ hζ hu₀) := ⟨D.j₁ hζ hu₀ (Classical.arbitrary _)⟩
  haveI : Nonempty (D.N hζ hu₀) := ⟨D.j₂ hζ hu₀ (Classical.arbitrary _)⟩
  exact ⟨D.compactSpace hζ hu₀, D.t2Space hζ hu₀, D.isSingularHSSurface hζ hu₀,
    D.completed_sing hζ hu₀, D.xBar_ne_yBar hζ hu₀, D.isApexLink_xBar hζ hu₀,
    D.isApexLink_yBar hζ hu₀, D.noHighDegree hζ hu₀ h,
    SingularChartStructure.isIsoEmbedding_glue_ι₁ _ _,
    SingularChartStructure.isIsoEmbedding_glue_ι₂ _ _⟩

end CutChart

end Cut

/-! ## 3. The chart across the meridian and the twist -/

section LocChart

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- `E` on an open interval. -/
def eJ (E : ℝ → L) (a b : ℝ) (s : Ioo a b) : L := E s

/-- The developing map on an open interval. -/
def dJ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D : ℝ → ℝ) (a b : ℝ) (s : Ioo a b) : Link C.pt :=
  linkCover C.pt θ (D s)

theorem isOpenEmbedding_eJ (h : C.IsLiftedDev θ E D f) {a b : ℝ} (hab : b ≤ a + 1) :
    IsOpenEmbedding (eJ E a b) := by
  refine .of_continuous_injective_isOpenMap
    (h.1.isCoveringMap.continuous.comp continuous_subtype_val) ?_ ?_
  · intro u v huv
    exact Subtype.ext (E_injOn h a ⟨u.2.1.le, by linarith [u.2.2]⟩
      ⟨v.2.1.le, by linarith [v.2.2]⟩ huv)
  · exact h.1.isCoveringMap.isLocalHomeomorph.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val

theorem isOpenEmbedding_dJ (h : C.IsLiftedDev θ E D f) {a b : ℝ} (hD : D b ≤ D a + 2) :
    IsOpenEmbedding (dJ (C := C) θ D a b) := by
  refine .of_continuous_injective_isOpenMap
    ((isCoveringMap_linkCover C.pt θ).continuous.comp (h.2.1.comp continuous_subtype_val)) ?_ ?_
  · intro u v huv
    have hu1 := h.2.2.1 u.2.1
    have hu2 := h.2.2.1 u.2.2
    have hv1 := h.2.2.1 v.2.1
    have hv2 := h.2.2.1 v.2.2
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 huv
    have h1 : (2 * n : ℝ) < 2 := by linarith
    have h2 : (-2 : ℝ) < 2 * n := by linarith
    have : n = 0 := by
      have : (2 * n : ℤ) < 2 := by exact_mod_cast h1
      have : (-2 : ℤ) < 2 * n := by exact_mod_cast h2
      omega
    rw [this] at hn
    simp only [Int.cast_zero, mul_zero, add_zero] at hn
    exact Subtype.ext (h.2.2.1.injective hn.symm)
  · exact (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph.isOpenMap.comp
      (h.isLocalHomeomorph.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val)

/-- **A chart of `L` over an interval** `]a, b[` (`b ≤ a + 1`, `D b ≤ D a + 2`):
`E s ↦ linkCover (D s)`. -/
def locChart (h : C.IsLiftedDev θ E D f) {a b : ℝ} (hab' : a < b) (hab : b ≤ a + 1)
    (hD : D b ≤ D a + 2) : OpenPartialHomeomorph L (Link C.pt) :=
  haveI : Nonempty (Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
  ((isOpenEmbedding_eJ h hab).toOpenPartialHomeomorph _).symm.trans
    ((isOpenEmbedding_dJ h hD).toOpenPartialHomeomorph _)

theorem locChart_source (h : C.IsLiftedDev θ E D f) {a b : ℝ} (hab' : a < b) (hab : b ≤ a + 1)
    (hD : D b ≤ D a + 2) : (locChart h hab' hab hD).source = E '' Ioo a b := by
  haveI : Nonempty (Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
  rw [locChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]
  ext z
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, s.2, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩

theorem locChart_apply (h : C.IsLiftedDev θ E D f) {a b : ℝ} (hab' : a < b) (hab : b ≤ a + 1)
    (hD : D b ≤ D a + 2) {s : ℝ} (hs : s ∈ Ioo a b) :
    locChart h hab' hab hD (E s) = linkCover C.pt θ (D s) := by
  haveI : Nonempty (Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
  have he := isOpenEmbedding_eJ h hab
  have hsrc : ((he.toOpenPartialHomeomorph _).symm (E s)) = ⟨s, hs⟩ := by
    have := (he.toOpenPartialHomeomorph (eJ E a b)).left_inv (x := ⟨s, hs⟩)
      (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  rw [locChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsrc,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rfl

/-- **The chart over an interval is a chart of the maximal atlas** of `L`. -/
theorem locChart_mem_maxAtlas (h : C.IsLiftedDev θ E D f) {a b : ℝ} (hab' : a < b)
    (hab : b ≤ a + 1) (hD : D b ≤ D a + 2) : locChart h hab' hab hD ∈ C.maxAtlas := by
  haveI : Nonempty (Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
  letI := C.atlas
  haveI := C.hasGroupoid
  show locChart h hab' hab hD ∈ (gxGroupoid (GammaP C.pt) (Link C.pt)).maximalAtlas L
  rw [mem_maximalAtlas_iff_eventually]
  intro z hz
  have he := isOpenEmbedding_eJ h hab
  set φ := he.toOpenPartialHomeomorph (eJ E a b) with hφ
  have hzt : z ∈ φ.target := by
    rw [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    rw [locChart_source] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨⟨s, hs⟩, rfl⟩
  set q := φ.symm z with hq
  have hEq : E (q : ℝ) = z := by
    have := φ.right_inv hzt
    rwa [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  obtain ⟨A, hA⟩ := h.2.2.2.1 (q : ℝ)
  refine ⟨A, ?_⟩
  have hτ : Tendsto (fun z' => ((φ.symm z' : Ioo a b) : ℝ)) (𝓝 z) (𝓝 (q : ℝ)) :=
    (continuous_subtype_val.continuousAt.comp (φ.continuousAt_symm hzt))
  filter_upwards [hτ.eventually hA, φ.open_target.mem_nhds hzt] with z' h1 h2
  have hE' : E ((φ.symm z' : Ioo a b) : ℝ) = z' := by
    have := φ.right_inv h2
    rwa [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  rw [hEq, hE'] at h1
  conv_lhs => rw [← hE']
  rw [locChart_apply h hab' hab hD (φ.symm z').2]
  exact h1

/-- An eventual property along `E` near `s` holds near `E s`. -/
theorem eventually_of_E (h : C.IsLiftedDev θ E D f) {P : L → Prop} {s : ℝ}
    (hP : ∀ᶠ s' in 𝓝 s, P (E s')) : ∀ᶠ z in 𝓝 (E s), P z := by
  filter_upwards [h.1.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds hP] with z hz
  obtain ⟨s', hs', rfl⟩ := hz
  exact hs'

/-- A half-width `δ ≤ 1/2` about `s₀` on which `D` moves by less than `1`. -/
theorem exists_delta (h : C.IsLiftedDev θ E D f) (s₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ D s₀ - 1 < D (s₀ - δ) ∧ D (s₀ + δ) < D s₀ + 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.continuous_iff.1 h.2.1 s₀ 1 one_pos
  refine ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_, ?_⟩
  · have := hball (s₀ - min (ε / 2) (1 / 2)) (by
      rw [Real.dist_eq, show s₀ - min (ε / 2) (1 / 2) - s₀ = -min (ε / 2) (1 / 2) by ring,
        abs_neg, abs_of_pos (lt_min (by linarith) (by norm_num))]
      linarith [min_le_left (ε / 2) (1 / 2)])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  · have := hball (s₀ + min (ε / 2) (1 / 2)) (by
      rw [Real.dist_eq, show s₀ + min (ε / 2) (1 / 2) - s₀ = min (ε / 2) (1 / 2) by ring,
        abs_of_pos (lt_min (by linarith) (by norm_num))]
      linarith [min_le_left (ε / 2) (1 / 2)])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]

variable {A : GammaP C.pt} {s₀ δ : ℝ}

/-- **The two sides of the cut**: across `E s₀`, the cut-open chart `c` equals the chart `c'` over
`]s₀ − δ, s₀ + δ[` on the side `s > s₀` and `A • c'` on the side `s < s₀`. -/
theorem cutChart_eq_locChart (h : C.IsLiftedDev θ E D f) (hs₀ : f (D s₀) = D s₀ + 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : D (s₀ + δ) ≤ D (s₀ - δ) + 2) {s : ℝ}
    (hs : s ∈ Ioo s₀ (s₀ + δ)) :
    ∀ᶠ z in 𝓝 (E s), cutChart h hs₀ z =
      (1 : GammaP C.pt) • locChart h (by linarith : s₀ - δ < s₀ + δ) (by linarith) hD z := by
  refine eventually_of_E h ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
  rw [one_smul, cutChart_apply h hs₀ ⟨hs'.1, by linarith [hs'.2]⟩,
    locChart_apply h _ _ hD ⟨by linarith [hs'.1], hs'.2⟩]

theorem cutChart_eq_smul_locChart (h : C.IsLiftedDev θ E D f) (hs₀ : f (D s₀) = D s₀ + 2)
    (hfA : ∀ t, linkCover C.pt θ (f t) = A • linkCover C.pt θ t)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : D (s₀ + δ) ≤ D (s₀ - δ) + 2) {s : ℝ}
    (hs : s ∈ Ioo (s₀ - δ) s₀) :
    ∀ᶠ z in 𝓝 (E s), cutChart h hs₀ z =
      A • locChart h (by linarith : s₀ - δ < s₀ + δ) (by linarith) hD z := by
  refine eventually_of_E h ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
  have hs1 := hs'.1
  have hs2 := hs'.2
  conv_lhs => rw [← h.1.add_one s']
  rw [cutChart_apply h hs₀ ⟨by linarith, by linarith⟩,
    h.2.2.2.2 s', hfA, locChart_apply h _ _ hD ⟨hs1, by linarith⟩]

theorem E_ne_of_pos (h : C.IsLiftedDev θ E D f) {s : ℝ} (hs : s ∈ Ioo s₀ (s₀ + 1)) :
    E s ≠ E s₀ := fun he =>
  hs.1.ne' (E_injOn h s₀ ⟨hs.1.le, hs.2⟩ ⟨le_rfl, by linarith⟩ he)

theorem E_ne_of_neg (h : C.IsLiftedDev θ E D f) (hδ' : δ ≤ 1 / 2) {s : ℝ}
    (hs : s ∈ Ioo (s₀ - δ) s₀) : E s ≠ E s₀ := fun he =>
  hs.2.ne (E_injOn h (s₀ - δ) ⟨hs.1.le, by linarith [hs.2]⟩ ⟨by linarith [hs.1, hs.2], by linarith⟩
    he)

variable (Δ : C.DevData)

/-- **On the side `s > s₀`, the cut-open cone chart is the cone chart over `]s₀ − δ, s₀ + δ[`.** -/
theorem cone_cut_eq (h : C.IsLiftedDev θ E D f) (hs₀ : f (D s₀) = D s₀ + 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : D (s₀ + δ) ≤ D (s₀ - δ) + 2) {s : ℝ}
    (hs : s ∈ Ioo s₀ (s₀ + δ)) (t : Icc (0 : ℝ) Real.pi) :
    Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀) (BiSusp.mk (E s) t) =
      Δ.cone (locChart h (by linarith : s₀ - δ < s₀ + δ) (by linarith) hD)
        (locChart_mem_maxAtlas h _ _ hD) (BiSusp.mk (E s) t) := by
  have hσ : E s ∈ (cutChart h hs₀).source := by
    rw [cutChart_source]; exact E_ne_of_pos h ⟨hs.1, by linarith [hs.2]⟩
  have hσ' : E s ∈ (locChart h (by linarith : s₀ - δ < s₀ + δ) (by linarith) hD).source := by
    rw [locChart_source]; exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
  show arcPt C.pt (Δ.canLift (cutChart h hs₀) (E s)) t = arcPt C.pt (Δ.canLift _ (E s)) t
  rw [Δ.canLift_smul (locChart_mem_maxAtlas h _ _ hD) hσ' hσ
    (cutChart_eq_locChart h hs₀ hδ hδ' hD hs)]
  rfl

/-- **On the side `s < s₀`, the cut-open cone chart is `A` times the cone chart over
`]s₀ − δ, s₀ + δ[`.** -/
theorem cone_cut_eq_smul (h : C.IsLiftedDev θ E D f) (hs₀ : f (D s₀) = D s₀ + 2)
    (hfA : ∀ t, linkCover C.pt θ (f t) = A • linkCover C.pt θ t)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : D (s₀ + δ) ≤ D (s₀ - δ) + 2) {s : ℝ}
    (hs : s ∈ Ioo (s₀ - δ) s₀) (t : Icc (0 : ℝ) Real.pi) :
    Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀) (BiSusp.mk (E s) t) =
      (A : Causal.Flat.lorentz 2) • Δ.cone (locChart h (by linarith : s₀ - δ < s₀ + δ)
        (by linarith) hD) (locChart_mem_maxAtlas h _ _ hD) (BiSusp.mk (E s) t) := by
  have hσ : E s ∈ (cutChart h hs₀).source := by
    rw [cutChart_source]; exact E_ne_of_neg h hδ' hs
  have hσ' : E s ∈ (locChart h (by linarith : s₀ - δ < s₀ + δ) (by linarith) hD).source := by
    rw [locChart_source]; exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
  have hW := Δ.isConeLift_canLift (locChart_mem_maxAtlas h (by linarith : s₀ - δ < s₀ + δ)
    (by linarith) hD)
  show arcPt C.pt (Δ.canLift (cutChart h hs₀) (E s)) t =
    (A : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.canLift _ (E s)) t
  rw [Δ.canLift_smul (locChart_mem_maxAtlas h _ _ hD) hσ' hσ
    (cutChart_eq_smul_locChart h hs₀ hfA hδ hδ' hD hs), smul_arcPt _ A (hW.tpMk_ne _ hσ')]

end LocChart

/-! ### The side of the cut: a volume computation -/

section Sign

variable {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ}

/-- **The volume in an oriented frame**: `vol3 p w w' = a b Im(z̄ z') K`, `K > 0`, when
`[w] = a θ⁻¹ z` and `[w'] = b θ⁻¹ z'` in `T_p HS²`. -/
theorem exists_vol3_eq (hθ : IsOrientedTangent p θ) : ∃ K : ℝ, 0 < K ∧
    ∀ {w w' : 𝕄} {a b : ℝ} {z z' : ℂ}, tpMk p w = a • θ.symm z → tpMk p w' = b • θ.symm z' →
      vol3 (p : 𝕄) w w' = a * b * (z.re * z'.im - z.im * z'.re) * K := by
  obtain ⟨w₁, hw₁⟩ := Submodule.Quotient.mk_surjective _ (θ.symm 1)
  obtain ⟨w₂, hw₂⟩ := Submodule.Quotient.mk_surjective _ (θ.symm Complex.I)
  refine ⟨vol3 (p : 𝕄) w₁ w₂, hθ w₁ w₂ hw₁ hw₂, fun {w w' a b z z'} h h' => ?_⟩
  have hz : ∀ z : ℂ, θ.symm z = z.re • θ.symm 1 + z.im • θ.symm Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have e1 : (Submodule.Quotient.mk w : TpHS p) =
      Submodule.Quotient.mk ((a * z.re) • w₁ + (a * z.im) • w₂) := by
    rw [show (Submodule.Quotient.mk w : TpHS p) = tpMk p w from rfl, h, hz,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hw₁, hw₂,
      smul_add, smul_smul, smul_smul]
  have e2 : (Submodule.Quotient.mk w' : TpHS p) =
      Submodule.Quotient.mk ((b * z'.re) • w₁ + (b * z'.im) • w₂) := by
    rw [show (Submodule.Quotient.mk w' : TpHS p) = tpMk p w' from rfl, h', hz,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hw₁, hw₂,
      smul_add, smul_smul, smul_smul]
  rw [vol3_eq_of_mk_eq p e1 e2, vol3_lin]
  ring

/-- `vol3 u v (a • (b • u + c • w)) = a c vol3 u v w`. -/
theorem vol3_smul_add (u v w : 𝕄) (a b c : ℝ) :
    vol3 u v (a • (b • u + c • w)) = a * c * vol3 u v w := by
  simp only [vol3_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- A lift of a direction is a positive multiple of it in `T_p HS²`. -/
theorem tpMk_eq_norm_smul {w : 𝕄} (hw : tpMk p w ≠ 0) :
    tpMk p w = ‖tpMk p w‖ • ((dirOf p w : Link p) : TpHS p) := by
  rw [coe_dirOf p hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]

theorem coe_linkCover_eq (t : ℝ) : ((linkCover p θ t : Link p) : TpHS p) =
    ‖θ.symm (Circle.exp (Real.pi * t))‖⁻¹ • θ.symm (Circle.exp (Real.pi * t)) :=
  coe_linkCover p θ t

theorem linkCover_ne (t : ℝ) : θ.symm (Circle.exp (Real.pi * t)) ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff _).2 (Circle.coe_ne_zero _)

/-- `[w] = a θ⁻¹ e^{iπt}` with `a > 0` when `w` lifts `linkCover t`. -/
theorem exists_pos_of_dirOf {w : 𝕄} (hw : tpMk p w ≠ 0) {t : ℝ}
    (hd : dirOf p w = linkCover p θ t) :
    ∃ a : ℝ, 0 < a ∧ tpMk p w = a • θ.symm (Circle.exp (Real.pi * t)) := by
  refine ⟨‖tpMk p w‖ * ‖θ.symm (Circle.exp (Real.pi * t))‖⁻¹,
    mul_pos (norm_pos_iff.2 hw) (inv_pos.2 (norm_pos_iff.2 (linkCover_ne t))), ?_⟩
  conv_lhs => rw [tpMk_eq_norm_smul hw, hd, coe_linkCover_eq, smul_smul]

theorem exp_cross (a b : ℝ) :
    ((Circle.exp (Real.pi * a) : ℂ).re * (Circle.exp (Real.pi * b) : ℂ).im -
      (Circle.exp (Real.pi * a) : ℂ).im * (Circle.exp (Real.pi * b) : ℂ).re) =
      Real.sin (Real.pi * (b - a)) := by
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_sub, Real.sin_sub]
  ring

/-- **The side of a cone point**: for `w₀` lifting `linkCover t₀` and a regular point `[σ, τ]`
over `c σ = linkCover t`, `vol3 p w₀ (cone [σ, τ]) = K sin (π (t − t₀))` with `K > 0`. -/
theorem vol3_cone {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent C.pt θ) (Δ : C.DevData)
    {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas) {σ : L} (hσ : σ ∈ c.source)
    {t : ℝ} (hcσ : c σ = linkCover C.pt θ t) {w₀ : 𝕄} (hw₀ : tpMk C.pt w₀ ≠ 0) {t₀ : ℝ}
    (hd₀ : dirOf C.pt w₀ = linkCover C.pt θ t₀) {τ : Icc (0 : ℝ) Real.pi} (hτ0 : 0 < (τ : ℝ))
    (hτπ : (τ : ℝ) < Real.pi) :
    ∃ K : ℝ, 0 < K ∧ vol3 (C.pt : 𝕄) w₀ ((Δ.cone c hc (BiSusp.mk σ τ) : HS 2) : 𝕄) =
      K * Real.sin (Real.pi * (t - t₀)) := by
  have hW := Δ.isConeLift_canLift hc
  have hW0 := hW.tpMk_ne σ hσ
  obtain ⟨a, ha, hwa⟩ := exists_pos_of_dirOf hw₀ hd₀
  obtain ⟨b, hb, hwb⟩ := exists_pos_of_dirOf hW0 (by rw [hW.dirOf_eq σ hσ, hcσ])
  obtain ⟨K, hK, hvol⟩ := exists_vol3_eq hθ
  have hv := arcVec_ne_zero C.pt hW0 τ
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ0 hτπ
  refine ⟨‖arcVec C.pt (Δ.canLift c σ) τ‖⁻¹ * Real.sin τ * (a * b * K),
    mul_pos (mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) hsin) (mul_pos (mul_pos ha hb) hK), ?_⟩
  show vol3 (C.pt : 𝕄) w₀ ((arcPt C.pt (Δ.canLift c σ) τ : HS 2) : 𝕄) = _
  rw [arcPt, coe_rayNormalize _ hv, arcVec, vol3_smul_add, hvol hwa hwb, exp_cross]
  ring

end Sign

/-! ### The two sides of the leaf in the pospos frame -/

section Frame

open PosposGlue

/-- `m = (0, 0, 1)`, the direction of the leaf `ℓ` at `x = −u₀`. -/
theorem leafNormal_baseU : leafNormal 1 ((baseU : HS 2) : 𝕄) = mink3 0 0 1 := by
  rw [coe_baseU]
  apply mink3_ext <;> simp [leafNormal]

/-- **`vol3 x m v = v₁ − v₀`** at `x = −u₀ = (−1, −1, 0)`, `m = (0, 0, 1)`. -/
theorem vol3_xPt_leafNormal (v : 𝕄) :
    vol3 ((xPt : HS 2) : 𝕄) (leafNormal 1 ((baseU : HS 2) : 𝕄)) v = v.2 0 - v.1 := by
  rw [coe_xPt, leafNormal_baseU, vol3_eq]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  ring

/-- `t ↦ t / √(1 − t²)` is strictly increasing on `]−1, 1[` (it is `tan ∘ arcsin`). -/
theorem div_sqrt_lt_iff {a b : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) :
    a / √(1 - a ^ 2) < b / √(1 - b ^ 2) ↔ a < b := by
  have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hb' : b ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hA : Real.arcsin a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.2 ha'.1, Real.arcsin_lt_pi_div_two.2 ha'.2⟩
  have hB : Real.arcsin b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.2 hb'.1, Real.arcsin_lt_pi_div_two.2 hb'.2⟩
  rw [← Real.tan_arcsin, ← Real.tan_arcsin, Real.strictMonoOn_tan.lt_iff_lt hA hB,
    Real.strictMonoOn_arcsin.lt_iff_lt ⟨ha'.1.le, ha'.2.le⟩ ⟨hb'.1.le, hb'.2.le⟩]

/-- **The sign of `Y` on `dS²` where `v₂ > 0`**: `Y < 0` iff `v₀ < v₁`. -/
theorem hsTorusY_neg_iff {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (h2 : 0 < (σ : 𝕄).2 1) :
    hsTorusY σ < 0 ↔ (σ : 𝕄).1 < (σ : 𝕄).2 0 := by
  obtain ⟨hc1, -⟩ := HS.closedDS_coord (mem_closedDS_of_mem_deSitter hσ)
  have hq : 0 < Causal.Flat.minkQ (σ : 𝕄) := hσ
  rw [minkQ_two] at hq
  set v0 := (σ : 𝕄).1
  set v1 := (σ : 𝕄).2 0
  set v2 := (σ : 𝕄).2 1
  have h0 : v0 ^ 2 < 1 := by nlinarith
  have h1 : v1 ^ 2 < 1 := by nlinarith
  have hv2 : v2 = √(1 - v1 ^ 2) := by
    rw [show 1 - v1 ^ 2 = v2 ^ 2 by linarith, Real.sqrt_sq h2.le]
  have ha : 0 < √(1 - v0 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hY : hsTorusY σ = v0 * v2 - 1 * √(1 - v0 ^ 2) * v1 := by
    simp [hsTorusY, nullDir, mink3_snd_one, v0, v1, v2]
  rw [hY, ← div_sqrt_lt_iff h0 h1, ← hv2, div_lt_div_iff₀ ha h2]
  constructor <;> intro h <;> nlinarith

/-- `Y > 0` iff `v₁ < v₀` there. -/
theorem hsTorusY_pos_iff {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (h2 : 0 < (σ : 𝕄).2 1) :
    0 < hsTorusY σ ↔ (σ : 𝕄).2 0 < (σ : 𝕄).1 := by
  obtain ⟨hc1, -⟩ := HS.closedDS_coord (mem_closedDS_of_mem_deSitter hσ)
  have hq : 0 < Causal.Flat.minkQ (σ : 𝕄) := hσ
  rw [minkQ_two] at hq
  set v0 := (σ : 𝕄).1
  set v1 := (σ : 𝕄).2 0
  set v2 := (σ : 𝕄).2 1
  have h0 : v0 ^ 2 < 1 := by nlinarith
  have h1 : v1 ^ 2 < 1 := by nlinarith
  have hv2 : v2 = √(1 - v1 ^ 2) := by
    rw [show 1 - v1 ^ 2 = v2 ^ 2 by linarith, Real.sqrt_sq h2.le]
  have ha : 0 < √(1 - v0 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hY : hsTorusY σ = v0 * v2 - 1 * √(1 - v0 ^ 2) * v1 := by
    simp [hsTorusY, nullDir, mink3_snd_one, v0, v1, v2]
  rw [hY, ← div_sqrt_lt_iff h1 h0, ← hv2, div_lt_div_iff₀ h2 ha]
  constructor <;> intro h <;> nlinarith

/-- **`F < F₀` iff `Y < 0`** on `dS²` over the arc `X > 0` (`F₀ = F(u₀) = 0`). -/
theorem hsTorusF_lt_iff {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) :
    hsTorusF σ < hsTorusF (baseU : HS 2) ↔ hsTorusY σ < 0 := by
  have hc := mem_closedDS_of_mem_deSitter hσ
  have hs := hsTorusX_sq_add_Y_sq hc
  have hY1 : hsTorusY σ ^ 2 < 1 := by nlinarith
  have hp : 0 < 1 + hsTorusY σ := by nlinarith
  have hm : 0 < 1 - hsTorusY σ := by nlinarith
  rw [hsTorusF_baseU, hsTorusF_of_mem_closedDS hc
    ((mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hX.ne'), Real.log_neg_iff (div_pos hp hm),
    div_lt_one hm]
  constructor <;> intro h <;> linarith

/-- **`F > F₀` iff `Y > 0`** there. -/
theorem hsTorusF_gt_iff {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) :
    hsTorusF (baseU : HS 2) < hsTorusF σ ↔ 0 < hsTorusY σ := by
  have hc := mem_closedDS_of_mem_deSitter hσ
  have hs := hsTorusX_sq_add_Y_sq hc
  have hY1 : hsTorusY σ ^ 2 < 1 := by nlinarith
  have hp : 0 < 1 + hsTorusY σ := by nlinarith
  have hm : 0 < 1 - hsTorusY σ := by nlinarith
  rw [hsTorusF_baseU, hsTorusF_of_mem_closedDS hc
    ((mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hX.ne'), Real.log_pos_iff (div_pos hp hm).le,
    one_lt_div hm]
  constructor <;> intro h <;> linarith

/-- **A cone point over the cut direction has `v₂ > 0`**: it lies in the open upper half of the
plane of `x = −u₀` and `m`. -/
theorem snd_one_pos_of_cutDir {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
    (Δ : (GammaLinkCircle.mk xPt cs hcs hL).DevData) {c : OpenPartialHomeomorph L (Link xPt)}
    (hc : c ∈ (GammaLinkCircle.mk xPt cs hcs hL).maxAtlas) {σ : L} (hσ : σ ∈ c.source)
    (hcσ : c σ = cutDir baseU) {τ : Icc (0 : ℝ) Real.pi} (hτ0 : 0 < (τ : ℝ))
    (hτπ : (τ : ℝ) < Real.pi) :
    0 < ((Δ.cone c hc (BiSusp.mk σ τ) : HS 2) : 𝕄).2 1 := by
  have hW := Δ.isConeLift_canLift hc
  have hW0 : tpMk xPt (Δ.canLift c σ) ≠ 0 := hW.tpMk_ne σ hσ
  have hm0 := tpMk_leafNormal_ne baseU
  set m := leafNormal 1 ((baseU : HS 2) : 𝕄) with hm_def
  have hd : dirOf xPt (Δ.canLift c σ) = dirOf xPt m := by rw [hW.dirOf_eq σ hσ, hcσ]; rfl
  set k := ‖tpMk xPt (Δ.canLift c σ)‖ / ‖tpMk xPt m‖ with hk
  have hkpos : 0 < k := div_pos (norm_pos_iff.2 hW0) (norm_pos_iff.2 hm0)
  have h0 : tpMk xPt (Δ.canLift c σ - k • m) = 0 := by
    rw [tpMk, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      show (Submodule.Quotient.mk (Δ.canLift c σ) : TpHS xPt) = tpMk xPt (Δ.canLift c σ) from rfl,
      show (Submodule.Quotient.mk m : TpHS xPt) = tpMk xPt m from rfl,
      tpMk_eq_norm_smul hW0, tpMk_eq_norm_smul hm0, hd, smul_smul, hk,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hm0), sub_self]
  obtain ⟨a, ha⟩ := (tpMk_eq_zero_iff xPt).1 h0
  have hWe : Δ.canLift c σ = k • m + a • ((xPt : HS 2) : 𝕄) := by
    rw [← ha]; abel
  have hv := arcVec_ne_zero xPt hW0 τ
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ0 hτπ
  show 0 < ((arcPt xPt (Δ.canLift c σ) τ : HS 2) : 𝕄).2 1
  rw [arcPt, coe_rayNormalize _ hv, arcVec]
  have e : (((xPt : HS 2) : 𝕄)).2 1 = 0 := by rw [coe_xPt]; simp [mink3_snd_one]
  have e' : m.2 1 = 1 := by rw [hm_def, leafNormal_baseU]; simp [mink3_snd_one]
  simp only [Prod.smul_snd, Prod.snd_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hWe, e, e']
  have hv' : Real.cos τ • ((xPt : HS 2) : 𝕄) + Real.sin τ • (k • m + a • ((xPt : HS 2) : 𝕄)) ≠ 0 :=
    by rw [← hWe]; exact hv
  simp only [mul_zero, zero_add, add_zero, mul_one]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hv')) (mul_pos hsin hkpos)

end Frame

/-! ### The twist across the open meridian -/

section Twist

open PosposGlue

variable {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
  {θ : TpHS xPt ≃ₗ[ℝ] ℂ} {A : GammaP xPt} {g : GTilde} {E : ℝ → L} {Dv : ℝ → ℝ}

/-- `linkCover (δ² g t) = A • linkCover t` when `g` lifts `A`. -/
theorem linkCover_delta_sq (hg : ∀ t, linkCover xPt θ (g t) = A • linkCover xPt θ t) (t : ℝ) :
    linkCover xPt θ ((GTilde.delta ^ (2 : ℤ) * g) t) = A • linkCover xPt θ t := by
  rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply,
    show g t + ((2 : ℤ) : ℝ) = g t + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul,
    hg]

/-- **The twist of the completion across the open meridian** (N57 § 4): at every point
`[E s₀, t₀]` (`0 < t₀ < π`) of the open meridian there is a cone chart `χ'` of `𝔢(L)` across it,
sending the meridian into the leaf `ℓ`, such that near `[E s₀, t₀]` every point `z` off the meridian
lies in `dS²` over `X > 0` under `χ'`, and the cut-open cone chart `χ` (through which
`𝔢(L) ∖ meridian`
is glued to the torus) reads `χ z = χ' z` where `F (χ' z) < F₀` and `χ z = A χ' z` where
`F (χ' z) > F₀`. With `A = P_λ` this is DEC-296's gluing (the identity on the side `F < F₀`,
`P` on the side `F > F₀`): the lifted holonomy of the link is `δ² g` for the lift `g` of `P_λ`
itself, not of `P_λ⁻¹`. -/
theorem twist (hθ : IsOrientedTangent xPt θ)
    (hg : ∀ t, linkCover xPt θ (g t) = A • linkCover xPt θ t)
    (h : (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g))
    {s₀ : ℝ} (hσ₀ : linkCover xPt θ (Dv s₀) = cutDir baseU)
    (hs₀ : (GTilde.delta ^ (2 : ℤ) * g) (Dv s₀) = Dv s₀ + 2)
    (Δ : (GammaLinkCircle.mk xPt cs hcs hL).DevData) {t₀ : Icc (0 : ℝ) Real.pi}
    (ht0 : 0 < (t₀ : ℝ)) (htπ : (t₀ : ℝ) < Real.pi) :
    ∃ χ' ∈ Δ.suspAtlas, BiSusp.mk (E s₀) t₀ ∈ χ'.source ∧
      χ' (BiSusp.mk (E s₀) t₀) ∈ leaf baseU ∧
      ∀ᶠ z in 𝓝 (BiSusp.mk (E s₀) t₀), z ∈ χ'.source ∧ χ' z ∈ HS.piece 2 .deSitter ∧
        0 < hsTorusX (χ' z) ∧ (z ∉ meridian (E s₀) →
          (hsTorusF (χ' z) < hsTorusF (baseU : HS 2) ∧
            Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀) z = χ' z) ∨
          (hsTorusF (baseU : HS 2) < hsTorusF (χ' z) ∧
            Δ.cone (cutChart h hs₀) (cutChart_mem_maxAtlas h hs₀) z =
              (A : Causal.Flat.lorentz 2) • χ' z)) := by
  obtain ⟨δ, hδ, hδ', hDm, hDp⟩ := exists_delta h s₀
  have hD : Dv (s₀ + δ) ≤ Dv (s₀ - δ) + 2 := by linarith
  have hab : s₀ - δ < s₀ + δ := by linarith
  have hab' : s₀ + δ ≤ s₀ - δ + 1 := by linarith
  set c' := locChart h hab hab' hD with hc'_def
  have hc' := locChart_mem_maxAtlas h hab hab' hD
  have hσ0 : E s₀ ∈ c'.source := by
    rw [hc'_def, locChart_source]; exact ⟨s₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hc'σ0 : c' (E s₀) = cutDir baseU := by
    rw [hc'_def, locChart_apply h hab hab' hD ⟨by linarith, by linarith⟩, hσ₀]
  set χ' := Δ.cone c' hc' with hχ'
  have hz0 : BiSusp.mk (E s₀) t₀ ∈ χ'.source := ⟨(E s₀, t₀), ⟨hσ0, ht0, htπ⟩, rfl⟩
  have hz0ℓ : χ' (BiSusp.mk (E s₀) t₀) ∈ leaf baseU := by
    have hcl : χ' (BiSusp.mk (E s₀) t₀) ∈ closure (leaf baseU) := by
      rw [← suspSeg_cutDir baseU, ← hc'σ0,
        ← range_suspMap_mk (Δ.isConeLift_canLift hc') hσ0]
      exact ⟨t₀, rfl⟩
    have ht := χ'.map_source hz0
    obtain ⟨h1, h2⟩ := (tpMk_ne_zero_iff xPt).1 ht.1
    rw [leaf, closure_leafOver] at hcl
    rcases hcl with hl | hl | hl
    · exact hl
    · exact absurd (by rw [hl, xPt, neg_neg]) h2
    · exact absurd hl h1
  have hS : IsOpen (HS.piece 2 .deSitter ∩ {σ : HS 2 | 0 < hsTorusX σ} ∩
      {σ : HS 2 | 0 < (σ : 𝕄).2 1}) :=
    (HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX)).inter
      (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_subtype_val)))
  have hz0S : χ' (BiSusp.mk (E s₀) t₀) ∈ HS.piece 2 .deSitter ∩ {σ : HS 2 | 0 < hsTorusX σ} ∩
      {σ : HS 2 | 0 < (σ : 𝕄).2 1} := by
    obtain ⟨hd, hX, -⟩ := (mem_leaf_iff hsTorusX_baseU).1 hz0ℓ
    exact ⟨⟨hd, hX⟩, snd_one_pos_of_cutDir Δ hc' hσ0 hc'σ0 ht0 htπ⟩
  refine ⟨χ', Δ.cone_mem_suspAtlas hc', hz0, hz0ℓ, ?_⟩
  have hm0 := tpMk_leafNormal_ne baseU
  have hdm : dirOf xPt (leafNormal 1 ((baseU : HS 2) : 𝕄)) = linkCover xPt θ (Dv s₀) := by
    rw [hσ₀]; rfl
  filter_upwards [(χ'.isOpen_inter_preimage hS).mem_nhds ⟨hz0, hz0S⟩] with z ⟨hzs, hzS⟩
  refine ⟨hzs, hzS.1.1, hzS.1.2, fun hzm => ?_⟩
  obtain ⟨⟨σ, τ⟩, ⟨hσ, hτ0, hτπ⟩, rfl⟩ := hzs
  have hσ' := hσ
  rw [hc'_def, locChart_source] at hσ'
  obtain ⟨s, hs, rfl⟩ := hσ'
  have hne : s ≠ s₀ := by
    rintro rfl
    exact hzm ⟨τ, rfl⟩
  have hcs' : c' (E s) = linkCover xPt θ (Dv s) := by
    rw [hc'_def, locChart_apply h hab hab' hD hs]
  have hσE : E s ∈ c'.source := hσ
  have hτ0' : 0 < (τ : ℝ) := hτ0
  have hτπ' : (τ : ℝ) < Real.pi := hτπ
  obtain ⟨K, hK, hvol⟩ := vol3_cone (C := GammaLinkCircle.mk xPt cs hcs hL) (θ := θ) hθ Δ hc'
    (σ := E s) hσE hcs' (w₀ := leafNormal 1 ((baseU : HS 2) : 𝕄)) hm0 hdm (τ := τ) hτ0' hτπ'
  rw [vol3_xPt_leafNormal] at hvol
  have hvol' : ((χ' (BiSusp.mk' (E s, τ)) : HS 2) : 𝕄).2 0 -
      ((χ' (BiSusp.mk' (E s, τ)) : HS 2) : 𝕄).1 = K * Real.sin (Real.pi * (Dv s - Dv s₀)) := hvol
  have hdS := hzS.1.1
  have hX := hzS.1.2
  have h2 := hzS.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hsin : Real.sin (Real.pi * (Dv s - Dv s₀)) < 0 := by
      have h1 : Dv s < Dv s₀ := h.2.2.1 hlt
      have h2 : Dv (s₀ - δ) < Dv s := h.2.2.1 hs.1
      apply Real.sin_neg_of_neg_of_neg_pi_lt
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hm := mul_neg_of_pos_of_neg hK hsin
    refine ⟨(hsTorusF_gt_iff hdS hX).2 ((hsTorusY_pos_iff hdS h2).2 (by linarith)), ?_⟩
    exact cone_cut_eq_smul Δ h hs₀ (linkCover_delta_sq hg) hδ hδ' hD ⟨hs.1, hlt⟩ τ
  · left
    have hsin : 0 < Real.sin (Real.pi * (Dv s - Dv s₀)) := by
      have h1 : Dv s₀ < Dv s := h.2.2.1 hgt
      have h2 : Dv s < Dv (s₀ + δ) := h.2.2.1 hs.2
      apply Real.sin_pos_of_pos_of_lt_pi
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hm := mul_pos hK hsin
    refine ⟨(hsTorusF_lt_iff hdS hX).2 ((hsTorusY_neg_iff hdS h2).2 (by linarith)), ?_⟩
    exact cone_cut_eq Δ h hs₀ hδ hδ' hD ⟨hgt, hs.2⟩ τ

end Twist

/-! ## 4. The pospos surgery completed -/

section Pospos

variable {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}

/-- **The cut-open chart at `x = −u₀`** (`T-bbs-pospos-link` (3)): for a lifted developing pair
of `L`, a parameter `s₀` over the cut direction with `f (D s₀) = D s₀ + 2`, and any developing data
`Δ`, the cone chart over `GX.PosposLink.cutChart` is a cut-open chart onto `HS² ∖ closure ℓ`. -/
def posposCut {θ : TpHS xPt ≃ₗ[ℝ] ℂ} {f : GTilde} {E : ℝ → L} {Dv : ℝ → ℝ}
    (h : (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv f) {s₀ : ℝ}
    (hσ₀ : linkCover xPt θ (Dv s₀) = cutDir baseU) (hs₀ : f (Dv s₀) = Dv s₀ + 2)
    (Δ : (GammaLinkCircle.mk xPt cs hcs hL).DevData) :
    CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU where
  Δ := Δ
  c := cutChart h hs₀
  hc := cutChart_mem_maxAtlas h hs₀
  m := E s₀
  source_eq := (cone_cutChart h hs₀ Δ).2.1
  target_eq := by
    rw [(cone_cutChart h hs₀ Δ).2.2]
    exact congrArg _ ((congrArg (suspSeg xPt) hσ₀).trans (suspSeg_cutDir baseU))

/-- A link of light-like type of degree `2` is not of degree `≥ 4`. -/
theorem lowDegree_of_lightlike_two {L' : Type} [TopologicalSpace L']
    {C' : GammaLinkCircle L'} {b c : Bool} (h : C'.HasType (.lightlike b c 2)) :
    ¬ C'.linkType.IsHighDegree := by
  rw [GammaLinkCircle.hasType_iff.1 h]
  simp [LinkType.IsHighDegree]

/-- **The pospos surgery of `bbsrem:pospos` completed by `x` and `y`** (N57 § 4), for the parabolic
`P_λ = PosposGlue.parab λ`, `λ ≠ 0`, and every `ζ > 0`: the link `L = ℝ/⟨δ² g⟩` at `x = −u₀` of
`γ = P_λ ∈ Γ_x` (`T-bbs-pospos-link`), of type `.lightlike false true 2` iff `λ < 0` and
`.lightlike false false 2` iff `λ > 0` (and `L⁻` of type `.lightlike true _ 2` with the same flag),
and a cut-open chart `D` of `𝔢(L)` onto `HS² ∖ closure ℓ`, such that the completion is a compact
Hausdorff singular HS-surface with singular set `{x̄, ȳ}`, `x̄ ≠ ȳ`, `x̄` linked at `p̄` by `L`,
`ȳ` by `L⁻`, and no singularity of degree `≥ 4`. -/
theorem pospos_complete {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (θ : TpHS xPt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (Dv : ℝ → ℝ) (g : GTilde), IsOrientedTangent xPt θ ∧
      (∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false true 2) ↔ l < 0) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ↔ 0 < l) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true true 2) ↔ l < 0) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true false 2) ↔ 0 < l) ∧
      ∃ D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU,
        CompactSpace (D.Space hζ hsTorusX_baseU) ∧ T2Space (D.Space hζ hsTorusX_baseU) ∧
        IsSingularHSSurface (D.Space hζ hsTorusX_baseU) (D.completed hζ hsTorusX_baseU) ∧
        (D.completed hζ hsTorusX_baseU).sing =
          {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
        D.xBar hζ hsTorusX_baseU ≠ D.yBar hζ hsTorusX_baseU ∧
        (D.completed hζ hsTorusX_baseU).IsApexLink (D.xBar hζ hsTorusX_baseU)
          (GammaLinkCircle.mk xPt cs hcs hL) ∧
        (D.completed hζ hsTorusX_baseU).IsApexLink (D.yBar hζ hsTorusX_baseU)
          (GammaLinkCircle.mk xPt cs hcs hL).antipode ∧
        (∀ x ∈ (D.completed hζ hsTorusX_baseU).sing,
          ¬ (D.completed hζ hsTorusX_baseU).HasHighDegreeAt x) ∧
        ∀ t₀ : Icc (0 : ℝ) Real.pi, 0 < (t₀ : ℝ) → (t₀ : ℝ) < Real.pi →
          ∃ χ' ∈ D.Δ.suspAtlas, BiSusp.mk D.m t₀ ∈ χ'.source ∧ χ' (BiSusp.mk D.m t₀) ∈ leaf baseU ∧
            ∀ᶠ z in 𝓝 (BiSusp.mk D.m t₀), z ∈ χ'.source ∧ χ' z ∈ HS.piece 2 .deSitter ∧
              0 < hsTorusX (χ' z) ∧ (z ∉ meridian D.m →
                (hsTorusF (χ' z) < hsTorusF (baseU : HS 2) ∧ D.χ z = χ' z) ∨
                (hsTorusF (baseU : HS 2) < hsTorusF (χ' z) ∧
                  D.χ z = PosposGlue.parab l • χ' z)) := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h⟩ := exists_pospos_link l
  obtain ⟨h1, h2, h3, h4, -⟩ := pospos_link hl0 hθ hg hfix h
  obtain ⟨s₀, hσ₀, hs₀⟩ := exists_cut (C := GammaLinkCircle.mk xPt cs hcs hL) (minkQ_neg_u baseU)
    hg hfix h (cutDir_mem_tangentDirs baseU)
  obtain ⟨Δ⟩ := (GammaLinkCircle.mk xPt cs hcs hL).nonempty_devData
  set D := posposCut h hσ₀ hs₀ Δ with hD
  have hdeg : ¬ (GammaLinkCircle.mk xPt cs hcs hL).linkType.IsHighDegree := by
    rcases lt_or_gt_of_ne hl0 with hl | hl
    · exact lowDegree_of_lightlike_two (h1.2 hl)
    · exact lowDegree_of_lightlike_two (h2.2 hl)
  obtain ⟨hc, ht, hs, hsing, hne, hx, hy, hdg, -⟩ := D.completed_spec hζ hsTorusX_baseU hdeg
  exact ⟨L, inferInstance, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, h1, h2, h3, h4, D,
    hc, ht, hs, hsing, hne, hx, hy, hdg, fun t₀ ht0 htπ => twist hθ hg h hσ₀ hs₀ Δ ht0 htπ⟩

/-- **Instance** (`ζ = 1`, `λ = 5` and `λ = −5`): both completions exist, compact singular
HS-surfaces with the two singular points `x̄ ≠ ȳ`, of light-like types of degree `2` at `x̄`
(`.lightlike false false 2` for `λ = 5`, `.lightlike false true 2` for `λ = −5`) and of the
antipodal types at `ȳ`, with no singularity of degree `≥ 4`. -/
theorem five_complete_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU),
      C.pt = xPt ∧ C.HasType (.lightlike false false 2) ∧
      C.antipode.HasType (.lightlike true false 2) ∧
      CompactSpace (D.Space one_pos hsTorusX_baseU) ∧
      IsSingularHSSurface (D.Space one_pos hsTorusX_baseU) (D.completed one_pos hsTorusX_baseU) ∧
      (D.completed one_pos hsTorusX_baseU).sing =
        {D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU} ∧
      D.xBar one_pos hsTorusX_baseU ≠ D.yBar one_pos hsTorusX_baseU ∧
      (D.completed one_pos hsTorusX_baseU).IsApexLink (D.xBar one_pos hsTorusX_baseU) C ∧
      (D.completed one_pos hsTorusX_baseU).IsApexLink (D.yBar one_pos hsTorusX_baseU)
        C.antipode ∧
      ∀ x ∈ (D.completed one_pos hsTorusX_baseU).sing,
        ¬ (D.completed one_pos hsTorusX_baseU).HasHighDegreeAt x) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU),
      C.pt = xPt ∧ C.HasType (.lightlike false true 2) ∧
      C.antipode.HasType (.lightlike true true 2) ∧
      CompactSpace (D.Space one_pos hsTorusX_baseU) ∧
      IsSingularHSSurface (D.Space one_pos hsTorusX_baseU) (D.completed one_pos hsTorusX_baseU) ∧
      (D.completed one_pos hsTorusX_baseU).sing =
        {D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU} ∧
      D.xBar one_pos hsTorusX_baseU ≠ D.yBar one_pos hsTorusX_baseU ∧
      (D.completed one_pos hsTorusX_baseU).IsApexLink (D.xBar one_pos hsTorusX_baseU) C ∧
      (D.completed one_pos hsTorusX_baseU).IsApexLink (D.yBar one_pos hsTorusX_baseU)
        C.antipode ∧
      ∀ x ∈ (D.completed one_pos hsTorusX_baseU).sing,
        ¬ (D.completed one_pos hsTorusX_baseU).HasHighDegreeAt x) := by
  constructor
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, -, h2, -, h4, D, hc, -, hs, hsing, hne, hx,
      hy, hdg, -⟩ := pospos_complete one_pos (by norm_num : (5 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, rfl, h2.2 (by norm_num), h4.2 (by norm_num), hc, hs, hsing,
      hne, hx, hy, hdg⟩
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, h1, -, h3, -, D, hc, -, hs, hsing, hne, hx,
      hy, hdg, -⟩ := pospos_complete one_pos (by norm_num : (-5 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, rfl, h1.2 (by norm_num), h3.2 (by norm_num), hc, hs, hsing,
      hne, hx, hy, hdg⟩

end Pospos

end PosposComplete

end GX
