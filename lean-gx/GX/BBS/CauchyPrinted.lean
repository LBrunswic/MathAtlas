import GX.BBS.AdSCauchyEmbedding
import GX.BBS.FutPastConverseAll
import GX.BBS.LineChronal
import GX.Lorentz.StaticParticleCauchy

/-!
# BBS § 6.4: the printed Cauchy surfaces and globally hyperbolic singular AdS spacetimes are those of record, with particles; two causal curves which meet on a singular line concatenate

Target `T-bbs-cauchy-printed` (`roadmap/roadmap.toml`; route `papers/bbs/NOTES-3+1.md` N66 § 6). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.2450–2466; the causal curves through singular points are those
of l.1032–1033. The readings are those of DEC-269 (a) and DEC-257, unchanged. Imports the strict
`GX.BBS.AdSCauchyEmbedding`, `GX.BBS.FutPastConverseAll`, `GX.BBS.LineChronal`,
`GX.Lorentz.StaticParticleCauchy`. 0 `sorry`, standard axioms only. No label is marked here: the
definitions of record and their marks are in `GX.BBS.CauchySurface`.

> A space-like surface $S$ is a Cauchy surface if it is acausal and intersects every inextendible
> causal curve in $M$. (l.2451)

> A singular AdS spacetime is globally hyperbolic if it admits a Cauchy surface. (l.2465)

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a
> space-like singular line, or to go for a while along a time-like or a light-like singular line.
> (l.1032–1033)

## Main declarations

`A` is a singular κ-structure on `M`; « curve of record » is `A.IsCurve R` (FutPast); `R` is
`G_κ`-invariant (`IsKInvariant κ R`) and transitive near the diagonal (`IsLocTrans κ R`); both hold for
`KLe κ` and `KLt κ`, `κ ≤ 0`.

* **(1)** `isCurve_concat`: two curves of record with `γ₁ 1 = γ₂ 0` concatenate (`concatPath`) into a
  curve of record, whatever the junction. New at a point of a singular line, of any kind and any link:
  `lineClause_in_model` (the clause at a line point holds in every local model there),
  `eventually_devVal_near_gammaP` (near the junction every developed value goes near the value `q₀` of
  the junction by an element of `Γ_p`), `eventually_trans_lineVal` (so `R q₁ q₀` and `R q₀ q₂` give
  `R q₁ q₂` when one of the two points is on the line).
* **(2)** `transGen_curveJoin_iff_all`: a chain of curves of record inside `U` is one curve inside `U`;
  `precausality_iff_curveJoin`: for `κ ≤ 0`, `x ≤_U y` (`x ≪_U y`) iff one causal (time-like) curve of
  record inside `U` joins `x` to `y`.
* **(3)** For `κ ≤ 0` and `C.toPrecausality = A.precausality`: `isCauchySurfaceFor_iff_printed`, with
  no interaction, `A.IsCauchySurfaceFor C S ↔ A.IsCauchySurfacePrinted C S`;
  `isCauchySurfaceFor_iff_printed_of_no_isolated`, the same with interactions, when no point of `M` is
  isolated; `isCauchySurfaceFor_iff_printed_and`, the exact form with no hypothesis on `A` or `M`:
  record iff printed and no point of `S` is an interaction isolated in `M`. For particles,
  `isCauchySurfaceFor_particle_iff` (`κ = −1`, `C = adsParticleCausality`).
* **(4)** `isGloballyHyperbolic_particle_iff` (`κ = −1`, `A` a particle structure):
  `A.IsGloballyHyperbolic ↔ ∃ S, A.IsCauchySurfacePrinted (A.adsParticleCausality hA) S`;
  `isGloballyHyperbolic_iff_printed` (`κ ≤ 0`, no interaction, some `C`).
* **Cauchy embeddings (§ 6.5)** `isCauchyEmbeddingFor_particle_iff` (`κ = −1`, the target a particle
  structure, `C` and `D` extending the precausalities): `IsCauchyEmbeddingFor` is « isometric embedding,
  `S` and `i(S)` printed Cauchy surfaces »; `isCauchyEmbeddingFor_iff_printed` (`κ ≤ 0`, no interaction
  which is an isolated point);
  `isParticleStructure_of_isIsometricEmbedding` (the source is then a particle structure).
* **At an interaction** `isCurve_klt_const_iff` (every κ): the constant curve at `x` is a time-like
  curve of record iff `x` is an interaction. So, for `κ ≤ 0` and `S` acausal for the curves, the
  relational achronality is « no interaction on `S` » (`isAchronal_precausality_iff`).
  `exists_closed_curve_of_isInteraction` (`κ ≤ 0`): if some `C` extends `A.precausality` and the interaction `x`
  is not isolated in `M`, a non-constant closed causal curve of record passes through `x`.
* **Instances** `exists_printed_particle_instance` ((3), (4): a singular point on `S`),
  `exists_printed_cauchyEmbedding_instance`, `exists_concat_along_line` ((1): two pieces of a time-like
  line), `exists_concat_across_line` with `exists_links_with_future_and_past` ((1): a curve crossing a
  time-like, a light-like, a space-like line). Non-instance `onePoint_printed_and_not_record`.

## Hypothesis checklist

| BBS / target | here |
|---|---|
| (1), (2): `κ ∈ ℝ`, `R` invariant, `IsLocTrans κ R` | ✓ carried, no hypothesis on the singular points |
| (3): `κ ≤ 0`, `C.toPrecausality = A.precausality` | ✓ carried |
| (3): « no interaction » (l.2276–2277) | ✓ `isCauchySurfaceFor_iff_printed`; ⚠ weakened in `…_of_no_isolated` (no isolated point of `M`) and `…_printed_and` |
| « space-like surface », « acausal » (l.2451) | ✓ `A.IsSpacelikeSurface`, `A.IsAcausal`, the same clauses on both sides |
| « inextendible causal curve in `M` » (l.2451) | ✓ `C.Inextensible ⊤`, the same on both sides (DEC-269 (a)); SCOPE (b) |
| (4): « singular AdS spacetime » of § 6 (l.2276–2277) | ✓ `κ = −1`, `A.IsParticleStructure`: any cone angle, so wider than « massive particles » |

## SCOPE (disclosed)

* **(a) Interactions.** The curves of record of `IsCauchySurfaceFor` and `precausality` are FutPast's
  `IsCurve`, which only pass continuously through an interaction; the curves with a vertex clause
  (`IsCurveV`, DEC-269 (c)) are not treated here. « No interaction » enters (3) only through
  `isCurve_klt_const_iff`: at an interaction `x ≪ x`, so no Cauchy surface of record contains one. A
  printed one does not either when no point of `M` is isolated. On a one-point `M` whose point is
  singular (not a 3-manifold) the two definitions differ (`onePoint_printed_and_not_record`).
* **(b) Readings kept from the definition of record.** The Causality `C` of `M` and its inextensible
  curves are lean-causal's, on both sides of (3). For `κ ≤ 0` and `C.toPrecausality = A.precausality`
  they are the maximal causal curves of FutPast's `IsCurve` (`GX.InextensibleCurves.inextensible_iff`,
  `GX.BBS.InextensibleCurves`). « Smooth » is `C¹` (`IsSpacelikeC1`, DEC-257).
* **(c) `κ > 0`.** (1) and (2) hold for every relation transitive near the diagonal; that `KLe κ` and
  `KLt κ` are is in the library for `κ ≤ 0` only, so (3) and (4) are not stated for `κ > 0`.
* **(d) Instances.** In `exists_printed_cauchyEmbedding_instance` neither structure has a singular point.
  `isCauchySurfaceFor_iff_printed_of_no_isolated` and `exists_closed_curve_of_isInteraction` have no
  instance here with an interaction: whether some Causality extends the precausality of a structure
  with a non-isolated interaction is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX.CauchyPrinted

open GX.SingularChartStructure GX.GammaLinkCircle.DevData

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The line clause in a given local model, and one developed value near the junction -/

section Model

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The line clause is read in every local model** (every `κ`, every invariant `R`): at a
parameter `s` with `γ s` singular, the clause of record, which holds in some local model, holds in
every local model `φ` with `γ s ∈ φ.source`. -/
theorem lineClause_in_model {A : SingularKStructure κ M} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : ContinuousWithinAt γ (Icc 0 1) s) (hsA : γ s ∈ A.sing)
    (hsφ : γ s ∈ φ.source) (h : A.LineClauseS R γ s) :
    ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → (γ s₁ ∈ A.sing ∨ γ s₂ ∈ A.sing) →
      ∀ q₁ q₂, Δ.IsDevVal κ (φ (γ s₁)) q₁ → Δ.IsDevVal κ (φ (γ s₂)) q₂ → R q₁ q₂ := by
  obtain ⟨L', _, C', Δ', φ', hφ', ε, hε, hsrc, hw⟩ := h
  set ψ := φ'.symm.trans φ
  have hψ := hφ'.symm.trans hφ
  have hs₀ : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
  have hz : φ' (γ s) ∈ ψ.source := by
    simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    rw [φ'.left_inv (hsrc s hs₀)]
    exact ⟨φ'.map_source (hsrc s hs₀), hsφ⟩
  have hzs : φ' (γ s) ∈ (Δ'.liftedSusp.kSuspStructure κ).sing := (hφ'.1 _ (hsrc s hs₀)).2 hsA
  obtain ⟨N, hN, -, hT⟩ := devTransfer_of_isIso_all κ Δ' Δ hψ hz hzs
  have hcont : ContinuousWithinAt (fun u => φ' (γ u)) (Icc 0 1) s :=
    (φ'.continuousAt (hsrc s hs₀)).comp_continuousWithinAt hc
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.preimage_mem_nhdsWithin hN)
  have hW : ∀ u ∈ parWin s (min ε ε₂), u ∈ parWin s ε ∧ φ' (γ u) ∈ N := fun u hu => by
    refine ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε₂], by linarith [hu.1.2, min_le_left ε ε₂]⟩,
      hu.2⟩, hball ⟨?_, hu.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1.1, min_le_right ε ε₂], by linarith [hu.1.2, min_le_right ε ε₂]⟩
  have hψe : ∀ u ∈ parWin s (min ε ε₂), ψ (φ' (γ u)) = φ (γ u) := fun u hu => by
    simp only [ψ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [φ'.left_inv (hsrc u (hW u hu).1)]
  refine ⟨min ε ε₂, lt_min hε hε₂, fun s₁ hs₁ s₂ hs₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
  have hor' := hor.imp (hφ'.1 _ (hsrc s₁ (hW s₁ hs₁).1)).2 (hφ'.1 _ (hsrc s₂ (hW s₂ hs₂).1)).2
  have hrel := hT R hR _ (hW s₁ hs₁).2 _ (hW s₂ hs₂).2 hor'
    (hw s₁ (hW s₁ hs₁).1 s₂ (hW s₂ hs₂).1 h12 hor)
  rw [hψe s₁ hs₁, hψe s₂ hs₂] at hrel
  exact hrel q₁ q₂ hq₁ hq₂

/-- **One developed value near the junction** (every `κ`, every link: time-like, light-like or
space-like): near a point `z` of the singular line of `e(𝔢(L))`, every developed value of a point
is carried into a given neighbourhood of the value `lineVal z` by some `diag(1, B)` with `B` in
`Γ_p`, hence fixing the values of the line. The strict `eventually_isDevVal_near` gives a
Lorentz `B`, without `B p = p`. -/
theorem eventually_devVal_near_gammaP (Δ : C.DevData) {z : Susp (BiSusp L)}
    (hz : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) {N : Set (KAmb 2)}
    (hN : N ∈ 𝓝 (C.lineVal κ z)) :
    ∀ᶠ y in 𝓝 z, ∀ q, Δ.IsDevVal κ y q → ∃ B : GammaP C.pt,
      kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ N := by
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  -- the readings `(α, β, s) ↦ Ξ_κ(α p + β w(s))`, `s ∈ [0, 1]` compact, near `β = 0`
  have hF : Continuous fun x : (ℝ × ℝ) × ℝ =>
      kStraight κ (x.1.1 • (C.pt : 𝕄) + x.1.2 • Δ.vlift x.2) :=
    (continuous_kStraight κ).comp (((continuous_fst.comp continuous_fst).smul continuous_const).add
      ((continuous_snd.comp continuous_fst).smul (Δ.continuous_vlift.comp continuous_snd)))
  have hev : ∀ᶠ ab : ℝ × ℝ in 𝓝 (pageA z, 0), ∀ s ∈ Icc (0 : ℝ) 1,
      kStraight κ (ab.1 • (C.pt : 𝕄) + ab.2 • Δ.vlift s) ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hF.continuousAt.preimage_mem_nhds ?_
    simpa [GammaLinkCircle.lineVal] using hN
  have hpg : Tendsto (fun y : Susp (BiSusp L) => (pageA y, pageB y)) (𝓝 z) (𝓝 (pageA z, 0)) := by
    have h := ((continuous_pageA (L := L)).prodMk (continuous_pageB (L := L))).tendsto z
    rwa [Δ.pageB_of_mem_sing hz] at h
  have hlv : ∀ᶠ y in 𝓝 z, C.lineVal κ y ∈ N :=
    ((continuous_kStraight κ).comp ((continuous_pageA (L := L)).smul
      continuous_const)).continuousAt.preimage_mem_nhds hN
  filter_upwards [hpg.eventually hev, hlv] with y hy hyl q hq
  rcases hq with ⟨-, e, he, hye, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨g, s, hs, h⟩ := Δ.exists_kLin_chart_eq he hye
    exact ⟨g, h ▸ hy s hs⟩
  · exact ⟨1, by rw [kLin_lineVal]; exact hyl⟩

/-- **Transitivity through a point of the line** (every `κ`, every link): `R` invariant and
transitive near the diagonal, `z` on the singular line of `e(𝔢(L))`. For `y₁, y₂` near `z`, one of
them on the line, `R q₁ q₀` and `R q₀ q₂` give `R q₁ q₂`, `q₀ = lineVal z` and `q₁`, `q₂` any
developed values of `y₁`, `y₂`. -/
theorem eventually_trans_lineVal (Δ : C.DevData) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) (hT : IsLocTrans κ R) {z : Susp (BiSusp L)}
    (hz : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    ∃ V ∈ 𝓝 z, ∀ y₁ ∈ V, ∀ y₂ ∈ V, (y₁ ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∨
      y₂ ∈ (Δ.liftedSusp.kSuspStructure κ).sing) → ∀ q₁ q₂, Δ.IsDevVal κ y₁ q₁ →
        Δ.IsDevVal κ y₂ q₂ → R q₁ (C.lineVal κ z) → R (C.lineVal κ z) q₂ → R q₁ q₂ := by
  have h0 : Δ.IsDevVal κ z (C.lineVal κ z) := Or.inr ⟨hz, rfl⟩
  have hm0 := (IsDevVal.mem Δ h0).1
  obtain ⟨N, hN, hNt⟩ := hT _ hm0
  refine ⟨_, eventually_devVal_near_gammaP Δ hz hN, fun y₁ h₁ y₂ h₂ hor q₁ q₂ hq₁ hq₂ r₁ r₂ => ?_⟩
  obtain ⟨B₁, hB₁⟩ := h₁ q₁ hq₁
  obtain ⟨B₂, hB₂⟩ := h₂ q₂ hq₂
  have hm₁ := (IsDevVal.mem Δ hq₁).1
  have hm₂ := (IsDevVal.mem Δ hq₂).1
  have hfix : ∀ {y q} (B : GammaP C.pt), y ∈ (Δ.liftedSusp.kSuspStructure κ).sing →
      Δ.IsDevVal κ y q → kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q = q := by
    rintro y q B hy (⟨h, -⟩ | ⟨-, rfl⟩)
    · exact absurd hy h
    · exact kLin_lineVal κ B y
  -- one `B ∈ Γ_p` carries `q₁`, `q₀`, `q₂` into `N`
  obtain ⟨B, hb₁, hb₂⟩ : ∃ B : GammaP C.pt, kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q₁ ∈ N ∧
      kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q₂ ∈ N := by
    rcases hor with h | h
    · exact ⟨B₂, by rw [hfix B₂ h hq₁]; rwa [hfix B₁ h hq₁] at hB₁, hB₂⟩
    · exact ⟨B₁, hB₁, by rw [hfix B₁ h hq₂]; rwa [hfix B₂ h hq₂] at hB₂⟩
  have hmem : ∀ {q}, q ∈ kModel κ 2 →
      kLin ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ kModel κ 2 := fun hq =>
    kGroup_mem_kModel (kLinGroup κ 2 (B : Causal.Flat.lorentz 2)).2 hq
  have hb₀ := kLin_lineVal κ B z
  have k₁ := (hR (kLinGroup κ 2 (B : Causal.Flat.lorentz 2)) _ _ hm₁).2 r₁
  have k₂ := (hR (kLinGroup κ 2 (B : Causal.Flat.lorentz 2)) _ _ hm0).2 r₂
  exact (hR (kLinGroup κ 2 (B : Causal.Flat.lorentz 2)) _ _ hm₁).1
    (hNt _ ⟨hb₁, hmem hm₁⟩ _ ⟨by rw [hb₀]; exact mem_of_mem_nhds hN, hmem hm0⟩ _ ⟨hb₂, hmem hm₂⟩
      k₁ k₂)

end Model

/-! ## 2. Concatenation at any junction, chains -/

section Concat

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **The line clause at a junction on a singular line.** -/
theorem junction_lineClauseS {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    (hT : IsLocTrans κ R) {γ₁ γ₂ : ℝ → M} (h₁ : A.IsCurve R γ₁) (h₂ : A.IsCurve R γ₂)
    (hj : γ₁ 1 = γ₂ 0) (hjl : A.IsSingLinePoint (γ₁ 1)) :
    A.LineClauseS R (concatPath γ₁ γ₂) (1 / 2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcont := continuousOn_concatPath h₁.1 h₂.1 hj
  have hjs := hjl.1
  obtain ⟨-, L, _, C, Δ, φ, hφs, -, hφ⟩ := id hjl
  obtain ⟨ε₁, hε₁, hw₁⟩ := lineClause_in_model hφ hR h1 (h₁.1 1 h1) hjs hφs (h₁.2.2 1 h1 hjl)
  obtain ⟨ε₂, hε₂, hw₂⟩ := lineClause_in_model hφ hR h0 (h₂.1 0 h0) (hj ▸ hjs) (hj ▸ hφs)
    (h₂.2.2 0 h0 (hj ▸ hjl))
  have hzs : φ (γ₁ 1) ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (hφ.1 _ hφs).2 hjs
  obtain ⟨V, hV, htr⟩ := eventually_trans_lineVal Δ hR hT hzs
  have hq₀ : Δ.IsDevVal κ (φ (γ₁ 1)) (C.lineVal κ (φ (γ₁ 1))) := Or.inr ⟨hzs, rfl⟩
  have hW : φ.source ∩ φ ⁻¹' V ∈ 𝓝 (concatPath γ₁ γ₂ (1 / 2)) := by
    rw [concatPath_half]
    exact inter_mem (φ.open_source.mem_nhds hφs) ((φ.continuousAt hφs).preimage_mem_nhds hV)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont (1 / 2) hhalf).preimage_mem_nhdsWithin hW)
  set ε := min δ (min (ε₁ / 2) (ε₂ / 2)) with hεdef
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith) (by linarith))
  have mδ : ε ≤ δ := min_le_left _ _
  have m1 : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : ε ≤ ε₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hin : ∀ u ∈ parWin (1 / 2) ε, concatPath γ₁ γ₂ u ∈ φ.source ∧
      φ (concatPath γ₁ γ₂ u) ∈ V := fun u hu => by
    refine hball ⟨?_, hu.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
  have hL : ∀ u ∈ parWin (1 / 2) ε, u ≤ 1 / 2 → 2 * u ∈ parWin 1 ε₁ := fun u hu hu2 =>
    ⟨⟨by linarith [hu.1.1], by linarith⟩, by linarith [hu.2.1], by linarith⟩
  have hRt : ∀ u ∈ parWin (1 / 2) ε, 1 / 2 ≤ u → 2 * u - 1 ∈ parWin 0 ε₂ := fun u hu hu2 =>
    ⟨⟨by linarith, by linarith [hu.1.2]⟩, by linarith, by linarith [hu.2.2]⟩
  -- pairs in the first half, pairs in the second half
  have hR1 : ∀ u ∈ parWin (1 / 2) ε, ∀ v ∈ parWin (1 / 2) ε, v ≤ 1 / 2 → u < v →
      (concatPath γ₁ γ₂ u ∈ A.sing ∨ concatPath γ₁ γ₂ v ∈ A.sing) → ∀ q₁ q₂,
      Δ.IsDevVal κ (φ (concatPath γ₁ γ₂ u)) q₁ → Δ.IsDevVal κ (φ (concatPath γ₁ γ₂ v)) q₂ →
        R q₁ q₂ := fun u hu v hv hv2 huv => by
    have hu2 : u ≤ 1 / 2 := by linarith
    rw [concatPath_of_le hu2, concatPath_of_le hv2]
    exact hw₁ _ (hL u hu hu2) _ (hL v hv hv2) (by linarith)
  have hR2 : ∀ u ∈ parWin (1 / 2) ε, ∀ v ∈ parWin (1 / 2) ε, 1 / 2 ≤ u → u < v →
      (concatPath γ₁ γ₂ u ∈ A.sing ∨ concatPath γ₁ γ₂ v ∈ A.sing) → ∀ q₁ q₂,
      Δ.IsDevVal κ (φ (concatPath γ₁ γ₂ u)) q₁ → Δ.IsDevVal κ (φ (concatPath γ₁ γ₂ v)) q₂ →
        R q₁ q₂ := fun u hu v hv hu2 huv => by
    have hv2 : 1 / 2 ≤ v := by linarith
    rw [concatPath_of_ge hj hu2, concatPath_of_ge hj hv2]
    exact hw₂ _ (hRt u hu hu2) _ (hRt v hv hv2) (by linarith)
  have hmid : (1 / 2 : ℝ) ∈ parWin (1 / 2) ε := ⟨⟨by linarith, by linarith⟩, hhalf⟩
  have hcs : concatPath γ₁ γ₂ (1 / 2) ∈ A.sing := by rw [concatPath_half]; exact hjs
  have hcq : Δ.IsDevVal κ (φ (concatPath γ₁ γ₂ (1 / 2))) (C.lineVal κ (φ (γ₁ 1))) := by
    rw [concatPath_half]; exact hq₀
  refine ⟨L, inferInstance, C, Δ, φ, hφ, ε, hε, fun s₁ hs₁ => (hin s₁ hs₁).1,
    fun s₁ hs₁ s₂ hs₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
  by_cases hs₂' : s₂ ≤ 1 / 2
  · exact hR1 s₁ hs₁ s₂ hs₂ hs₂' h12 hor q₁ q₂ hq₁ hq₂
  by_cases hs₁' : 1 / 2 ≤ s₁
  · exact hR2 s₁ hs₁ s₂ hs₂ hs₁' h12 hor q₁ q₂ hq₁ hq₂
  rw [not_le] at hs₁' hs₂'
  exact htr _ (hin s₁ hs₁).2 _ (hin s₂ hs₂).2
    (hor.imp (hφ.1 _ (hin s₁ hs₁).1).2 (hφ.1 _ (hin s₂ hs₂).1).2) q₁ q₂ hq₁ hq₂
    (hR1 s₁ hs₁ _ hmid le_rfl hs₁' (Or.inr hcs) _ _ hq₁ hcq)
    (hR2 _ hmid s₂ hs₂ le_rfl hs₂' (Or.inl hcs) _ _ hcq hq₂)

/-- **(1) Concatenation of curves of record at any junction** (every `κ`, every singular
κ-structure, every `G_κ`-invariant relation `R` transitive near the diagonal): two `R`-curves with
`γ₁ 1 = γ₂ 0` concatenate into an `R`-curve, the junction being a regular point, a point of a
singular line (time-like, light-like or space-like) or an interaction (where only continuity is
asked of the curves of record). -/
theorem isCurve_concat {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) (hT : IsLocTrans κ R)
    {γ₁ γ₂ : ℝ → M} (h₁ : A.IsCurve R γ₁) (h₂ : A.IsCurve R γ₂) (hj : γ₁ 1 = γ₂ 0) :
    A.IsCurve R (concatPath γ₁ γ₂) := by
  by_cases hjl : A.IsSingLinePoint (γ₁ 1)
  swap
  · exact h₁.concat hR hT h₂ hj hjl
  have hm1 : ∀ u v : ℝ, u < v → 2 * u < 2 * v := fun u v h => by linarith
  have hm2 : ∀ u v : ℝ, u < v → 2 * u - 1 < 2 * v - 1 := fun u v h => by linarith
  refine ⟨continuousOn_concatPath h₁.1 h₂.1 hj, fun s hs hsr => ?_, fun s hs hsl => ?_⟩
  · rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
    · rw [concatPath_of_le hlt.le] at hsr
      exact regClause_transfer (concat_window_left hlt) hm1
        (h₁.2.1 _ ⟨by linarith [hs.1], by linarith⟩ hsr)
    · subst heq
      rw [concatPath_half] at hsr
      exact absurd hjl.1 hsr
    · rw [concatPath_of_lt hgt] at hsr
      exact regClause_transfer (concat_window_right hgt) hm2
        (h₂.2.1 _ ⟨by linarith, by linarith [hs.2]⟩ hsr)
  · show A.LineClauseS R (concatPath γ₁ γ₂) s
    rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
    · rw [concatPath_of_le hlt.le] at hsl
      exact lineClauseS_transfer (concat_window_left hlt) hm1
        (h₁.2.2 _ ⟨by linarith [hs.1], by linarith⟩ hsl)
    · subst heq
      exact junction_lineClauseS hR hT h₁ h₂ hj hjl
    · rw [concatPath_of_lt hgt] at hsl
      exact lineClauseS_transfer (concat_window_right hgt) hm2
        (h₂.2.2 _ ⟨by linarith, by linarith [hs.2]⟩ hsl)

/-- **(2) Chains are single curves** (every `κ`, every singular κ-structure, `R` invariant and
transitive near the diagonal, every `U`), with no hypothesis on the singular points. -/
theorem transGen_curveJoin_iff_all {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    (hT : IsLocTrans κ R) {U : Set M} {x y : M} :
    TransGen (CurveJoin (A.IsCurve R) U) x y ↔ CurveJoin (A.IsCurve R) U x y := by
  refine ⟨fun h => ?_, TransGen.single⟩
  induction h with
  | single h => exact h
  | tail _ hbc ih =>
    obtain ⟨γ₁, h₁, hU₁, h₁0, h₁1⟩ := ih
    obtain ⟨γ₂, h₂, hU₂, h₂0, h₂1⟩ := hbc
    refine ⟨concatPath γ₁ γ₂, isCurve_concat hR hT h₁ h₂ (h₁1.trans h₂0.symm), fun s hs => ?_,
      by rw [concatPath_zero, h₁0], by rw [concatPath_one, h₂1]⟩
    by_cases hs2 : s ≤ 1 / 2
    · rw [concatPath_of_le hs2]; exact hU₁ _ ⟨by linarith [hs.1], by linarith⟩
    · rw [concatPath_of_lt (not_le.1 hs2)]; exact hU₂ _ ⟨by linarith, by linarith [hs.2]⟩

/-- **The relations of the precausality are the printed ones**, `κ ≤ 0`: `x ≤_U y` iff one causal
curve of record inside `U` joins `x` to `y`, `x ≪_U y` iff one time-like curve does. -/
theorem precausality_iff_curveJoin (hκ : κ ≤ 0) {U : TopologicalSpace.Opens M} {x y : M} :
    (A.precausality.le U x y ↔ CurveJoin (A.IsCurve (KLe κ)) U x y) ∧
      (A.precausality.lt U x y ↔ CurveJoin (A.IsCurve (KLt κ)) U x y) :=
  ⟨transGen_curveJoin_iff_all (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ),
    transGen_curveJoin_iff_all (isKInvariant_klt κ) (isLocTrans_klt_of_nonpos hκ)⟩

end Concat

/-! ## 3. The printed definition of a Cauchy surface is the one of record -/

section Cauchy

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
  {C : Causal.Causality M} {S : Set M}

/-- **A constant curve is time-like exactly at an interaction** (every `κ`): at a regular point and
at a point of a singular line `KLt κ` would relate a value to itself; at an interaction the curves
of record are only asked to be continuous. -/
theorem isCurve_klt_const_iff {x : M} : A.IsCurve (KLt κ) (fun _ => x) ↔ A.IsInteraction x := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hwin : ∀ ε > 0, (0 : ℝ) ∈ parWin 0 ε ∧ min (ε / 2) 1 ∈ parWin 0 ε ∧ 0 < min (ε / 2) 1 := by
    intro ε hε
    have hu : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    exact ⟨⟨⟨by linarith, by linarith⟩, h0⟩,
      ⟨⟨by linarith, by linarith [min_le_left (ε / 2) 1]⟩, hu.le, min_le_right _ _⟩, hu⟩
  rw [isInteraction_iff]
  constructor
  · intro h
    have hx : x ∈ A.sing := by
      by_contra hx
      obtain ⟨e, -, ε, hε, hw⟩ := h.2.1 0 h0 hx
      obtain ⟨w0, w1, hu⟩ := hwin ε hε
      exact not_klt_self_of_mem (e x).2 ((hw 0 w0).2 _ w1 hu)
    refine ⟨hx, fun hl => ?_⟩
    obtain ⟨L, _, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := h.2.2 0 h0 hl
    obtain ⟨w0, w1, hu⟩ := hwin ε hε
    obtain ⟨q, hq⟩ := Δ.exists_isDevVal κ (φ x)
    exact not_klt_self_of_mem (IsDevVal.mem Δ hq).1 (hw 0 w0 _ w1 hu (Or.inl hx) q q hq hq)
  · rintro ⟨hx, hl⟩
    exact ⟨continuousOn_const, fun _ _ h => absurd hx h, fun _ _ h => absurd h hl⟩

/-- **The relational acausality follows from the acausality of the curves**, `κ ≤ 0`, every
singular κ-structure: a chain is one curve, and a curve with both ends on `S` is constant. -/
theorem isAcausal_precausality_all (hκ : κ ≤ 0) (hS : A.IsAcausal S) :
    ∀ x ∈ S, ∀ y ∈ S, A.precausality.le ⊤ x y → x = y := by
  intro x hx y hy hxy
  obtain ⟨γ, hγ, -, rfl, rfl⟩ := (precausality_iff_curveJoin hκ).1.1 hxy
  by_contra hne
  exact hS γ hγ (fun _ _ => trivial) hx hy ⟨1, ⟨zero_le_one, le_rfl⟩, Ne.symm hne⟩

/-- **The relational achronality, exactly**, `κ ≤ 0`, every singular κ-structure: for `S` acausal
for the curves, no `x ≪ y` holds on `S` iff no point of `S` is an interaction. -/
theorem isAchronal_precausality_iff (hκ : κ ≤ 0) (hS : A.IsAcausal S) :
    (∀ x ∈ S, ∀ y ∈ S, ¬ A.precausality.lt ⊤ x y) ↔ ∀ x ∈ S, ¬ A.IsInteraction x := by
  constructor
  · intro h x hx hi
    exact h x hx x hx (TransGen.single ⟨_, isCurve_klt_const_iff.2 hi, fun _ _ => trivial, rfl, rfl⟩)
  · intro h x hx y hy hxy
    obtain ⟨γ, hγ, -, rfl, rfl⟩ := (precausality_iff_curveJoin hκ).2.1 hxy
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0 := by
      intro s hs
      by_contra hne
      exact hS γ (hγ.mono fun _ _ => KLt.kle) (fun _ _ => trivial) hx hy ⟨s, hs, hne⟩
    refine h _ hx (isCurve_klt_const_iff.1 ?_)
    refine ⟨continuousOn_const, fun s hs hr => ?_, fun s hs hl => ?_⟩
    · obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 s hs (by rw [hconst s hs]; exact hr)
      refine ⟨e, he, ε, hε, fun s₁ h₁ => ?_⟩
      have := hw s₁ h₁
      rw [hconst s₁ h₁.2] at this
      exact ⟨this.1, fun s₂ h₂ h12 => by have := this.2 s₂ h₂ h12; rwa [hconst s₂ h₂.2] at this⟩
    · obtain ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := hγ.2.2 s hs (by rw [hconst s hs]; exact hl)
      refine ⟨L, tL, C, Δ, φ, hφ, ε, hε, fun s₁ h₁ => hconst s₁ h₁.2 ▸ hsrc s₁ h₁, ?_⟩
      intro s₁ h₁ s₂ h₂ h12
      have := hw s₁ h₁ s₂ h₂ h12
      rwa [hconst s₁ h₁.2, hconst s₂ h₂.2] at this

/-- **An interaction in a compatible Causality**, `κ ≤ 0`: if `C` extends `A.precausality` and `x`
is an interaction which is not an isolated point of `M`, then `x` lies on a non-constant closed
causal curve of record: `x ≪ x` and the openness of the futures and pasts of `C` give `y ≠ x` with
`x ≪ y ≪ x`. -/
theorem exists_closed_curve_of_isInteraction (hκ : κ ≤ 0)
    (hC : C.toPrecausality = A.precausality) {x : M} (hx : A.IsInteraction x)
    (hiso : ¬ IsOpen ({x} : Set M)) :
    ∃ γ, A.IsCurve (KLe κ) γ ∧ γ 0 = x ∧ γ 1 = x ∧ IsNontrivialOn γ := by
  have hself : C.lt ⊤ x x := by
    have h : A.precausality.lt ⊤ x x :=
      TransGen.single ⟨_, isCurve_klt_const_iff.2 hx, fun _ _ => trivial, rfl, rfl⟩
    rwa [← hC] at h
  have hU : {y | C.lt ⊤ x y} ∩ {y | C.lt ⊤ y x} ∈ 𝓝 x :=
    ((C.isOpen_lt_right ⊤ x).inter (C.isOpen_lt_left ⊤ x)).mem_nhds ⟨hself, hself⟩
  obtain ⟨y, ⟨h1, h2⟩, hne⟩ : ∃ y ∈ {y | C.lt ⊤ x y} ∩ {y | C.lt ⊤ y x}, y ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hiso (isOpen_singleton_iff_nhds_eq_pure x |>.2 (le_antisymm
      (le_pure_iff.2 (mem_of_superset hU hcon)) (pure_le_nhds x)))
  have h1' : A.precausality.lt ⊤ x y := by rw [← hC]; exact h1
  have h2' : A.precausality.lt ⊤ y x := by rw [← hC]; exact h2
  obtain ⟨γ₁, hγ₁, -, a0, a1⟩ := (precausality_iff_curveJoin hκ).1.1 (A.precausality_le_of_lt h1')
  obtain ⟨γ₂, hγ₂, -, b0, b1⟩ := (precausality_iff_curveJoin hκ).1.1 (A.precausality_le_of_lt h2')
  refine ⟨concatPath γ₁ γ₂, isCurve_concat (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ)
    hγ₁ hγ₂ (a1.trans b0.symm), by rw [concatPath_zero, a0], by rw [concatPath_one, b1],
    1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [concatPath_half, concatPath_zero, a0, a1]
  exact hne

/-- **(3), exact form**: `κ ≤ 0`, every singular κ-structure `A`, `C` extending `A.precausality`.
`S` is a Cauchy surface of record iff it is a printed one and carries no interaction which is an
isolated point of `M`. No hypothesis on the singular points of `A`: at an interaction which is not
isolated the printed acausality already fails (`exists_closed_curve_of_isInteraction`). -/
theorem isCauchySurfaceFor_iff_printed_and (hκ : κ ≤ 0) (hC : C.toPrecausality = A.precausality) :
    A.IsCauchySurfaceFor C S ↔
      A.IsCauchySurfacePrinted C S ∧ ∀ x ∈ S, A.IsInteraction x → ¬ IsOpen ({x} : Set M) := by
  have hle : ∀ {x y}, C.le ⊤ x y ↔ A.precausality.le ⊤ x y := by rw [← hC]
  have hlt : ∀ {x y}, C.lt ⊤ x y ↔ A.precausality.lt ⊤ x y := by rw [← hC]
  constructor
  · intro h
    refine ⟨h.isCauchySurfacePrinted, fun x hx hi => absurd hi ?_⟩
    exact (isAchronal_precausality_iff hκ h.2.2.1).1
      (fun x hx y hy hxy => h.2.2.2.2.1 x hx y hy (hlt.2 hxy)) x hx
  · rintro ⟨⟨h2, h3, h6⟩, hint⟩
    have hno : ∀ x ∈ S, ¬ A.IsInteraction x := fun x hx hi => by
      obtain ⟨γ, hγ, g0, g1, hn⟩ := exists_closed_curve_of_isInteraction hκ hC hi (hint x hx hi)
      exact h3 γ hγ (fun _ _ => trivial) (g0 ▸ hx) (g1 ▸ hx) hn
    exact isCauchySurfaceFor_iff_meets.2 ⟨⟨hC, h2, h3,
      fun x hx y hy hxy => isAcausal_precausality_all hκ h3 x hx y hy (hle.1 hxy),
      fun x hx y hy hxy => (isAchronal_precausality_iff hκ h3).2 hno x hx y hy (hlt.1 hxy)⟩, h6⟩

/-- **(3) The printed definition is the one of record**, `κ ≤ 0`, no interaction,
`C.toPrecausality = A.precausality`. -/
theorem isCauchySurfaceFor_iff_printed (hκ : κ ≤ 0) (hA : ∀ x, ¬ A.IsInteraction x)
    (hC : C.toPrecausality = A.precausality) :
    A.IsCauchySurfaceFor C S ↔ A.IsCauchySurfacePrinted C S := by
  rw [isCauchySurfaceFor_iff_printed_and hκ hC]
  exact and_iff_left fun x _ hi => absurd hi (hA x)

/-- **(3) with interactions allowed**: `κ ≤ 0`, `C.toPrecausality = A.precausality`, no point of
`M` isolated (every manifold of positive dimension). A Cauchy surface of either kind then carries
no interaction. -/
theorem isCauchySurfaceFor_iff_printed_of_no_isolated (hκ : κ ≤ 0)
    (hM : ∀ x : M, ¬ IsOpen ({x} : Set M)) (hC : C.toPrecausality = A.precausality) :
    (A.IsCauchySurfaceFor C S ↔ A.IsCauchySurfacePrinted C S) ∧
      (A.IsCauchySurfacePrinted C S → ∀ x ∈ S, ¬ A.IsInteraction x) := by
  have h : A.IsCauchySurfaceFor C S ↔ A.IsCauchySurfacePrinted C S := by
    rw [isCauchySurfaceFor_iff_printed_and hκ hC]
    exact and_iff_left fun x _ _ => hM x
  refine ⟨h, fun hp x hx hi => ?_⟩
  obtain ⟨γ, hγ, g0, g1, hn⟩ := exists_closed_curve_of_isInteraction hκ hC hi (hM x)
  exact hp.2.1 γ hγ (fun _ _ => trivial) (g0 ▸ hx) (g1 ▸ hx) hn

/-- **Global hyperbolicity, printed**, `κ ≤ 0`, no interaction: `A` is globally hyperbolic (record)
iff some Causality extending `A.precausality` has a printed Cauchy surface. -/
theorem isGloballyHyperbolic_iff_printed (hκ : κ ≤ 0) (hA : ∀ x, ¬ A.IsInteraction x) :
    A.IsGloballyHyperbolic ↔ ∃ (C : Causal.Causality M) (S : Set M),
      C.toPrecausality = A.precausality ∧ A.IsCauchySurfacePrinted C S := by
  constructor
  · rintro ⟨C, S, h⟩
    exact ⟨C, S, h.1, h.isCauchySurfacePrinted⟩
  · rintro ⟨C, S, hC, h⟩
    exact ⟨C, S, (isCauchySurfaceFor_iff_printed hκ hA hC).2 h⟩

/-- **Cauchy embeddings, printed** (`IsCauchyEmbeddingFor`), `κ ≤ 0`, `C` and `D` extending the
precausalities of `A` and `B`, no interaction of `A` or `B` an isolated point (in particular no
interaction at all, or `M` and `N` without isolated point): the definition of record is « `i` is an
isometric embedding, `S` a printed Cauchy surface of `M` and `i(S)` a printed one of `N` ». -/
theorem isCauchyEmbeddingFor_iff_printed {N : Type*} [TopologicalSpace N]
    {B : SingularKStructure κ N} {D : Causal.Causality N} {i : M → N} (hκ : κ ≤ 0)
    (hA : ∀ x, A.IsInteraction x → ¬ IsOpen ({x} : Set M))
    (hB : ∀ x, B.IsInteraction x → ¬ IsOpen ({x} : Set N))
    (hC : C.toPrecausality = A.precausality) (hD : D.toPrecausality = B.precausality) :
    A.IsCauchyEmbeddingFor B C D i S ↔ A.IsIsometricEmbedding B i ∧
      A.IsCauchySurfacePrinted C S ∧ B.IsCauchySurfacePrinted D (i '' S) := by
  unfold SingularChartStructure.IsCauchyEmbeddingFor
  rw [isCauchySurfaceFor_iff_printed_and hκ hC, isCauchySurfaceFor_iff_printed_and hκ hD,
    and_iff_left fun x _ => hA x, and_iff_left fun x _ => hB x]

end Cauchy

/-! ## 4. Particle structures, `κ = −1` -/

section Particle

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **(3) for particles**, `κ = −1`: for a particle structure and its Causality
`adsParticleCausality`, the Cauchy surfaces of record are the printed ones. -/
theorem isCauchySurfaceFor_particle_iff (hA : A.IsParticleStructure) {S : Set M} :
    A.IsCauchySurfaceFor (A.adsParticleCausality hA) S ↔
      A.IsCauchySurfacePrinted (A.adsParticleCausality hA) S :=
  isCauchySurfaceFor_iff_printed (by norm_num) hA.not_isInteraction rfl

/-- **(4) « globally hyperbolic if it admits a Cauchy surface », printed**, `κ = −1`, `A` a
particle structure. -/
theorem isGloballyHyperbolic_particle_iff (hA : A.IsParticleStructure) :
    A.IsGloballyHyperbolic ↔ ∃ S, A.IsCauchySurfacePrinted (A.adsParticleCausality hA) S := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := h.isGloballyHyperbolicFor (A.adsParticleCausality_toPrecausality hA)
    exact ⟨S, hS.isCauchySurfacePrinted⟩
  · rintro ⟨S, hS⟩
    exact ⟨_, S, (isCauchySurfaceFor_particle_iff hA).2 hS⟩

/-- **An isometric embedding into a particle structure has a particle structure as source** (every
`κ`): the local models compose with the embedding. -/
theorem isParticleStructure_of_isIsometricEmbedding {κ : ℝ} {N : Type*} [TopologicalSpace N]
    {A : SingularKStructure κ M} {B : SingularKStructure κ N} {i : M → N}
    (hB : B.IsParticleStructure) (hi : A.IsIsometricEmbedding B i) : A.IsParticleStructure := by
  obtain ⟨ψ, hs, -, hψ⟩ := hi
  intro x hx
  have hxs : x ∈ ψ.source := hs ▸ mem_univ x
  obtain ⟨L, tL, C, Δ, ⟨φ, h1, h2, h3⟩, hp⟩ := hB (ψ x) ((hψ.1 x hxs).2 hx)
  exact ⟨L, tL, C, Δ, ⟨ψ.trans φ, by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxs, h1⟩, h2, hψ.trans h3⟩, hp⟩

/-- **The Cauchy embeddings of § 6.5 are the printed ones**, `κ = −1`, the target `B` a particle
structure, `C` and `D` extending the precausalities. -/
theorem isCauchyEmbeddingFor_particle_iff {N : Type*} [TopologicalSpace N]
    {B : SingularKStructure (-1) N} {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N}
    {S : Set M} (hB : B.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) :
    A.IsCauchyEmbeddingFor B C D i S ↔ A.IsIsometricEmbedding B i ∧
      A.IsCauchySurfacePrinted C S ∧ B.IsCauchySurfacePrinted D (i '' S) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1.isCauchySurfacePrinted, h.2.2.isCauchySurfacePrinted⟩
  · rintro ⟨hi, h1, h2⟩
    have hA := isParticleStructure_of_isIsometricEmbedding hB hi
    exact ⟨hi, (isCauchySurfaceFor_iff_printed (by norm_num) hA.not_isInteraction hC).2 h1,
      (isCauchySurfaceFor_iff_printed (by norm_num) hB.not_isInteraction hD).2 h2⟩

end Particle

/-! ## 5. Instances -/

section Instances

/-- **Instance of (3) and (4), with a particle on the surface**: in the static particle domain of
`exists_staticParticleCauchy_instance` (cone angle `π`), a particle structure `B` at `κ = −1`, the
slice `T` is a printed Cauchy surface for `adsParticleCausality`, it contains a singular point, it is
a Cauchy surface of record and `B` is globally hyperbolic, both obtained from the printed form. -/
theorem exists_printed_particle_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (M : TopologicalSpace.Opens (Susp (BiSusp L)))
      (hB : ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsParticleStructure) (T : Set M),
      C.coneAngle = Real.pi ∧
      (T ∩ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing).Nonempty ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsCauchySurfacePrinted
        (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality hB) T ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsCauchySurfaceFor
        (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality hB) T ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsGloballyHyperbolic := by
  obtain ⟨L, _, C, Δ, hA, hθ, M, T, x, -, hx, -, hS⟩ := exists_staticParticleCauchy_instance
  have hB := hA.restrictOpens (U := M)
  have hS' : ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsCauchySurfacePrinted
      (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality hB) T := by
    rw [← causality_eq_of_toPrecausality_eq (hS.1.trans rfl :
      _ = (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
        hB).toPrecausality)]
    exact hS.isCauchySurfacePrinted
  exact ⟨L, inferInstance, C, Δ, M, hB, T, hθ, ⟨x, hx⟩, hS',
    (isCauchySurfaceFor_particle_iff hB).2 hS', (isGloballyHyperbolic_particle_iff hB).2 ⟨T, hS'⟩⟩

/-- **Instance of the Cauchy embeddings**, `κ = −1`: the static sub-domain of `ũAdS₃` in the static
domain, not onto. All the hypotheses and both sides of `isCauchyEmbeddingFor_particle_iff` hold: the
target is a particle structure (with no singular point), the two Causalities extend the
precausalities, the inclusion is an isometric embedding, and the slice and its image are printed
Cauchy surfaces. -/
theorem exists_printed_cauchyEmbedding_instance :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N)
      (A : SingularKStructure (-1) M) (B : SingularKStructure (-1) N) (C : Causal.Causality M)
      (D : Causal.Causality N) (i : M → N) (S : Set M), B.IsParticleStructure ∧
      C.toPrecausality = A.precausality ∧ D.toPrecausality = B.precausality ∧
      A.IsIsometricEmbedding B i ∧ A.IsCauchySurfacePrinted C S ∧
      B.IsCauchySurfacePrinted D (i '' S) ∧ A.IsCauchyEmbeddingFor B C D i S ∧
      ¬ Function.Surjective i := by
  have h := adsStatic_isCauchyEmbeddingFor
  have hB := IsParticleStructure.restrictOpens (U := adsStaticDomain)
    adsCoverStructure_isParticleStructure
  obtain ⟨h1, h2, h3⟩ := (isCauchyEmbeddingFor_particle_iff hB h.2.1.1 h.2.2.1).1 h
  exact ⟨_, _, _, _, _, _, _, _, _, _, hB, h.2.1.1, h.2.2.1, h1, h2, h3, h, adsStatic_not_surjective⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Instance of (1), along the line**: two consecutive pieces of a time-like singular line of
`e(𝔢(L))`, `κ = −1`, meeting at a singular-line point; both are time-like curves with
all their values on the line, so is their concatenation, and its ends are distinct. -/
theorem exists_concat_along_line :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (γ₁ γ₂ : ℝ → Susp (BiSusp L)), Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧
      (∀ t, γ₁ t ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        γ₂ t ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing) ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ₁ ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ₂ ∧
      γ₁ 1 = γ₂ 0 ∧ (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePoint (γ₁ 1) ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) (concatPath γ₁ γ₂) ∧
      concatPath γ₁ γ₂ 0 ≠ concatPath γ₁ γ₂ 1 := by
  obtain ⟨L, tL, C, Δ, -, s, hQ, hs, hθ, hs0, -, -, hne⟩ := exists_singLine_chronal
  haveI := C.nonempty
  have h₁ := Δ.isCurve_structure (isKInvariant_klt (-1)) (Δ.isCurve_singLine hQ (a := -1) (b := 0)
    (by norm_num) (hs.mono (Icc_subset_Icc le_rfl zero_le_one))
    fun u hu => hθ u ⟨hu.1, hu.2.trans zero_le_one⟩)
  have h₂ := Δ.isCurve_structure (isKInvariant_klt (-1)) (Δ.isCurve_singLine hQ (a := 0) (b := 1)
    (by norm_num) (hs.mono (Icc_subset_Icc (by norm_num) le_rfl))
    fun u hu => hθ u ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hu.1, hu.2⟩)
  have hsing : ∀ u, singLine L u ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun u => by
    rw [Δ.kSuspStructure_sing_eq]; exact mem_range_self u
  refine ⟨L, tL, C, Δ, _, _, hQ, fun t => ⟨hsing _, hsing _⟩, h₁, h₂, by norm_num, ?_,
    isCurve_concat (isKInvariant_klt _) (isLocTrans_klt_of_nonpos (by norm_num)) h₁ h₂
      (by norm_num), ?_⟩
  · exact (Δ.isParticleStructure (-1) hQ).isSingLinePoint (hsing _)
  · rw [concatPath_zero, concatPath_one]
    norm_num
    exact hne

/-- **A curve crossing the line of `e(𝔢(L))`**, `κ = −1`, any link with a future and a past
(`ℍ⁺(𝔢(L))`, `ℍ⁻(𝔢(L))` not empty): a time-like curve from a regular point to the vertex `x`, one
from `x` to a regular point, and their concatenation, a time-like curve of record. -/
theorem exists_concat_across_line (Δ : C.DevData) (hf : (Δ.hypPart true).Nonempty)
    (hp : (Δ.hypPart false).Nonempty) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    ∃ γ₁ γ₂ : ℝ → Susp (BiSusp L),
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ₁ ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ₂ ∧ γ₁ 1 = x ∧ γ₂ 0 = x ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePoint x ∧
      γ₁ 0 ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      γ₂ 1 ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) (concatPath γ₁ γ₂) := by
  have reg : ∀ {b : Bool}, (Δ.hypPart b).Nonempty → ∃ y ∈ suspCone (Δ.hypPart b),
      y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    intro b h
    obtain ⟨σ, hσ, hσp⟩ := Δ.exists_mem_hypPart_notMem_poles h
    refine ⟨Susp.mk (σ, 1), ⟨(σ, 1), ⟨hσ, (one_pos : (0 : NNReal) < 1)⟩, rfl⟩, ?_⟩
    rintro (h0 | ⟨q, ⟨hq, -⟩, hqe⟩)
    · exact one_ne_zero (Susp.mk_mem_O.1 h0)
    · rcases eq_or_lt_of_le (bot_le : (0 : NNReal) ≤ q.2) with h2 | h2
      · have : Susp.mk (σ, (1 : NNReal)) ∈ (Susp.O : Set (Susp (BiSusp L))) :=
          hqe ▸ Susp.mk_mem_O.2 h2.symm
        exact one_ne_zero (Susp.mk_mem_O.1 this)
      · have := Susp.eq_of_mk_eq_of_pos hqe h2
        rw [this] at hq
        exact hσp hq
  obtain ⟨y, hy, hys⟩ := reg hf
  obtain ⟨y', hy', hys'⟩ := reg hp
  rw [← Δ.chronFuture_vertex hx] at hy
  rw [← Δ.chronPast_vertex hx] at hy'
  obtain ⟨γ₂, h₂, b0, rfl⟩ := hy
  obtain ⟨γ₁, h₁, rfl, a1⟩ := hy'
  have h₁' := Δ.isCurve_structure (isKInvariant_klt (-1)) h₁
  have h₂' := Δ.isCurve_structure (isKInvariant_klt (-1)) h₂
  have hxl : (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePoint x :=
    ⟨Δ.mem_sing_of_mem_O hx, L, inferInstance, C, Δ, OpenPartialHomeomorph.refl _, trivial, hx,
      SingularChartStructure.isIso_refl _⟩
  exact ⟨γ₁, γ₂, h₁', h₂', a1, b0, hxl, hys', hys,
    isCurve_concat (isKInvariant_klt _) (isLocTrans_klt_of_nonpos (by norm_num)) h₁' h₂'
      (a1.trans b0.symm)⟩

/-- **Instances of the crossing, the three kinds of line**: a time-like, a light-like and a
space-like `p`, each with a link whose `ℍ⁺` and `ℍ⁻` are not empty, the hypotheses of
`exists_concat_across_line`. -/
theorem exists_links_with_future_and_past :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ (Δ.hypPart true).Nonempty ∧ (Δ.hypPart false).Nonempty) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ (Δ.hypPart true).Nonempty ∧ (Δ.hypPart false).Nonempty) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      0 < Causal.Flat.minkQ (C.pt : 𝕄) ∧ (Δ.hypPart true).Nonempty ∧
        (Δ.hypPart false).Nonempty) := by
  have key : ∀ {X : Type} [TopologicalSpace X] {n : ℕ}, 0 < n →
      Nonempty (ConnectedComponents X ≃ Fin n) → Nonempty X := by
    rintro X _ n hn ⟨e⟩
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, hn⟩)
    exact ⟨x⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨L, tL, C, Δ, -, -, hQ, -⟩ := exists_timelike_line_futpast
    exact ⟨L, tL, C, Δ, hQ, (Δ.isConnected_hypPart_of_timelike hQ true).nonempty,
      (Δ.isConnected_hypPart_of_timelike hQ false).nonempty⟩
  · obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .bdPlus
    obtain ⟨L, tL, C, rfl, hC⟩ := exists_hasType_listed.2 true p (HS.region_eq_of_mem hp) true 1 le_rfl
    obtain ⟨Δ⟩ := C.nonempty_devData
    obtain ⟨h1, h2⟩ := Δ.hypPart_count hC
    refine ⟨L, tL, C, Δ, hp.1, ?_, ?_⟩
    · exact nonempty_coe_sort.1 (key (by simp [LinkType.toLine, LinkType.futureCount, LineType.futureCount]) h1)
    · exact nonempty_coe_sort.1 (key (by simp [LinkType.toLine, LinkType.pastCount, LineType.pastCount]) h2)
  · obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .deSitter
    obtain ⟨L, tL, C, rfl, hC⟩ := (exists_hasType_listed.1 p hp).2 true 1 le_rfl
    obtain ⟨Δ⟩ := C.nonempty_devData
    obtain ⟨h1, h2⟩ := Δ.hypPart_count hC
    refine ⟨L, tL, C, Δ, hp, ?_, ?_⟩
    · exact nonempty_coe_sort.1 (key (by simp [LinkType.toLine, LinkType.futureCount, LineType.futureCount]) h1)
    · exact nonempty_coe_sort.1 (key (by simp [LinkType.toLine, LinkType.pastCount, LineType.pastCount]) h2)

/-- The structure on one point, every `κ`: the point is singular, there is no chart. -/
def onePoint (κ : ℝ) : SingularKStructure κ PUnit.{1} where
  sing := univ
  atlas := ∅
  compatible := by simp
  support_eq := by simp [support]

/-- **The clause on isolated interactions is needed** (every `κ`): on a one-point `M` whose point is
declared singular, an interaction, some Causality extends the precausality, and `M` itself is a
printed Cauchy surface which is not one of record (`x ≪ x`). `M` is not a 3-manifold. -/
theorem onePoint_printed_and_not_record (κ : ℝ) :
    ∃ C : Causal.Causality PUnit.{1}, C.toPrecausality = (onePoint κ).precausality ∧
      (∀ x, (onePoint κ).IsInteraction x) ∧
      (onePoint κ).IsCauchySurfacePrinted C univ ∧ ¬ (onePoint κ).IsCauchySurfaceFor C univ := by
  have hint : ∀ x, (onePoint κ).IsInteraction x := fun x => by
    refine isInteraction_iff.2 ⟨trivial, ?_⟩
    rintro ⟨-, L, _, C, Δ, φ, hxφ, hO, -⟩
    haveI := C.nonempty
    have h0 : φ x = singLine L 0 := Susp.eq_of_mem_O hO (by simp [singLine, Susp.O])
    have hT : ∀ᶠ s in 𝓝 (0 : ℝ), singLine L s ∈ φ.target :=
      (continuous_singLine L).continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (h0 ▸ φ.map_source hxφ))
    obtain ⟨ε, hε, hεT⟩ := Metric.eventually_nhds_iff.1 hT
    have hs : singLine L (ε / 2) ∈ φ.target :=
      hεT (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have h1 : singLine L (ε / 2) = singLine L 0 := by
      rw [← φ.right_inv hs, ← h0]
    exact (half_pos hε).ne' (singLine_injective L h1)
  let C : Causal.Causality PUnit.{1} :=
    { toPrecausality := (onePoint κ).precausality
      le_of_lt := (onePoint κ).precausality_le_of_lt
      isOpen_lt_right := fun _ _ => isOpen_discrete _
      isOpen_lt_left := fun _ _ => isOpen_discrete _
      glues := (onePoint κ).precausality_glues }
  have hac : ∀ (R : KAmb 2 → KAmb 2 → Prop) (U S : Set PUnit.{1}),
      IsAchronalFor ((onePoint κ).IsCurve R) U S := by
    rintro R U S γ - - - - ⟨s, -, h⟩
    exact h (Subsingleton.elim _ _)
  refine ⟨C, rfl, hint, ⟨⟨isClosed_univ, ⟨fun x _ => ⟨univ, univ_mem, hac _ _ _⟩, fun x _ =>
    ⟨univ, univ_mem, fun γ _ _ _ _ => ⟨0, ⟨le_rfl, zero_le_one⟩, trivial⟩⟩⟩,
    fun x _ => ⟨univ, univ_mem, hac _ _ _⟩, fun x hx => absurd trivial hx.2⟩, hac _ _ _, ?_⟩, ?_⟩
  · intro I c hc
    obtain ⟨t, ht⟩ := hc.1.nonempty
    exact ⟨c t, ⟨t, ht, rfl⟩, trivial⟩
  · intro h
    exact h.2.2.2.2.1 PUnit.unit trivial PUnit.unit trivial (TransGen.single
      ⟨_, isCurve_klt_const_iff.2 (hint _), fun _ _ => trivial, rfl, rfl⟩)

end Instances

end GX.CauchyPrinted
