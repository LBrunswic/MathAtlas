import GX.BBS.FutPast

/-!
# BBS § 3.6, l.1040–1042 at every point of a singular line: the translation along the line of `e(𝔢(L))` and the isomorphisms of singular κ-structures carry causal curves, `I^±` and `J^±`; at `κ = −1` the local future and past of every point `singLine L s` are the preimages of `e(ℍ^±(𝔢(L)))`, with the counts of `bbsprop:classising`

Target `T-bbs-futpast-line-points` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-255), on
`T-bbs-futpast` and `T-bbs-singular-lines`. Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.531–546 and l.1019–1059. Imports the strict `GX.BBS.FutPast` only. 0 `sorry`, standard axioms only.

* `bbsprop:classising` — `colI_v1.tex:531` — partial, unmarked: its causal clauses (l.537–545,
  l.1043–1059) are proved here **at every point** `x = singLine L s` of the singular line of every
  local model `e(𝔢(L))`, `κ = −1`, not only at its vertex
  (`GX.GammaLinkCircle.DevData.bbsprop_classising_line`, `…chron_count_line`), from l.1040–1042
  at every point (`GX.GammaLinkCircle.DevData.futIn_lineNbhd`). Not here: the converse
  inclusion in an arbitrary singular AdS spacetime (`GX.BBS.FutPastConverseAll`), « bounded by
  light-like geodesics », the annulus × ℝ of l.1049–1052 and the CTCs of l.1059. The whole
  proposition is in `GX.BBS.ClassisingPrinted`, where the label is marked.

> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in
> $e(\Sigma_{x})$ is $e(\HH^-_{x})$. (l.1040–1042)
>
> On the other hand, points in a future BTZ-like singularity, extreme or not, have no future, and
> only one past component. (l.1048–1049)
>
> If $L$ has degree $k \geq 4$, then the local future of a singular point in $e(\mathfrak{e}(L))$
> admits $k/2$ components, hence at least $2$, and the local past as well. (l.1053–1054)
>
> Points in Misner singularities have no future, and no past. (l.1059)

## Main declarations

* **The translation carries the model's curves** (§ 1, every `κ`, every `G_κ`-invariant relation
  `R`, so time-like and causal curves): the developed values of a translated point are, up to
  `diag(1, A)`, `A ∈ Γ_p`, the `R_μ`-images of those of the point
  (`GX.GammaLinkCircle.DevData.isDevVal_trMap`; on the line `R_μ` carries `lineVal`,
  `lineVal_trMap`, and `Γ_p` fixes it, `kLin_lineVal`), so the translation `trPH` sends a curve
  of `e(𝔢(L))` in its source to a curve (`GX.GammaLinkCircle.DevData.IsCurve.trMap`, the line
  clause included) and carries the local futures and pasts: `φ(I^±_U(x)) = I^±_{φ(U)}(φ x)`
  (`…image_futIn_trPH`; `FutIn`, `PastIn` the local `I^±_U`, `J^±_U` in an open set `U`,
  `futIn_univ`: the whole model gives `chronFuture` etc. of FutPast).
* **Components** (§ 3): `e(H) ∩ {r < ε}` has the components of `H`
  (`GX.nonempty_connectedComponents_suspCone_ball_equiv`, `GX.isConnected_suspCone_ball`); a
  local homeomorphism keeps them (`GX.nonempty_connectedComponents_image_symm`).
* **l.1040–1042 at every point of the line** (§ 4, `κ = −1`): the neighbourhoods of record
  `lineNbhd (−1) s ε = φ⁻¹{r < ε}`, `φ = centrePH (−1) s` (open, containing `x`, monotone, a
  neighbourhood basis at `x`: `exists_lineNbhd_subset`); `⊆` in every open set of the source
  (`futIn_subset_centrePH`); the equalities `I^±_U(x) = U ∩ φ⁻¹(e(ℍ^±)) = φ⁻¹(e(ℍ^±) ∩ {r < ε})`
  for every small `ε` (`futIn_lineNbhd`), restrictions of one another (`futIn_lineNbhd_germ`);
  the counts (`chron_count_line`) and the clauses of `bbsprop:classising`
  (`bbsprop_classising_line`).
* **Isomorphisms of singular κ-structures** (§ 6, every `κ`, every `M`, `N`): the inverse of an
  isomorphism is one (`GX.SingularChartStructure.IsIso.symm`); an isomorphism carries the regular
  clause (`IsIso.regClause`), the curves of § 3.6 (`IsIso.isCurve`: at a parameter on a singular
  line, through the local model composed with the inverse) and the local `I^±_U`, `J^±_U`
  (`IsIso.image_futIn`; `SingularChartStructure.FutIn`, `PastIn`, `futIn_univ`).
* **Instances** (§ 5): `GX.exists_timelike_line_futpast` (a time-like `L` at the pole, `Q(p) < 0`:
  at every point of the line, `s ≠ 0` included and not the vertex, `singLine_notMem_O`, the local
  future and past are nonempty and connected); `GX.exists_misner_line_futpast` (a Misner `L`: no
  local future and no local past at any point of the line, in any open set of the source of `φ`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS spacetime (l.1026) | ⚠ the transport for every singular κ-structure (DEC-214); the equalities and counts in the local model `e(𝔢(L))`, `κ = −1`, every `L`, every `Δ` |
| `x` a point of a singular line (l.1028, l.1040) | ✓ every `singLine L s`, `s ∈ ℝ` (the vertex is `s = 0`) |
| « the local future of `x` in `e(Σ_x)` » (l.1040) | ⚠ reading (DEC-213, generalisation, the dispatch's): the germ at `x` of `I⁺` computed in the small neighbourhoods `lineNbhd (−1) s ε` (a basis at `x`); the whole-model `I⁺(x)` of a non-vertex point is not claimed |
| `e(ℍ^±_x)` (l.1041) | ✓ read through the centring translation `φ` sending `x` to the vertex, `Σ_x = 𝔢(L)` (l.979–982, `centrePH_spec`) |
| causal curves through singular points (l.1032–1034) | ✓ those of FutPast (DEC-255 (a), (b)): `DevData.IsCurve` in the model, `SingularChartStructure.IsCurve` in a structure |
| l.1043–1059, the clauses by type | ✓ at every point, `bbsprop_classising_line`; the annulus × ℝ, « bounded by light-like geodesics » and the CTCs not here |

## SCOPE (disclosed)

* **(a) The reading of « local future ».** At a point of the line other than the vertex the
  whole-model `I⁺(x)` is not computed here; the local future is the germ of `I⁺_U(x)` over the
  basis `lineNbhd (−1) s ε`, `ε ≤ ε₀`, `ε₀` the radius of a ball around the vertex in the target
  of `φ` (`futIn_lineNbhd` returns it). Other open sets `U` are not treated, beyond the inclusion
  `futIn_subset_centrePH` for every `U` in the source of `φ`.
* **(b) Not here.** The converse inclusion `I^±(x) ⊆ φ⁻¹(e(ℍ^±))` near `x` in an arbitrary singular
  AdS spacetime (two local models at `x` reading the same developed relations: T-bbs-futpast-converse);
  `IsIso.image_futIn` reduces it to the structure-level `I^±` of `e(𝔢(L))` near its vertex. The
  causal `J^±` are carried (every result of § 1 and § 6 is for every invariant `R`), not computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

section Transl

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

local notation "Pt" => ((C.pt : HS 2) : 𝕄)

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- The page coordinate `α` of `pagePt σ α β`. -/
theorem pageA_pagePt (σ : L) {a b : ℝ} (hb : 0 ≤ b) : pageA (pagePt σ a b) = a :=
  pageLift_pagePt _ _ σ hb

/-- `Γ_p` fixes the development of the singular line. -/
theorem kLin_lineVal (κ : ℝ) (A : GammaP C.pt) (z : Susp (BiSusp L)) :
    kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.lineVal κ z) = C.lineVal κ z := by
  have hAP : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) Pt = Pt := A.2
  unfold GammaLinkCircle.lineVal
  rw [← kStraight_lorentz κ (A : Causal.Flat.lorentz 2).2, map_smul, hAP]

/-- **The translation carries the development of the line**: on the singular line, `R_μ` sends
`lineVal y` to `lineVal` of the translated point. -/
theorem lineVal_trMap {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1) (hD : 0 < kTrD κ Pt μ)
    {y : Susp (BiSusp L)} (hy : y ∈ Δ.trSrc κ μ τ)
    (hys : y ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    C.lineVal κ (Δ.trMap κ μ τ y) = kTrLin κ Pt μ (C.lineVal κ y) := by
  obtain ⟨σ, α, β, hβ, rfl⟩ := exists_eq_pagePt y
  have hb0 : β = 0 := (pagePt_mem_sing_iff σ α hβ).1 hys
  subst hb0
  rw [Δ.mem_trSrc_pagePt κ μ τ σ le_rfl] at hy
  have key := Δ.kStraight_tr hτ1 hD σ (Δ.liftBQ_wOf σ).symm hy.2 hτ
  rw [Δ.trMap_pagePt κ μ τ σ le_rfl]
  unfold GammaLinkCircle.lineVal
  rw [pageA_pagePt σ (trB_nonneg hτ le_rfl), pageA_pagePt σ le_rfl]
  simp only [trB_zero, zero_smul, add_zero] at key
  exact key

/-- **The developed values of a translated point**: up to an element of `Γ_p`, the `R_μ`-images
of the developed values of the point. -/
theorem isDevVal_trMap {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1) (hD : 0 < kTrD κ Pt μ)
    {y : Susp (BiSusp L)} (hy : y ∈ Δ.trSrc κ μ τ) {q' : KAmb 2}
    (hq' : Δ.IsDevVal κ (Δ.trMap κ μ τ y) q') :
    ∃ (A : GammaP C.pt) (q : KAmb 2), Δ.IsDevVal κ y q ∧
      q' = kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kTrLin κ Pt μ q) := by
  have hiso := (Δ.isIso_trPH hτ hτ1 hD).1 y hy
  by_cases hys : y ∈ (Δ.liftedSusp.kSuspStructure κ).sing
  · -- on the line: the development of the line, any `A`
    have hs' : Δ.trMap κ μ τ y ∈ (Δ.liftedSusp.kSuspStructure κ).sing := hiso.2 hys
    refine ⟨1, C.lineVal κ y, Or.inr ⟨hys, rfl⟩, ?_⟩
    rw [← Δ.lineVal_trMap hτ hτ1 hD hy hys, kLin_lineVal κ 1 _]
    rcases hq' with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact absurd hs' h
    · rfl
  · -- at a regular point: the two cone charts
    have hs' : Δ.trMap κ μ τ y ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun h => hys (hiso.1 h)
    obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hys
    rcases hq' with ⟨-, e', he', hye', rfl⟩ | ⟨h, -⟩
    swap
    · exact absurd h hs'
    have he0 := he
    have hye0 := hye
    obtain ⟨_, ⟨c, W, hW, hl, rfl⟩, rfl⟩ := he
    obtain ⟨_, ⟨c', W', hW', hl', rfl⟩, rfl⟩ := he'
    rw [LiftedChart.kConeChart_source] at hye hye'
    obtain ⟨⟨y₀, r⟩, ⟨hy₀, hr⟩, rfl⟩ := hye
    obtain ⟨⟨σ, t⟩, hσt, rfl⟩ := hy₀
    have hβ : 0 < (r : ℝ) * Real.sin t := mul_pos (NNReal.coe_pos.2 hr)
      (Real.sin_pos_of_pos_of_lt_pi hσt.2.1 hσt.2.2)
    have hx' : Susp.mk (BiSusp.mk' (σ, t), r) =
        pagePt σ ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t) := (pagePt_mk σ t r).symm
    have hσ' : σ ∈ c'.source := by
      obtain ⟨⟨y', r'⟩, ⟨hy', hr'⟩, he⟩ := hye'
      obtain ⟨q', hq', rfl⟩ := hy'
      rw [hx', Δ.trMap_pagePt κ μ τ σ hβ.le] at he
      have hβ' : 0 < trB κ (Causal.Flat.minkQ Pt) μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2
          ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t) := lt_of_le_of_ne (trB_nonneg hτ hβ.le)
        (fun h => hβ.ne' ((trB_eq_zero_iff hτ).1 h.symm))
      obtain ⟨he2, hreg, -⟩ := pagePt_eq_mk_reg σ (α := trA κ (Causal.Flat.minkQ Pt) μ τ
        (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t)) hβ'
      rw [he2] at he
      have he3 := Susp.eq_of_mk_eq_of_pos he hr'
      have he4 := BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ hreg (congrArg Prod.fst he3)
      rw [he4] at hq'
      exact hq'.1
    obtain ⟨g, hg⟩ := Δ.exists_eventually_lift_eq hl hl' hσt.1 hσ'
    have hgσ : W' σ = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ) := hg.self_of_nhds
    have hgP : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) Pt = Pt := g.2
    refine ⟨g, _, Or.inl ⟨hys, _, he0, hye0, rfl⟩, ?_⟩
    rw [hx', mem_trSrc_pagePt Δ κ μ τ σ hβ.le] at hy
    have key := Δ.kStraight_tr hτ1 hD σ (Δ.liftBQ_of_isLiftOf hl hσt.1) hy.2 hτ
    show (((liftedConeChart c' W' hW').kConeChart κ)
        (Δ.trMap κ μ τ (Susp.mk (BiSusp.mk' (σ, t), r))) : KAmb 2) =
      kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (kTrLin κ Pt μ (((liftedConeChart c W hW).kConeChart κ
          (Susp.mk (BiSusp.mk' (σ, t), r))) : KAmb 2))
    rw [hx', Δ.trMap_pagePt κ μ τ σ hβ.le, kConeChart_pagePt κ hW' σ (trB_nonneg hτ hβ.le),
      kConeChart_pagePt κ hW σ hβ.le, hgσ, ← key,
      ← kStraight_lorentz κ (g : Causal.Flat.lorentz 2).2, map_add, map_smul, map_smul, hgP]

/-- **The translation carries the curves of `e(𝔢(L))`** (every `κ`, every `G_κ`-invariant `R`):
a curve with values in the source of the translation is sent to a curve. -/
theorem IsCurve.trMap {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1) (hD : 0 < kTrD κ Pt μ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → Susp (BiSusp L)}
    (hγ : Δ.IsCurve κ R γ) (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Δ.trSrc κ μ τ) :
    Δ.IsCurve κ R (Δ.trMap κ μ τ ∘ γ) := by
  set φ := Δ.trPH κ μ τ hτ hτ1 hD
  have hφ := Δ.isIso_trPH hτ hτ1 hD
  have hsing : ∀ s ∈ Icc (0 : ℝ) 1, (Δ.trMap κ μ τ (γ s) ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔
      γ s ∈ (Δ.liftedSusp.kSuspStructure κ).sing) := fun s hs => hφ.1 _ (hS s hs)
  have hcont : ContinuousOn (Δ.trMap κ μ τ ∘ γ) (Icc 0 1) :=
    (Δ.continuous_trMap hτ).comp_continuousOn hγ.1
  refine ⟨hcont, fun s hs hreg => ?_, fun s hs hline => ?_⟩
  · -- the regular clause: `φ` reads as an element of `G_κ` in the charts
    have hreg' : γ s ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun h => hreg ((hsing s hs).2 h)
    obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 s hs hreg'
    have hγe : γ s ∈ e.source := (hw s ⟨⟨by linarith, by linarith⟩, hs⟩).1
    obtain ⟨e', he', hxe'⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hreg
    obtain ⟨g, hg⟩ := hφ.2 _ (hS s hs) hreg' e he hγe e' he' hxe'
    have hsrc' : ∀ᶠ z in 𝓝 (γ s), Δ.trMap κ μ τ z ∈ e'.source :=
      (φ.continuousAt (hS s hs)).preimage_mem_nhds (e'.open_source.mem_nhds hxe')
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hγ.1 s hs).preimage_mem_nhdsWithin (inter_mem hg hsrc'))
    refine ⟨e', he', min ε ε₂, lt_min hε hε₂, fun s₁ hs₁ => ?_⟩
    have hW : ∀ u ∈ parWin s (min ε ε₂), u ∈ parWin s ε ∧ (e' (Δ.trMap κ μ τ (γ u)) =
        g • e (γ u) ∧ Δ.trMap κ μ τ (γ u) ∈ e'.source) := fun u hu => by
      refine ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε₂], by linarith [hu.1.2, min_le_left ε ε₂]⟩,
        hu.2⟩, hball ⟨?_, hu.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1.1, min_le_right ε ε₂], by linarith [hu.1.2, min_le_right ε ε₂]⟩
    refine ⟨(hW s₁ hs₁).2.2, fun s₂ hs₂ h12 => ?_⟩
    have h := (hw s₁ (hW s₁ hs₁).1).2 s₂ (hW s₂ hs₂).1 h12
    show R (e' (Δ.trMap κ μ τ (γ s₁)) : KAmb 2) (e' (Δ.trMap κ μ τ (γ s₂)) : KAmb 2)
    rw [(hW s₁ hs₁).2.1, (hW s₂ hs₂).2.1]
    exact (hR g _ _ (e (γ s₁)).2).2 h
  · -- the line clause: the developed values are carried by `diag(1, A) R_μ`
    have hs' : γ s ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (hsing s hs).1 hline
    obtain ⟨ε, hε, hw⟩ := hγ.2.2 s hs hs'
    refine ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 hor q₁' q₂' hq₁' hq₂' => ?_⟩
    obtain ⟨A₁, q₁, hq₁, rfl⟩ := Δ.isDevVal_trMap hτ hτ1 hD (hS s₁ hs₁.2) hq₁'
    obtain ⟨A₂, q₂, hq₂, rfl⟩ := Δ.isDevVal_trMap hτ hτ1 hD (hS s₂ hs₂.2) hq₂'
    have hor' : γ s₁ ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∨
        γ s₂ ∈ (Δ.liftedSusp.kSuspStructure κ).sing := by
      rcases hor with h | h
      · exact Or.inl ((hsing s₁ hs₁.2).1 h)
      · exact Or.inr ((hsing s₂ hs₂.2).1 h)
    have h := hw s₁ hs₁ s₂ hs₂ h12 hor' q₁ q₂ hq₁ hq₂
    have hm₁ := (IsDevVal.mem Δ hq₁).1
    -- on the line the developed value is the line's, fixed by `Γ_p`: one element of `G_κ`
    have hline_val : ∀ {u : ℝ} {q : KAmb 2}, u ∈ Icc (0 : ℝ) 1 →
        γ u ∈ (Δ.liftedSusp.kSuspStructure κ).sing → Δ.IsDevVal κ (γ u) q →
        ∀ A A' : GammaP C.pt, kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kTrLin κ Pt μ q) =
          kLin ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kTrLin κ Pt μ q) := by
      intro u q hu hsu hq A A'
      rcases hq with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd hsu h
      · rw [← Δ.lineVal_trMap hτ hτ1 hD (hS u hu) hsu, kLin_lineVal, kLin_lineVal]
    rcases hor' with h1 | h2
    · rw [hline_val hs₁.2 h1 hq₁ A₁ A₂]
      exact (hR (kLinGroup κ 2 (A₂ : Causal.Flat.lorentz 2) * kTrGroup κ Pt μ hD) q₁ q₂ hm₁).2 h
    · rw [hline_val hs₂.2 h2 hq₂ A₂ A₁]
      exact (hR (kLinGroup κ 2 (A₁ : Causal.Flat.lorentz 2) * kTrGroup κ Pt μ hD) q₁ q₂ hm₁).2 h

/-! ## 2. Local futures and pasts in an open set -/

/-- **The local future of `x` in `U`** for the relation `R` (`R = KLt κ`: `I⁺_U(x)`; `R = KLe κ`:
`J⁺_U(x)`): the final extremities of the `R`-curves of `e(𝔢(L))` from `x` with values in `U`. -/
def FutIn (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (U : Set (Susp (BiSusp L)))
    (x : Susp (BiSusp L)) : Set (Susp (BiSusp L)) :=
  {y | ∃ γ, Δ.IsCurve κ R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = x ∧ γ 1 = y}

/-- **The local past of `x` in `U`**: the initial extremities of the `R`-curves to `x` in `U`. -/
def PastIn (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (U : Set (Susp (BiSusp L)))
    (x : Susp (BiSusp L)) : Set (Susp (BiSusp L)) :=
  {y | ∃ γ, Δ.IsCurve κ R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = y ∧ γ 1 = x}

/-- In the whole model, the local future is `I⁺` (`J⁺`). -/
theorem futIn_univ (κ : ℝ) (x : Susp (BiSusp L)) :
    Δ.FutIn κ (KLt κ) univ x = Δ.chronFuture κ x ∧ Δ.FutIn κ (KLe κ) univ x = Δ.causalFuture κ x ∧
      Δ.PastIn κ (KLt κ) univ x = Δ.chronPast κ x ∧ Δ.PastIn κ (KLe κ) univ x = Δ.causalPast κ x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;>
    exact ⟨fun ⟨γ, h1, _, h2, h3⟩ => ⟨γ, h1, h2, h3⟩, fun ⟨γ, h1, h2, h3⟩ =>
      ⟨γ, h1, fun _ _ => trivial, h2, h3⟩⟩

theorem futIn_subset {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {U : Set (Susp (BiSusp L))}
    {x : Susp (BiSusp L)} : Δ.FutIn κ R U x ⊆ U :=
  fun _ ⟨_, _, hU, _, h1⟩ => h1 ▸ hU 1 ⟨zero_le_one, le_rfl⟩

theorem pastIn_subset {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {U : Set (Susp (BiSusp L))}
    {x : Susp (BiSusp L)} : Δ.PastIn κ R U x ⊆ U :=
  fun _ ⟨_, _, hU, h0, _⟩ => h0 ▸ hU 0 ⟨le_rfl, zero_le_one⟩

/-- The curves of `e(𝔢(L))` in the source of the translation, read through it, are the curves in
its target. -/
theorem isCurve_trMap_iff {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1) (hD : 0 < kTrD κ Pt μ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {U : Set (Susp (BiSusp L))}
    (hU : U ⊆ Δ.trSrc κ μ τ) {γ' : ℝ → Susp (BiSusp L)} (hγ' : Δ.IsCurve κ R γ')
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ Δ.trPH κ μ τ hτ hτ1 hD '' U) :
    ∃ γ, Δ.IsCurve κ R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧
      Δ.trPH κ μ τ hτ hτ1 hD (γ s) = γ' s) := by
  set φ := Δ.trPH κ μ τ hτ hτ1 hD
  have hD' : 0 < kTrD κ Pt (-μ) := by rwa [kTrD_neg]
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ Δ.trSrc κ (-μ) τ := fun s hs => by
    obtain ⟨u, hu, hue⟩ := hγU s hs
    rw [← hue]
    exact φ.map_source (hU hu)
  refine ⟨Δ.trMap κ (-μ) τ ∘ γ', IsCurve.trMap Δ hτ hτ1 hD' hR hγ' hT, fun s hs => ?_⟩
  obtain ⟨u, hu, hue⟩ := hγU s hs
  have hinv : Δ.trMap κ (-μ) τ (γ' s) = u := by
    rw [← hue]
    exact φ.left_inv (hU hu)
  refine ⟨by simp only [Function.comp_apply, hinv]; exact hu, ?_⟩
  simp only [Function.comp_apply, hinv]
  exact hue

/-- **The translation carries the local futures and pasts** (every `κ`, every `G_κ`-invariant
`R`, so `I^±` and `J^±`): for `x` and `U` in the source, `φ(I^±_U(x)) = I^±_{φ(U)}(φ x)`. -/
theorem image_futIn_trPH {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1) (hD : 0 < kTrD κ Pt μ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {U : Set (Susp (BiSusp L))}
    (hU : U ⊆ Δ.trSrc κ μ τ) {x : Susp (BiSusp L)} (hx : x ∈ Δ.trSrc κ μ τ) :
    Δ.trPH κ μ τ hτ hτ1 hD '' Δ.FutIn κ R U x =
        Δ.FutIn κ R (Δ.trPH κ μ τ hτ hτ1 hD '' U) (Δ.trPH κ μ τ hτ hτ1 hD x) ∧
      Δ.trPH κ μ τ hτ hτ1 hD '' Δ.PastIn κ R U x =
        Δ.PastIn κ R (Δ.trPH κ μ τ hτ hτ1 hD '' U) (Δ.trPH κ μ τ hτ hτ1 hD x) := by
  set φ := Δ.trPH κ μ τ hτ hτ1 hD
  have hinj : ∀ {a b}, a ∈ Δ.trSrc κ μ τ → b ∈ Δ.trSrc κ μ τ → φ a = φ b → a = b :=
    fun ha hb h => φ.injOn ha hb h
  have fwd : ∀ {γ : ℝ → Susp (BiSusp L)}, Δ.IsCurve κ R γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) →
      Δ.IsCurve κ R (φ ∘ γ) ∧ ∀ s ∈ Icc (0 : ℝ) 1, (φ ∘ γ) s ∈ φ '' U := fun hγ hγU =>
    ⟨IsCurve.trMap Δ hτ hτ1 hD hR hγ fun s hs => hU (hγU s hs), fun s hs => ⟨_, hγU s hs, rfl⟩⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨y, ⟨γ, hγ, hγU, hγ0, hγ1⟩, rfl⟩
    obtain ⟨c, hc⟩ := fwd hγ hγU
    exact ⟨φ ∘ γ, c, hc, by simp [hγ0], by simp [hγ1]⟩
  · rintro ⟨γ', hγ', hγU, hγ0, hγ1⟩
    obtain ⟨γ, hγ, hs⟩ := Δ.isCurve_trMap_iff hτ hτ1 hD hR hU hγ' hγU
    refine ⟨γ 1, ⟨γ, hγ, fun s hs' => (hs s hs').1, ?_, rfl⟩, by rw [(hs 1 h1).2, hγ1]⟩
    exact hinj (hU (hs 0 h0).1) hx (by rw [(hs 0 h0).2, hγ0])
  · rintro ⟨y, ⟨γ, hγ, hγU, hγ0, hγ1⟩, rfl⟩
    obtain ⟨c, hc⟩ := fwd hγ hγU
    exact ⟨φ ∘ γ, c, hc, by simp [hγ0], by simp [hγ1]⟩
  · rintro ⟨γ', hγ', hγU, hγ0, hγ1⟩
    obtain ⟨γ, hγ, hs⟩ := Δ.isCurve_trMap_iff hτ hτ1 hD hR hU hγ' hγU
    refine ⟨γ 0, ⟨γ, hγ, fun s hs' => (hs s hs').1, rfl, ?_⟩, by rw [(hs 0 h0).2, hγ0]⟩
    exact hinj (hU (hs 1 h1).1) hx (by rw [(hs 1 h1).2, hγ1])

end GammaLinkCircle.DevData

end Transl

/-! ## 3. The cone over `H` in a ball: the components of `H` -/

section Count

variable {S : Type*} [TopologicalSpace S]

/-- **`e(H) ∩ {r < ε}` has the components of `H`**: it is `H × ]0, ε[`, and `]0, ε[` is
connected. -/
theorem nonempty_connectedComponents_suspCone_ball_equiv [Nonempty S] (H : Set S) {ε : ℝ≥0}
    (hε : 0 < ε) :
    Nonempty (ConnectedComponents (suspCone H ∩ Susp.ball ε : Set (Susp S)) ≃
      ConnectedComponents H) := by
  set σ₀ : S := Classical.arbitrary S
  set K : Set (Susp S) := suspCone H ∩ Susp.ball ε
  have hpos : ∀ z ∈ K, 0 < z.r := by
    rintro _ ⟨⟨q, ⟨-, hq⟩, rfl⟩, -⟩; exact hq
  have hmemH : ∀ z : K, suspProj σ₀ z.1 ∈ H := by
    rintro ⟨_, ⟨q, ⟨hq1, hq2⟩, rfl⟩, -⟩
    show suspProj σ₀ (Susp.mk q) ∈ H
    rw [suspProj_mk σ₀ hq2]; exact hq1
  set g : K → H := fun z => ⟨suspProj σ₀ z.1, hmemH z⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_suspProj σ₀).comp_continuous continuous_subtype_val
      fun z => hpos z.1 z.2
  have hmk : ∀ (x : H) (r : ℝ≥0), 0 < r → r < ε → Susp.mk ((x : S), r) ∈ K :=
    fun x r hr hrε => ⟨⟨((x : S), r), ⟨x.2, hr⟩, rfl⟩, hrε⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε2' : ε / 2 < ε := half_lt_self hε.ne'
  set h : H → K := fun x => ⟨Susp.mk ((x : S), ε / 2), hmk x _ hε2 hε2'⟩
  have hh : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    exact Susp.continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)
  have hgh : ∀ x, g (h x) = x := fun x => by
    apply Subtype.ext
    show suspProj σ₀ (Susp.mk ((x : S), ε / 2)) = x
    rw [suspProj_mk σ₀ hε2]
  have hhg : ∀ z : K, (ConnectedComponents.mk (h (g z)) : ConnectedComponents _) =
      ConnectedComponents.mk z := fun z => by
    obtain ⟨_, ⟨q, ⟨hq1, hq2⟩, rfl⟩, hqε⟩ := z
    rw [ConnectedComponents.coe_eq_coe']
    -- the ray `r ↦ [q.1, r]`, `0 < r < ε`, is connected
    set ray : Ioo (0 : ℝ≥0) ε → K := fun r => ⟨Susp.mk (q.1, r.1), hmk ⟨q.1, hq1⟩ r.1 r.2.1 r.2.2⟩
    have hray : Continuous ray := by
      refine Continuous.subtype_mk ?_ _
      exact Susp.continuous_mk.comp (continuous_const.prodMk continuous_subtype_val)
    have hconn : IsPreconnected (range ray) := by
      haveI : PreconnectedSpace (Ioo (0 : ℝ≥0) ε) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      exact isPreconnected_range hray
    have h1 : h (g ⟨Susp.mk q, ⟨q, ⟨hq1, hq2⟩, rfl⟩, hqε⟩) ∈ range ray := by
      refine ⟨⟨ε / 2, hε2, hε2'⟩, Subtype.ext ?_⟩
      show Susp.mk (q.1, ε / 2) = Susp.mk (suspProj σ₀ (Susp.mk q), ε / 2)
      rw [suspProj_mk σ₀ hq2]
    have h2 : (⟨Susp.mk q, ⟨q, ⟨hq1, hq2⟩, rfl⟩, hqε⟩ : K) ∈ range ray :=
      ⟨⟨q.2, hq2, hqε⟩, rfl⟩
    exact hconn.subset_connectedComponent h2 h1
  refine ⟨⟨hg.connectedComponentsMap, hh.connectedComponentsMap, fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
    exact hhg z
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, hgh]

theorem isConnected_suspCone_ball {H : Set S} (hH : IsConnected H) {ε : ℝ≥0} (hε : 0 < ε) :
    IsConnected (suspCone H ∩ Susp.ball ε : Set (Susp S)) := by
  have : IsConnected (H ×ˢ Ioo (0 : ℝ≥0) ε) :=
    hH.prod ⟨⟨ε / 2, half_pos hε, half_lt_self hε.ne'⟩, isPreconnected_Ioo⟩
  have e : suspCone H ∩ Susp.ball ε = Susp.mk '' (H ×ˢ Ioo (0 : ℝ≥0) ε) := by
    ext z
    constructor
    · rintro ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, hqε⟩
      exact ⟨q, ⟨hq1, hq2, hqε⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hq2, hqε⟩, rfl⟩
      exact ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, hqε⟩
  rw [e]
  exact this.image _ Susp.continuous_mk.continuousOn

/-- **Two spaces with mutually inverse continuous maps have the same components.** -/
theorem nonempty_connectedComponents_equiv_of_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    Nonempty (ConnectedComponents X ≃ ConnectedComponents Y) := by
  refine ⟨⟨hf.connectedComponentsMap, hg.connectedComponentsMap, fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, hgf]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, hfg]

end Count

/-- **The image of a set in the target under the inverse of a local homeomorphism has its
components.** -/
theorem nonempty_connectedComponents_image_symm {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : OpenPartialHomeomorph X Y) {K : Set Y}
    (hK : K ⊆ φ.target) :
    Nonempty (ConnectedComponents (φ.symm '' K) ≃ ConnectedComponents K) := by
  have hmem : ∀ z : φ.symm '' K, φ z.1 ∈ K := fun z => by
    obtain ⟨w, hw, hwz⟩ := z.2
    rw [← hwz, φ.right_inv (hK hw)]
    exact hw
  have hsrc : ∀ z : φ.symm '' K, z.1 ∈ φ.source := fun z => by
    obtain ⟨w, hw, hwz⟩ := z.2
    rw [← hwz]
    exact φ.map_target (hK hw)
  refine nonempty_connectedComponents_equiv_of_inverse (f := fun z => ⟨φ z.1, hmem z⟩)
    (g := fun w => ⟨φ.symm w.1, w.1, w.2, rfl⟩) ?_ ?_ (fun z => ?_) (fun w => ?_)
  · exact (φ.continuousOn.comp_continuous continuous_subtype_val hsrc).subtype_mk _
  · exact (φ.continuousOn_symm.comp_continuous continuous_subtype_val fun w => hK w.2).subtype_mk _
  · exact Subtype.ext (φ.left_inv (hsrc z))
  · exact Subtype.ext (φ.right_inv (hK w.2))

/-! ## 4. The local future and past of a point of the singular line, `κ = −1` -/

section LinePoints

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **The neighbourhoods of `singLine L s` of record**: the preimages, under the centring
translation `φ = centrePH κ s`, of the balls `{r < ε}` around the vertex. -/
def lineNbhd (κ s : ℝ) (ε : ℝ≥0) : Set (Susp (BiSusp L)) :=
  (Δ.centrePH κ s).source ∩ Δ.centrePH κ s ⁻¹' Susp.ball ε

theorem lineNbhd_subset_source (κ s : ℝ) (ε : ℝ≥0) :
    Δ.lineNbhd κ s ε ⊆ (Δ.centrePH κ s).source := inter_subset_left

theorem isOpen_lineNbhd (κ s : ℝ) (ε : ℝ≥0) : IsOpen (Δ.lineNbhd κ s ε) :=
  (Δ.centrePH κ s).isOpen_inter_preimage (Susp.isOpen_ball ε)

theorem mem_lineNbhd (κ s : ℝ) {ε : ℝ≥0} (hε : 0 < ε) :
    haveI : Nonempty L := C.nonempty
    singLine L s ∈ Δ.lineNbhd κ s ε := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨h1, h2, -⟩ := Δ.centrePH_spec κ s
  exact ⟨h1, Susp.O_subset_ball hε h2⟩

theorem lineNbhd_mono (κ s : ℝ) {ε δ : ℝ≥0} (h : ε ≤ δ) :
    Δ.lineNbhd κ s ε ⊆ Δ.lineNbhd κ s δ :=
  fun _ hy => ⟨hy.1, Susp.ball_mono h hy.2⟩

/-- **The neighbourhoods `lineNbhd` are a basis at `singLine L s`**: so a statement for all small
`ε` is one about the germ at `x` (DEC-213, the reading of « the local future of `x` »). -/
theorem exists_lineNbhd_subset (κ s : ℝ) {N : Set (Susp (BiSusp L))}
    (hN : haveI : Nonempty L := C.nonempty; N ∈ 𝓝 (singLine L s)) :
    ∃ ε > 0, Δ.lineNbhd κ s ε ⊆ N := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨hxs, hxO, -⟩ := Δ.centrePH_spec κ s
  set φ := Δ.centrePH κ s
  have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' (interior N ∩ φ.source)) :=
    φ.isOpen_inter_preimage_symm (isOpen_interior.inter φ.open_source)
  have hxT : φ (singLine L s) ∈ φ.target ∩ φ.symm ⁻¹' (interior N ∩ φ.source) := by
    refine ⟨φ.map_source hxs, ?_⟩
    rw [mem_preimage, φ.left_inv hxs]
    exact ⟨mem_interior_iff_mem_nhds.2 hN, hxs⟩
  obtain ⟨ε, hε, hb⟩ := Susp.exists_ball_subset_of_isOpen hT hxO hxT
  refine ⟨ε, hε, fun y hy => interior_subset ?_⟩
  have h := (hb hy.2).2
  rw [mem_preimage, φ.left_inv hy.1] at h
  exact h.1

/-- The radius below which the balls around the vertex lie in the target of `centrePH (−1) s`. -/
theorem exists_ball_subset_target (κ s : ℝ) :
    ∃ ε₀ > 0, Susp.ball ε₀ ⊆ (Δ.centrePH κ s).target := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨h1, h2, -⟩ := Δ.centrePH_spec κ s
  exact Susp.exists_ball_subset_of_isOpen (Δ.centrePH κ s).open_target h2
    ((Δ.centrePH κ s).map_source h1)

/-- **`⊆` of l.1040–1042 at a point of the line, in every open set in the source**: the local
future (past) of `singLine L s` in `U` lies in the preimage of `e(ℍ^±(𝔢(L)))` under the centring
translation. -/
theorem futIn_subset_centrePH (s : ℝ) {U : Set (Susp (BiSusp L))}
    (hU : U ⊆ (Δ.centrePH (-1) s).source) :
    haveI : Nonempty L := C.nonempty
    Δ.FutIn (-1) (KLt (-1)) U (singLine L s) ⊆
        U ∩ Δ.centrePH (-1) s ⁻¹' suspCone (Δ.hypPart true) ∧
      Δ.PastIn (-1) (KLt (-1)) U (singLine L s) ⊆
        U ∩ Δ.centrePH (-1) s ⁻¹' suspCone (Δ.hypPart false) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨hxs, hxO, -⟩ := Δ.centrePH_spec (-1) s
  have hR := isKInvariant_klt (-1)
  obtain ⟨hF, hP⟩ := Δ.image_futIn_trPH (κ := -1) (neg_one_lt_trTau (-1) _ s)
    (trTau_lt_one (-1) _ s) (kTrD_kTrMu_pos (-1) _ s) hR hU hxs
  change Δ.centrePH (-1) s '' _ = Δ.FutIn (-1) (KLt (-1)) (Δ.centrePH (-1) s '' U)
    (Δ.centrePH (-1) s (singLine L s)) at hF
  change Δ.centrePH (-1) s '' _ = Δ.PastIn (-1) (KLt (-1)) (Δ.centrePH (-1) s '' U)
    (Δ.centrePH (-1) s (singLine L s)) at hP
  have hF' := (Δ.futIn_univ (-1) (Δ.centrePH (-1) s (singLine L s))).1
  have hP' := (Δ.futIn_univ (-1) (Δ.centrePH (-1) s (singLine L s))).2.2.1
  rw [Δ.chronFuture_vertex hxO] at hF'
  rw [Δ.chronPast_vertex hxO] at hP'
  refine ⟨fun y hy => ⟨Δ.futIn_subset hy, ?_⟩, fun y hy => ⟨Δ.pastIn_subset hy, ?_⟩⟩
  · have h1 : Δ.centrePH (-1) s y ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.centrePH (-1) s '' U)
        (Δ.centrePH (-1) s (singLine L s)) := hF ▸ mem_image_of_mem _ hy
    obtain ⟨γ, hγ, -, h0, h1⟩ := h1
    rw [← hF']
    exact ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩
  · have h1 : Δ.centrePH (-1) s y ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.centrePH (-1) s '' U)
        (Δ.centrePH (-1) s (singLine L s)) := hP ▸ mem_image_of_mem _ hy
    obtain ⟨γ, hγ, -, h0, h1⟩ := h1
    rw [← hP']
    exact ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩

/-- **l.1040–1042 at every point `x = singLine L s` of the singular line** (`κ = −1`): for every
small `ε`, the local future of `x` in `U = lineNbhd (−1) s ε` is `U ∩ φ⁻¹(e(ℍ⁺(𝔢(L))))`,
`φ = centrePH (−1) s` the centring translation, equivalently `φ⁻¹(e(ℍ⁺) ∩ {r < ε})`; the same for
the past with `e(ℍ⁻)`. -/
theorem futIn_lineNbhd (s : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε₀ > 0, Susp.ball ε₀ ⊆ (Δ.centrePH (-1) s).target ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s) =
          Δ.lineNbhd (-1) s ε ∩ Δ.centrePH (-1) s ⁻¹' suspCone (Δ.hypPart true) ∧
        Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s) =
          Δ.lineNbhd (-1) s ε ∩ Δ.centrePH (-1) s ⁻¹' suspCone (Δ.hypPart false) ∧
        Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s) =
          (Δ.centrePH (-1) s).symm '' (suspCone (Δ.hypPart true) ∩ Susp.ball ε) ∧
        Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s) =
          (Δ.centrePH (-1) s).symm '' (suspCone (Δ.hypPart false) ∩ Susp.ball ε) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, hball⟩ := Δ.exists_ball_subset_target (-1) s
  refine ⟨ε₀, hε₀, hball, fun ε hε hεε₀ => ?_⟩
  set φ := Δ.centrePH (-1) s
  set U := Δ.lineNbhd (-1) s ε
  have hUs : U ⊆ φ.source := Δ.lineNbhd_subset_source (-1) s ε
  have hballε : Susp.ball ε ⊆ φ.target := (Susp.ball_mono hεε₀).trans hball
  obtain ⟨hxs, hxO, -⟩ := Δ.centrePH_spec (-1) s
  obtain ⟨hsF, hsP⟩ := Δ.futIn_subset_centrePH s hUs
  obtain ⟨hF, hP⟩ := Δ.image_futIn_trPH (κ := -1) (neg_one_lt_trTau (-1) _ s)
    (trTau_lt_one (-1) _ s) (kTrD_kTrMu_pos (-1) _ s) (isKInvariant_klt (-1)) hUs hxs
  change φ '' _ = Δ.FutIn (-1) (KLt (-1)) (φ '' U) (φ (singLine L s)) at hF
  change φ '' _ = Δ.PastIn (-1) (KLt (-1)) (φ '' U) (φ (singLine L s)) at hP
  -- the radial curves from the vertex stay in `φ(U)`
  have hT : ∀ {y : Susp (BiSusp L)}, y ∈ U → ∀ {γ' : ℝ → Susp (BiSusp L)},
      (∀ u ∈ Icc (0 : ℝ) 1, (γ' u).r ≤ (φ y).r) → ∀ u ∈ Icc (0 : ℝ) 1, γ' u ∈ φ '' U := by
    intro y hyU γ' hr u hu
    have hb : γ' u ∈ Susp.ball ε := lt_of_le_of_lt (hr u hu) hyU.2
    have ht := hballε hb
    refine ⟨φ.symm (γ' u), ⟨φ.map_target ht, ?_⟩, φ.right_inv ht⟩
    rw [mem_preimage, φ.right_inv ht]
    exact hb
  have himg : ∀ H : Set (Susp (BiSusp L)),
      U ∩ φ ⁻¹' H = φ.symm '' (H ∩ Susp.ball ε) := fun H => by
    ext y
    constructor
    · rintro ⟨⟨hys, hyb⟩, hyH⟩
      exact ⟨φ y, ⟨hyH, hyb⟩, φ.left_inv hys⟩
    · rintro ⟨w, ⟨hwH, hwb⟩, rfl⟩
      have ht := hballε hwb
      refine ⟨⟨φ.map_target ht, ?_⟩, ?_⟩
      · rw [mem_preimage, φ.right_inv ht]; exact hwb
      · rw [mem_preimage, φ.right_inv ht]; exact hwH
  have eF : Δ.FutIn (-1) (KLt (-1)) U (singLine L s) = U ∩ φ ⁻¹' suspCone (Δ.hypPart true) := by
    refine hsF.antisymm fun y ⟨hyU, hyc⟩ => ?_
    obtain ⟨γ', hγ', h0, h1, hr⟩ := Δ.suspCone_subset_radial hxO true hyc
    have hmem : φ y ∈ Δ.FutIn (-1) (KLt (-1)) (φ '' U) (φ (singLine L s)) :=
      ⟨γ', hγ', hT hyU hr, by simpa using h0, by simpa using h1⟩
    rw [← hF] at hmem
    obtain ⟨y', hy', hyy'⟩ := hmem
    rwa [← φ.injOn (hUs (Δ.futIn_subset hy')) (hUs hyU) hyy']
  have eP : Δ.PastIn (-1) (KLt (-1)) U (singLine L s) = U ∩ φ ⁻¹' suspCone (Δ.hypPart false) := by
    refine hsP.antisymm fun y ⟨hyU, hyc⟩ => ?_
    obtain ⟨γ', hγ', h0, h1, hr⟩ := Δ.suspCone_subset_radial hxO false hyc
    have hmem : φ y ∈ Δ.PastIn (-1) (KLt (-1)) (φ '' U) (φ (singLine L s)) :=
      ⟨γ', hγ', hT hyU hr, by simpa using h1, by simpa using h0⟩
    rw [← hP] at hmem
    obtain ⟨y', hy', hyy'⟩ := hmem
    rwa [← φ.injOn (hUs (Δ.pastIn_subset hy')) (hUs hyU) hyy']
  exact ⟨eF, eP, eF.trans (himg _), eP.trans (himg _)⟩

/-- **The germ reading**: the local futures (pasts) in the neighbourhoods `lineNbhd (−1) s ε`
are restrictions of one another, `I⁺_{U_ε}(x) = U_ε ∩ I⁺_{U_δ}(x)` for `ε ≤ δ` small, so they
define a germ at `x = singLine L s`. -/
theorem futIn_lineNbhd_germ (s : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε₀ > 0, ∀ ε δ : ℝ≥0, 0 < ε → ε ≤ δ → δ ≤ ε₀ →
      Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s) =
          Δ.lineNbhd (-1) s ε ∩ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s δ) (singLine L s) ∧
        Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s) =
          Δ.lineNbhd (-1) s ε ∩ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s δ) (singLine L s) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, -, h⟩ := Δ.futIn_lineNbhd s
  refine ⟨ε₀, hε₀, fun ε δ hε hεδ hδ => ?_⟩
  obtain ⟨eF, eP, -, -⟩ := h ε hε (hεδ.trans hδ)
  obtain ⟨eF', eP', -, -⟩ := h δ (lt_of_lt_of_le hε hεδ) hδ
  have hsub := Δ.lineNbhd_mono (-1) s hεδ
  rw [eF, eP, eF', eP', ← inter_assoc, ← inter_assoc, inter_eq_left.2 hsub]
  exact ⟨rfl, rfl⟩

/-- **The counts at every point of the line** (`κ = −1`): for every small `ε`, the local future
of `singLine L s` in `lineNbhd (−1) s ε` has `t.futureCount` components, its local past
`t.pastCount`, `t` the type of `L`. -/
theorem chron_count_line {t : LinkType} (ht : C.HasType t) (s : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε₀ > 0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      Nonempty (ConnectedComponents
          (Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s)) ≃ Fin t.futureCount) ∧
        Nonempty (ConnectedComponents
          (Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s)) ≃ Fin t.pastCount) := by
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.north L⟩
  obtain ⟨ε₀, hε₀, hball, h⟩ := Δ.futIn_lineNbhd s
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨-, -, eF, eP⟩ := h ε hε hεε₀
  obtain ⟨⟨cF⟩, ⟨cP⟩⟩ := Δ.hypPart_count ht
  have hK : ∀ H : Set (Susp (BiSusp L)), H ∩ Susp.ball ε ⊆ (Δ.centrePH (-1) s).target :=
    fun H => inter_subset_right.trans ((Susp.ball_mono hεε₀).trans hball)
  obtain ⟨iF⟩ := nonempty_connectedComponents_image_symm (Δ.centrePH (-1) s)
    (hK (suspCone (Δ.hypPart true)))
  obtain ⟨iP⟩ := nonempty_connectedComponents_image_symm (Δ.centrePH (-1) s)
    (hK (suspCone (Δ.hypPart false)))
  obtain ⟨bF⟩ := nonempty_connectedComponents_suspCone_ball_equiv (Δ.hypPart true) hε
  obtain ⟨bP⟩ := nonempty_connectedComponents_suspCone_ball_equiv (Δ.hypPart false) hε
  rw [eF, eP]
  exact ⟨⟨iF.trans (bF.trans cF)⟩, ⟨iP.trans (bP.trans cP)⟩⟩

/-- **`bbsprop:classising`, the causal clauses, at every point of a singular line** (`κ = −1`,
the local future and past in the neighbourhoods `lineNbhd (−1) s ε`, `ε` small; l.537–545,
l.1040–1059): the clauses of `GX.GammaLinkCircle.DevData.bbsprop_classising_spacetime`, at
`singLine L s` for every `s`. -/
theorem bbsprop_classising_line {t : LinkType} (ht : C.HasType t) (s : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε₀ > 0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      let F := Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s)
      let P := Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s)
      (t.toLine = .timelike → IsConnected F ∧ IsConnected P) ∧
      (t.toLine = .spacelike 2 ∨ t.toLine = .lightlike 2 → IsConnected F ∧ IsConnected P) ∧
      (t.toLine = .btzFuture ∨ t.toLine = .extremeBTZ true → F = ∅ ∧ IsConnected P) ∧
      (t.toLine = .btzPast ∨ t.toLine = .extremeBTZ false → P = ∅ ∧ IsConnected F) ∧
      (t.toLine = .misner → F = ∅ ∧ P = ∅) ∧
      (∀ k : ℤ, 4 ≤ k →
        (t.toLine = .spacelike k ∨ t.toLine = .lightlike k ∨ t.toLine = .trivialHolonomy k) →
        Nonempty (ConnectedComponents F ≃ Fin (k / 2).toNat) ∧
        Nonempty (ConnectedComponents P ≃ Fin (k / 2).toNat) ∧
        ¬ IsPreconnected F ∧ ¬ IsPreconnected P) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, hball, h⟩ := Δ.futIn_lineNbhd s
  obtain ⟨ε₁, hε₁, hc⟩ := Δ.chron_count_line ht s
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hεm => ?_⟩
  have hεε₀ : ε ≤ ε₀ := hεm.trans (min_le_left _ _)
  obtain ⟨-, -, eF, eP⟩ := h ε hε hεε₀
  obtain ⟨hF, hP⟩ := hc ε hε (hεm.trans (min_le_right _ _))
  intro F P
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Δ.bbsprop_classising_futpast ht
  simp only [LinkType.futureCount, LinkType.pastCount] at hF hP
  have hK : ∀ H : Set (Susp (BiSusp L)), H ∩ Susp.ball ε ⊆ (Δ.centrePH (-1) s).target :=
    fun H => inter_subset_right.trans ((Susp.ball_mono hεε₀).trans hball)
  have conn : ∀ {H : Set (BiSusp L)}, IsConnected H →
      IsConnected ((Δ.centrePH (-1) s).symm '' (suspCone H ∩ Susp.ball ε)) := fun hH =>
    (isConnected_suspCone_ball hH hε).image _ ((Δ.centrePH (-1) s).continuousOn_symm.mono (hK _))
  have empt : ∀ {H : Set (BiSusp L)}, H = ∅ →
      (Δ.centrePH (-1) s).symm '' (suspCone H ∩ Susp.ball ε) = ∅ := fun hH => by
    rw [hH, suspCone_empty, empty_inter, image_empty]
  have eF' : F = (Δ.centrePH (-1) s).symm '' (suspCone (Δ.hypPart true) ∩ Susp.ball ε) := eF
  have eP' : P = (Δ.centrePH (-1) s).symm '' (suspCone (Δ.hypPart false) ∩ Susp.ball ε) := eP
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun k hk h => ?_⟩
  · rw [eF', eP']; exact ⟨conn (h1 h).1, conn (h1 h).2⟩
  · rw [eF', eP']; exact ⟨conn (h2 h).1, conn (h2 h).2⟩
  · rw [eF', eP']; exact ⟨empt (h3 h).1, conn (h3 h).2⟩
  · rw [eF', eP']; exact ⟨empt (h4 h).1, conn (h4 h).2⟩
  · rw [eF', eP']; exact ⟨empt (h5 h).1, empt (h5 h).2⟩
  · have h2k : 2 ≤ (k / 2).toNat := by omega
    rcases h with h | h | h <;> rw [h] at hF hP <;>
      exact ⟨hF, hP, not_isPreconnected_of_equiv_fin h2k hF, not_isPreconnected_of_equiv_fin h2k hP⟩

end GammaLinkCircle.DevData

end LinePoints

/-! ## 5. Instances -/

section Instances

/-- A point `singLine L s`, `s ≠ 0`, is not the vertex. -/
theorem singLine_notMem_O {L : Type} [TopologicalSpace L] [Nonempty L] {s : ℝ} (hs : s ≠ 0) :
    singLine L s ∉ (Susp.O : Set (Susp (BiSusp L))) := by
  unfold singLine
  split_ifs with h
  · show ¬ Real.toNNReal (-s) = 0
    rw [Real.toNNReal_eq_zero, not_le]
    exact neg_pos.2 (lt_of_le_of_ne h hs)
  · show ¬ Real.toNNReal s = 0
    rw [Real.toNNReal_eq_zero, not_le]
    exact lt_of_not_ge h

/-- **Instance: an elliptic (time-like) singular line at `κ = −1`**: a `(Γ_p, ℓ(p))`-circle `L` at
the pole `p` (`Q(p) < 0`) of type time-like, such that at **every** point `singLine L s` of the
line of `e(𝔢(L))`, the vertex (`s = 0`) and the other points (`s ≠ 0`) alike, the local future and
the local past in `lineNbhd (−1) s ε` are nonempty and connected for every small `ε`. -/
theorem exists_timelike_line_futpast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ),
      C.HasType (.timelike true a) ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
      ∀ s : ℝ, haveI : Nonempty L := C.nonempty
        (s ≠ 0 → singLine L s ∉ (Susp.O : Set (Susp (BiSusp L)))) ∧
        ∃ ε₀ > 0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
          IsConnected (Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s)) ∧
          IsConnected (Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) s ε) (singLine L s)) := by
  set p : HS 2 := HS.pole 2
  have hp : Causal.Flat.minkQ (p : 𝕄) < 0 := minkQ_pole_neg
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
  have hlt : ∀ x, x < (GTilde.delta ^ (1 : ℤ)) x := fun x => by
    rw [GTilde.delta_zpow_apply]; push_cast; linarith
  have hDf : ∀ x, linkCover p θ ((GTilde.delta ^ (1 : ℤ)) x) =
      gammaHalfTurn hp • linkCover p θ x := fun x => by
    rw [GTilde.delta_zpow_apply]
    have e : x + ((1 : ℤ) : ℝ) = x + 1 := by push_cast; ring
    rw [e, linkCover_add_one]
    apply Subtype.ext
    rw [gammaP_smul_def, coe_linRaySmul, GammaP.tangent_gammaHalfTurn hp, norm_neg,
      norm_raySphere, inv_one, one_smul, coe_neg_sphere]
  obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψf, hdev⟩ :=
    exists_gammaLinkCircle_quotient_of_forall_lt p
      (isCoveringMap_linkCover p θ).isLocalHomeomorph hlt hDf
  set C : GammaLinkCircle L := GammaLinkCircle.mk p cs hcs hL
  have hD : C.IsLiftedDev θ E ψ (GTilde.delta ^ (1 : ℤ)) := ⟨hE, hψc, hψm, hdev, hψf⟩
  have ht : C.HasType (.timelike true (GTilde.angle (GTilde.delta ^ (1 : ℤ)) / 2)) :=
    ⟨θ, hθ, E, ψ, _, hD, HS.region_eq_of_mem HS.pole_mem_hypPlus, rfl⟩
  obtain ⟨Δ⟩ := C.nonempty_devData
  refine ⟨L, inferInstance, C, Δ, _, ht, hp, fun s => ?_⟩
  haveI : Nonempty L := C.nonempty
  refine ⟨fun hs => singLine_notMem_O hs, ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := Δ.bbsprop_classising_line ht s
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ => (h ε hε hεε₀).1 rfl⟩

/-- **Instance: a Misner singular line** (at a point of `dS²`): at **every** point of the line,
no local future and no local past, in every open set in the source of the centring translation
(l.1059, « Points in Misner singularities have no future, and no past », at every point). -/
theorem exists_misner_line_futpast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ ∀ s : ℝ, ∀ U ⊆ (Δ.centrePH (-1) s).source,
        haveI : Nonempty L := C.nonempty
        Δ.FutIn (-1) (KLt (-1)) U (singLine L s) = ∅ ∧
          Δ.PastIn (-1) (KLt (-1)) U (singLine L s) = ∅ := by
  obtain ⟨L, _, C, Δ, hC, hF, hP, -⟩ := exists_misner_futpast
  refine ⟨L, inferInstance, C, Δ, hC, fun s U hU => ?_⟩
  haveI : Nonempty L := C.nonempty
  obtain ⟨h1, h2⟩ := Δ.futIn_subset_centrePH s hU
  rw [hF, suspCone_empty, preimage_empty, inter_empty] at h1
  rw [hP, suspCone_empty, preimage_empty, inter_empty] at h2
  exact ⟨subset_empty_iff.1 h1, subset_empty_iff.1 h2⟩

end Instances

/-! ## 6. Isomorphisms of singular κ-structures carry curves, `I^±` and `J^±` -/

section IsoCurves

section Symm

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **The inverse of an isomorphism of singular `(G, X)`-structures is one.** -/
theorem SingularChartStructure.IsIso.symm {A : SingularChartStructure G X M}
    {B : SingularChartStructure G X N} {φ : OpenPartialHomeomorph M N} (h : A.IsIso B φ) :
    B.IsIso A φ.symm := by
  refine ⟨fun y hy => ?_, fun y hy hys e he hye e' he' hye' => ?_⟩
  · rw [← h.1 _ (φ.map_target hy), φ.right_inv hy]
  · have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hxs : φ.symm y ∉ A.sing := fun hs => hys (by
      have := (h.1 _ hx).2 hs
      rwa [φ.right_inv hy] at this)
    have hye2 : φ (φ.symm y) ∈ e.source := by rw [φ.right_inv hy]; exact hye
    obtain ⟨g, hg⟩ := h.2 _ hx hxs e' he' hye' e he hye2
    refine ⟨g⁻¹, ?_⟩
    have hg' := (φ.continuousAt_symm hy).eventually hg
    filter_upwards [hg', φ.open_target.mem_nhds hy] with w h1 h2
    rw [φ.right_inv h2] at h1
    rw [h1, inv_smul_smul]

end Symm

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **An isomorphism carries the regular clause** of a curve at a regular parameter. -/
theorem SingularChartStructure.IsIso.regClause {A : SingularKStructure κ M}
    {B : SingularKStructure κ N} {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M}
    (hc : ContinuousOn γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsrc : γ s ∈ ψ.source)
    (hreg : γ s ∉ A.sing) (hγ : A.RegClause R γ s) : B.RegClause R (ψ ∘ γ) s := by
  obtain ⟨e, he, ε, hε, hw⟩ := hγ
  have hγe : γ s ∈ e.source := (hw s ⟨⟨by linarith, by linarith⟩, hs⟩).1
  have hreg' : ψ (γ s) ∉ B.sing := fun h => hreg ((hψ.1 _ hsrc).1 h)
  obtain ⟨e', he', hxe'⟩ := B.exists_chart hreg'
  obtain ⟨g, hg⟩ := hψ.2 _ hsrc hreg e he hγe e' he' hxe'
  have hsrc' : ∀ᶠ z in 𝓝 (γ s), ψ z ∈ e'.source :=
    (ψ.continuousAt hsrc).preimage_mem_nhds (e'.open_source.mem_nhds hxe')
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc s hs).preimage_mem_nhdsWithin (inter_mem hg hsrc'))
  refine ⟨e', he', min ε ε₂, lt_min hε hε₂, fun s₁ hs₁ => ?_⟩
  have hW : ∀ u ∈ parWin s (min ε ε₂), u ∈ parWin s ε ∧ (e' (ψ (γ u)) =
      g • e (γ u) ∧ ψ (γ u) ∈ e'.source) := fun u hu => by
    refine ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε₂], by linarith [hu.1.2, min_le_left ε ε₂]⟩,
      hu.2⟩, hball ⟨?_, hu.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1.1, min_le_right ε ε₂], by linarith [hu.1.2, min_le_right ε ε₂]⟩
  refine ⟨(hW s₁ hs₁).2.2, fun s₂ hs₂ h12 => ?_⟩
  have h := (hw s₁ (hW s₁ hs₁).1).2 s₂ (hW s₂ hs₂).1 h12
  show R (e' (ψ (γ s₁)) : KAmb 2) (e' (ψ (γ s₂)) : KAmb 2)
  rw [(hW s₁ hs₁).2.1, (hW s₂ hs₂).2.1]
  exact (hR g _ _ (e (γ s₁)).2).2 h

/-- **An isomorphism of singular κ-structures carries the curves** (`IsIso.isCurve`; every `κ`,
every `G_κ`-invariant `R`: time-like and causal curves): a curve with values in the source is
sent to a curve, read at a parameter on a singular line in the local model composed with the
inverse isomorphism. -/
theorem SingularChartStructure.IsIso.isCurve {A : SingularKStructure κ M}
    {B : SingularKStructure κ N} {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M} (hγ : A.IsCurve R γ)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.source) : B.IsCurve R (ψ ∘ γ) := by
  have hsing : ∀ s ∈ Icc (0 : ℝ) 1, (ψ (γ s) ∈ B.sing ↔ γ s ∈ A.sing) :=
    fun s hs => hψ.1 _ (hS s hs)
  refine ⟨ψ.continuousOn.comp hγ.1 hS, fun s hs hreg => ?_, fun s hs hline => ?_⟩
  · have hreg' : γ s ∉ A.sing := fun h => hreg ((hsing s hs).2 h)
    exact hψ.regClause hR hγ.1 hs (hS s hs) hreg' (hγ.2.1 s hs hreg')
  · -- `γ s` is a singular-line point of `A`, through `ψ` followed by a local model of `B`
    obtain ⟨hsB, L', _, C', Δ', φ', hx', hO', hφ'⟩ := hline
    have hA : A.IsSingLinePoint (γ s) := by
      refine ⟨(hsing s hs).1 hsB, L', inferInstance, C', Δ', ψ.trans φ', ?_, ?_, hψ.trans hφ'⟩
      · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hS s hs, hx'⟩
      · exact hO'
    obtain ⟨L, _, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := hγ.2.2 s hs hA
    refine ⟨L, inferInstance, C, Δ, ψ.symm.trans φ, hψ.symm.trans hφ, ε, hε, fun s₁ hs₁ => ?_,
      fun s₁ hs₁ s₂ hs₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨ψ.map_source (hS s₁ hs₁.2), ?_⟩
      rw [mem_preimage, Function.comp_apply, ψ.left_inv (hS s₁ hs₁.2)]
      exact hsrc s₁ hs₁
    · simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        ψ.left_inv (hS s₁ hs₁.2), ψ.left_inv (hS s₂ hs₂.2)] at hq₁ hq₂
      refine hw s₁ hs₁ s₂ hs₂ h12 ?_ q₁ q₂ hq₁ hq₂
      simp only [Function.comp_apply] at hor
      rcases hor with h | h
      · exact Or.inl ((hsing s₁ hs₁.2).1 h)
      · exact Or.inr ((hsing s₂ hs₂.2).1 h)

namespace SingularChartStructure

variable (A : SingularKStructure κ M)

/-- **The local future of `x` in `U`** in a singular κ-structure (`R = KLt κ`: `I⁺_U(x)`,
`R = KLe κ`: `J⁺_U(x)`). -/
def FutIn (R : KAmb 2 → KAmb 2 → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ, A.IsCurve R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = x ∧ γ 1 = y}

/-- **The local past of `x` in `U`.** -/
def PastIn (R : KAmb 2 → KAmb 2 → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ, A.IsCurve R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = y ∧ γ 1 = x}

theorem futIn_univ (x : M) :
    A.FutIn (KLt κ) univ x = A.chronFuture x ∧ A.FutIn (KLe κ) univ x = A.causalFuture x ∧
      A.PastIn (KLt κ) univ x = A.chronPast x ∧ A.PastIn (KLe κ) univ x = A.causalPast x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;>
    exact ⟨fun ⟨γ, h1, _, h2, h3⟩ => ⟨γ, h1, h2, h3⟩, fun ⟨γ, h1, h2, h3⟩ =>
      ⟨γ, h1, fun _ _ => trivial, h2, h3⟩⟩

end SingularChartStructure

/-- **An isomorphism carries the local futures and pasts** (`I^±_U`, `J^±_U`, every `κ`): for `x`
and `U` in the source, `ψ(I^±_U(x)) = I^±_{ψ(U)}(ψ x)`. -/
theorem SingularChartStructure.IsIso.image_futIn {A : SingularKStructure κ M}
    {B : SingularKStructure κ N} {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {U : Set M} (hU : U ⊆ ψ.source)
    {x : M} (hx : x ∈ ψ.source) :
    ψ '' A.FutIn R U x = B.FutIn R (ψ '' U) (ψ x) ∧
      ψ '' A.PastIn R U x = B.PastIn R (ψ '' U) (ψ x) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fwd : ∀ {γ : ℝ → M}, A.IsCurve R γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) →
      B.IsCurve R (ψ ∘ γ) ∧ ∀ s ∈ Icc (0 : ℝ) 1, (ψ ∘ γ) s ∈ ψ '' U := fun hγ hγU =>
    ⟨hψ.isCurve hR hγ fun s hs => hU (hγU s hs), fun s hs => ⟨_, hγU s hs, rfl⟩⟩
  have bwd : ∀ {γ' : ℝ → N}, B.IsCurve R γ' → (∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ ψ '' U) →
      A.IsCurve R (ψ.symm ∘ γ') ∧ ∀ s ∈ Icc (0 : ℝ) 1, (ψ.symm ∘ γ') s ∈ U ∧
        ψ ((ψ.symm ∘ γ') s) = γ' s := fun {γ'} hγ' hγU => by
    have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ ψ.symm.source := fun s hs => by
      obtain ⟨u, hu, hue⟩ := hγU s hs
      rw [← hue]
      exact ψ.map_source (hU hu)
    refine ⟨hψ.symm.isCurve hR hγ' hT, fun s hs => ?_⟩
    obtain ⟨u, hu, hue⟩ := hγU s hs
    have hinv : ψ.symm (γ' s) = u := by rw [← hue]; exact ψ.left_inv (hU hu)
    simp only [Function.comp_apply, hinv]
    exact ⟨hu, hue⟩
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨y, ⟨γ, hγ, hγU, hγ0, hγ1⟩, rfl⟩
    obtain ⟨c, hc⟩ := fwd hγ hγU
    exact ⟨ψ ∘ γ, c, hc, by simp [hγ0], by simp [hγ1]⟩
  · rintro ⟨γ', hγ', hγU, hγ0, hγ1⟩
    obtain ⟨hγ, hs⟩ := bwd hγ' hγU
    refine ⟨(ψ.symm ∘ γ') 1, ⟨_, hγ, fun s hs' => (hs s hs').1, ?_, rfl⟩,
      by rw [(hs 1 h1).2, hγ1]⟩
    exact ψ.injOn (hU (hs 0 h0).1) hx (by rw [(hs 0 h0).2, hγ0])
  · rintro ⟨y, ⟨γ, hγ, hγU, hγ0, hγ1⟩, rfl⟩
    obtain ⟨c, hc⟩ := fwd hγ hγU
    exact ⟨ψ ∘ γ, c, hc, by simp [hγ0], by simp [hγ1]⟩
  · rintro ⟨γ', hγ', hγU, hγ0, hγ1⟩
    obtain ⟨hγ, hs⟩ := bwd hγ' hγU
    refine ⟨(ψ.symm ∘ γ') 0, ⟨_, hγ, fun s hs' => (hs s hs').1, rfl, ?_⟩,
      by rw [(hs 0 h0).2, hγ0]⟩
    exact ψ.injOn (hU (hs 1 h1).1) hx (by rw [(hs 1 h1).2, hγ1])

end IsoCurves

end GX
