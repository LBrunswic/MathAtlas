import GX.BBS.HSPosposCausal
import GX.BBS.HSTorusAnnuli

/-!
# The regions of the surgered surface: two de Sitter regions, `D′` connected, and the hyperbolic regions of the torus

Research target `T-bbs-pospos-regions` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N60 § 2),
for the surgered surface of DEC-296 (`GX.PosposCausal.Surf hζ λ`, `GX.PosposGlue.surgered` at
`u₀ = [1 : 0]`, `P = PosposGlue.parab λ`), at every `ζ > 0` and every `λ`. It answers finding 1 of
`lean-gx/campaign/T-bbs-pospos-causal/AUDIT-1.json` (« region is not shown connected, so it is not
shown to be an element of (Surf).dsRegions »). **No label is marked**: `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2161–2172) speaks of « the two boundary components of
the de Sitter region » (l.2170–2171), and this file only identifies that region and the others; it
claims no printed sentence. 0 `sorry`, standard axioms only.

> every leaf of the new foliation $\cF_{2}$ in the new singular surface joins the two boundary
> components of the de Sitter region, which is therefore causal. (l.2170–2171)

## Main declarations (namespace `GX.PosposRegions`)

* **Reading a point of the surgered surface** in a piece of `HS²` through its representative:
  `GX.PosposRegions.i₁_mem_regPiece_iff` (`ι₁ [x]` is read in the piece of `x`),
  `GX.PosposRegions.i₂_mem_regPiece_iff` (`ι₂ v` in the piece of `v`), from the chart relations
  `chart_rel_torus`, `chart_rel_strip`; the surface has no singular point of any piece
  (`GX.PosposRegions.singPiece_eq`).
* **(1) The de Sitter part** `(Surf).dsPart = D′ ∪ D_J` (`GX.PosposRegions.dsPart_eq`; `⊆` is
  `cover_region`).
* **(2) `D′` is connected** (`GX.PosposRegions.isConnected_region`): `D′ = ι₁(band part) ∪ ι₂(ℓ)`
  (`GX.PosposRegions.region_eq`), because `ι₂ w = ι₁ (j₁ w)` lies in the band part for `w ∈ V₋ ∪ V₊`
  (`GX.PosposRegions.j₁_mem_bandPart`); the band part is the image of `]0, 2ζ[ × ℝ` in the
  coordinates `(F, τ)` of `hsTorusDSHomeo true` (`GX.PosposRegions.bandDS_eq`), hence connected;
  each point of the cut leaf is the limit of the points `(F, τ) = (−t, τ₀)`, `t ↓ 0`, of `V₋`
  (`GX.PosposRegions.leaf_mem_closure`), so `D′` lies in the closure of the band part
  (`GX.PosposRegions.range_i₂_subset_closure`).
* **(3) `D_J`** is `ι₁` of the torus's `D_J = W_J/ℤ` (`GX.PosposRegions.regionMinus_eq`; `K` misses
  `W_J`: `GX.PosposRegions.hsTorusWJ_subset_M₁`), **an annulus**
  (`GX.PosposRegions.regionMinusAnnulus : regionMinus ≃ₜ Circle × ℝ`, through
  `GX.PosposRegions.imageHomeo` and `hsTorusDJAnnulus`), connected.
* **(4) The de Sitter regions** `(Surf).dsRegions = {D′, D_J}`, `D′ ≠ D_J`
  (`GX.PosposRegions.dsRegions_eq`).
* **(5) The hyperbolic part** `(Surf).hypPart b = ι₁ (ℍ²±(T))` (`GX.PosposRegions.hypPart_eq`;
  `K` misses `ℍ²±(T)`: `GX.PosposRegions.hypPart_subset_M₁`), **one hyperbolic region of each
  sign** (`GX.PosposRegions.hypRegions_eq`), **an annulus** (`GX.PosposRegions.hypAnnulus`, through
  `hsTorusHypAnnulus`); the same with `AddCircle (2ζ) × ℝ` (`GX.PosposRegions.regionMinusAddCircle`,
  `GX.PosposRegions.hypAddCircle`).
* **Assembly** `GX.PosposRegions.regions_spec`; **instance** `GX.PosposRegions.regions_one_instance`
  (`ζ = 1`, `λ = −1`: `dsRegions = {D′, D_J}`, a point of each, `D′ ≠ D_J`).

## Hypothesis checklist

| roadmap (T-bbs-pospos-regions) / N60 § 2 | here |
|---|---|
| `Surf hζ λ`, every `ζ > 0`, every `λ` | ✓ no hypothesis on `λ`; the sign of l.2169 is not used |
| (1) `(Surf).dsPart = region ∪ regionMinus` | ✓ `dsPart_eq` |
| (2) `region` connected; `region = ι₁(band part) ∪ ι₂(ℓ)` | ✓ `isConnected_region`, `region_eq` |
| (3) `regionMinus = ι₁ '' (orbitMk '' W_J)`, an annulus, connected | ✓ `regionMinus_eq` (as `ι₁ '' (val ⁻¹' D_J)`: `ι₁` is defined on `M₁`), `regionMinusAnnulus`, `isConnected_regionMinus` |
| « homeomorphic to `AddCircle (2ζ) × ℝ` » | ✓ `regionMinusAddCircle`, `hypAddCircle`; and as `Circle × ℝ`, the annulus of record of `hsTorusDJAnnulus` and `hsTorusHypAnnulus` (DEC-293): `regionMinusAnnulus`, `hypAnnulus` |
| (4) `(Surf).dsRegions = {region, regionMinus}`, `region ≠ regionMinus` | ✓ `dsRegions_eq` |
| (5) `(Surf).hypPart b = ι₁ '' ℍ²±(T)`, `hypRegions b = {ι₁ '' ℍ²±(T)}`, each an annulus | ✓ `hypPart_eq`, `hypRegions_eq`, `hypAnnulus`, `regions_spec` |
| instance `ζ = 1`, `λ = −1` | ✓ `regions_one_instance` |

## SCOPE (disclosed)

* **(a) Not here** (roadmap block): that `D′` is itself an annulus (a mapping torus of `P_λ` on the
  cut leaf; N60 § 2 writes no route); the doubly surgered surface of DEC-297
  (T-bbs-pospos-both-regions). The printed « negative way » (l.2169) is `λ < 0` (DEC-388 (h)).
* **(b) « The two boundary components of the de Sitter region »** (l.2170–2171) are not identified
  here; on the completed surface (`λ ≠ 0`) they are two disjoint circles of photons, one through `x̄`
  and one through `ȳ` (`GX.PosposSingleAssembly.Single.frontier_region`).
* **(c) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsPreconnected.subset_closure`, `closure_subtype`, `Topology.IsEmbedding.toHomeomorph`,
`Function.Surjective.connectedSpace`; `connectedComponentIn_union_open_left` (`GX.BBS.HSRegions`);
builds on the strict `GX.BBS.HSPosposCausal` (and through it `GX.BBS.HSPosposGlue`,
`GX.BBS.HSPosposLeafReturn`, `GX.BBS.HSRegions`, `GX.BBS.HSTorusModel`) and `GX.BBS.HSTorusAnnuli`;
lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace PosposRegions

open PosposGlue PosposLeaf PosposCausal

variable {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ)

/-- **The band part** of `M₁`: the classes of the band `0 < F < 2ζ` of `dS² ∩ {X > 0}` (the set
`ι₁` maps into `D′` in the definition of `GX.PosposCausal.region`). -/
def bandPart : Set (M₁ (ζ := ζ) hζ hsTorusX_baseU) :=
  {m | ∃ x ∈ bandDS ζ, orbitMk (Multiplicative ℤ) x = (m : Tor ζ)}

/-- **`ι₁ [x]` is read in the piece of `x`.** -/
theorem i₁_mem_regPiece_iff (m : M₁ (ζ := ζ) hζ hsTorusX_baseU) {x : HSTorus ζ}
    (hx : orbitMk (Multiplicative ℤ) x = (m : Tor ζ)) (P : HSPiece) :
    i₁ hζ l m ∈ (Surf hζ l).regPiece P ↔ x.val ∈ HS.piece 2 P := by
  obtain ⟨e, he, hme⟩ := (Surf hζ l).exists_chart (sing_free hζ l (i₁ hζ l m))
  set z : U₁ hζ := ⟨x, show orbitMk (Multiplicative ℤ) x ∈ _ by rw [hx]; exact m.2⟩
  have hmz : (⟨orbitMk (Multiplicative ℤ) (z : HSTorus ζ), z.2⟩ :
      M₁ (ζ := ζ) hζ hsTorusX_baseU) = m := Subtype.ext hx
  obtain ⟨ψ, -, hψ, g, hg⟩ := chart_rel_torus hζ l he z (by rw [hmz]; exact hme)
  have he' : e (i₁ hζ l m) = g • x.val := by
    have := hg.self_of_nhds
    rw [hψ z, hmz] at this
    exact this
  rw [SingularHSStructure.mem_regPiece_iff_region he hme, he', HS.region_smul,
    ← HS.mem_piece_iff_region]

/-- **`ι₂ v` is read in the piece of `v`.** -/
theorem i₂_mem_regPiece_iff (v : V hζ hsTorusX_baseU (parab_smul_baseU l)) (P : HSPiece) :
    i₂ hζ l v ∈ (Surf hζ l).regPiece P ↔ (v : HS 2) ∈ HS.piece 2 P := by
  obtain ⟨e, he, hve⟩ := (Surf hζ l).exists_chart (sing_free hζ l (i₂ hζ l v))
  obtain ⟨g, hg⟩ := chart_rel_strip hζ l he v hve
  have he' : e (i₂ hζ l v) = g • (v : HS 2) := by
    have := hg.self_of_nhds
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
    exact this
  rw [SingularHSStructure.mem_regPiece_iff_region he hve, he', HS.region_smul,
    ← HS.mem_piece_iff_region]

/-- The surgered surface has no singular point, so no singular point of any piece. -/
theorem singPiece_eq (P : HSPiece) : (Surf hζ l).singPiece P = ∅ :=
  eq_empty_of_subset_empty fun p hp =>
    sing_free hζ l p (SingularHSStructure.singPiece_subset_sing P hp)

/-- Its de Sitter part is its regular de Sitter part. -/
theorem dsPart_eq_regPiece : (Surf hζ l).dsPart = (Surf hζ l).regPiece .deSitter := by
  rw [SingularHSStructure.dsPart, singPiece_eq, union_empty]; rfl

/-- **(1) The de Sitter part of the surgered surface is `D′ ∪ D_J`.** -/
theorem dsPart_eq : (Surf hζ l).dsPart = region hζ l ∪ regionMinus hζ l := by
  rw [dsPart_eq_regPiece]
  apply subset_antisymm
  · rintro p ⟨e, he, hp, hd⟩
    exact cover_region hζ l he hp hd
  · rintro p ((⟨v, rfl⟩ | ⟨m, ⟨x, hx, hxm⟩, rfl⟩) | ⟨m, ⟨x, hxm, hxd, -⟩, rfl⟩)
    · exact (i₂_mem_regPiece_iff hζ l v _).2 (V_sub l v).1
    · exact (i₁_mem_regPiece_iff hζ l m hxm _).2 hx.2.1
    · exact (i₁_mem_regPiece_iff hζ l m hxm _).2 hxd

omit hζ in
/-- **The band of `dS² ∩ {X > 0}` in the coordinates `(F, τ)`**: the image of `]0, 2ζ[ × ℝ` under
the inverse of `hsTorusDSHomeo true`. -/
theorem bandDS_eq : bandDS ζ = (fun p => ((hsTorusDSHomeo ζ true).symm p : HSTorus ζ)) ''
    (Ioo 0 (2 * ζ) ×ˢ (univ : Set ℝ)) := by
  have hF0 : hsTorusF (baseU : HS 2) = 0 := hsTorusF_baseU
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hX⟩
    have hx : x ∈ hsTorusDS ζ true := ⟨hd, by simpa [hsTorusSgn] using hX⟩
    refine ⟨hsTorusDSHomeo ζ true ⟨x, hx⟩, ⟨?_, trivial⟩, ?_⟩
    · show HSTorus.logF x ∈ Ioo 0 (2 * ζ)
      rw [hF0] at h1 h2
      exact ⟨h1, by linarith⟩
    · simp
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    have hmem := ((hsTorusDSHomeo ζ true).symm p).2
    have hlog : HSTorus.logF ((hsTorusDSHomeo ζ true).symm p : HSTorus ζ) = p.1 := by
      have := congrArg Prod.fst ((hsTorusDSHomeo ζ true).apply_symm_apply p)
      exact this
    refine ⟨⟨?_, ?_⟩, hmem.1, by simpa [hsTorusSgn] using hmem.2⟩
    · show hsTorusF (baseU : HS 2) < HSTorus.logF _
      rw [hlog, hF0]; exact hp.1
    · show HSTorus.logF _ < hsTorusF (baseU : HS 2) + 2 * ζ
      rw [hlog, hF0]; linarith [hp.2]

omit hζ in
/-- The band is connected. -/
theorem isPreconnected_bandDS : IsPreconnected (bandDS ζ) := by
  rw [bandDS_eq]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (continuous_subtype_val.comp (hsTorusDSHomeo ζ true).symm.continuous).continuousOn

/-- The band part, as the preimage in `M₁` of the classes of the band. -/
theorem bandPart_eq : bandPart hζ =
    Subtype.val ⁻¹' (orbitMk (Multiplicative ℤ) '' bandDS ζ) := by
  ext m; simp [bandPart, mem_image]

/-- **The band part is connected** (the band misses `K`). -/
theorem isPreconnected_bandPart : IsPreconnected (bandPart hζ) := by
  have hsub : orbitMk (Multiplicative ℤ) '' bandDS ζ ⊆
      (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact orbitMk_notMem_K_of_band hζ hx.1
  have hc : IsPreconnected (orbitMk (Multiplicative ℤ) '' bandDS ζ) :=
    isPreconnected_bandDS.image _ continuous_quot_mk.continuousOn
  rw [bandPart_eq]
  refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
  convert hc using 1
  ext y
  constructor
  · rintro ⟨m, hm, rfl⟩; exact hm
  · intro hy; exact ⟨⟨y, hsub hy⟩, hy, rfl⟩

/-- **`j₁` sends `V₋ ∪ V₊` into the band part**: `V₋` by `B_ζ`, `V₊` by `P` (`VPlus` asks it). -/
theorem j₁_mem_bandPart (w : W ζ baseU (PosposGlue.parab l)) :
    j₁ hζ hsTorusX_baseU w ∈ bandPart hζ := by
  have hF0 : hsTorusF (baseU : HS 2) = 0 := hsTorusF_baseU
  by_cases hw : (w : HS 2) ∈ VPlus ζ baseU (PosposGlue.parab l)
  · obtain ⟨-, hd, hX, hF1, hF2⟩ := id hw
    rw [hF0] at hF1 hF2
    refine ⟨HSTorus.mk ζ (PosposGlue.parab l • (w : HS 2)) (strip_subset_omega _ _ hw.2),
      ⟨⟨?_, ?_⟩, hd, hX⟩, (j₁_of_VPlus hζ hsTorusX_baseU hw).symm⟩
    · show hsTorusF (baseU : HS 2) < hsTorusF (PosposGlue.parab l • (w : HS 2))
      linarith
    · show hsTorusF (PosposGlue.parab l • (w : HS 2)) < hsTorusF (baseU : HS 2) + 2 * ζ
      linarith
  · have hw' : (w : HS 2) ∈ VMinus ζ baseU := w.2.resolve_right hw
    obtain ⟨hd, hX, hF1, hF2⟩ := id hw'
    rw [hF0] at hF1 hF2
    have hΩ := strip_subset_omega _ _ hw'
    set x : HSTorus ζ := Multiplicative.ofAdd (1 : ℤ) • HSTorus.mk ζ (w : HS 2) hΩ with hxdef
    have hxv : x.val = HS.boost (1 : Fin 2) ζ • (w : HS 2) := by
      rw [hxdef, HSTorus.val_smul, toAdd_ofAdd, Int.cast_one, one_mul]; rfl
    have hl := HSTorus.logF_smul (Multiplicative.ofAdd (1 : ℤ)) (HSTorus.mk ζ (w : HS 2) hΩ)
    rw [toAdd_ofAdd, Int.cast_one, one_mul, ← hxdef] at hl
    have hl' : HSTorus.logF (HSTorus.mk ζ (w : HS 2) hΩ) = hsTorusF (w : HS 2) := rfl
    obtain ⟨c, hc, hcX⟩ := hsTorusX_boost ζ (mem_closedDS_of_mem_deSitter hd)
    refine ⟨x, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · show hsTorusF (baseU : HS 2) < HSTorus.logF x
      rw [hF0, hl, hl']; linarith
    · show HSTorus.logF x < hsTorusF (baseU : HS 2) + 2 * ζ
      rw [hF0, hl, hl']; linarith
    · rw [hxv]; exact (HS.smul_mem_piece_iff _).2 hd
    · rw [hxv, hcX]; positivity
    · rw [hxdef, orbitMk_smul, j₁_of_VMinus hζ hsTorusX_baseU hw']

/-- **`ι₂` of a point of `V ∖ ℓ` lies in `ι₁` of the band part.** -/
theorem i₂_mem_of_mem_W (v : V hζ hsTorusX_baseU (parab_smul_baseU l))
    (hv : (v : HS 2) ∈ (W ζ baseU (PosposGlue.parab l) : Set (HS 2))) :
    i₂ hζ l v ∈ i₁ hζ l '' bandPart hζ := by
  refine ⟨j₁ hζ hsTorusX_baseU ⟨v, hv⟩, j₁_mem_bandPart hζ l _, ?_⟩
  exact Causal.Gluing.ι₁_j₁ (j₁ := j₁ hζ hsTorusX_baseU)
    (j₂ := j₂ hζ hsTorusX_baseU (parab_smul_baseU l)) ⟨v, hv⟩

/-- **Every point of the cut leaf is a limit of points of `V₋`**: in the coordinates `(F, τ)`, the
points `(−t, τ₀)`, `0 < t < ζ`. -/
theorem leaf_mem_closure (v : V hζ hsTorusX_baseU (parab_smul_baseU l))
    (hv : (v : HS 2) ∈ leaf baseU) :
    v ∈ closure {v' : V hζ hsTorusX_baseU (parab_smul_baseU l) |
      (v' : HS 2) ∈ VMinus ζ baseU} := by
  rw [closure_subtype]
  obtain ⟨hd, hX, hF⟩ := (mem_leaf_iff hsTorusX_baseU).1 hv
  have hF0 : hsTorusF (baseU : HS 2) = 0 := hsTorusF_baseU
  set c : ℝ → HS 2 := fun t => hsDSPt true (-t, hsTorusTau (v : HS 2)) with hcdef
  have hc : Continuous c :=
    (continuous_hsDSPt true).comp (continuous_neg.prodMk continuous_const)
  have hc0 : c 0 = v := by
    have key := hsDSPt_hsTorusF (b := true) hd (by simpa [hsTorusSgn] using hX)
    rw [hF, hF0] at key
    simpa [hcdef] using key
  have hmem : ∀ t ∈ Ioo 0 ζ, c t ∈ (Subtype.val '' {v' : V hζ hsTorusX_baseU
      (parab_smul_baseU l) | (v' : HS 2) ∈ VMinus ζ baseU}) := by
    intro t ht
    have hVm : c t ∈ VMinus ζ baseU := by
      have hX' := sgn_mul_hsTorusX_hsDSPt true (-t, hsTorusTau (v : HS 2))
      simp only [hsTorusSgn, if_true, one_mul] at hX'
      refine ⟨hsDSPt_mem_deSitter _ _, hX', ?_, ?_⟩
      · rw [hcdef, hsTorusF_hsDSPt, hF0]; linarith [ht.2]
      · rw [hcdef, hsTorusF_hsDSPt, hF0]; linarith [ht.1]
    exact ⟨⟨c t, Or.inl (Or.inl hVm)⟩, hVm, rfl⟩
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 ζ) := by
    rw [closure_Ioo hζ.ne]; exact ⟨le_rfl, hζ.le⟩
  have hsub : c '' Ioo 0 ζ ⊆ Subtype.val '' {v' : V hζ hsTorusX_baseU
      (parab_smul_baseU l) | (v' : HS 2) ∈ VMinus ζ baseU} := by
    rintro _ ⟨t, ht, rfl⟩; exact hmem t ht
  rw [← hc0]
  exact closure_mono hsub (image_closure_subset_closure_image hc ⟨0, h0, rfl⟩)

/-- **`ι₂ V` lies in the closure of `ι₁` of the band part.** -/
theorem range_i₂_subset_closure : range (i₂ hζ l) ⊆ closure (i₁ hζ l '' bandPart hζ) := by
  rintro _ ⟨v, rfl⟩
  by_cases hv : (v : HS 2) ∈ (W ζ baseU (PosposGlue.parab l) : Set (HS 2))
  · exact subset_closure (i₂_mem_of_mem_W hζ l v hv)
  · have hl := mem_leaf_of_mem_V_notMem_W v.2 hv
    have h := image_closure_subset_closure_image (isOpenEmbedding_i₂ hζ l).continuous
      ⟨v, leaf_mem_closure hζ l v hl, rfl⟩
    refine closure_mono ?_ h
    rintro _ ⟨v', hv', rfl⟩
    exact i₂_mem_of_mem_W hζ l v' (Or.inl hv')

/-- **`D′ = ι₁(band part) ∪ ι₂(ℓ)`**: the strip contributes only the cut leaf beyond the band. -/
theorem region_eq : region hζ l =
    i₁ hζ l '' bandPart hζ ∪ i₂ hζ l '' {v | (v : HS 2) ∈ leaf baseU} := by
  apply subset_antisymm
  · rintro p (⟨v, rfl⟩ | hp)
    · by_cases hv : (v : HS 2) ∈ (W ζ baseU (PosposGlue.parab l) : Set (HS 2))
      · exact Or.inl (i₂_mem_of_mem_W hζ l v hv)
      · exact Or.inr ⟨v, mem_leaf_of_mem_V_notMem_W v.2 hv, rfl⟩
    · exact Or.inl hp
  · rintro p (hp | ⟨v, -, rfl⟩)
    · exact Or.inr hp
    · exact Or.inl ⟨v, rfl⟩

/-- **(2) The surgered de Sitter region `D′` is connected.** -/
theorem isConnected_region : IsConnected (region hζ l) := by
  refine ⟨region_nonempty hζ l, ?_⟩
  refine IsPreconnected.subset_closure ((isPreconnected_bandPart hζ).image _
    (isOpenEmbedding_i₁ hζ l).continuous.continuousOn) (fun p hp => Or.inr hp) ?_
  rintro p (hp | hp)
  · exact range_i₂_subset_closure hζ l hp
  · exact subset_closure hp

/-! ## The images under `ι₁` of sets of the torus off `K` -/

/-- **`ι₁` maps a set `H` of the torus off `K` homeomorphically onto its image.** -/
def imageHomeo (H : Set (Tor ζ)) (hH : H ⊆ (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ))) :
    (i₁ hζ l '' (Subtype.val ⁻¹' H) : Set (Sp hζ l)) ≃ₜ H := by
  let f : H → M₁ (ζ := ζ) hζ hsTorusX_baseU := fun y => ⟨y.1, hH y.2⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.1 IsEmbedding.subtypeVal
  have hg : IsEmbedding (i₁ hζ l ∘ f) := (isOpenEmbedding_i₁ hζ l).isEmbedding.comp hf
  have hr : range (i₁ hζ l ∘ f) = i₁ hζ l '' (Subtype.val ⁻¹' H) := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨f y, y.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m.1, hm⟩, rfl⟩
  exact (hg.toHomeomorph.trans (Homeomorph.setCongr hr)).symm

/-- `ι₁` of a connected set of the torus off `K` is connected. -/
theorem isConnected_image (H : Set (Tor ζ))
    (hH : H ⊆ (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ))) (hc : IsConnected H) :
    IsConnected (i₁ hζ l '' (Subtype.val ⁻¹' H)) := by
  rw [isConnected_iff_connectedSpace] at hc ⊢
  exact (imageHomeo hζ l H hH).symm.surjective.connectedSpace (imageHomeo hζ l H hH).symm.continuous

omit hζ in
/-- The points of the torus over the closed leaf are read in `closedDS` with `X > 0`. -/
theorem of_mem_K {x : HSTorus ζ} (hx : orbitMk (Multiplicative ℤ) x ∈ K ζ baseU) :
    ∃ y : HSTorus ζ, orbitMk (Multiplicative ℤ) y = orbitMk (Multiplicative ℤ) x ∧
      y.val ∈ HS.closedDS ∧ 0 < hsTorusX y.val := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨h, hι⟩ := (mem_closure_leafOver_iff baseU).1 hy
  refine ⟨y, hyx, h, ?_⟩
  rw [← hsTorusX_iota h, hι]
  exact hsTorusX_baseU

/-- **`K` misses `D_J`** (`X > 0` on `K`, `X < 0` on `W_J`). -/
theorem hsTorusWJ_subset_M₁ :
    orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ ⊆ (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ)) := by
  rintro _ ⟨x, hx, rfl⟩ hK
  obtain ⟨y, hyx, hyc, hyX⟩ := of_mem_K hK
  obtain ⟨c, hc, hcX⟩ := hsTorusX_of_orbitMk_eq hyx.symm (mem_closedDS_of_mem_deSitter hx.1)
  nlinarith [hx.2]

/-- **`K` misses `ℍ²±(T)`** (`K` lies over `closedDS`). -/
theorem hypPart_subset_M₁ (b : Bool) : (hsTorusQuotient hζ).hypPart b ⊆
    (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ)) := by
  rw [hsTorusQuotient_hypPart]
  rintro _ ⟨x, hx, rfl⟩ hK
  obtain ⟨y, hyx, hyc, -⟩ := of_mem_K hK
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq hyx.symm
  have hy : y.val ∈ HS.piece 2 (hypPiece b) := by
    rw [← hn, HSTorus.val_smul]; exact (HS.smul_mem_piece_iff _).2 hx
  have h1 := minkQ_lt_zero_of_mem_hypPiece hy
  have h2 : (0 : ℝ) ≤ Causal.Flat.minkQ ((y.val : HS 2) : Causal.Minkowski 2) := hyc
  linarith

/-! ## The untouched de Sitter region -/

/-- **(3) `D_J` is `ι₁` of the torus's `W_J/ℤ`.** -/
theorem regionMinus_eq : regionMinus hζ l =
    i₁ hζ l '' (Subtype.val ⁻¹' (orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ)) := by
  ext p
  constructor
  · rintro ⟨m, ⟨x, hxm, hxd, hxX⟩, rfl⟩
    exact ⟨m, ⟨x, ⟨hxd, hxX⟩, hxm⟩, rfl⟩
  · rintro ⟨m, ⟨x, ⟨hxd, hxX⟩, hxm⟩, rfl⟩
    exact ⟨m, ⟨x, hxm, hxd, hxX⟩, rfl⟩

/-- `D_J` is connected. -/
theorem isConnected_regionMinus : IsConnected (regionMinus hζ l) := by
  rw [regionMinus_eq]
  exact isConnected_image hζ l _ (hsTorusWJ_subset_M₁ hζ)
    ⟨⟨_, hsTorusLoopJ_mem (ζ := ζ) 0⟩,
      isPreconnected_hsTorusWJ.image _ continuous_quot_mk.continuousOn⟩

/-- **The untouched de Sitter region is an annulus**: `ι₁` of `D_J ≃ₜ Circle × ℝ`. -/
def regionMinusAnnulus : regionMinus hζ l ≃ₜ Circle × ℝ :=
  (Homeomorph.setCongr (regionMinus_eq hζ l)).trans
    ((imageHomeo hζ l _ (hsTorusWJ_subset_M₁ hζ)).trans (hsTorusDJAnnulus hζ))

/-! ## The de Sitter regions -/

/-- **(4) The de Sitter regions of the surgered surface are `D′` and `D_J`**, distinct. -/
theorem dsRegions_eq : (Surf hζ l).dsRegions = {region hζ l, regionMinus hζ l} ∧
    region hζ l ≠ regionMinus hζ l := by
  set DI := region hζ l
  set DJ := regionMinus hζ l
  have hoI : IsOpen DI := isOpen_region hζ l
  have hoJ : IsOpen DJ := isOpen_regionMinus hζ l
  have hcI : IsPreconnected DI := (isConnected_region hζ l).isPreconnected
  have hcJ : IsPreconnected DJ := (isConnected_regionMinus hζ l).isPreconnected
  have hd : Disjoint DI DJ := disjoint_region hζ l
  have hnI : DI.Nonempty := region_nonempty hζ l
  have hnJ : DJ.Nonempty := (isConnected_regionMinus hζ l).nonempty
  have hcompI : ∀ x ∈ DI, connectedComponentIn (DI ∪ DJ) x = DI := fun x hx => by
    rw [connectedComponentIn_union_open_left hoI hoJ hd hx, hcI.connectedComponentIn hx]
  have hcompJ : ∀ x ∈ DJ, connectedComponentIn (DI ∪ DJ) x = DJ := fun x hx => by
    rw [union_comm, connectedComponentIn_union_open_left hoJ hoI hd.symm hx,
      hcJ.connectedComponentIn hx]
  refine ⟨?_, fun h => ?_⟩
  · ext U
    simp only [SingularHSStructure.dsRegions, dsPart_eq, mem_setOf_eq, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (hcompI x hx)
      · exact Or.inr (hcompJ x hx)
    · rintro (rfl | rfl)
      · obtain ⟨x, hx⟩ := hnI
        exact ⟨x, Or.inl hx, (hcompI x hx).symm⟩
      · obtain ⟨x, hx⟩ := hnJ
        exact ⟨x, Or.inr hx, (hcompJ x hx).symm⟩
  · obtain ⟨x, hx⟩ := hnI
    exact Set.disjoint_left.1 hd hx (h ▸ hx)

/-! ## The hyperbolic regions -/

/-- **(5) The hyperbolic part of each sign is `ι₁` of the torus's.** -/
theorem hypPart_eq (b : Bool) : (Surf hζ l).hypPart b =
    i₁ hζ l '' (Subtype.val ⁻¹' (hsTorusQuotient hζ).hypPart b) := by
  rw [SingularHSStructure.hypPart, singPiece_eq, union_empty]
  ext p
  constructor
  · intro hp
    rcases Causal.Gluing.exists_ι p with ⟨m, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨x, hx⟩ := Quot.exists_rep (m : Tor ζ)
      have hx' : orbitMk (Multiplicative ℤ) x = (m : Tor ζ) := hx
      refine ⟨m, ?_, rfl⟩
      show (m : Tor ζ) ∈ (hsTorusQuotient hζ).hypPart b
      rw [hsTorusQuotient_hypPart]
      exact ⟨x, (i₁_mem_regPiece_iff hζ l m hx' _).1 hp, hx'⟩
    · exfalso
      have h1 := minkQ_lt_zero_of_mem_hypPiece ((i₂_mem_regPiece_iff hζ l v _).1 hp)
      have h2 : (0 : ℝ) < Causal.Flat.minkQ (((v : HS 2) : HS 2) : Causal.Minkowski 2) :=
        (V_sub l v).1
      linarith
  · rintro ⟨m, hm, rfl⟩
    rw [mem_preimage, hsTorusQuotient_hypPart] at hm
    obtain ⟨x, hx, hxm⟩ := hm
    exact (i₁_mem_regPiece_iff hζ l m hxm _).2 hx

/-- It is connected. -/
theorem isConnected_hypPart (b : Bool) : IsConnected ((Surf hζ l).hypPart b) := by
  rw [hypPart_eq]
  refine isConnected_image hζ l _ (hypPart_subset_M₁ hζ b) ?_
  exact (hsTorusQuotient hζ).isConnected_of_mem_hypRegions
    (by rw [(hsTorusQuotient_hypRegions hζ b).1]; rfl)

/-- **One hyperbolic region of each sign**: the hyperbolic part itself, not empty. -/
theorem hypRegions_eq (b : Bool) : (Surf hζ l).hypRegions b = {(Surf hζ l).hypPart b} ∧
    ((Surf hζ l).hypPart b).Nonempty := by
  have hc := isConnected_hypPart hζ l b
  refine ⟨?_, hc.nonempty⟩
  ext U
  simp only [SingularHSStructure.hypRegions, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

/-- **Each hyperbolic region is an annulus**: `ι₁` of `ℍ²±(T) ≃ₜ Circle × ℝ`. -/
def hypAnnulus (b : Bool) : (Surf hζ l).hypPart b ≃ₜ Circle × ℝ :=
  (Homeomorph.setCongr (hypPart_eq hζ l b)).trans
    ((imageHomeo hζ l _ (hypPart_subset_M₁ hζ b)).trans (hsTorusHypAnnulus hζ b))

/-- **`D_J ≃ₜ AddCircle (2ζ) × ℝ`**, the form of the roadmap block (`Circle ≃ₜ AddCircle (2ζ)`:
`AddCircle.homeomorphCircle`). -/
def regionMinusAddCircle : regionMinus hζ l ≃ₜ AddCircle (2 * ζ) × ℝ :=
  (regionMinusAnnulus hζ l).trans
    ((AddCircle.homeomorphCircle (two_mul_ne_zero_of_pos hζ)).symm.prodCongr (Homeomorph.refl ℝ))

/-- **`ℍ²±(Surf) ≃ₜ AddCircle (2ζ) × ℝ`**, the form of the roadmap block. -/
def hypAddCircle (b : Bool) : (Surf hζ l).hypPart b ≃ₜ AddCircle (2 * ζ) × ℝ :=
  (hypAnnulus hζ l b).trans
    ((AddCircle.homeomorphCircle (two_mul_ne_zero_of_pos hζ)).symm.prodCongr (Homeomorph.refl ℝ))

/-! ## Assembly and instance -/

/-- **The regions of the surgered surface** (for every `ζ > 0` and every `λ`): its de Sitter part
is `D′ ∪ D_J` (`region ∪ regionMinus`), its de Sitter regions are exactly these two, distinct, with
`D′` connected and `D_J` an annulus; for each sign `b`, its one hyperbolic region is the image under
`ι₁` of the torus's `ℍ²±(T)`, an annulus. -/
theorem regions_spec :
    (Surf hζ l).dsPart = region hζ l ∪ regionMinus hζ l ∧
      (Surf hζ l).dsRegions = {region hζ l, regionMinus hζ l} ∧
      region hζ l ≠ regionMinus hζ l ∧
      IsConnected (region hζ l) ∧
      region hζ l = i₁ hζ l '' bandPart hζ ∪ i₂ hζ l '' {v | (v : HS 2) ∈ leaf baseU} ∧
      Nonempty (regionMinus hζ l ≃ₜ Circle × ℝ) ∧
      ∀ b : Bool,
        (Surf hζ l).hypRegions b =
            {i₁ hζ l '' (Subtype.val ⁻¹' (hsTorusQuotient hζ).hypPart b)} ∧
          Nonempty ((Surf hζ l).hypPart b ≃ₜ Circle × ℝ) := by
  refine ⟨dsPart_eq hζ l, (dsRegions_eq hζ l).1, (dsRegions_eq hζ l).2, isConnected_region hζ l,
    region_eq hζ l, ⟨regionMinusAnnulus hζ l⟩, fun b => ⟨?_, ⟨hypAnnulus hζ l b⟩⟩⟩
  rw [(hypRegions_eq hζ l b).1, hypPart_eq]

/-- **Instance** `ζ = 1`, `λ = −1`: the de Sitter regions of the surgered surface are `D′` and
`D_J`, each with an explicit point (the point of the cut leaf `ℓ` at height `0` under `ι₂`; the
point of the torus's loop `hsTorusLoopJ 1 0` under `ι₁`), and they differ. -/
theorem regions_one_instance :
    (Surf one_pos (-1)).dsRegions = {region one_pos (-1), regionMinus one_pos (-1)} ∧
      i₂ one_pos (-1) ⟨leafPt0 baseU, Or.inl (Or.inr (leafPt0_mem baseU))⟩ ∈
        region one_pos (-1) ∧
      i₁ one_pos (-1) ⟨hsTorusLoopJ 1 0, hsTorusWJ_subset_M₁ one_pos (hsTorusLoopJ_mem 0)⟩ ∈
        regionMinus one_pos (-1) ∧
      region one_pos (-1) ≠ regionMinus one_pos (-1) := by
  refine ⟨(dsRegions_eq one_pos (-1)).1, Or.inl ⟨_, rfl⟩, ?_, (dsRegions_eq one_pos (-1)).2⟩
  rw [regionMinus_eq]
  exact ⟨_, hsTorusLoopJ_mem 0, rfl⟩

end PosposRegions

end GX
