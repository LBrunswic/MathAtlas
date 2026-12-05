import GX.BBS.HSPosposComplete
import GX.BBS.HSPosposLeafReturn

/-!
# The two surgered surfaces are one: DEC-296's `PosposGlue.Space` is HS-isomorphic to the completed surface minus its two apices, by a map which is the identity on the torus minus the closed leaf; the first return of `HSPosposLeafReturn` read on the completed surface

Research target `T-bbs-pospos-iso` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N58 § 1),
the follow-up of AUDIT-1 finding 1 of T-bbs-pospos-complete: `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171) has two presentations of record, DEC-296's
pair gluing `GX.PosposGlue.Space` (the torus minus the closed leaf `M₁` glued to a strip `V ⊇ ℓ`)
and `GX.BBS.HSPosposComplete`'s completion `GX.PosposComplete.CutChart.Space` (`M₁` glued to a
neighbourhood `N` of the closed meridian of `𝔢(L)`). No label is marked: `bbsrem:pospos` claims the
surgered surface and its causality, not this identification. 0 `sorry`, standard axioms only.

> Cut along $L$, and glue back by a parabolic isometry fixing $x$ and $y$. (l.2167)

## Main declarations (namespace `GX.PosposIso`)

* **A uniform twist** (`GX.PosposIso.UniformTwist D P`): one chart `χ'` of the suspension
  structure of `𝔢(L)` and an open set `O ⊆ χ'.source` containing the open meridian, such that `χ'`
  maps `O ∩ meridian` onto the leaf `ℓ` and, on `O` off the meridian, the cut-open chart `χ` reads
  `χ = χ'` where `F (χ' z) < F₀` and `χ = P χ'` where `F (χ' z) > F₀`. **Instance**
  (`GX.PosposIso.nonempty_uniformTwist`): for the cut chart `GX.PosposComplete.posposCut` and `P` the
  element `A ∈ Γ_x` whose lift gives the lifted holonomy `δ² g`, the chart `twist` builds is
  uniform (it is built from `s₀` and `δ` only, N58 § 1): `χ' = Δ.cone (locChart h …)` over
  `]s₀ − δ, s₀ + δ[`, `O = χ'⁻¹(dS² ∩ {X > 0} ∩ {v₂ > 0})`.
* **Two general facts**: `IsIso` is local (`GX.PosposIso.isIso_of_eventuallyEq`), and a chart of
  the suspension structure is an HS-isomorphism onto its image (`GX.PosposIso.isIso_of_mem_suspAtlas`).
* **The map** `GX.PosposIso.isoMap D U = Causal.Gluing.desc ι₁ (stripMap D U)`: `ι₁` on `M₁`, and
  on the strip `V` the map `GX.PosposIso.stripMap`, `ι₁ ∘ j₁` off `ℓ` and `ι₂ ∘ χ'⁻¹` on `ℓ`
  (through the inverse of the apex chart). Near `ℓ` it is `ι₂ ∘ χ'⁻¹`
  (`GX.PosposIso.stripMap_eq_of_mem_good`: the twist is DEC-296's gluing rule).
* **`GX.PosposIso.isoMap_spec`** (any `CutChart` with a uniform twist): `isoMap` is an open embedding
  (`GX.PosposIso.map_nhds_isoMap` at every point, `GX.PosposIso.injective_isoMap`;
  `GX.PosposIso.range_isoMap`) onto the complement of `{x̄, ȳ}`, the identity on `M₁`
  (`isoMap ∘ ι₁ = ι₁`), and an **HS-isomorphism** `surgered → completed`
  (`GX.PosposIso.isIso_isoHom`, by locality: `ι₁ ∘ ι₁⁻¹` near `M₁`,
  `apexChart⁻¹ ∘ χ'⁻¹ ∘ ι₂⁻¹` near `ℓ`); every oriented leaf relation of the surgered surface is
  one of the completed surface.
* **`GX.PosposIso.pospos_complete_iso`** (`ζ > 0`, `λ ≠ 0`): with `pospos_complete`'s existential
  prefix (the link at `x` of `P_λ`, its type, the cut chart), the completed surface is a compact
  singular HS-surface with singular set `{x̄, ȳ}`, and there is an HS-isomorphism `Φ` from DEC-296's
  `PosposGlue.surgered` (for `P = PosposGlue.parab λ`) onto the completed surface minus `{x̄, ȳ}`,
  the identity on `M₁`, carrying the first return of `GX.PosposLeaf.leafReturn` to the completed
  surface.
* **Instances.** `GX.PosposIso.uniformTwist_five_instance` (the new hypothesis `UniformTwist`, met
  for `λ = 5`); `GX.PosposIso.five_iso_instance` (`ζ = 1`, `λ = 5`, `v = vFive`): the iso exists,
  `Φ (ι₂ (ℓV vFive)) ∉ {x̄, ȳ}`, and the return of `leafReturn_five_instance` holds on the completed
  surface between two distinct points.

## Hypothesis checklist

| roadmap (T-bbs-pospos-iso) / N58 § 1 | here |
|---|---|
| a uniform twist chart `χ'` along the open meridian | ✓ `UniformTwist`, built for `posposCut` (`nonempty_uniformTwist`) |
| `Φ = Causal.Gluing.desc` of `ι₁` on `M₁` and of `ι₁ ∘ j₁` / `ι₂ ∘ χ'⁻¹` on `V` | ✓ `isoMap`, `stripMap` |
| `Φ` continuous, injective, open, an HS-isomorphism, range `{x̄, ȳ}ᶜ`, `Φ ∘ ι₁ = ι₁` | ✓ `isoMap_spec` |
| `ζ > 0`, `λ ≠ 0`, the link data and cut chart of `pospos_complete` | ✓ `pospos_complete_iso` (the core `isoMap_spec` takes any `CutChart` over any `u₀` with `X u₀ > 0` and any `P` fixing `u₀` with a uniform twist: ⚠ weakened) |
| `leafReturn` transported, `P = parab λ` | ✓ in `pospos_complete_iso` |
| instance `ζ = 1`, `λ = 5`, `v = vFive`, `Φ (ι₂ (ℓV vFive)) ∉ {x̄, ȳ}` | ✓ `five_iso_instance` |
| the sign of the printed « negative way » | not decided (l.2168, the author's) |

## SCOPE (disclosed)

* **(a)** This proves the two presentations of the surgered surface of `bbsrem:pospos` isomorphic;
  it asserts nothing printed. The definitional choice of T-bbs-pospos-complete SCOPE (a) stands, now
  with the isomorphism to DEC-296's `Space` proved.
* **(b) Not here.** The foliations and causality of the completed surface beyond the transported
  return; which sign of `λ` is the printed « negative way » (l.2168).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsOpenMap.of_nhds_le`, `IsOpenEmbedding.of_continuous_injective_isOpenMap`,
`OpenPartialHomeomorph.map_nhds_eq`; builds on the strict `GX.BBS.HSPosposComplete` and
`GX.BBS.HSPosposLeafReturn` (and through them `GX.BBS.HSPosposGlue`, `GX.BBS.HSPosposLink`,
`GX.BBS.KStructureGlue`, `GX.BBS.HSApexDegree`, `GX.BBS.HSIsotropicOrient`); lean-causal's
`Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposIso

open PosposGlue PosposComplete PosposLink

/-! ## 1. Two general facts on HS-isomorphisms -/

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **`IsIso` is local**: an open partial homeomorphism which near every point of its source
coincides with an HS-isomorphism (whose source contains the point) is one (the HS form of
`GX.SingularKStructure.isIso_of_locally_eqOn`). -/
theorem isIso_of_eventuallyEq {A : SingularHSStructure M} {B : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N}
    (h : ∀ x ∈ φ.source, ∃ φ' : OpenPartialHomeomorph M N, A.IsIso B φ' ∧ x ∈ φ'.source ∧
      (φ : M → N) =ᶠ[𝓝 x] φ') : A.IsIso B φ := by
  refine ⟨fun x hx => ?_, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
  · obtain ⟨φ', hI, hx', heq⟩ := h x hx
    rw [heq.eq_of_nhds]
    exact hI.1 x hx'
  · obtain ⟨φ', hI, hx', heq⟩ := h x hx
    obtain ⟨g, hg⟩ := hI.2 x hx' hxs e he hxe e' he' (by rw [← heq.eq_of_nhds]; exact hxe')
    refine ⟨g, ?_⟩
    filter_upwards [hg, heq] with y hy hy'
    rw [hy']
    exact hy

/-- **A chart of the suspension structure is an HS-isomorphism** onto its image in `HS²`. -/
theorem isIso_of_mem_suspAtlas {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) {χ : OpenPartialHomeomorph (BiSusp L) (HS 2)} (hχ : χ ∈ Δ.suspAtlas) :
    Δ.suspStructure.IsIso (SingularHSStructure.ofHSSurface (HS 2)) χ := by
  refine ⟨fun x hx => ?_, fun x hx _ e he hxe e' he' _ => ?_⟩
  · have := Δ.suspStructure.toChart.notMem_sing_of_mem_chartSource hχ hx
    exact iff_of_false (fun h => h) this
  · rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2] at he'
    subst he'
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
      (Δ.suspStructure.compatible e he χ hχ) hxe hx
    exact ⟨g, hg⟩

end General

/-! ## 2. A uniform twist -/

section Uniform

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {u₀ : HS.piece 2 .bdPlus}

/-- **A uniform twist of a cut chart `D` by `P`**: one chart `χ'` of the suspension structure, and an
open `O ⊆ χ'.source` containing the open meridian, such that `χ'` maps `O ∩ meridian` onto the leaf
`ℓ`, and on `O` off the meridian the cut-open chart `χ` reads `χ'` where `F (χ' z) < F₀` and
`P χ'` where `F (χ' z) > F₀` (DEC-296's rule: the identity on `V₋`, `P` on `V₊`). -/
structure UniformTwist (D : CutChart C u₀) (P : Causal.Flat.lorentz 2) where
  /-- the chart across the meridian -/
  χ' : OpenPartialHomeomorph (BiSusp L) (HS 2)
  mem : χ' ∈ D.Δ.suspAtlas
  /-- the neighbourhood of the open meridian on which the twist is read -/
  O : Set (BiSusp L)
  isOpen_O : IsOpen O
  O_subset : O ⊆ χ'.source
  meridian_subset : ∀ z ∈ meridian D.m, z ∉ BiSusp.poles L → z ∈ O
  mapsTo : ∀ z ∈ O, z ∈ meridian D.m → χ' z ∈ leaf u₀
  surj : ∀ σ ∈ leaf u₀, ∃ z ∈ O, z ∈ meridian D.m ∧ χ' z = σ
  side : ∀ z ∈ O, z ∉ meridian D.m →
    (hsTorusF (χ' z) < hsTorusF (u₀ : HS 2) ∧ D.χ z = χ' z) ∨
      (hsTorusF (u₀ : HS 2) < hsTorusF (χ' z) ∧ D.χ z = P • χ' z)

end Uniform

/-! ## 3. The map `Φ : PosposGlue.Space → CutChart.Space` -/

section Map

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {u₀ : HS.piece 2 .bdPlus}
  (D : CutChart C u₀) {ζ : ℝ} (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
  {P : Causal.Flat.lorentz 2} (hP : P • (u₀ : HS 2) = u₀) (U : UniformTwist D P)

open Classical in
/-- **The map on the strip**: `ι₁ ∘ j₁` off the leaf, `ι₂ ∘ χ'⁻¹` on it (through the inverse of the
apex chart, which is `ι₂` on `N`). -/
def stripMap (τ : PosposGlue.V hζ hu₀ hP) : D.Space hζ hu₀ :=
  if hτ : (τ : HS 2) ∈ PosposGlue.W ζ u₀ P then
    Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) (PosposGlue.j₁ hζ hu₀ ⟨τ, hτ⟩)
  else (D.apexChart hζ hu₀).symm (U.χ'.symm τ)

theorem stripMap_compat (w : PosposGlue.W ζ u₀ P) :
    Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) (PosposGlue.j₁ hζ hu₀ w) =
      stripMap D hζ hu₀ hP U (PosposGlue.j₂ hζ hu₀ hP w) := by
  rw [stripMap, dif_pos w.2]

/-- The inverse of the apex chart is `ι₂` on `N`. -/
theorem apexChart_symm_apply (n : D.N hζ hu₀) :
    (D.apexChart hζ hu₀).symm n = Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) n := by
  have := (D.apexChart hζ hu₀).left_inv (D.mem_apexChart_source hζ hu₀ n)
  rwa [D.apexChart_apply hζ hu₀ n] at this

theorem mem_apexChart_target {z : BiSusp L} (hz : z ∈ D.N hζ hu₀) :
    z ∈ (D.apexChart hζ hu₀).target := by
  have := (D.apexChart hζ hu₀).map_source (D.mem_apexChart_source hζ hu₀ ⟨z, hz⟩)
  rwa [D.apexChart_apply hζ hu₀ ⟨z, hz⟩] at this

/-- **The good set**: the points of the target of `χ'` whose preimage lies in `O ∩ N`; an open
neighbourhood of the leaf on which `Φ` is `ι₂ ∘ χ'⁻¹`. -/
def good : Set (HS 2) := U.χ'.target ∩ U.χ'.symm ⁻¹' (U.O ∩ (D.N hζ hu₀ : Set (BiSusp L)))

theorem isOpen_good : IsOpen (good D hζ hu₀ U) :=
  U.χ'.isOpen_inter_preimage_symm (U.isOpen_O.inter (D.N hζ hu₀).isOpen)

theorem leaf_subset_good : leaf u₀ ⊆ good D hζ hu₀ U := by
  intro σ hσ
  obtain ⟨z, hzO, hzm, hzσ⟩ := U.surj σ hσ
  subst hzσ
  have hzs := U.O_subset hzO
  refine ⟨U.χ'.map_source hzs, ?_⟩
  show U.χ'.symm (U.χ' z) ∈ U.O ∩ (D.N hζ hu₀ : Set (BiSusp L))
  rw [U.χ'.left_inv hzs]
  exact ⟨hzO, D.meridian_subset_N hζ hu₀ hzm⟩

/-- **Near the leaf, `Φ` is `ι₂ ∘ χ'⁻¹`**: on the good set, the twist is DEC-296's gluing rule. -/
theorem stripMap_eq_of_mem_good (τ : PosposGlue.V hζ hu₀ hP) (hτ : (τ : HS 2) ∈ good D hζ hu₀ U) :
    stripMap D hζ hu₀ hP U τ = (D.apexChart hζ hu₀).symm (U.χ'.symm τ) := by
  by_cases hW : (τ : HS 2) ∈ PosposGlue.W ζ u₀ P
  · rw [stripMap, dif_pos hW]
    obtain ⟨hτt, hzO, hzN⟩ := hτ
    set z := U.χ'.symm τ with hz
    have hχz : U.χ' z = τ := U.χ'.right_inv hτt
    have hzm : z ∉ meridian D.m := fun hm => by
      have := U.mapsTo z hzO hm
      rw [hχz] at this
      exact Set.disjoint_left.1 (leaf_disjoint_W hu₀ ζ P) this hW
    have hzs : z ∈ D.χ.source := by rw [D.source_eq]; exact hzm
    have hzW : z ∈ D.W hζ hu₀ := ⟨hzN, hzs⟩
    have hq : PosposGlue.q ζ u₀ P τ = D.χ z := by
      rcases U.side z hzO hzm with ⟨hF, he⟩ | ⟨hF, he⟩
      · rw [he, hχz]
        refine q_of_notMem_VPlus fun hV => ?_
        have := hV.1.2.2.1
        rw [hχz] at hF
        linarith
      · rw [he, hχz]
        refine q_of_mem_VPlus ((hW.resolve_left fun hV => ?_))
        have := hV.2.2.2
        rw [hχz] at hF
        linarith
    have hj : PosposGlue.j₁ hζ hu₀ ⟨τ, hW⟩ = D.j₁ hζ hu₀ ⟨z, hzW⟩ := by
      apply Subtype.ext
      show orbitMk (Multiplicative ℤ) (PosposGlue.Q ζ u₀ P ⟨τ, hW⟩) =
        orbitMk (Multiplicative ℤ) (D.Q hζ hu₀ ⟨z, hzW⟩)
      congr 1
      exact HSTorus.ext hq
    rw [hj, Causal.Gluing.ι₁_j₁]
    exact (apexChart_symm_apply D hζ hu₀ ⟨z, hzN⟩).symm
  · rw [stripMap, dif_neg hW]

/-- **The map `Φ`**: `ι₁` on `M₁`, `stripMap` on `V`. -/
def isoMap : PosposGlue.Space hζ hu₀ hP → D.Space hζ hu₀ :=
  Causal.Gluing.desc (Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀)) (stripMap D hζ hu₀ hP U)
    (stripMap_compat D hζ hu₀ hP U)

theorem isoMap_ι₁ (m : M₁ hζ hu₀) :
    isoMap D hζ hu₀ hP U (Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) m) =
      Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) m := rfl

theorem isoMap_ι₂ (τ : PosposGlue.V hζ hu₀ hP) :
    isoMap D hζ hu₀ hP U (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) τ) =
      stripMap D hζ hu₀ hP U τ := rfl

theorem stripMap_of_mem_leaf (τ : PosposGlue.V hζ hu₀ hP) (hτ : (τ : HS 2) ∈ leaf u₀) :
    stripMap D hζ hu₀ hP U τ = (D.apexChart hζ hu₀).symm (U.χ'.symm τ) :=
  stripMap_eq_of_mem_good D hζ hu₀ hP U τ (leaf_subset_good D hζ hu₀ U hτ)

/-- **On the leaf, `Φ` is `ι₂ ∘ χ'⁻¹`**: a point `χ' z` of `ℓ` (`z` on the open meridian) goes to
`ι₂ z`. -/
theorem isoMap_ι₂_of_mem_leaf (τ : PosposGlue.V hζ hu₀ hP) {z : BiSusp L} (hzO : z ∈ U.O)
    (hzm : z ∈ meridian D.m) (hzτ : U.χ' z = τ) :
    isoMap D hζ hu₀ hP U (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) τ) =
      Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) ⟨z, D.meridian_subset_N hζ hu₀ hzm⟩ := by
  have hτ : (τ : HS 2) ∈ leaf u₀ := hzτ ▸ U.mapsTo z hzO hzm
  rw [isoMap_ι₂, stripMap_of_mem_leaf D hζ hu₀ hP U τ hτ, ← hzτ, U.χ'.left_inv (U.O_subset hzO)]
  exact apexChart_symm_apply D hζ hu₀ ⟨z, _⟩

/-- **Every point of DEC-296's surface is `ι₁ m` or `ι₂ τ` with `τ` on the leaf.** -/
theorem exists_normal (x : PosposGlue.Space hζ hu₀ hP) :
    (∃ m, Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) m = x) ∨
      ∃ τ : PosposGlue.V hζ hu₀ hP, (τ : HS 2) ∈ leaf u₀ ∧
        Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) τ = x := by
  rcases Causal.Gluing.exists_ι x with h | ⟨τ, rfl⟩
  · exact Or.inl h
  · by_cases hW : (τ : HS 2) ∈ PosposGlue.W ζ u₀ P
    · left
      exact ⟨PosposGlue.j₁ hζ hu₀ ⟨τ, hW⟩, Causal.Gluing.ι₁_j₁ _⟩
    · exact Or.inr ⟨τ, mem_leaf_of_mem_V_notMem_W τ.2 hW, rfl⟩

theorem isOpenEmbedding_ι₁S : IsOpenEmbedding
    (Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP)) :=
  SingularChartStructure.isOpenEmbedding_glue_ι₁ (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)

theorem isOpenEmbedding_ι₂S : IsOpenEmbedding
    (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP)) :=
  SingularChartStructure.isOpenEmbedding_glue_ι₂ (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)

theorem isOpenEmbedding_ι₁C : IsOpenEmbedding (Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀)) :=
  SingularChartStructure.isOpenEmbedding_glue_ι₁ (D.isIsoEmbedding_j₁ hζ hu₀)
    (D.isIsoEmbedding_j₂ hζ hu₀)

theorem isOpenEmbedding_ι₂C : IsOpenEmbedding (Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀)) :=
  SingularChartStructure.isOpenEmbedding_glue_ι₂ (D.isIsoEmbedding_j₁ hζ hu₀)
    (D.isIsoEmbedding_j₂ hζ hu₀)

/-- **`Φ` maps neighbourhoods onto neighbourhoods** at every point: `ι₁ ∘ ι₁⁻¹` near `M₁`,
`apexChart⁻¹ ∘ χ'⁻¹` near the leaf. -/
theorem map_nhds_isoMap (x : PosposGlue.Space hζ hu₀ hP) :
    map (isoMap D hζ hu₀ hP U) (𝓝 x) = 𝓝 (isoMap D hζ hu₀ hP U x) := by
  rcases exists_normal hζ hu₀ hP x with ⟨m, rfl⟩ | ⟨τ, hτ, rfl⟩
  · rw [← (isOpenEmbedding_ι₁S hζ hu₀ hP).map_nhds_eq m, map_map]
    exact (isOpenEmbedding_ι₁C D hζ hu₀).map_nhds_eq m
  · rw [← (isOpenEmbedding_ι₂S hζ hu₀ hP).map_nhds_eq τ, map_map]
    have heq : (isoMap D hζ hu₀ hP U ∘
        Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP)) =ᶠ[𝓝 τ]
        ((D.apexChart hζ hu₀).symm ∘ U.χ'.symm ∘ Subtype.val) := by
      filter_upwards [((isOpen_good D hζ hu₀ U).preimage continuous_subtype_val).mem_nhds
        (leaf_subset_good D hζ hu₀ U hτ)] with τ' h
      exact stripMap_eq_of_mem_good D hζ hu₀ hP U τ' h
    have hg := leaf_subset_good D hζ hu₀ U hτ
    have h1 : map Subtype.val (𝓝 τ) = 𝓝 (τ : HS 2) :=
      (PosposGlue.V hζ hu₀ hP).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq τ
    rw [map_congr heq, ← map_map, ← map_map, h1,
      U.χ'.symm.map_nhds_eq (by exact hg.1),
      (D.apexChart hζ hu₀).symm.map_nhds_eq (by exact mem_apexChart_target D hζ hu₀ hg.2.2),
      isoMap_ι₂, stripMap_of_mem_leaf D hζ hu₀ hP U τ hτ]

theorem north_mem_meridian [Nonempty L] : BiSusp.north L ∈ meridian D.m :=
  D.mk_zero_mem_meridian _

theorem south_mem_meridian [Nonempty L] : BiSusp.south L ∈ meridian D.m :=
  D.mk_pi_mem_meridian _

/-- A point of the meridian is not in `W` (the source of `χ` is the complement of the meridian). -/
theorem notMem_W_of_mem_meridian {z : BiSusp L} (hz : z ∈ meridian D.m) : z ∉ D.W hζ hu₀ :=
  fun h => by
    have := D.mem_source_of_mem_W hζ hu₀ h
    rw [D.source_eq] at this
    exact this hz

/-- `ι₁ m` is never `ι₂` of a meridian point. -/
theorem ι₁C_ne_ι₂C (m : M₁ hζ hu₀) {n : D.N hζ hu₀} (hn : (n : BiSusp L) ∈ meridian D.m) :
    Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) m ≠
      Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) n := fun h => by
  obtain ⟨w, -, hw⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff (D.isOpenEmbedding_j₁ hζ hu₀).injective
    (isOpenEmbedding_opensIncl (D.W_le_N hζ hu₀)).injective).1 h
  have : (n : BiSusp L) ∈ D.W hζ hu₀ := by rw [← hw]; exact w.2
  exact notMem_W_of_mem_meridian D hζ hu₀ hn this

/-- **`Φ` is injective.** -/
theorem injective_isoMap : Function.Injective (isoMap D hζ hu₀ hP U) := by
  have hi1 := (isOpenEmbedding_ι₁C D hζ hu₀).injective
  have hi2 := (isOpenEmbedding_ι₂C D hζ hu₀).injective
  intro x y hxy
  rcases exists_normal hζ hu₀ hP x with ⟨m, rfl⟩ | ⟨τ, hτ, rfl⟩ <;>
    rcases exists_normal hζ hu₀ hP y with ⟨m', rfl⟩ | ⟨τ', hτ', rfl⟩
  · rw [isoMap_ι₁, isoMap_ι₁] at hxy
    rw [hi1 hxy]
  · obtain ⟨z', hzO', hzm', hzτ'⟩ := U.surj τ' hτ'
    rw [isoMap_ι₁, isoMap_ι₂_of_mem_leaf D hζ hu₀ hP U τ' hzO' hzm' hzτ'] at hxy
    exact absurd hxy (ι₁C_ne_ι₂C D hζ hu₀ m hzm')
  · obtain ⟨z, hzO, hzm, hzτ⟩ := U.surj τ hτ
    rw [isoMap_ι₁, isoMap_ι₂_of_mem_leaf D hζ hu₀ hP U τ hzO hzm hzτ] at hxy
    exact absurd hxy.symm (ι₁C_ne_ι₂C D hζ hu₀ m' hzm)
  · obtain ⟨z, hzO, hzm, hzτ⟩ := U.surj τ hτ
    obtain ⟨z', hzO', hzm', hzτ'⟩ := U.surj τ' hτ'
    rw [isoMap_ι₂_of_mem_leaf D hζ hu₀ hP U τ hzO hzm hzτ,
      isoMap_ι₂_of_mem_leaf D hζ hu₀ hP U τ' hzO' hzm' hzτ'] at hxy
    have hz : z = z' := congrArg Subtype.val (hi2 hxy)
    congr 1
    apply Subtype.ext
    rw [← hzτ, ← hzτ', hz]

/-- **`Φ` is an open embedding.** -/
theorem isOpenEmbedding_isoMap : IsOpenEmbedding (isoMap D hζ hu₀ hP U) :=
  .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun x => (map_nhds_isoMap D hζ hu₀ hP U x).le)
    (injective_isoMap D hζ hu₀ hP U)
    (IsOpenMap.of_nhds_le fun x => (map_nhds_isoMap D hζ hu₀ hP U x).ge)

/-- **The range of `Φ` is the completed surface minus its two apices.** -/
theorem range_isoMap : range (isoMap D hζ hu₀ hP U) = {D.xBar hζ hu₀, D.yBar hζ hu₀}ᶜ := by
  haveI := C.nonempty
  have hpole : ∀ z ∈ U.O, z ∉ BiSusp.poles L := fun z hz =>
    D.Δ.suspStructure.toChart.notMem_sing_of_mem_chartSource U.mem (U.O_subset hz)
  have hn : BiSusp.north L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inl rfl
  have hs : BiSusp.south L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inr rfl
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rcases exists_normal hζ hu₀ hP x with ⟨m, rfl⟩ | ⟨τ, hτ, rfl⟩
    · rw [isoMap_ι₁]
      rintro (h | h)
      · exact ι₁C_ne_ι₂C D hζ hu₀ m (north_mem_meridian D) h
      · exact ι₁C_ne_ι₂C D hζ hu₀ m (south_mem_meridian D) h
    · obtain ⟨z, hzO, hzm, hzτ⟩ := U.surj τ hτ
      rw [isoMap_ι₂_of_mem_leaf D hζ hu₀ hP U τ hzO hzm hzτ]
      rintro (h | h)
      · have : z = BiSusp.north L :=
          congrArg Subtype.val ((isOpenEmbedding_ι₂C D hζ hu₀).injective h)
        exact hpole z hzO (by rw [this]; exact hn)
      · have : z = BiSusp.south L :=
          congrArg Subtype.val ((isOpenEmbedding_ι₂C D hζ hu₀).injective h)
        exact hpole z hzO (by rw [this]; exact hs)
  · intro hy
    rcases Causal.Gluing.exists_ι y with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨_, isoMap_ι₁ D hζ hu₀ hP U m⟩
    · by_cases hns : (n : BiSusp L) ∈ D.χ.source
      · have hnW : (n : BiSusp L) ∈ D.W hζ hu₀ := ⟨n.2, hns⟩
        refine ⟨Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP)
          (D.j₁ hζ hu₀ ⟨n, hnW⟩), ?_⟩
        rw [isoMap_ι₁, Causal.Gluing.ι₁_j₁]
        rfl
      · have hnm : (n : BiSusp L) ∈ meridian D.m := by
          rw [D.source_eq] at hns; exact not_not.1 hns
        have hnp : (n : BiSusp L) ∉ BiSusp.poles L := by
          rw [BiSusp.poles_eq]
          rintro (h | h)
          · exact hy (Or.inl (congrArg _ (Subtype.ext h)))
          · exact hy (Or.inr (congrArg _ (Subtype.ext h)))
        have hnO := U.meridian_subset n hnm hnp
        have hσ := U.mapsTo n hnO hnm
        refine ⟨Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP)
          ⟨U.χ' n, Or.inl (Or.inr hσ)⟩, ?_⟩
        rw [isoMap_ι₂_of_mem_leaf D hζ hu₀ hP U _ hnO hnm rfl]

/-- `Φ` as an open partial homeomorphism with source everything. -/
def isoHom : OpenPartialHomeomorph (PosposGlue.Space hζ hu₀ hP) (D.Space hζ hu₀) :=
  haveI : Nonempty (PosposGlue.Space hζ hu₀ hP) :=
    ⟨Causal.Gluing.ι₂ _ _ ⟨_, Or.inl (Or.inl (boost_leafPt0_mem_VMinus hζ hu₀))⟩⟩
  (isOpenEmbedding_isoMap D hζ hu₀ hP U).toOpenPartialHomeomorph _

/-- **`Φ` is an HS-isomorphism** `surgered → completed`. -/
theorem isIso_isoHom :
    (PosposGlue.surgered hζ hu₀ hP).IsIso (D.completed hζ hu₀) (isoHom D hζ hu₀ hP U) := by
  haveI := PosposLeaf.nonempty_V hζ hu₀ hP
  refine isIso_of_eventuallyEq fun x _ => ?_
  rcases exists_normal hζ hu₀ hP x with ⟨m, rfl⟩ | ⟨τ, hτ, rfl⟩
  · -- near `M₁`: `ι₁ ∘ ι₁⁻¹`
    haveI : Nonempty (M₁ hζ hu₀) := ⟨m⟩
    set e₁ := PosposLeaf.ι₁Hom hζ hu₀ hP with he₁
    set e₂ := (isOpenEmbedding_ι₁C D hζ hu₀).toOpenPartialHomeomorph _ with he₂
    have h₂ : ((hsTorusQuotient hζ).restrictTo (M₁ hζ hu₀)).IsIso (D.completed hζ hu₀) e₂ :=
      SingularChartStructure.isIso_glue_ι₁ (D.isIsoEmbedding_j₁ hζ hu₀)
        (D.isIsoEmbedding_j₂ hζ hu₀)
    refine ⟨e₁.symm.trans e₂, (PosposLeaf.isIso_ι₁Hom hζ hu₀ hP).symm.trans h₂, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, he₁,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, he₂,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact mem_range_self m
    · rw [← (isOpenEmbedding_ι₁S hζ hu₀ hP).map_nhds_eq m]
      refine eventually_map.2 (Eventually.of_forall fun m' => ?_)
      have hl : e₁.symm (Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) m') =
          m' := by
        have := e₁.left_inv (x := m') (by
          rw [he₁, IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
        rwa [he₁, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hl, he₂,
        IsOpenEmbedding.toOpenPartialHomeomorph_apply, isoHom,
        IsOpenEmbedding.toOpenPartialHomeomorph_apply, isoMap_ι₁]
  · -- near the leaf: `apexChart⁻¹ ∘ χ'⁻¹ ∘ ι₂⁻¹`
    set e₁ := PosposLeaf.ι₂Hom hζ hu₀ hP with he₁
    set e₂ := (PosposGlue.V hζ hu₀ hP).openPartialHomeomorphSubtypeCoe ⟨τ⟩ with he₂
    have hI : (PosposGlue.surgered hζ hu₀ hP).IsIso (D.completed hζ hu₀)
        (((e₁.symm.trans e₂).trans U.χ'.symm).trans (D.apexChart hζ hu₀).symm) :=
      (((PosposLeaf.isIso_ι₂Hom hζ hu₀ hP).symm.trans
        ((SingularHSStructure.ofHSSurface (HS 2)).isIso_restrictTo _ ⟨τ⟩)).trans
        (isIso_of_mem_suspAtlas D.Δ U.mem).symm).trans (D.isIso_apexChart hζ hu₀).symm
    have hl : ∀ τ' : PosposGlue.V hζ hu₀ hP,
        e₁.symm (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) τ') = τ' := by
      intro τ'
      have := e₁.left_inv (x := τ') (by
        rw [he₁, IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
      rwa [he₁, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
    have hval : ∀ τ' : PosposGlue.V hζ hu₀ hP,
        (((e₁.symm.trans e₂).trans U.χ'.symm).trans (D.apexChart hζ hu₀).symm)
          (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) τ') =
          (D.apexChart hζ hu₀).symm (U.χ'.symm τ') := by
      intro τ'
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hl, he₂,
        Opens.openPartialHomeomorphSubtypeCoe_coe]
    have hg := leaf_subset_good D hζ hu₀ U hτ
    refine ⟨_, hI, ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply, hl, he₂,
        Opens.openPartialHomeomorphSubtypeCoe_coe, OpenPartialHomeomorph.symm_source,
        Opens.openPartialHomeomorphSubtypeCoe_source, mem_univ, and_true]
      refine ⟨⟨?_, hg.1⟩, mem_apexChart_target D hζ hu₀ hg.2.2⟩
      rw [he₁, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact mem_range_self τ
    · rw [← (isOpenEmbedding_ι₂S hζ hu₀ hP).map_nhds_eq τ]
      refine eventually_map.2 ?_
      filter_upwards [((isOpen_good D hζ hu₀ U).preimage continuous_subtype_val).mem_nhds hg]
        with τ' h
      rw [hval, isoHom, IsOpenEmbedding.toOpenPartialHomeomorph_apply, isoMap_ι₂,
        stripMap_eq_of_mem_good D hζ hu₀ hP U τ' h]

include U in
/-- **The isomorphism, all of it**: for a cut chart `D` with a uniform twist by `P`, an
HS-isomorphism from DEC-296's surgered surface onto the completed surface minus `{x̄, ȳ}`, the
identity on `M₁`, carrying every oriented leaf relation to one of the completed surface. -/
theorem isoMap_spec :
    ∃ Φ : OpenPartialHomeomorph (PosposGlue.Space hζ hu₀ hP) (D.Space hζ hu₀),
      Φ.source = univ ∧ Φ.target = {D.xBar hζ hu₀, D.yBar hζ hu₀}ᶜ ∧
      (PosposGlue.surgered hζ hu₀ hP).IsIso (D.completed hζ hu₀) Φ ∧
      (∀ m : M₁ hζ hu₀,
        Φ (Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hu₀) (PosposGlue.j₂ hζ hu₀ hP) m) =
          Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) m) ∧
      ∀ x y, (PosposGlue.surgered hζ hu₀ hP).IsoFutLeafRel 1 x y →
        (D.completed hζ hu₀).IsoFutLeafRel 1 (Φ x) (Φ y) := by
  haveI : Nonempty (PosposGlue.Space hζ hu₀ hP) :=
    ⟨Causal.Gluing.ι₂ _ _ ⟨_, Or.inl (Or.inl (boost_leafPt0_mem_VMinus hζ hu₀))⟩⟩
  have hs : (isoHom D hζ hu₀ hP U).source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  refine ⟨isoHom D hζ hu₀ hP U, hs, ?_, isIso_isoHom D hζ hu₀ hP U, fun m => ?_,
    fun x y h => (isIso_isoHom D hζ hu₀ hP U).isoFutLeafRel_map (one_pow 2) hs h⟩
  · rw [isoHom, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact range_isoMap D hζ hu₀ hP U
  · rw [isoHom, IsOpenEmbedding.toOpenPartialHomeomorph_apply, isoMap_ι₁]

end Map

/-! ## 4. The twist of the pospos cut chart is uniform -/

section PosposTwist

variable {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
  {θ : TpHS xPt ≃ₗ[ℝ] ℂ} {A : GammaP xPt} {g : GTilde} {E : ℝ → L} {Dv : ℝ → ℝ}

/-- `minkQ` vanishes at `u₀ = [(1, 1, 0)]`. -/
theorem minkQ_baseU : Causal.Flat.minkQ ((baseU : HS 2) : 𝕄) = 0 := by
  rw [minkQ_two, coe_baseU]
  simp [mink3_snd_one]

/-- **The twist of `posposCut` is uniform** (N58 § 1): the chart `twist` builds,
`χ' = Δ.cone (locChart h …)` over `]s₀ − δ, s₀ + δ[`, is built from `s₀` and `δ` only, so one
chart has the whole open meridian in its source, maps it onto `ℓ`, and on
`O = χ'⁻¹(dS² ∩ {X > 0} ∩ {v₂ > 0})` reads the cut-open chart as `χ'` on `F < F₀` and `A χ'` on
`F > F₀`. -/
theorem nonempty_uniformTwist (hθ : IsOrientedTangent xPt θ)
    (hg : ∀ t, linkCover xPt θ (g t) = A • linkCover xPt θ t)
    (h : (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g))
    {s₀ : ℝ} (hσ₀ : linkCover xPt θ (Dv s₀) = cutDir baseU)
    (hs₀ : (GTilde.delta ^ (2 : ℤ) * g) (Dv s₀) = Dv s₀ + 2)
    (Δ : (GammaLinkCircle.mk xPt cs hcs hL).DevData) :
    Nonempty (UniformTwist (posposCut h hσ₀ hs₀ Δ) (A : Causal.Flat.lorentz 2)) := by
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
  set S : Set (HS 2) := HS.piece 2 .deSitter ∩ {σ : HS 2 | 0 < hsTorusX σ} ∩
      {σ : HS 2 | 0 < (σ : 𝕄).2 1} with hS_def
  have hS : IsOpen S :=
    (HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX)).inter
      (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_subtype_val)))
  -- the open meridian: in the source, onto the leaf, into `S`
  have key : ∀ t₀ : Icc (0 : ℝ) Real.pi, 0 < (t₀ : ℝ) → (t₀ : ℝ) < Real.pi →
      BiSusp.mk (E s₀) t₀ ∈ χ'.source ∧ χ' (BiSusp.mk (E s₀) t₀) ∈ leaf baseU ∧
        χ' (BiSusp.mk (E s₀) t₀) ∈ S := by
    intro t₀ ht0 htπ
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
    obtain ⟨hd, hX, -⟩ := (mem_leaf_iff hsTorusX_baseU).1 hz0ℓ
    exact ⟨hz0, hz0ℓ, ⟨hd, hX⟩, snd_one_pos_of_cutDir Δ hc' hσ0 hc'σ0 ht0 htπ⟩
  -- a meridian point off the poles is `[E s₀, t]` with `0 < t < π`
  have hmer : ∀ z ∈ meridian (E s₀), z ∉ BiSusp.poles L →
      ∃ t₀ : Icc (0 : ℝ) Real.pi, 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < Real.pi ∧ z = BiSusp.mk (E s₀) t₀ := by
    rintro z ⟨t₀, rfl⟩ hp
    refine ⟨t₀, lt_of_le_of_ne t₀.2.1 fun h0 => hp (Or.inl h0.symm),
      lt_of_le_of_ne t₀.2.2 fun hπ => hp (Or.inr hπ), rfl⟩
  have hreg : ∀ z ∈ χ'.source, z ∉ BiSusp.poles L := fun z hz =>
    Δ.suspStructure.toChart.notMem_sing_of_mem_chartSource (Δ.cone_mem_suspAtlas hc') hz
  set O : Set (BiSusp L) := χ'.source ∩ χ' ⁻¹' S with hO_def
  refine ⟨{ χ' := χ'
            mem := Δ.cone_mem_suspAtlas hc'
            O := O
            isOpen_O := χ'.isOpen_inter_preimage hS
            O_subset := inter_subset_left
            meridian_subset := ?_
            mapsTo := ?_
            surj := ?_
            side := ?_ }⟩
  · intro z hz hp
    obtain ⟨t₀, ht0, htπ, rfl⟩ := hmer z hz hp
    obtain ⟨h1, -, h3⟩ := key t₀ ht0 htπ
    exact ⟨h1, h3⟩
  · intro z hz hm
    obtain ⟨t₀, ht0, htπ, rfl⟩ := hmer z hm (hreg z hz.1)
    exact (key t₀ ht0 htπ).2.1
  · intro σ hσ
    have hcl : σ ∈ closure (leaf baseU) := subset_closure hσ
    rw [← suspSeg_cutDir baseU, ← hc'σ0,
      ← range_suspMap_mk (Δ.isConeLift_canLift hc') hσ0] at hcl
    obtain ⟨t₀, rfl⟩ := hcl
    have hd := ((mem_leaf_iff hsTorusX_baseU).1 hσ).1
    have hq : 0 < Causal.Flat.minkQ
        ((suspMap xPt (Δ.canLift c') (BiSusp.mk (E s₀) t₀) : HS 2) : 𝕄) := hd
    have ht0 : 0 < (t₀ : ℝ) := by
      refine lt_of_le_of_ne t₀.2.1 fun h0 => ?_
      have e : suspMap xPt (Δ.canLift c') (BiSusp.mk (E s₀) t₀) = xPt := by
        show arcPt xPt _ t₀ = xPt
        rw [← h0]; exact arcPt_zero _ _
      rw [e, minkQ_neg_u baseU] at hq
      exact lt_irrefl _ hq
    have htπ : (t₀ : ℝ) < Real.pi := by
      refine lt_of_le_of_ne t₀.2.2 fun hπ => ?_
      have e : suspMap xPt (Δ.canLift c') (BiSusp.mk (E s₀) t₀) = baseU := by
        show arcPt xPt _ t₀ = baseU
        rw [hπ, arcPt_pi, xPt, neg_neg]
      rw [e, minkQ_baseU] at hq
      exact lt_irrefl _ hq
    obtain ⟨h1, -, h3⟩ := key t₀ ht0 htπ
    exact ⟨_, ⟨h1, h3⟩, ⟨t₀, rfl⟩, rfl⟩
  · have hm0 := tpMk_leafNormal_ne baseU
    have hdm : dirOf xPt (leafNormal 1 ((baseU : HS 2) : 𝕄)) = linkCover xPt θ (Dv s₀) := by
      rw [hσ₀]; rfl
    rintro z ⟨hzs, hzS⟩ hzm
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
        ((χ' (BiSusp.mk' (E s, τ)) : HS 2) : 𝕄).1 = K * Real.sin (Real.pi * (Dv s - Dv s₀)) :=
      hvol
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

end PosposTwist

/-! ## 5. The pospos surgery: the two surfaces are one, and the first return on the completion -/

section Pospos

/-- **The pospos surgery of `bbsrem:pospos`, its two presentations identified** (N58 § 1): for
`ζ > 0`, `λ ≠ 0`, with `pospos_complete`'s link `L = ℝ/⟨δ² g⟩` at `x = −u₀` of `P_λ` and its cut
chart `D`, the completed surface is a compact singular HS-surface with singular set `{x̄, ȳ}`, and
there is an HS-isomorphism `Φ` from DEC-296's surgered surface (`P = PosposGlue.parab λ`) onto the
completed surface minus `{x̄, ȳ}`, the identity on `M₁` (the torus minus the closed leaf), which
carries the first return of `GX.PosposLeaf.leafReturn` to the completed surface: for `v ≠ u₀`
with `P_λ v` off the exit arc, the future `1`-leaf of the completed surface from `Φ (ℓpt v)` reaches
`Φ (ℓpt (B_ζ⁻¹ P_λ v))`. -/
theorem pospos_complete_iso {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (θ : TpHS xPt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (Dv : ℝ → ℝ) (g : GTilde), IsOrientedTangent xPt θ ∧
      (∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false true 2) ↔ l < 0) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ↔ 0 < l) ∧
      ∃ D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU,
        CompactSpace (D.Space hζ hsTorusX_baseU) ∧
        IsSingularHSSurface (D.Space hζ hsTorusX_baseU) (D.completed hζ hsTorusX_baseU) ∧
        (D.completed hζ hsTorusX_baseU).sing =
          {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
        ∃ Φ : OpenPartialHomeomorph (PosposGlue.Space hζ hsTorusX_baseU (parab_smul_baseU l))
            (D.Space hζ hsTorusX_baseU),
          Φ.source = univ ∧ Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ ∧
          (PosposGlue.surgered hζ hsTorusX_baseU (parab_smul_baseU l)).IsIso
            (D.completed hζ hsTorusX_baseU) Φ ∧
          (∀ m : M₁ hζ hsTorusX_baseU,
            Φ (Causal.Gluing.ι₁ (PosposGlue.j₁ hζ hsTorusX_baseU)
              (PosposGlue.j₂ hζ hsTorusX_baseU (parab_smul_baseU l)) m) =
              Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU) m) ∧
          ∀ (v : HS.piece 2 .bdPlus) (hv : v ≠ baseU)
            (hexit : ((PosposGlue.parab l • v : HS.piece 2 .bdPlus) : HS 2) ∉
              PosposLeaf.exitArc ζ baseU),
            (D.completed hζ hsTorusX_baseU).IsoFutLeafRel 1
              (Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hsTorusX_baseU)
                (PosposGlue.j₂ hζ hsTorusX_baseU (parab_smul_baseU l))
                (PosposLeaf.ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)))
              (Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ hζ hsTorusX_baseU)
                (PosposGlue.j₂ hζ hsTorusX_baseU (parab_smul_baseU l))
                (PosposLeaf.ℓV hζ hsTorusX_baseU (parab_smul_baseU l)
                  ((HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v)
                  (PosposLeaf.returnLabel_ne hζ.le hsTorusX_baseU hexit)))) := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h⟩ := exists_pospos_link l
  obtain ⟨h1, h2, -, -, -⟩ := pospos_link hl0 hθ hg hfix h
  obtain ⟨s₀, hσ₀, hs₀⟩ := exists_cut (C := GammaLinkCircle.mk xPt cs hcs hL) (minkQ_neg_u baseU)
    hg hfix h (cutDir_mem_tangentDirs baseU)
  obtain ⟨Δ⟩ := (GammaLinkCircle.mk xPt cs hcs hL).nonempty_devData
  set D := posposCut h hσ₀ hs₀ Δ with hD
  have hdeg : ¬ (GammaLinkCircle.mk xPt cs hcs hL).linkType.IsHighDegree := by
    rcases lt_or_gt_of_ne hl0 with hl | hl
    · exact lowDegree_of_lightlike_two (h1.2 hl)
    · exact lowDegree_of_lightlike_two (h2.2 hl)
  obtain ⟨hc, -, hs, hsing, -⟩ := D.completed_spec hζ hsTorusX_baseU hdeg
  obtain ⟨U⟩ := nonempty_uniformTwist hθ hg h hσ₀ hs₀ Δ
  obtain ⟨Φ, hsrc, htgt, hiso, hι₁, hrel⟩ :=
    isoMap_spec D hζ hsTorusX_baseU (parab_smul_baseU l) U
  exact ⟨L, inferInstance, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, h1, h2, D, hc, hs, hsing,
    Φ, hsrc, htgt, hiso, hι₁, fun v hv hexit =>
      hrel _ _ (PosposLeaf.leafReturn hζ hsTorusX_baseU (parab_smul_baseU l) hv hexit)⟩

/-- **Instance of the new hypothesis** (`UniformTwist`): for `λ = 5`, the cut chart of
`pospos_complete`'s link carries a uniform twist by `PosposGlue.parab 5`. -/
theorem uniformTwist_five_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU),
      C.pt = xPt ∧ Nonempty (UniformTwist D (PosposGlue.parab 5)) := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h⟩ := exists_pospos_link 5
  obtain ⟨s₀, hσ₀, hs₀⟩ := exists_cut (C := GammaLinkCircle.mk xPt cs hcs hL) (minkQ_neg_u baseU)
    hg hfix h (cutDir_mem_tangentDirs baseU)
  obtain ⟨Δ⟩ := (GammaLinkCircle.mk xPt cs hcs hL).nonempty_devData
  exact ⟨L, inferInstance, _, posposCut h hσ₀ hs₀ Δ, rfl,
    nonempty_uniformTwist hθ hg h hσ₀ hs₀ Δ⟩

/-- **Instance** (`ζ = 1`, `λ = 5`, `v = vFive = [10 : 1]`): the completed surface (link of type
`.lightlike false false 2` at `x̄`, singular set `{x̄, ȳ}`) is HS-isomorphic off `{x̄, ȳ}` to DEC-296's
surgered surface for the parabolic `PosposGlue.parab 5`; the image `Φ (ι₂ (ℓV vFive))` of the
point of the cut leaf with `ι₋₁ = vFive` is not an apex; and the first return of
`leafReturn_five_instance` holds on the completed surface, between two distinct points. -/
theorem five_iso_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (PosposGlue.Space one_pos hsTorusX_baseU (parab_smul_baseU 5))
        (D.Space one_pos hsTorusX_baseU)),
      C.pt = xPt ∧ C.HasType (.lightlike false false 2) ∧
      (D.completed one_pos hsTorusX_baseU).sing =
        {D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU} ∧
      Φ.source = univ ∧ Φ.target = {D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU}ᶜ ∧
      (PosposGlue.surgered one_pos hsTorusX_baseU (parab_smul_baseU 5)).IsIso
        (D.completed one_pos hsTorusX_baseU) Φ ∧
      Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ one_pos hsTorusX_baseU)
          (PosposGlue.j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          (PosposLeaf.ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) PosposLeaf.vFive
            PosposLeaf.vFive_ne)) ∉
        ({D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU} :
          Set (D.Space one_pos hsTorusX_baseU)) ∧
      (D.completed one_pos hsTorusX_baseU).IsoFutLeafRel 1
        (Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ one_pos hsTorusX_baseU)
          (PosposGlue.j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          (PosposLeaf.ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) PosposLeaf.vFive
            PosposLeaf.vFive_ne)))
        (Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ one_pos hsTorusX_baseU)
          (PosposGlue.j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          (PosposLeaf.ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5)
            ((HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 5 • PosposLeaf.vFive)
            (PosposLeaf.returnLabel_ne zero_le_one hsTorusX_baseU PosposLeaf.vFive_exit)))) ∧
      Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ one_pos hsTorusX_baseU)
          (PosposGlue.j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          (PosposLeaf.ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) PosposLeaf.vFive
            PosposLeaf.vFive_ne)) ≠
        Φ (Causal.Gluing.ι₂ (PosposGlue.j₁ one_pos hsTorusX_baseU)
          (PosposGlue.j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          (PosposLeaf.ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5)
            ((HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 5 • PosposLeaf.vFive)
            (PosposLeaf.returnLabel_ne zero_le_one hsTorusX_baseU PosposLeaf.vFive_exit))) := by
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, -, h2, D, -, -, hsing, Φ, hsrc, htgt, hiso,
    -, hret⟩ := pospos_complete_iso one_pos (by norm_num : (5 : ℝ) ≠ 0)
  obtain ⟨-, hne⟩ := PosposLeaf.leafReturn_five_instance
  refine ⟨L, inferInstance, _, D, Φ, rfl, h2.2 (by norm_num), hsing, hsrc, htgt, hiso, ?_,
    hret _ PosposLeaf.vFive_ne PosposLeaf.vFive_exit, fun h => hne (Φ.injOn
      (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) h)⟩
  have := Φ.map_source (x := Causal.Gluing.ι₂ (PosposGlue.j₁ one_pos hsTorusX_baseU)
    (PosposGlue.j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
    (PosposLeaf.ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) PosposLeaf.vFive
      PosposLeaf.vFive_ne)) (by rw [hsrc]; trivial)
  rw [htgt] at this
  exact this

end Pospos

end PosposIso

end GX
