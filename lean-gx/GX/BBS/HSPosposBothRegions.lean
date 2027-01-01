import GX.BBS.HSPosposBoth
import GX.BBS.HSPosposRegions

/-!
# The regions of the doubly surgered HS-surface: `D′_I` and `D′_J`, one hyperbolic annulus of each sign, and their common photons

Research target `T-bbs-pospos-both-regions` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N60
§ 2, N61 § 3), for the surface of record of DEC-297, `GX.PosposBoth.S₂ hζ λ`, at every `ζ > 0` and
every `λ`. **No label is marked**: this file identifies the regions of that surface; it proves no
printed sentence of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171), whose
claims on the leaves of `𝓕₂`, on causality and on the necessity of positivity are not here.
0 `sorry`, standard axioms only.

> Indeed, consider a regular HS-surface made of one annular past hyperbolic region connected to one
> annular future hyperbolic region by two de Sitter regions isometric to the region
> $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}.
> (l.2162–2164)

## Main declarations (namespace `GX.PosposBothRegions`)

* **Generalities**: an embedding of structures preserves and reflects each `regPiece P`
  (`mem_regPiece_iff_of_embedding`); a surface whose de Sitter part is the disjoint union of two
  connected open sets has exactly these two de Sitter regions (`dsRegions_of_dsPart_eq`).
* **Reading `S₂`**: `ι₁ q` and `ι₂ q` are read in the piece of `q` (`ι₁_mem_regPiece_iff`,
  `ι₂_mem_regPiece_iff`).
* **(1) The de Sitter regions**: `(S₂).dsPart = D′_I ∪ D′_J` (`dsPart_eq`);
  `(S₂).dsRegions = {D′_I, D′_J}` and `D′_I ≠ D′_J` (`dsRegions_eq`); each connected
  (`isConnected_DI`, `isConnected_DJ`); `ι₁` and `ι₂ = T ∘ ι₁` are HS-isomorphisms of the
  surgered region `D′` of DEC-296 (`(Surf hζ λ).restrictTo (regionOpens hζ λ)`) onto the
  restrictions of `S₂` to `D′_I` and to `D′_J` (`isIso_DIHomeo`, `isIso_DJHomeo`, with
  `coe_DIHomeo`, `coe_DJHomeo`).
* **(2) The hyperbolic regions**: `ℍ²±(T)` lies in `M₀` (`hypPart_subset_M₀`);
  `(S₂).hypPart b = H_b = ι₁ (k (ℍ²±(T)))` (`hypPart_eq`, `Hb`); `(S₂).hypRegions b = {H_b}`,
  `H_b` not empty (`hypRegions_eq`); `T H_b = H_b` (`Tsym_image_Hb`); `H_b ≃ₜ Circle × ℝ`
  (`HbAnnulus`).
* **(3) The common photons**: `q₊`, `q₋` (`qPhoton hζ λ true`, `qPhoton hζ λ false`), the classes
  of `B_{ζ/2} u₀ = (1, 1/cosh (ζ/2), tanh (ζ/2))` and of its opposite (`photonPt`,
  `coe_photonPt_true`, `coe_photonPt_false`), are read in `∂ℍ²₊`, `∂ℍ²₋` (`qPhoton_mem_regPiece`)
  and lie in `closure D′_I` (`qPhoton_mem_closure_DI`) and in the closure of the hyperbolic part of
  their sign (`qPhoton_mem_closure_hypPart`); `T q₊`, `T q₋` are the same for `D′_J`
  (`Tsym_qPhoton_mem_closure_DJ`, `Tsym_qPhoton_mem_closure_hypPart`), and `T q± ≠ q±`
  (`Tsym_qPhoton_ne`); existential form `commonPhotons_spec`. A point read in `∂ℍ²±` lies in the
  photon part (`mem_photonPart`).
* **Assembly** `bothRegions_spec`; **instance** `bothRegions_one_instance` (`ζ = 1`, `λ = −1`):
  the de Sitter regions, the hyperbolic region of each sign, a point of each of the four
  (`pI`, `T pI`, `pH true`, `pH false`), the photons `±(1, 1/cosh (1/2), tanh (1/2))` and the
  four memberships of (3).

## Hypothesis checklist

| roadmap (T-bbs-pospos-both-regions) | here |
|---|---|
| `S₂ hζ λ`, every `ζ > 0`, every `λ` | ✓ carried; no hypothesis on `λ` |
| (1) `dsPart = DI ∪ DJ`, `dsRegions = {DI, DJ}`, `DI ≠ DJ`, each connected | ✓ `dsPart_eq`, `dsRegions_eq`, `isConnected_DI`, `isConnected_DJ` |
| (1) HS-isomorphisms of `(Surf).restrictTo (regionOpens)` onto the restrictions of `S₂` | ✓ `isIso_DIHomeo` (by `ι₁`), `isIso_DJHomeo` (by `ι₂ = Tsym ∘ ι₁`), both with source and target `univ` |
| (2) `hypPart b = H_b`, `hypRegions b = {H_b}`, `Tsym '' H_b = H_b`, `H_b ≃ₜ Circle × ℝ` | ✓ `hypPart_eq`, `hypRegions_eq`, `Tsym_image_Hb`, `HbAnnulus` |
| (3) `q₊ ∈ regPiece .bdPlus`, `q₋ ∈ regPiece .bdMinus` in the two closures, the same for `DJ` | ✓ `commonPhotons_spec`, and with the explicit photons `bothRegions_spec` |
| instance `ζ = 1`, `λ = −1` | ✓ `bothRegions_one_instance` |

## SCOPE (disclosed)

* **(a) « Adjacent »** (l.2059) is not defined here and not claimed: (3) gives one common photon of
  two closures. DEC-314 (a) rules the reading (a circle of photons, a component of the photon part,
  contained in both closures); that is not proved here.
* **(b) Not here**: that `D′_I` is an annulus; the completed surface; the causality of `S₂`
  (`GX.PosposBothCausal`); the leaves of `𝓕₂`.
* **(c) The sign**: the printed « negative way » (l.2169) is `λ < 0` (DEC-388 (h)).
* **(d) Nothing printed is asserted or refuted.** The printed surgery is made in one de Sitter
  component (l.2165); `S₂` has it in both, by DEC-297. The surface quoted above is the regular torus
  before surgery; after the surgery the regions `D′_I`, `D′_J` are HS-isomorphic to the surgered
  region of DEC-296, and no comparison with `T'` is made here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`mem_closure_of_frequently_of_tendsto`, `Topology.IsInducing.isPreconnected_image`,
`image_closure_subset_closure_image`; builds on the strict `GX.BBS.HSPosposBoth` (`cover_DI_DJ`,
`isIsoEmbedding_torusPart`, `isIso_Tsym`), `GX.BBS.HSPosposRegions` (`isConnected_region`,
`hypPart_eq`, `i₁_mem_regPiece_iff`) and through them `GX.BBS.HSRegions`, `GX.BBS.HSTorusAnnuli`
(`hsTorusHypAnnulus`), `GX.BBS.HSTorusSwap`, `GX.BBS.HSThierryCases`
(`mem_closure_deSitter_of_norm_snd`); lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace PosposBothRegions

open GX.PosposGlue GX.PosposLeaf GX.PosposCausal GX.PosposRegions GX.TorusSwap GX.PosposBoth

local notation "𝕄" => Causal.Minkowski 2

/-! ## 0. Generalities: embeddings of structures, pieces, restrictions, regions -/

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularHSStructure M} {B : SingularHSStructure N}

/-- **An HS-isomorphism carries `regPiece P` into `regPiece P`** (re-proved from
`GX.PosposLeafEnds.mem_regPiece_of_isIso`, whose file is not imported here). -/
theorem mem_regPiece_of_isIso {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ) {x : M}
    (hx : x ∈ φ.source) {P : HSPiece} (hxr : x ∈ A.regPiece P) : φ x ∈ B.regPiece P := by
  obtain ⟨e, he, hxe, hxP⟩ := hxr
  have hxs : x ∉ A.sing := (SingularHSStructure.mem_regPiece_iff.1 ⟨e, he, hxe, hxP⟩).1
  obtain ⟨e', he', hφe'⟩ := B.exists_chart (x := φ x) (by rw [hφ.1 x hx]; exact hxs)
  obtain ⟨g, hg⟩ := hφ.2 x hx hxs e he hxe e' he' hφe'
  refine ⟨e', he', hφe', ?_⟩
  rw [hg.self_of_nhds]
  exact (HS.smul_mem_piece_iff g).2 hxP

/-- **An embedding of structures preserves and reflects each `regPiece P`.** -/
theorem mem_regPiece_iff_of_embedding {j : M → N} (hj : A.toChart.IsIsoEmbedding B.toChart j)
    (x : M) (P : HSPiece) : j x ∈ B.regPiece P ↔ x ∈ A.regPiece P := by
  obtain ⟨φ, hs, rfl, hφ⟩ := hj
  have hx : x ∈ φ.source := by rw [hs]; trivial
  refine ⟨fun h => ?_, fun h => mem_regPiece_of_isIso hφ hx h⟩
  have h' := mem_regPiece_of_isIso (SingularHSStructure.IsIso.symm hφ) (φ.map_source hx) h
  rwa [φ.left_inv hx] at h'

/-- A homeomorphism which is an embedding of structures is, as an open partial homeomorphism with
source `univ`, an HS-isomorphism. -/
theorem isIso_of_isIsoEmbedding {h : M ≃ₜ N} (hh : A.toChart.IsIsoEmbedding B.toChart h) :
    A.IsIso B h.toOpenPartialHomeomorph := by
  obtain ⟨φ, hs, he, hφ⟩ := hh
  have hx : ∀ x, x ∈ φ.source := fun x => by rw [hs]; trivial
  refine ⟨fun x _ => ?_, fun x _ hxA e hea hxe e' he' hxe' => ?_⟩
  · have := hφ.1 x (hx x)
    rw [he] at this
    exact this
  · have := hφ.2 x (hx x) hxA e hea hxe e' he'
    rw [he] at this
    exact this hxe'

/-- **The regions of a surface whose de Sitter part is the disjoint union of two connected open
sets** are these two sets, distinct (the pattern of `GX.PosposRegions.dsRegions_eq`). -/
theorem dsRegions_of_dsPart_eq {U V : Set M} (hds : A.dsPart = U ∪ V) (hoU : IsOpen U)
    (hoV : IsOpen V) (hd : Disjoint U V) (hcU : IsConnected U) (hcV : IsConnected V) :
    A.dsRegions = {U, V} ∧ U ≠ V := by
  have hcompU : ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := fun x hx => by
    rw [connectedComponentIn_union_open_left hoU hoV hd hx,
      hcU.isPreconnected.connectedComponentIn hx]
  have hcompV : ∀ x ∈ V, connectedComponentIn (U ∪ V) x = V := fun x hx => by
    rw [union_comm, connectedComponentIn_union_open_left hoV hoU hd.symm hx,
      hcV.isPreconnected.connectedComponentIn hx]
  refine ⟨?_, fun h => ?_⟩
  · ext W
    simp only [SingularHSStructure.dsRegions, hds, mem_setOf_eq, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (hcompU x hx)
      · exact Or.inr (hcompV x hx)
    · rintro (rfl | rfl)
      · obtain ⟨x, hx⟩ := hcU.nonempty
        exact ⟨x, Or.inl hx, (hcompU x hx).symm⟩
      · obtain ⟨x, hx⟩ := hcV.nonempty
        exact ⟨x, Or.inr hx, (hcompV x hx).symm⟩
  · obtain ⟨x, hx⟩ := hcU.nonempty
    exact Set.disjoint_left.1 hd hx (h ▸ hx)

end General

variable {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ)

/-! ## 1. Reading the points of `S₂` -/

private theorem nonempty_O : Nonempty (O hζ l) := by
  obtain ⟨p, hp⟩ := region_nonempty hζ l
  exact ⟨⟨p, region_subset_O hζ l hp⟩⟩

/-- `ι₁ : O → S₂` is an embedding of structures. -/
theorem isIsoEmbedding_ι₁ : (AO hζ l).IsIsoEmbedding (S₂ hζ l).toChart (ι₁ hζ l) := by
  haveI := nonempty_O hζ l
  exact TauDouble.isIsoEmbedding_ι₁ (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ)

/-- `ι₂ : O → S₂` is an embedding of structures. -/
theorem isIsoEmbedding_ι₂ : (AO hζ l).IsIsoEmbedding (S₂ hζ l).toChart (ι₂ hζ l) := by
  haveI := nonempty_O hζ l
  exact TauDouble.isIsoEmbedding_ι₂ (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ)

theorem mem_regPiece_O_iff (q : O hζ l) (P : HSPiece) :
    (q : Sp hζ l) ∈ (Surf hζ l).regPiece P ↔
      q ∈ ((Surf hζ l).restrictTo (O hζ l)).regPiece P := by
  haveI := nonempty_O hζ l
  exact mem_regPiece_iff_of_embedding (A := (Surf hζ l).restrictTo (O hζ l)) (B := Surf hζ l)
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (O hζ l)) q P

/-- **`ι₁ q` is read in the piece of `q`.** -/
theorem ι₁_mem_regPiece_iff (q : O hζ l) (P : HSPiece) :
    ι₁ hζ l q ∈ (S₂ hζ l).regPiece P ↔ (q : Sp hζ l) ∈ (Surf hζ l).regPiece P := by
  rw [mem_regPiece_O_iff]
  exact mem_regPiece_iff_of_embedding (A := (Surf hζ l).restrictTo (O hζ l)) (B := S₂ hζ l)
    (isIsoEmbedding_ι₁ hζ l) q P

/-- **`ι₂ q` is read in the piece of `q`.** -/
theorem ι₂_mem_regPiece_iff (q : O hζ l) (P : HSPiece) :
    ι₂ hζ l q ∈ (S₂ hζ l).regPiece P ↔ (q : Sp hζ l) ∈ (Surf hζ l).regPiece P := by
  rw [mem_regPiece_O_iff]
  exact mem_regPiece_iff_of_embedding (A := (Surf hζ l).restrictTo (O hζ l)) (B := S₂ hζ l)
    (isIsoEmbedding_ι₂ hζ l) q P

/-- `S₂` has no singular point of any piece. -/
theorem singPiece_eq (P : HSPiece) : (S₂ hζ l).singPiece P = ∅ :=
  eq_empty_of_subset_empty fun p hp => by
    have := SingularHSStructure.singPiece_subset_sing P hp
    rwa [S₂_sing] at this

theorem dsPart_eq_regPiece : (S₂ hζ l).dsPart = (S₂ hζ l).regPiece .deSitter := by
  rw [SingularHSStructure.dsPart, singPiece_eq, union_empty]; rfl

theorem hypPart_eq_regPiece (b : Bool) : (S₂ hζ l).hypPart b = (S₂ hζ l).regPiece (hypPiece b) := by
  rw [SingularHSStructure.hypPart, singPiece_eq, union_empty]

/-! ## 2. The two de Sitter regions -/

theorem region_subset_regPiece : region hζ l ⊆ (Surf hζ l).regPiece .deSitter := by
  rw [← PosposRegions.dsPart_eq_regPiece, PosposRegions.dsPart_eq]
  exact subset_union_left

/-- **(1) The de Sitter part of `S₂` is `D′_I ∪ D′_J`.** -/
theorem dsPart_eq : (S₂ hζ l).dsPart = DI hζ l ∪ DJ hζ l := by
  rw [dsPart_eq_regPiece]
  apply subset_antisymm
  · rintro p ⟨e, he, hp, hd⟩
    exact cover_DI_DJ hζ l he hp hd
  · rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (ι₁_mem_regPiece_iff hζ l q _).2 (region_subset_regPiece hζ l hq)
    · exact (ι₂_mem_regPiece_iff hζ l q _).2 (region_subset_regPiece hζ l hq)

/-- `D′`, as a subset of `O`, is connected. -/
theorem isConnected_regionO : IsConnected (regionO hζ l) := by
  have hc := isConnected_region hζ l
  have himg : (Subtype.val : O hζ l → Sp hζ l) '' regionO hζ l = region hζ l := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hp; exact ⟨⟨p, region_subset_O hζ l hp⟩, hp, rfl⟩
  refine ⟨?_, (IsInducing.subtypeVal (t := (O hζ l : Set (Sp hζ l)))).isPreconnected_image.1
    (himg.symm ▸ hc.isPreconnected)⟩
  obtain ⟨p, hp⟩ := hc.nonempty
  exact ⟨⟨p, region_subset_O hζ l hp⟩, hp⟩

/-- **`D′_I` is connected.** -/
theorem isConnected_DI : IsConnected (DI hζ l) :=
  (isConnected_regionO hζ l).image _
    (isIsoEmbedding_ι₁ hζ l).isOpenEmbedding.continuous.continuousOn

/-- **`D′_J` is connected.** -/
theorem isConnected_DJ : IsConnected (DJ hζ l) :=
  (isConnected_regionO hζ l).image _
    (isIsoEmbedding_ι₂ hζ l).isOpenEmbedding.continuous.continuousOn

/-- **(1) The de Sitter regions of `S₂` are `D′_I` and `D′_J`**, distinct. -/
theorem dsRegions_eq : (S₂ hζ l).dsRegions = {DI hζ l, DJ hζ l} ∧ DI hζ l ≠ DJ hζ l :=
  dsRegions_of_dsPart_eq (dsPart_eq hζ l) (isOpen_DI hζ l) (isOpen_DJ hζ l)
    (disjoint_DI_DJ hζ l) (isConnected_DI hζ l) (isConnected_DJ hζ l)

/-- `D′_I` as an open set. -/
def DIOpens : Opens (S₂Space hζ l) := ⟨DI hζ l, isOpen_DI hζ l⟩

/-- `D′_J` as an open set. -/
def DJOpens : Opens (S₂Space hζ l) := ⟨DJ hζ l, isOpen_DJ hζ l⟩

/-- The inclusion `D′ → O`. -/
def regionIncl : regionOpens hζ l → O hζ l := opensIncl (region_subset_O hζ l)

/-- `f ∘ (D′ ⊆ O)` is a homeomorphism of `D′` onto `f '' D′`, for an open embedding `f` of `O`. -/
def regionHomeo {f : O hζ l → S₂Space hζ l} (hf : IsOpenEmbedding f) {U : Opens (S₂Space hζ l)}
    (hU : f '' regionO hζ l = U) : regionOpens hζ l ≃ₜ U :=
  (hf.isEmbedding.comp
    (isOpenEmbedding_opensIncl (region_subset_O hζ l)).isEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [← hU]
      ext p
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, x.2, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩))

theorem coe_regionHomeo {f : O hζ l → S₂Space hζ l} (hf : IsOpenEmbedding f)
    {U : Opens (S₂Space hζ l)} (hU : f '' regionO hζ l = U) (x : regionOpens hζ l) :
    (regionHomeo hζ l hf hU x : S₂Space hζ l) = f (regionIncl hζ l x) := rfl

/-- It is an HS-isomorphism when `f` is an embedding of structures. -/
theorem isIso_regionHomeo {f : O hζ l → S₂Space hζ l}
    (hf : (AO hζ l).IsIsoEmbedding (S₂ hζ l).toChart f) {U : Opens (S₂Space hζ l)}
    (hU : f '' regionO hζ l = U) :
    ((Surf hζ l).restrictTo (regionOpens hζ l)).IsIso ((S₂ hζ l).restrictTo U)
      (regionHomeo hζ l hf.isOpenEmbedding hU).toOpenPartialHomeomorph := by
  haveI : Nonempty (regionOpens hζ l) :=
    ⟨⟨_, (region_nonempty hζ l).choose_spec⟩⟩
  haveI : Nonempty U := ⟨regionHomeo hζ l hf.isOpenEmbedding hU (Classical.arbitrary _)⟩
  apply isIso_of_isIsoEmbedding
  have h₁ : ((Surf hζ l).toChart.restrictOpens (regionOpens hζ l)).IsIsoEmbedding (S₂ hζ l).toChart
      (f ∘ opensIncl (region_subset_O hζ l)) :=
    (SingularChartStructure.isIsoEmbedding_opensIncl (Surf hζ l).toChart
      (region_subset_O hζ l)).comp hf
  exact SingularChartStructure.IsIsoEmbedding.of_comp
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val (S₂ hζ l).toChart U) h₁
    (regionHomeo hζ l hf.isOpenEmbedding hU).isOpenEmbedding

/-- **`ι₁ : D′ → D′_I`**, a homeomorphism. -/
def DIHomeo : regionOpens hζ l ≃ₜ DIOpens hζ l :=
  regionHomeo hζ l (isIsoEmbedding_ι₁ hζ l).isOpenEmbedding rfl

/-- **`ι₂ = T ∘ ι₁ : D′ → D′_J`**, a homeomorphism. -/
def DJHomeo : regionOpens hζ l ≃ₜ DJOpens hζ l :=
  regionHomeo hζ l (isIsoEmbedding_ι₂ hζ l).isOpenEmbedding rfl

theorem coe_DIHomeo (x : regionOpens hζ l) :
    (DIHomeo hζ l x : S₂Space hζ l) = ι₁ hζ l ⟨x, region_subset_O hζ l x.2⟩ := rfl

theorem coe_DJHomeo (x : regionOpens hζ l) :
    (DJHomeo hζ l x : S₂Space hζ l) = Tsym hζ l (ι₁ hζ l ⟨x, region_subset_O hζ l x.2⟩) := rfl

/-- **(1) `D′_I` is `D′`**: `ι₁` is an HS-isomorphism of the surgered region of DEC-296 onto the
restriction of `S₂` to `D′_I`. -/
theorem isIso_DIHomeo : ((Surf hζ l).restrictTo (regionOpens hζ l)).IsIso
    ((S₂ hζ l).restrictTo (DIOpens hζ l)) (DIHomeo hζ l).toOpenPartialHomeomorph :=
  isIso_regionHomeo hζ l (isIsoEmbedding_ι₁ hζ l) rfl

/-- **(1) `D′_J` is `D′`**: `ι₂ = T ∘ ι₁` is an HS-isomorphism of the surgered region of DEC-296
onto the restriction of `S₂` to `D′_J`. -/
theorem isIso_DJHomeo : ((Surf hζ l).restrictTo (regionOpens hζ l)).IsIso
    ((S₂ hζ l).restrictTo (DJOpens hζ l)) (DJHomeo hζ l).toOpenPartialHomeomorph :=
  isIso_regionHomeo hζ l (isIsoEmbedding_ι₂ hζ l) rfl

/-! ## 3. The hyperbolic regions -/

/-- **`ℍ²±(T)` misses `K ∪ τK`**: it lies in `M₀`. -/
theorem hypPart_subset_M₀ (b : Bool) :
    (hsTorusQuotient hζ).hypPart b ⊆ (M₀ hζ : Set (Tor ζ)) := by
  rintro m hm (hK | hK)
  · exact hypPart_subset_M₁ hζ b hm hK
  · rw [← swap_image_K_baseU] at hK
    obtain ⟨y, hy, rfl⟩ := hK
    refine hypPart_subset_M₁ hζ b (?_ : y ∈ _) hy
    rw [← swap_image_hypPart hζ b]
    exact ⟨_, hm, swap_swap y⟩

/-- **`H_b = ι₁ (k (ℍ²±(T)))`**: the hyperbolic part of the torus, in the torus part of `S₂`. -/
def Hb (b : Bool) : Set (S₂Space hζ l) :=
  ι₁ hζ l ∘ k hζ l '' {m | (m : Tor ζ) ∈ (hsTorusQuotient hζ).hypPart b}

/-- `T H_b ⊆ H_b`. -/
theorem Tsym_mem_Hb {b : Bool} {z : S₂Space hζ l} (hz : z ∈ Hb hζ l b) :
    Tsym hζ l z ∈ Hb hζ l b := by
  obtain ⟨m, hm, rfl⟩ := hz
  refine ⟨σ hζ m, ?_, (TauDouble.T_ι₁_k (σ_σ hζ) m).symm⟩
  show swap (m : Tor ζ) ∈ (hsTorusQuotient hζ).hypPart b
  rw [← swap_image_hypPart hζ b]
  exact ⟨_, hm, rfl⟩

/-- **(2) `T H_b = H_b`.** -/
theorem Tsym_image_Hb (b : Bool) : Tsym hζ l '' Hb hζ l b = Hb hζ l b := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩; exact Tsym_mem_Hb hζ l hz
  · intro z hz; exact ⟨_, Tsym_mem_Hb hζ l hz, TauDouble.T_T _ z⟩

/-- A point of `O` read in `ℍ²±` is `k m` for `m` in the hyperbolic part of the torus. -/
theorem exists_k_of_mem_hypPart {b : Bool} (q : O hζ l)
    (hq : (q : Sp hζ l) ∈ (Surf hζ l).regPiece (hypPiece b)) :
    ∃ m : M₀ hζ, (m : Tor ζ) ∈ (hsTorusQuotient hζ).hypPart b ∧ k hζ l m = q := by
  have h : (q : Sp hζ l) ∈ (Surf hζ l).hypPart b := Or.inl hq
  rw [PosposRegions.hypPart_eq] at h
  obtain ⟨m, hm, he⟩ := h
  exact ⟨⟨m, hypPart_subset_M₀ hζ b hm⟩, hm, Subtype.ext he⟩

/-- **(2) The hyperbolic part of each sign of `S₂` is `H_b`.** -/
theorem hypPart_eq (b : Bool) : (S₂ hζ l).hypPart b = Hb hζ l b := by
  rw [hypPart_eq_regPiece]
  apply subset_antisymm
  · intro z hz
    rcases Causal.Gluing.exists_ι z with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := exists_k_of_mem_hypPart hζ l q ((ι₁_mem_regPiece_iff hζ l q _).1 hz)
      exact ⟨m, hm, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := exists_k_of_mem_hypPart hζ l q ((ι₂_mem_regPiece_iff hζ l q _).1 hz)
      exact Tsym_mem_Hb hζ l ⟨m, hm, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    refine (ι₁_mem_regPiece_iff hζ l _ _).2 ?_
    have h : (k hζ l m : Sp hζ l) ∈ (Surf hζ l).hypPart b := by
      rw [PosposRegions.hypPart_eq]
      exact ⟨_, hm, rfl⟩
    rw [SingularHSStructure.hypPart, PosposRegions.singPiece_eq, union_empty] at h
    exact h

/-- **`ι₁ ∘ k` maps `ℍ²±(T)` homeomorphically onto `H_b`.** -/
def HbHomeo (b : Bool) : Hb hζ l b ≃ₜ (hsTorusQuotient hζ).hypPart b := by
  let f : (hsTorusQuotient hζ).hypPart b → M₀ hζ := fun y => ⟨y.1, hypPart_subset_M₀ hζ b y.2⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.1 IsEmbedding.subtypeVal
  have hg : IsEmbedding ((ι₁ hζ l ∘ k hζ l) ∘ f) :=
    (isIsoEmbedding_torusPart hζ l).isOpenEmbedding.isEmbedding.comp hf
  have hr : range ((ι₁ hζ l ∘ k hζ l) ∘ f) = Hb hζ l b := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨f y, y.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m.1, hm⟩, rfl⟩
  exact (hg.toHomeomorph.trans (Homeomorph.setCongr hr)).symm

/-- **(2) Each hyperbolic region of `S₂` is an annulus**, `H_b ≃ₜ Circle × ℝ`. -/
def HbAnnulus (b : Bool) : Hb hζ l b ≃ₜ Circle × ℝ :=
  (HbHomeo hζ l b).trans (hsTorusHypAnnulus hζ b)

/-- `H_b` is connected. -/
theorem isConnected_Hb (b : Bool) : IsConnected (Hb hζ l b) := by
  have h : IsConnected ((hsTorusQuotient hζ).hypPart b) :=
    (hsTorusQuotient hζ).isConnected_of_mem_hypRegions
      (by rw [(hsTorusQuotient_hypRegions hζ b).1]; rfl)
  rw [isConnected_iff_connectedSpace] at h ⊢
  exact (HbHomeo hζ l b).symm.surjective.connectedSpace (HbHomeo hζ l b).symm.continuous

/-- **(2) One hyperbolic region of each sign**: `H_b`, not empty. -/
theorem hypRegions_eq (b : Bool) :
    (S₂ hζ l).hypRegions b = {Hb hζ l b} ∧ (Hb hζ l b).Nonempty := by
  have hc := isConnected_Hb hζ l b
  refine ⟨?_, hc.nonempty⟩
  ext U
  simp only [SingularHSStructure.hypRegions, hypPart_eq, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

/-! ## 4. The common photons -/

/-- The piece of the photons bounding `ℍ²₊` (`true`) and `ℍ²₋` (`false`). -/
def bdPiece (b : Bool) : HSPiece := cond b .bdPlus .bdMinus

/-- **The photon `B_{ζ/2} u₀ ∈ ∂ℍ²₊`** (`b = true`) **and its opposite** (`b = false`). -/
def photonPt (ζ : ℝ) (b : Bool) : HS 2 :=
  cond b (HS.boost (1 : Fin 2) (ζ / 2) • (baseU : HS 2))
    (-(HS.boost (1 : Fin 2) (ζ / 2) • (baseU : HS 2)))

theorem photonPt_true_mem (ζ : ℝ) : photonPt ζ true ∈ HS.piece 2 .bdPlus :=
  (HS.boost (1 : Fin 2) (ζ / 2) • baseU).2

theorem photonPt_mem (ζ : ℝ) (b : Bool) : photonPt ζ b ∈ HS.piece 2 (bdPiece b) := by
  cases b
  · exact HS.neg_mem_bdMinus_iff.2 (photonPt_true_mem ζ)
  · exact photonPt_true_mem ζ

/-- **The coordinates of the photon**: `±(1, 1/cosh (ζ/2), tanh (ζ/2))`. -/
theorem coe_photonPt_true (ζ : ℝ) :
    (photonPt ζ true : 𝕄) = mink3 1 (1 / Real.cosh (ζ / 2)) (Real.tanh (ζ / 2)) := by
  have hc := Real.cosh_pos (ζ / 2)
  have h1 : (photonPt ζ true : 𝕄).1 = 1 := (HS.mem_bdPlus_iff.1 (photonPt_true_mem ζ)).1
  have hb : ((baseU : HS 2) : 𝕄) = mink3 1 1 0 := by
    rw [baseU, coe_rp1ToBdPlus]; simp
  have he : (photonPt ζ true : 𝕄) = _ := coe_hs_smul (HS.boost (1 : Fin 2) (ζ / 2)) (baseU : HS 2)
  rw [hb, boost_one_mink3] at he
  set c := ‖mink3 (Real.cosh (ζ / 2) * 1 + Real.sinh (ζ / 2) * 0) 1
    (Real.cosh (ζ / 2) * 0 + Real.sinh (ζ / 2) * 1)‖⁻¹
  have hcc : c * Real.cosh (ζ / 2) = 1 := by
    rw [he] at h1; simpa using h1
  have hc' : c = 1 / Real.cosh (ζ / 2) := by field_simp; linarith
  rw [he]
  apply mink3_ext
  · simpa using hcc
  · simp [hc']
  · simp [hc', Real.tanh_eq_sinh_div_cosh]; ring

theorem coe_photonPt_false (ζ : ℝ) :
    (photonPt ζ false : 𝕄) = -mink3 1 (1 / Real.cosh (ζ / 2)) (Real.tanh (ζ / 2)) := by
  rw [← coe_photonPt_true]; rfl

theorem photonPt_mem_closedDS (ζ : ℝ) (b : Bool) : photonPt ζ b ∈ HS.closedDS := by
  have h := photonPt_mem ζ b
  cases b
  · exact HS.mem_closedDS_iff.2 (Or.inr (Or.inr h))
  · exact HS.mem_closedDS_iff.2 (Or.inr (Or.inl h))

/-- `ι₁` sends both photons to `B_{ζ/2} u₀`. -/
theorem iota_photonPt (ζ : ℝ) (b : Bool) :
    ((iota 1 (one_pow 2) ⟨photonPt ζ b, photonPt_mem_closedDS ζ b⟩ : HS.piece 2 .bdPlus) : HS 2) =
      photonPt ζ true := by
  have h := photonPt_mem ζ b
  cases b
  · rw [iota_of_mem_bdMinus (one_pow 2) (σ := ⟨_, photonPt_mem_closedDS ζ false⟩) h]
    exact neg_neg _
  · exact iota_of_mem_bdPlus (one_pow 2) (σ := ⟨_, photonPt_mem_closedDS ζ true⟩) h

/-- **`X > 0`** at both photons. -/
theorem hsTorusX_photonPt_pos (ζ : ℝ) (b : Bool) : 0 < hsTorusX (photonPt ζ b) := by
  rw [← hsTorusX_iota (photonPt_mem_closedDS ζ b), iota_photonPt]
  obtain ⟨c, hc, hX⟩ := hsTorusX_boost (ζ / 2) (bdPlus_mem_closedDS baseU)
  show 0 < hsTorusX (HS.boost (1 : Fin 2) (ζ / 2) • (baseU : HS 2))
  rw [hX]
  exact mul_pos hc hsTorusX_baseU

theorem photonPt_mem_omega (ζ : ℝ) (b : Bool) : photonPt ζ b ∈ hsTorusOmega :=
  (mem_hsTorusOmega_iff_of_mem_closedDS (photonPt_mem_closedDS ζ b)).2
    (hsTorusX_photonPt_pos ζ b).ne'

/-- **`F = ζ`** at both photons, in the middle of the band `]0, 2ζ[`. -/
theorem hsTorusF_photonPt (ζ : ℝ) (b : Bool) : hsTorusF (photonPt ζ b) = ζ := by
  rw [hsTorusF_iota (photonPt_mem_closedDS ζ b), iota_photonPt]
  show hsTorusF (HS.boost (1 : Fin 2) (ζ / 2) • (baseU : HS 2)) = ζ
  rw [hsTorusF_boost _ ((mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS baseU)).2
    hsTorusX_baseU.ne'), hsTorusF_baseU]
  ring

/-- The photon as a point of `Ω`. -/
def photonT (ζ : ℝ) (b : Bool) : HSTorus ζ := HSTorus.mk ζ (photonPt ζ b) (photonPt_mem_omega ζ b)

/-- The class of the photon lies in `M₀`: `F = ζ` is off the closed leaf `K`, and `X > 0` is off
`τK`. -/
theorem photonT_mem_M₀ (b : Bool) :
    orbitMk (Multiplicative ℤ) (photonT ζ b) ∈ M₀ hζ := by
  have hK : orbitMk (Multiplicative ℤ) (photonT ζ b) ∉ K ζ baseU := by
    apply orbitMk_notMem_K_of_band hζ
    have hF : HSTorus.logF (photonT ζ b) = ζ := hsTorusF_photonPt ζ b
    show hsTorusF (baseU : HS 2) < HSTorus.logF _ ∧ HSTorus.logF _ < hsTorusF (baseU : HS 2) + 2 * ζ
    rw [hF, hsTorusF_baseU]
    constructor <;> linarith
  exact mem_M₀_of_overPos hζ ⟨_, hK⟩
    ⟨photonT ζ b, rfl, photonPt_mem_closedDS ζ b, hsTorusX_photonPt_pos ζ b⟩

/-- **The torus part, read on `Ω`**: `x ↦ ι₁ (k [x])` for `x` with class off `K ∪ τK`. -/
def torusMap (x : {x : HSTorus ζ // orbitMk (Multiplicative ℤ) x ∈ M₀ hζ}) : S₂Space hζ l :=
  ι₁ hζ l (k hζ l ⟨orbitMk (Multiplicative ℤ) x.1, x.2⟩)

theorem continuous_torusMap : Continuous (torusMap hζ l) :=
  (isIsoEmbedding_torusPart hζ l).isOpenEmbedding.continuous.comp
    ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _)

/-- **The common photon `q₊ = ι₁ (k [B_{ζ/2} u₀])`** (`b = true`), **`q₋ = ι₁ (k [−B_{ζ/2} u₀])`**
(`b = false`). -/
def qPhoton (b : Bool) : S₂Space hζ l := torusMap hζ l ⟨photonT ζ b, photonT_mem_M₀ hζ b⟩

/-- **`q₊` is read in `∂ℍ²₊`, `q₋` in `∂ℍ²₋`.** -/
theorem qPhoton_mem_regPiece (b : Bool) :
    qPhoton hζ l b ∈ (S₂ hζ l).regPiece (bdPiece b) :=
  (ι₁_mem_regPiece_iff hζ l _ _).2
    ((i₁_mem_regPiece_iff hζ l ⟨_, M₀_le hζ (photonT_mem_M₀ hζ b)⟩ rfl _).2 (photonPt_mem ζ b))

/-- **Transport of closures**: if the photon is a limit in `HS²` of points of `S`, and near it the
points of `S` go into `D`, then its image lies in the closure of `D`. -/
theorem qPhoton_mem_closure {b : Bool} {S : Set (HS 2)} (hS : photonPt ζ b ∈ closure S)
    {N : Set (HS 2)} (hN : N ∈ 𝓝 (photonPt ζ b)) {D : Set (S₂Space hζ l)}
    (h : ∀ x, x.1.val ∈ N → x.1.val ∈ S → torusMap hζ l x ∈ D) :
    qPhoton hζ l b ∈ closure D := by
  set x₀ : {x : HSTorus ζ // orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} :=
    ⟨photonT ζ b, photonT_mem_M₀ hζ b⟩
  have ho : IsOpen {x : HSTorus ζ | orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} :=
    (M₀ hζ).isOpen.preimage continuous_quot_mk
  have hv : IsOpenEmbedding (HSTorus.val : HSTorus ζ → HS 2) :=
    hsTorusOmega.isOpen.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding (fun x : {x : HSTorus ζ // orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} =>
      x.1.val) := hv.comp ho.isOpenEmbedding_subtypeVal
  have h1 : ∃ᶠ x in 𝓝 x₀, x.1.val ∈ S := by
    have := mem_closure_iff_frequently.1 hS
    rw [show photonPt ζ b = (fun x : {x : HSTorus ζ //
      orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} => x.1.val) x₀ from rfl, ← hf.map_nhds_eq] at this
    exact Filter.frequently_map.1 this
  have h2 : ∀ᶠ x in 𝓝 x₀, x.1.val ∈ N := hf.continuous.continuousAt.eventually hN
  exact mem_closure_of_frequently_of_tendsto ((h1.and_eventually h2).mono fun x hx => h x hx.2 hx.1)
    (continuous_torusMap hζ l).continuousAt

/-- **(3) `q₊`, `q₋ ∈ closure D′_I`.** -/
theorem qPhoton_mem_closure_DI (b : Bool) : qPhoton hζ l b ∈ closure (DI hζ l) := by
  have hS : photonPt ζ b ∈ closure (HS.piece 2 .deSitter) :=
    HS.mem_closure_deSitter_of_norm_snd (norm_snd_of_mem_closedDS (photonPt_mem_closedDS ζ b))
  have hN : ((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo 0 (2 * ζ)) ∩ {σ | 0 < hsTorusX σ} ∈
      𝓝 (photonPt ζ b) := by
    refine ((continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen isOpen_Ioo).inter
      (isOpen_lt continuous_const continuous_hsTorusX)).mem_nhds
      ⟨⟨photonPt_mem_omega ζ b, ?_⟩, hsTorusX_photonPt_pos ζ b⟩
    show hsTorusF (photonPt ζ b) ∈ Ioo 0 (2 * ζ)
    rw [hsTorusF_photonPt]
    constructor <;> linarith
  refine qPhoton_mem_closure hζ l hS hN fun x hx hd =>
    ⟨_, Or.inr ⟨_, ⟨x.1, ⟨?_, hd, hx.2⟩, rfl⟩, rfl⟩, rfl⟩
  have hF : HSTorus.logF x.1 ∈ Ioo 0 (2 * ζ) := hx.1.2
  show hsTorusF (baseU : HS 2) < HSTorus.logF _ ∧ HSTorus.logF _ < hsTorusF (baseU : HS 2) + 2 * ζ
  rw [hsTorusF_baseU, zero_add]
  exact hF

/-- **(3) `q₊ ∈ closure ℍ²₊(S₂)`, `q₋ ∈ closure ℍ²₋(S₂)`.** -/
theorem qPhoton_mem_closure_hypPart (b : Bool) :
    qPhoton hζ l b ∈ closure ((S₂ hζ l).hypPart b) := by
  have hS : photonPt ζ b ∈ closure (HS.piece 2 (hypPiece b)) := by
    have h := photonPt_mem ζ b
    cases b
    · show _ ∈ closure (HS.piece 2 .hypMinus)
      rw [HS.closure_hypMinus]; exact Or.inr h
    · show _ ∈ closure (HS.piece 2 .hypPlus)
      rw [HS.closure_hypPlus]; exact Or.inr h
  rw [hypPart_eq]
  refine qPhoton_mem_closure hζ l hS univ_mem fun x _ hx => ⟨_, ?_, rfl⟩
  show orbitMk (Multiplicative ℤ) x.1 ∈ (hsTorusQuotient hζ).hypPart b
  rw [hsTorusQuotient_hypPart]
  exact ⟨x.1, hx, rfl⟩

/-- `T` carries `regPiece P` into itself. -/
theorem Tsym_mem_regPiece {P : HSPiece} {z : S₂Space hζ l} (hz : z ∈ (S₂ hζ l).regPiece P) :
    Tsym hζ l z ∈ (S₂ hζ l).regPiece P :=
  mem_regPiece_of_isIso (isIso_Tsym hζ l) (φ := TauDouble.TIso (k := k hζ l) (σ_σ hζ)) trivial hz

/-- `T` carries `closure D` into `closure (T D)`. -/
theorem Tsym_mem_closure {D : Set (S₂Space hζ l)} {z : S₂Space hζ l} (hz : z ∈ closure D) :
    Tsym hζ l z ∈ closure (Tsym hζ l '' D) :=
  image_closure_subset_closure_image (TauDouble.continuous_T (σ_σ hζ)) ⟨z, hz, rfl⟩

/-- **(3) `T q₊`, `T q₋ ∈ closure D′_J`.** -/
theorem Tsym_qPhoton_mem_closure_DJ (b : Bool) :
    Tsym hζ l (qPhoton hζ l b) ∈ closure (DJ hζ l) := by
  rw [← Tsym_image_DI]
  exact Tsym_mem_closure hζ l (qPhoton_mem_closure_DI hζ l b)

/-- **(3) `T q₊ ∈ closure ℍ²₊(S₂)`, `T q₋ ∈ closure ℍ²₋(S₂)`.** -/
theorem Tsym_qPhoton_mem_closure_hypPart (b : Bool) :
    Tsym hζ l (qPhoton hζ l b) ∈ closure ((S₂ hζ l).hypPart b) := by
  have h := Tsym_mem_closure hζ l (qPhoton_mem_closure_hypPart hζ l b)
  rwa [hypPart_eq, Tsym_image_Hb, ← hypPart_eq] at h

/-- A regular point read in `∂ℍ²±` lies in the photon part. -/
theorem mem_photonPart {b : Bool} {z : S₂Space hζ l} (hz : z ∈ (S₂ hζ l).regPiece (bdPiece b)) :
    z ∈ (S₂ hζ l).photonPart := by
  have hd : ∀ P, bdPiece b ≠ P → z ∉ (S₂ hζ l).regPiece P := fun P hP h =>
    Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece hP) hz h
  rintro ((h | h) | h)
  · rw [hypPart_eq_regPiece] at h; exact hd _ (by cases b <;> decide) h
  · rw [hypPart_eq_regPiece] at h; exact hd _ (by cases b <;> decide) h
  · rw [dsPart_eq_regPiece] at h; exact hd _ (by cases b <;> decide) h

/-- The photons of `D′_I` and of `D′_J` given here differ: `T q ≠ q`. -/
theorem Tsym_qPhoton_ne (b : Bool) : Tsym hζ l (qPhoton hζ l b) ≠ qPhoton hζ l b := by
  intro h
  have h' : ι₁ hζ l (k hζ l (σ hζ ⟨_, photonT_mem_M₀ hζ b⟩)) =
      ι₁ hζ l (k hζ l ⟨_, photonT_mem_M₀ hζ b⟩) := (TauDouble.T_ι₁_k (σ_σ hζ) _).symm.trans h
  have h2 := congrArg Subtype.val ((isIsoEmbedding_torusPart hζ l).isOpenEmbedding.injective h')
  have hp : OverPos (orbitMk (Multiplicative ℤ) (photonT ζ b)) :=
    ⟨photonT ζ b, rfl, photonPt_mem_closedDS ζ b, hsTorusX_photonPt_pos ζ b⟩
  have hn := overNeg_swap hp
  rw [show swap (orbitMk (Multiplicative ℤ) (photonT ζ b)) =
    orbitMk (Multiplicative ℤ) (photonT ζ b) from h2] at hn
  exact false_of_overPos_overNeg hp hn

/-- **(3) The common photons** of each surgered de Sitter region and of the hyperbolic part of each
sign, for every `ζ > 0` and every `λ`. -/
theorem commonPhotons_spec :
    (∃ q ∈ (S₂ hζ l).regPiece .bdPlus,
        q ∈ closure (DI hζ l) ∩ closure ((S₂ hζ l).hypPart true)) ∧
      (∃ q ∈ (S₂ hζ l).regPiece .bdMinus,
        q ∈ closure (DI hζ l) ∩ closure ((S₂ hζ l).hypPart false)) ∧
      (∃ q ∈ (S₂ hζ l).regPiece .bdPlus,
        q ∈ closure (DJ hζ l) ∩ closure ((S₂ hζ l).hypPart true)) ∧
      ∃ q ∈ (S₂ hζ l).regPiece .bdMinus,
        q ∈ closure (DJ hζ l) ∩ closure ((S₂ hζ l).hypPart false) :=
  ⟨⟨_, qPhoton_mem_regPiece hζ l true, qPhoton_mem_closure_DI hζ l true,
      qPhoton_mem_closure_hypPart hζ l true⟩,
    ⟨_, qPhoton_mem_regPiece hζ l false, qPhoton_mem_closure_DI hζ l false,
      qPhoton_mem_closure_hypPart hζ l false⟩,
    ⟨_, Tsym_mem_regPiece hζ l (qPhoton_mem_regPiece hζ l true),
      Tsym_qPhoton_mem_closure_DJ hζ l true, Tsym_qPhoton_mem_closure_hypPart hζ l true⟩,
    ⟨_, Tsym_mem_regPiece hζ l (qPhoton_mem_regPiece hζ l false),
      Tsym_qPhoton_mem_closure_DJ hζ l false, Tsym_qPhoton_mem_closure_hypPart hζ l false⟩⟩

/-! ## 5. Assembly and instance -/

/-- **The regions of DEC-297's surface** (for every `ζ > 0` and every `λ`): (1) the de Sitter part
is `D′_I ∪ D′_J`, the de Sitter regions are exactly these two, distinct, each connected, and each
HS-isomorphic to the surgered region `D′` of DEC-296, by `ι₁` and by `ι₂ = T ∘ ι₁`; (2) for each
sign `b`, the hyperbolic part is `H_b`, the one hyperbolic region of that sign, preserved by `T`
and an annulus; (3) `q₊`, `q₋` are regular photons in the closures of `D′_I` and of the hyperbolic
part of their sign, and `T q₊`, `T q₋` are the same for `D′_J`. -/
theorem bothRegions_spec :
    ((S₂ hζ l).dsPart = DI hζ l ∪ DJ hζ l ∧
      (S₂ hζ l).dsRegions = {DI hζ l, DJ hζ l} ∧ DI hζ l ≠ DJ hζ l ∧
      IsConnected (DI hζ l) ∧ IsConnected (DJ hζ l) ∧
      ((Surf hζ l).restrictTo (regionOpens hζ l)).IsIso ((S₂ hζ l).restrictTo (DIOpens hζ l))
        (DIHomeo hζ l).toOpenPartialHomeomorph ∧
      (∀ x : regionOpens hζ l,
        (DIHomeo hζ l x : S₂Space hζ l) = ι₁ hζ l ⟨x, region_subset_O hζ l x.2⟩) ∧
      ((Surf hζ l).restrictTo (regionOpens hζ l)).IsIso ((S₂ hζ l).restrictTo (DJOpens hζ l))
        (DJHomeo hζ l).toOpenPartialHomeomorph ∧
      ∀ x : regionOpens hζ l,
        (DJHomeo hζ l x : S₂Space hζ l) = ι₂ hζ l ⟨x, region_subset_O hζ l x.2⟩ ∧
          (DJHomeo hζ l x : S₂Space hζ l) = Tsym hζ l (DIHomeo hζ l x)) ∧
    (∀ b : Bool,
      (S₂ hζ l).hypPart b =
          ι₁ hζ l ∘ k hζ l '' {m | (m : Tor ζ) ∈ (hsTorusQuotient hζ).hypPart b} ∧
        (S₂ hζ l).hypRegions b = {(S₂ hζ l).hypPart b} ∧
        Tsym hζ l '' (S₂ hζ l).hypPart b = (S₂ hζ l).hypPart b ∧
        Nonempty ((S₂ hζ l).hypPart b ≃ₜ Circle × ℝ)) ∧
    ∀ b : Bool,
      qPhoton hζ l b ∈ (S₂ hζ l).regPiece (bdPiece b) ∧
        qPhoton hζ l b ∈ closure (DI hζ l) ∩ closure ((S₂ hζ l).hypPart b) ∧
        Tsym hζ l (qPhoton hζ l b) ∈ (S₂ hζ l).regPiece (bdPiece b) ∧
        Tsym hζ l (qPhoton hζ l b) ∈ closure (DJ hζ l) ∩ closure ((S₂ hζ l).hypPart b) := by
  refine ⟨⟨dsPart_eq hζ l, (dsRegions_eq hζ l).1, (dsRegions_eq hζ l).2, isConnected_DI hζ l,
    isConnected_DJ hζ l, isIso_DIHomeo hζ l, coe_DIHomeo hζ l, isIso_DJHomeo hζ l,
    fun x => ⟨rfl, rfl⟩⟩, fun b => ⟨hypPart_eq hζ l b, ?_, ?_, ?_⟩, fun b =>
    ⟨qPhoton_mem_regPiece hζ l b,
      ⟨qPhoton_mem_closure_DI hζ l b, qPhoton_mem_closure_hypPart hζ l b⟩,
      Tsym_mem_regPiece hζ l (qPhoton_mem_regPiece hζ l b),
      Tsym_qPhoton_mem_closure_DJ hζ l b, Tsym_qPhoton_mem_closure_hypPart hζ l b⟩⟩
  · rw [hypPart_eq]; exact (hypRegions_eq hζ l b).1
  · rw [hypPart_eq]; exact Tsym_image_Hb hζ l b
  · rw [hypPart_eq]; exact ⟨HbAnnulus hζ l b⟩

/-- **The explicit point of `D′_I`**: `ι₁ (i₂ σ₀)`, `σ₀` the point at height `0` of the cut leaf. -/
def pI : S₂Space hζ l :=
  ι₁ hζ l ⟨i₂ hζ l ⟨leafPt0 baseU, Or.inl (Or.inr (leafPt0_mem baseU))⟩,
    region_subset_O hζ l (Or.inl ⟨_, rfl⟩)⟩

theorem pI_mem : pI hζ l ∈ DI hζ l := ⟨_, Or.inl ⟨_, rfl⟩, rfl⟩

/-- The pole `(1, 0, 0)` (`b = true`) or `(−1, 0, 0)` (`b = false`) of `Ω`. -/
def poleT (ζ : ℝ) (b : Bool) : HSTorus ζ :=
  cond b (HSTorus.mk ζ (HS.pole 2) pole_mem_hsTorusOmega)
    (HSTorus.mk ζ (-HS.pole 2) neg_pole_mem_hsTorusOmega)

theorem poleT_mem (b : Bool) :
    orbitMk (Multiplicative ℤ) (poleT ζ b) ∈ (hsTorusQuotient hζ).hypPart b := by
  rw [hsTorusQuotient_hypPart]
  refine ⟨_, ?_, rfl⟩
  have h : HS.pole 2 ∈ HS.piece 2 .hypPlus := HS.pole_mem_hypPlus
  cases b
  · exact HS.neg_mem_hypMinus_iff.2 h
  · exact h

/-- **The explicit point of `H_b`**: `ι₁ (k [±pole])`. -/
def pH (b : Bool) : S₂Space hζ l :=
  ι₁ hζ l (k hζ l ⟨_, hypPart_subset_M₀ hζ b (poleT_mem hζ b)⟩)

theorem pH_mem (b : Bool) : pH hζ l b ∈ (S₂ hζ l).hypPart b := by
  rw [hypPart_eq]; exact ⟨_, poleT_mem hζ b, rfl⟩

/-- **Instance** `ζ = 1`, `λ = −1`: the de Sitter regions are `D′_I` and `D′_J`, distinct, and there
is one hyperbolic region of each sign; a point of each region (`ι₁ (i₂ σ₀)`, its image by `T`, the
classes of the two poles); the photons `±(1, 1/cosh (1/2), tanh (1/2))`, whose classes `q₊`, `q₋`
are read in `∂ℍ²₊`, `∂ℍ²₋` and lie in `closure D′_I` and in the closure of the hyperbolic part of
their sign; `T q₊`, `T q₋` do the same for `D′_J`, and differ from `q₊`, `q₋`. -/
theorem bothRegions_one_instance :
    (S₂ one_pos (-1)).dsRegions = {DI one_pos (-1), DJ one_pos (-1)} ∧
      DI one_pos (-1) ≠ DJ one_pos (-1) ∧
      (S₂ one_pos (-1)).hypRegions true = {(S₂ one_pos (-1)).hypPart true} ∧
      (S₂ one_pos (-1)).hypRegions false = {(S₂ one_pos (-1)).hypPart false} ∧
      pI one_pos (-1) ∈ DI one_pos (-1) ∧
      Tsym one_pos (-1) (pI one_pos (-1)) ∈ DJ one_pos (-1) ∧
      pH one_pos (-1) true ∈ (S₂ one_pos (-1)).hypPart true ∧
      pH one_pos (-1) false ∈ (S₂ one_pos (-1)).hypPart false ∧
      (photonPt 1 true : 𝕄) = mink3 1 (1 / Real.cosh (1 / 2)) (Real.tanh (1 / 2)) ∧
      (photonPt 1 false : 𝕄) = -mink3 1 (1 / Real.cosh (1 / 2)) (Real.tanh (1 / 2)) ∧
      (qPhoton one_pos (-1) true ∈ (S₂ one_pos (-1)).regPiece .bdPlus ∧
        qPhoton one_pos (-1) true ∈
          closure (DI one_pos (-1)) ∩ closure ((S₂ one_pos (-1)).hypPart true)) ∧
      (qPhoton one_pos (-1) false ∈ (S₂ one_pos (-1)).regPiece .bdMinus ∧
        qPhoton one_pos (-1) false ∈
          closure (DI one_pos (-1)) ∩ closure ((S₂ one_pos (-1)).hypPart false)) ∧
      (Tsym one_pos (-1) (qPhoton one_pos (-1) true) ∈ (S₂ one_pos (-1)).regPiece .bdPlus ∧
        Tsym one_pos (-1) (qPhoton one_pos (-1) true) ∈
          closure (DJ one_pos (-1)) ∩ closure ((S₂ one_pos (-1)).hypPart true)) ∧
      (Tsym one_pos (-1) (qPhoton one_pos (-1) false) ∈ (S₂ one_pos (-1)).regPiece .bdMinus ∧
        Tsym one_pos (-1) (qPhoton one_pos (-1) false) ∈
          closure (DJ one_pos (-1)) ∩ closure ((S₂ one_pos (-1)).hypPart false)) ∧
      Tsym one_pos (-1) (qPhoton one_pos (-1) true) ≠ qPhoton one_pos (-1) true ∧
      Tsym one_pos (-1) (qPhoton one_pos (-1) false) ≠ qPhoton one_pos (-1) false := by
  have h := bothRegions_spec one_pos (-1)
  refine ⟨h.1.2.1, h.1.2.2.1, (h.2.1 true).2.1, (h.2.1 false).2.1, pI_mem _ _, ?_, pH_mem _ _ true,
    pH_mem _ _ false, coe_photonPt_true 1, coe_photonPt_false 1,
    ⟨(h.2.2 true).1, (h.2.2 true).2.1⟩, ⟨(h.2.2 false).1, (h.2.2 false).2.1⟩,
    (h.2.2 true).2.2, (h.2.2 false).2.2, Tsym_qPhoton_ne _ _ true, Tsym_qPhoton_ne _ _ false⟩
  rw [← Tsym_image_DI]
  exact ⟨_, pI_mem _ _, rfl⟩

end PosposBothRegions

end GX
