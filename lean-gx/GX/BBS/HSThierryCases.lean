import GX.BBS.HSRegions
import GX.BBS.HSIsotropicOrient
import GX.BBS.HolonomyBridge

/-!
# BBS `bbsthm:thierry`, research: the four cases as predicates on a singular HS-surface, pairwise exclusive, and `HS²` in case (1)

Target `T-bbs-thierry-cases` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N51 §§ 1, 4).
`papers/bbs/legacy/labeled/colI_v1.tex` l.2175–2225. Imports strict `GX.BBS` modules only
(`HSRegions`, `HSIsotropicOrient`, `HolonomyBridge`; no `Causal.*`, DEC-33).

`bbsthm:thierry` is **not** marked and not claimed: the classification is not in
this file. For `Σ` closed, connected, causal and `IsPositiveGlue`, every point over `dS²` of degree `2` of which has a
link of non-trivial holonomy, and whose components of the non-isolated photons are circles, or given `GX.CompactOneManifoldInput`
(a theorem, `GX.CompactOneManifold.compactOneManifoldInput`), it is `GX.Thierry.thierry_of_circles`, `thierry_of_input`. This file states the cases
over the regions of `GX.BBS.HSRegions`, in the readings of record of DEC-293, proves them pairwise
exclusive, and proves that `HS²` itself is in case (1).

> Let $\Sigma$ be a singular causal positive HS-surface, homeomorphic to the sphere. Then, it
> admits at most one past hyperbolic component, and at most one future hyperbolic component.
> Moreover, we are in one of the following mutually exclusive situations: (l.2176–2177)
>
> (1) *Causally regular case:* There is a unique de Sitter component, which is an annulus
> connecting one past hyperbolic region homeomorphic to the disk to a future hyperbolic region
> homeomorphic to the disk. (l.2181–2182)
>
> (2) *Interaction of black holes or white holes:* There is no past or no future hyperbolic
> region, and every de Sitter region is a either a disk containing a unique BTZ-like
> singularity, or a disk with an extreme BTZ-like singularity removed. (l.2184–2185)
>
> (3) *Big Bang and Big Crunch:* There is no de Sitter region, and only one hyperbolic region,
> which is a singular hyperbolic sphere - if the time-like region is a future one, the
> singularity is called a Big Bang; if the time-like region is a past one, the singularity is a
> Big Crunch. (l.2187–2189)
>
> (4) *Interaction of a white hole with a black hole:* There is no hyperbolic region. The surface
> $\Sigma$ contains one past BTZ-like singularity and one future BTZ-like singularity - these
> singularities may be extreme or not. (l.2191–2192)
>
> If there is no future hyperbolic region, but one past hyperbolic region, and at least one de
> Sitter region, then there cannot be any annular de Sitter component (l.2219–2220)

## Main declarations (all proved, 0 `sorry`)

For `A : GX.SingularHSStructure M` (regions: `GX.SingularHSStructure.hypRegions`,
`GX.SingularHSStructure.dsRegions`, `GX.BBS.HSRegions`):
* **Disc and annulus** (DEC-293): `GX.IsOpenDisk U` (`U` open, `U ≃ₜ ℝ²`), `GX.IsOpenAnnulus U`
  (`U` open, `U ≃ₜ Circle × ℝ`).
* **The singularities of the cases** (types of `GX.LinkType`, l.872–891, through a link at `p̄`,
  `GX.SingularHSStructure.IsApexLink`): `GX.SingularHSStructure.IsBTZLikeAt` (`.btzPast` or
  `.btzFuture`), `…IsExtremeBTZLikeAt` (`.extremeBTZ b`), `…IsPastBTZLikeAt` (`.btzPast` or
  `.extremeBTZ false`), `…IsFutureBTZLikeAt` (`.btzFuture` or `.extremeBTZ true`).
* **The cases.** `GX.SingularHSStructure.AtMostOneHypRegion` (the first sentence),
  `…ThierryRegular` (1), `…IsHoleRegion` and `…ThierryHoles` (2, DEC-293's reading),
  `…ThierryHolesPrinted` (2 read literally), `…IsBigBangCrunch b` and `…ThierryBigBang` (3),
  `…ThierryWhiteBlack` (4).
* **Exclusivity.** `GX.SingularHSStructure.thierry_cases_pairwise_exclusive` (the six pairs) and
  `GX.SingularHSStructure.isBigBangCrunch_true_false_exclusive` (Big Bang vs Big Crunch).
* **Why the reading (DEC-293).** `GX.SingularHSStructure.thierryHoles_iff` (the ruled case (2) is
  the printed one with « at least one de Sitter region » (l.2219) and a hyperbolic region);
  `GX.SingularHSStructure.IsBigBangCrunch.thierryHolesPrinted` (every case (3) surface satisfies
  the printed case (2), so read literally (2) and (3) are not exclusive as soon as (3) occurs).
* **Case (3) is a singular hyperbolic sphere.**
  `GX.SingularHSStructure.IsBigBangCrunch.compl_subset_sing`: every point outside its hyperbolic
  region is singular (no regular photon, no regular de Sitter point), through
  `GX.HS.mem_closure_deSitter_of_notMem_hyp` (`∂ℍ²± ⊆ closure dS²`).
* **`HS²` in case (1).** `GX.HS.hypPlusHomeomorphPlane`, `GX.HS.hypMinusHomeomorphPlane`
  (`ℍ²± ≃ₜ ℝ²`, the Klein disc), `GX.HS.deSitterHomeomorphAnnulus` (`dS² ≃ₜ Circle × ℝ`,
  through `GX.HS.iooNegOneOneHomeomorph` and `GX.circleToPenrose`), `GX.isConnected_of_homeomorph`,
  `GX.SingularHSStructure.hypRegions_ofHSSurface_hs2`, `…dsRegions_ofHSSurface_hs2`, and the
  assembly `GX.SingularHSStructure.hs2_thierryRegular`: `HS²` is a singular HS-surface,
  homeomorphic to `𝕊²`, causal, positive (both readings), with at most one hyperbolic region of
  each sign, and in case (1).

## Hypothesis checklist

| BBS | here |
|---|---|
| « singular causal positive HS-surface, homeomorphic to the sphere » (l.2176) | ✗ not assumed by the predicates or by their exclusivity (they are defined for every `SingularHSStructure`); proved of `HS²` (`hs2_thierryRegular`) |
| « disk », « annulus » | ⚠ DEC-293: open, `≃ₜ ℝ²` (`EuclideanSpace ℝ (Fin 2)`), resp. `≃ₜ Circle × ℝ` |
| (1) « connecting » | ⚠ reading: the closure of the annulus meets the closure of each disc |
| (1) « one past … to a future hyperbolic region » | ✓ exactly one of each (`hypRegions b = {V}`) |
| (2) « no past or no future hyperbolic region » | ⚠ DEC-293: and one hyperbolic region present, and (l.2219) at least one de Sitter region |
| (2) « BTZ-like singularity » | ✓ a link at `p̄` of type `.btzPast` or `.btzFuture` (l.872–876) |
| (2) « a disk with an extreme BTZ-like singularity removed » | ⚠ reading: `U = D ∖ {x}`, `D` an open disc, `x ∉ U` with a link of type `.extremeBTZ b` (l.886–891) |
| (3) « only one hyperbolic region, which is a singular hyperbolic sphere » | ✓ one region in all (`hypRegions b = {V}`, `hypRegions (!b) = ∅`); « singular hyperbolic sphere »: every point outside `V` is singular, proved (`IsBigBangCrunch.compl_subset_sing`), not assumed |
| (3) Big Bang / Big Crunch | ✓ `b = true` (future region) / `b = false` |
| (4) « one past … and one future BTZ-like singularity, extreme or not » | ⚠ reading: at least one of each (the most inclusive, so the stronger exclusivity result but the weaker conclusion for a classification; exact-one is the form of record of the theorem, DEC-388 (f)); past: `.btzPast` or `.extremeBTZ false`, future: `.btzFuture` or `.extremeBTZ true` (l.872–891) |
| « mutually exclusive » | ✓ `thierry_cases_pairwise_exclusive`, for every singular HS-structure |

## SCOPE (disclosed)

* **(a)** The theorem itself (that a singular causal positive HS-sphere is in one of the cases, and
  has at most one hyperbolic region of each sign) is not proved here. It is `GX.Thierry.thierry_of_circles` for `Σ`
  closed, connected, causal and `IsPositiveGlue`, every point over `dS²` of degree `2` of which has a link of
  non-trivial holonomy, the components of the non-isolated photons being given to be circles, and
  `GX.Thierry.thierry_of_input` given `GX.CompactOneManifoldInput`, a
  theorem (`GX.CompactOneManifold.compactOneManifoldInput`), instead.
* **(b)** The instances of cases (2), (3), (4) are not here: the BTZ-like HS-sphere
  (`GX.BBS.HSBTZSphere`) and the double of a hyperbolic triangle are T-bbs-thierry-realised; the
  white hole–black hole case is `GX.Lorentz.ThierryWhiteBlack` (the double of a de Sitter triangle).
* **(c)** The regions inherit `GX.BBS.HSRegions` SCOPE (a) (a degree-`0` point with a de Sitter
  link is in `dS²(Σ)`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## 1. Discs and annuli (DEC-293) -/

/-- **An open disc** (DEC-293): an open set homeomorphic to `ℝ²`. -/
def IsOpenDisk {M : Type*} [TopologicalSpace M] (U : Set M) : Prop :=
  IsOpen U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- **An open annulus** (DEC-293): an open set homeomorphic to `Circle × ℝ`. -/
def IsOpenAnnulus {M : Type*} [TopologicalSpace M] (U : Set M) : Prop :=
  IsOpen U ∧ Nonempty (U ≃ₜ Circle × ℝ)

/-! ## 2. The model: `ℍ²± ≃ₜ ℝ²`, `dS² ≃ₜ Circle × ℝ`, `∂ℍ²± ⊆ closure dS²` -/

namespace HS

/-- **`ℍ²₊ ≃ₜ ℝ²`**: the Klein disc (`GX.HS.hypPlusHomeomorph`) onto the plane. -/
def hypPlusHomeomorphPlane : piece 2 .hypPlus ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  hypPlusHomeomorph.trans Homeomorph.unitBall.symm

/-- **`ℍ²₋ ≃ₜ ℝ²`**, through the antipodal map. -/
def hypMinusHomeomorphPlane : piece 2 .hypMinus ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ((negHomeomorph : HS 2 ≃ₜ HS 2).subtype (p := fun σ => σ ∈ piece 2 .hypMinus)
    (q := fun σ => σ ∈ piece 2 .hypPlus) (fun σ => by
      show σ ∈ piece 2 .hypMinus ↔ -σ ∈ piece 2 .hypPlus
      rw [← neg_mem_hypMinus_iff, neg_neg])).trans hypPlusHomeomorphPlane

/-- `]−1, 1[ ≃ₜ ℝ`. -/
def iooNegOneOneHomeomorph : Ioo (-1 : ℝ) 1 ≃ₜ ℝ :=
  (Homeomorph.setCongr (by rw [Real.ball_eq_Ioo]; norm_num)).trans
    (Homeomorph.unitBall (E := ℝ)).symm

/-- **`dS² ≃ₜ Circle × ℝ`**: the de Sitter cylinder (`GX.HS.deSitterHomeomorph`). -/
def deSitterHomeomorphAnnulus : piece 2 .deSitter ≃ₜ Circle × ℝ :=
  deSitterHomeomorph.trans ((Homeomorph.prodComm _ _).trans
    (circleToPenrose.symm.prodCongr iooNegOneOneHomeomorph))

variable {d : ℕ}

/-- A ray with `‖x‖ = 1` is in the closure of `dSᵈ`: `(s t, x) ∈ dSᵈ` for `0 < s < 1`. -/
theorem mem_closure_deSitter_of_norm_snd {σ : HS d}
    (h : ‖(σ : Causal.Minkowski d).2‖ = 1) : σ ∈ closure (piece d .deSitter) := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
  set t := (σ : Causal.Minkowski d).1
  set x := (σ : Causal.Minkowski d).2
  have ht : |t| ≤ 1 := by
    have := max_abs_fst_norm_snd σ
    exact this ▸ le_max_left _ _
  have hf : Tendsto (fun s : ℝ => (s * t, x)) (𝓝[<] 1) (𝓝 (σ : Causal.Minkowski d)) := by
    have : Continuous fun s : ℝ => (s * t, x) := by fun_prop
    have h1 := this.tendsto 1
    rw [one_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hf ?_
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hev] with s hs
  have hst : |s * t| < 1 := by
    rw [abs_mul, abs_of_pos hs.1]
    calc s * |t| ≤ s * 1 := mul_le_mul_of_nonneg_left ht hs.1.le
      _ < 1 := by linarith [hs.2]
  refine ⟨⟨(s * t, x), mem_sphere_zero_iff_norm.2 ?_⟩, mem_deSitter_iff.2 ⟨hst, h⟩, rfl⟩
  rw [Prod.norm_mk, h, Real.norm_eq_abs, max_eq_right hst.le]

/-- **`∂ℍᵈ± ⊆ closure dSᵈ`**: a ray in neither `ℍᵈ₊` nor `ℍᵈ₋` is in the closure of `dSᵈ`. -/
theorem mem_closure_deSitter_of_notMem_hyp {σ : HS d} (hP : σ ∉ piece d .hypPlus)
    (hN : σ ∉ piece d .hypMinus) : σ ∈ closure (piece d .deSitter) := by
  refine mem_closure_deSitter_of_norm_snd ?_
  have hm := max_abs_fst_norm_snd σ
  by_contra hne
  have hlt : ‖(σ : Causal.Minkowski d).2‖ < 1 :=
    lt_of_le_of_ne (by
      have := le_max_right |(σ : Causal.Minkowski d).1| ‖(σ : Causal.Minkowski d).2‖
      rwa [hm] at this) hne
  have habs : |(σ : Causal.Minkowski d).1| = 1 := by
    rcases max_choice |(σ : Causal.Minkowski d).1| ‖(σ : Causal.Minkowski d).2‖ with h | h
    · rw [← h, hm]
    · rw [h] at hm; exact absurd hm hne
  rcases abs_eq (zero_le_one' ℝ) |>.1 habs with h1 | h1
  · exact hP (mem_hypPlus_iff.2 ⟨h1, hlt⟩)
  · exact hN (mem_hypMinus_iff.2 ⟨h1, hlt⟩)

end HS

/-- A set homeomorphic to a connected space is connected. -/
theorem isConnected_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] {S : Set X} (e : S ≃ₜ Y) : IsConnected S :=
  isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-! ## 3. The singularities and the cases -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)

/-- **A BTZ-like singularity** (l.872–876): a link at `p̄` of type `.btzPast` or `.btzFuture`. -/
def IsBTZLikeAt (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    (C.HasType .btzPast ∨ C.HasType .btzFuture)

/-- **An extreme BTZ-like singularity** (l.886–891): a link at `p̄` of type `.extremeBTZ b`. -/
def IsExtremeBTZLikeAt (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    ∃ b : Bool, C.HasType (.extremeBTZ b)

/-- **A past BTZ-like singularity, extreme or not** (l.873–874, l.889–891): a link at `p̄` of
type `.btzPast` or `.extremeBTZ false`. -/
def IsPastBTZLikeAt (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    (C.HasType .btzPast ∨ C.HasType (.extremeBTZ false))

/-- **A future BTZ-like singularity, extreme or not** (l.875–876, l.886–888): a link at `p̄` of
type `.btzFuture` or `.extremeBTZ true`. -/
def IsFutureBTZLikeAt (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    (C.HasType .btzFuture ∨ C.HasType (.extremeBTZ true))

/-- **At most one past and at most one future hyperbolic region** (l.2176–2177). -/
def AtMostOneHypRegion : Prop := ∀ b : Bool, (A.hypRegions b).Subsingleton

/-- **Case (1), causally regular** (l.2181–2182): a unique de Sitter region, an annulus, whose
closure meets the closures of the past and of the future hyperbolic region, each the only one of
its sign and a disc. -/
def ThierryRegular : Prop :=
  ∃ U Vm Vp : Set M, A.dsRegions = {U} ∧ A.hypRegions false = {Vm} ∧
    A.hypRegions true = {Vp} ∧ IsOpenAnnulus U ∧ IsOpenDisk Vm ∧ IsOpenDisk Vp ∧
    (closure U ∩ closure Vm).Nonempty ∧ (closure U ∩ closure Vp).Nonempty

/-- **The de Sitter regions of case (2)** (l.2184–2185): a disc containing a unique BTZ-like
singularity, or a disc with an extreme BTZ-like singularity `x ∉ U` removed. -/
def IsHoleRegion (U : Set M) : Prop :=
  (IsOpenDisk U ∧ ∃! x, x ∈ U ∧ A.IsBTZLikeAt x) ∨
    ∃ x, x ∉ U ∧ A.IsExtremeBTZLikeAt x ∧ IsOpenDisk (insert x U)

/-- **Case (2) as printed** (l.2184–2185), for comparison: no past or no future hyperbolic region,
every de Sitter region as in `IsHoleRegion`. -/
def ThierryHolesPrinted : Prop :=
  (A.hypRegions true = ∅ ∨ A.hypRegions false = ∅) ∧ ∀ U ∈ A.dsRegions, A.IsHoleRegion U

/-- **Case (2), interaction of black holes or white holes, reading of record (DEC-293)**: the
hyperbolic regions are all of one sign and there is one, there is at least one de Sitter region
(the proof's clause, l.2219), and every de Sitter region is as in `IsHoleRegion`. -/
def ThierryHoles : Prop :=
  ((A.hypRegions true = ∅ ∧ (A.hypRegions false).Nonempty) ∨
      (A.hypRegions false = ∅ ∧ (A.hypRegions true).Nonempty)) ∧
    A.dsRegions.Nonempty ∧ ∀ U ∈ A.dsRegions, A.IsHoleRegion U

/-- **Case (3) with the sign of its region** (l.2187–2189): no de Sitter region and a single
hyperbolic region in all, future (`b = true`, a Big Bang) or past (`b = false`, a Big Crunch). -/
def IsBigBangCrunch (b : Bool) : Prop :=
  A.dsRegions = ∅ ∧ A.hypRegions (!b) = ∅ ∧ ∃ V : Set M, A.hypRegions b = {V}

/-- **Case (3), Big Bang or Big Crunch.** -/
def ThierryBigBang : Prop := ∃ b : Bool, A.IsBigBangCrunch b

/-- **Case (4), a white hole with a black hole** (l.2191–2192): no hyperbolic region, a past and a
future BTZ-like singularity, extreme or not (at least one of each: the inclusive reading). -/
def ThierryWhiteBlack : Prop :=
  A.hypRegions true = ∅ ∧ A.hypRegions false = ∅ ∧ (∃ x, A.IsPastBTZLikeAt x) ∧
    ∃ y, A.IsFutureBTZLikeAt y

variable {A}

/-! ## 4. Exclusivity, and the reading of case (2) -/

/-- **The four cases are pairwise exclusive** (l.2177, under DEC-293), for every singular
HS-structure. -/
theorem thierry_cases_pairwise_exclusive :
    ¬ (A.ThierryRegular ∧ A.ThierryHoles) ∧ ¬ (A.ThierryRegular ∧ A.ThierryBigBang) ∧
      ¬ (A.ThierryRegular ∧ A.ThierryWhiteBlack) ∧ ¬ (A.ThierryHoles ∧ A.ThierryBigBang) ∧
      ¬ (A.ThierryHoles ∧ A.ThierryWhiteBlack) ∧ ¬ (A.ThierryBigBang ∧ A.ThierryWhiteBlack) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨U, Vm, Vp, -, hm, hp, -⟩, hh, -⟩
    rcases hh with ⟨h, -⟩ | ⟨h, -⟩
    · exact singleton_ne_empty Vp (hp.symm.trans h)
    · exact singleton_ne_empty Vm (hm.symm.trans h)
  · rintro ⟨⟨U, -, -, hU, -⟩, b, hds, -⟩
    exact singleton_ne_empty U (hU.symm.trans hds)
  · rintro ⟨⟨U, Vm, Vp, -, -, hp, -⟩, ht, -⟩
    exact singleton_ne_empty Vp (hp.symm.trans ht)
  · rintro ⟨⟨-, hds, -⟩, b, hds', -⟩
    exact hds.ne_empty hds'
  · rintro ⟨⟨hh, -⟩, ht, hf, -⟩
    rcases hh with ⟨-, hne⟩ | ⟨-, hne⟩
    · exact hne.ne_empty hf
    · exact hne.ne_empty ht
  · rintro ⟨⟨b, -, -, V, hV⟩, ht, hf, -⟩
    cases b
    · exact singleton_ne_empty V (hV.symm.trans hf)
    · exact singleton_ne_empty V (hV.symm.trans ht)

/-- **Big Bang and Big Crunch exclude each other.** -/
theorem isBigBangCrunch_true_false_exclusive :
    ¬ (A.IsBigBangCrunch true ∧ A.IsBigBangCrunch false) := by
  rintro ⟨⟨-, hf, -⟩, ⟨-, -, V, hV⟩⟩
  exact singleton_ne_empty V (hV.symm.trans hf)

/-- **DEC-293's case (2) is the printed one with the proof's « at least one de Sitter region »
(l.2219) and one hyperbolic region present.** -/
theorem thierryHoles_iff : A.ThierryHoles ↔
    A.ThierryHolesPrinted ∧ A.dsRegions.Nonempty ∧
      (A.hypRegions true ∪ A.hypRegions false).Nonempty := by
  constructor
  · rintro ⟨hh, hds, hU⟩
    refine ⟨⟨hh.imp And.left And.left, hU⟩, hds, ?_⟩
    rcases hh with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.mono subset_union_right
    · exact h.mono subset_union_left
  · rintro ⟨⟨hh, hU⟩, hds, ⟨V, hV⟩⟩
    refine ⟨?_, hds, hU⟩
    rcases hh with h | h
    · refine Or.inl ⟨h, V, ?_⟩
      rcases hV with hV | hV
      · rw [h] at hV; exact absurd hV (notMem_empty V)
      · exact hV
    · refine Or.inr ⟨h, V, ?_⟩
      rcases hV with hV | hV
      · exact hV
      · rw [h] at hV; exact absurd hV (notMem_empty V)

/-- **Read literally, case (2) contains case (3)**: a Big Bang or Big Crunch has no de Sitter
region and no hyperbolic region of one sign, so it satisfies the printed case (2) vacuously. -/
theorem IsBigBangCrunch.thierryHolesPrinted {b : Bool} (h : A.IsBigBangCrunch b) :
    A.ThierryHolesPrinted := by
  obtain ⟨hds, hnb, -⟩ := h
  refine ⟨?_, fun U hU => ?_⟩
  · cases b
    · exact Or.inl hnb
    · exact Or.inr hnb
  · rw [hds] at hU; exact absurd hU (notMem_empty U)

/-- **Case (3) is a singular hyperbolic sphere** (l.2188): every point outside its hyperbolic
region is singular. A regular point outside it would read in `∂ℍ²±`, hence (`∂ℍ²± ⊆ closure dS²`)
have regular de Sitter points near it, or in `ℍ²` of the other sign. -/
theorem IsBigBangCrunch.compl_subset_sing {b : Bool} {V : Set M} (h : A.IsBigBangCrunch b)
    (hV : A.hypRegions b = {V}) : Vᶜ ⊆ A.sing := by
  intro x hxV
  by_contra hx
  obtain ⟨hds, hnb, -⟩ := h
  have hcov : x ∈ support A.atlas := by rw [A.support_eq]; exact hx
  obtain ⟨e, he, hxe⟩ := mem_support.1 hcov
  have hhyp : ∀ b' : Bool, e x ∉ HS.piece 2 (hypPiece b') := by
    intro b' hb'
    have hxp : x ∈ A.hypPart b' := Or.inl ⟨e, he, hxe, hb'⟩
    by_cases hbb : b' = b
    · subst hbb
      have hU := sUnion_hypRegions (A := A) b'
      rw [hV, sUnion_singleton] at hU
      exact hxV (hU ▸ hxp)
    · have hb'' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb''
      have hmem : connectedComponentIn (A.hypPart (!b)) x ∈ A.hypRegions (!b) := ⟨x, hxp, rfl⟩
      rw [hnb] at hmem
      exact hmem
  have hcl := HS.mem_closure_deSitter_of_notMem_hyp (hhyp true) (hhyp false)
  obtain ⟨τ, hτt, hτd⟩ := mem_closure_iff.1 hcl e.target e.open_target (e.map_source hxe)
  have hy : e.symm τ ∈ A.dsPart :=
    Or.inl ⟨e, he, e.map_target hτt, by rwa [e.right_inv hτt]⟩
  have hmem : connectedComponentIn A.dsPart (e.symm τ) ∈ A.dsRegions := ⟨_, hy, rfl⟩
  rw [hds] at hmem
  exact hmem

/-! ## 5. `HS²` is in case (1) -/

theorem hypRegions_ofHSSurface_hs2 (b : Bool) :
    (ofHSSurface (HS 2)).hypRegions b = {HS.piece 2 (hypPiece b)} := by
  have hc : IsConnected (HS.piece 2 (hypPiece b)) := by
    cases b
    · exact isConnected_of_homeomorph HS.hypMinusHomeomorphPlane
    · exact isConnected_of_homeomorph HS.hypPlusHomeomorphPlane
  ext U
  simp only [hypRegions, hypPart_ofHSSurface_hs2, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

theorem dsRegions_ofHSSurface_hs2 :
    (ofHSSurface (HS 2)).dsRegions = {HS.piece 2 .deSitter} := by
  have hc : IsConnected (HS.piece 2 .deSitter) :=
    isConnected_of_homeomorph HS.deSitterHomeomorphAnnulus
  ext U
  simp only [dsRegions, dsPart_ofHSSurface_hs2, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

/-- **`HS²` is a singular causal positive HS-surface homeomorphic to the sphere, with at most one
hyperbolic region of each sign, in case (1)** (l.2181–2182): one de Sitter annulus `dS²` between
the discs `ℍ²₋` and `ℍ²₊`. -/
theorem hs2_thierryRegular :
    IsSingularHSSurface (HS 2) (ofHSSurface (HS 2)) ∧ Nonempty (HS 2 ≃ₜ Sph2) ∧
      (ofHSSurface (HS 2)).IsCausal ∧ (ofHSSurface (HS 2)).IsPositive ∧
      (ofHSSurface (HS 2)).IsPositiveGlue ∧ (ofHSSurface (HS 2)).AtMostOneHypRegion ∧
      (ofHSSurface (HS 2)).ThierryRegular := by
  set σ : HS 2 := HS.nullPt (circleToPenrose 1) with hσdef
  have hσ : σ ∈ HS.piece 2 .bdPlus := HS.nullPt_mem_bdPlus _
  have hσ' : -σ ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 hσ
  have hnot : ∀ {τ : HS 2} {P : HSPiece}, τ ∈ HS.piece 2 P → P ≠ .hypPlus → P ≠ .hypMinus →
      τ ∈ closure (HS.piece 2 .deSitter) := fun {τ P} hτ h1 h2 =>
    HS.mem_closure_deSitter_of_notMem_hyp
      (fun h => Set.disjoint_left.1 (HS.pairwise_disjoint_piece h1) hτ h)
      (fun h => Set.disjoint_left.1 (HS.pairwise_disjoint_piece h2) hτ h)
  refine ⟨isSingularHSSurface_ofHSSurface (HS 2), ⟨hs2HomeomorphSph2⟩,
    ⟨fun x hx => absurd hx (notMem_empty x), not_hasCCC_ofHSSurface_hs2⟩,
    fun x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x), ?_, ?_⟩
  · intro b
    rw [hypRegions_ofHSSurface_hs2]
    exact subsingleton_singleton
  · refine ⟨HS.piece 2 .deSitter, HS.piece 2 .hypMinus, HS.piece 2 .hypPlus,
      dsRegions_ofHSSurface_hs2, hypRegions_ofHSSurface_hs2 false, hypRegions_ofHSSurface_hs2 true,
      ⟨HS.isOpen_deSitter, ⟨HS.deSitterHomeomorphAnnulus⟩⟩,
      ⟨HS.isOpen_hypMinus, ⟨HS.hypMinusHomeomorphPlane⟩⟩,
      ⟨HS.isOpen_hypPlus, ⟨HS.hypPlusHomeomorphPlane⟩⟩, ⟨-σ, ?_, ?_⟩, ⟨σ, ?_, ?_⟩⟩
    · exact hnot hσ' (by decide) (by decide)
    · rw [HS.closure_hypMinus]; exact Or.inr hσ'
    · exact hnot hσ (by decide) (by decide)
    · rw [HS.closure_hypPlus]; exact Or.inr hσ

end SingularHSStructure

end GX
