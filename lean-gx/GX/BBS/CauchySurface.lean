import GX.BBS.FlatSheet
import GX.BBS.AdSLocTrans

/-!
# BBS § 6.4, the definitions: Cauchy surfaces and global hyperbolicity of a singular κ-spacetime (every κ), the disjointness of `I⁺(S)` and `I⁻(S)`, the printed form, and the instance (the slice `t = 0` of the flat sheet)

Target `T-bbs-s6-cauchy-defs` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-257 (a), DEC-260,
DEC-267 (b), DEC-269 (a)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.2448–2466. Imports
the strict `GX.BBS.FlatSheet` (the sheet of `X_0` as a regular κ = 0 structure, its Causality
`= Causal.minkowski 2`, the slice a lean-causal Cauchy surface; through it `GX.BBS.Achronal`,
`GX.BBS.SingularCausality`, lean-causal's `Causal.Cauchy`, `Causal.CauchyExtension`,
`Causal.Flat.Achronal`) and the strict `GX.BBS.AdSLocTrans` (transitivity near the diagonal at
κ < 0). DEC-33: no `Causal.*` import. 0 `sorry`, standard axioms only.

* **`bbsdef:space_like_surface_cauchy_surface`** — `colI_v1.tex:2450` — in the reading of
  DEC-269 (a) (delegated under DEC-213): `GX.SingularChartStructure.IsCauchySurfaceFor A C S`,
  every κ, every singular κ-structure `A`, every lean-causal Causality `C` with
  `C.toPrecausality = A.precausality` (a clause of the definition): `S` is a space-like surface
  (§ 6.2), acausal in both forms (FutPast's curves, `A.IsAcausal`; the relational form of `C`,
  `C.IsAcausal`, with `C.IsAchronal`), and meets every inextensible causal curve of `C` (lean-causal's
  `C.IsCauchySurface`, exactly once). The printed form is `…IsCauchySurfacePrinted`; the first
  implies the second (`…IsCauchySurfaceFor.isCauchySurfacePrinted`) and they are equivalent for
  every regular structure, κ ≤ 0 (`…isCauchySurfaceFor_iff_printed_of_regular`), and for every
  structure without interaction, κ ≤ 0, particles included
  (`GX.CauchyPrinted.isCauchySurfaceFor_iff_printed`, `GX.BBS.CauchyPrinted`). The sentence
  after the definition (l.2454): `…IsCauchySurfaceFor.disjoint_Iplus_Iminus`.
* **`bbsdef:singular_ads_spacetime_globally`** — `colI_v1.tex:2464` — in the reading of DEC-269 (a):
  `GX.SingularChartStructure.IsGloballyHyperbolic A` (some Causality `C` extending
  `A.precausality` and some Cauchy surface for it) and `…IsGloballyHyperbolicFor A C`; `C` is
  unique when it exists (`…causality_eq_of_toPrecausality_eq`), so the two agree
  (`…IsGloballyHyperbolic.isGloballyHyperbolicFor`, `…isGloballyHyperbolic_iff`).

Instance (§ 5): the slice `t = 0` of the flat sheet, `GX.sheetStructure_isCauchySurfaceFor_slice`,
`GX.sheetStructure_isGloballyHyperbolicFor`, `GX.sheetStructure_isGloballyHyperbolic`;
non-instance: the slice with the point `(1, 0)` added, `GX.sheetStructure_not_isCauchySurfaceFor_insert`.

> A space-like surface $S$ is a Cauchy surface if it is acausal and intersects every inextendible
> causal curve in $M$. (l.2451)

> Since a Cauchy surface is acausal, its future $I^+(S)$ and its past $I^-(S)$ are disjoint.
> (l.2454)

> A singular AdS spacetime is globally hyperbolic if it admits a Cauchy surface. (l.2465)

## Main declarations

* § 1 `IsCauchySurfaceFor`, `IsGloballyHyperbolicFor`, `IsGloballyHyperbolic`,
  `IsCauchySurfacePrinted`; `causality_eq_of_toPrecausality_eq`.
* § 2 `IsCauchySurfaceFor.disjoint_Iplus_Iminus` (`Disjoint (C.Iplus ⊤ S) (C.Iminus ⊤ S)`).
* § 3 `isCauchySurfaceFor_iff_meets`: « meets every inextensible causal curve » suffices, the
  uniqueness coming from the relational acausality along the curve (`CausalCurveIn.le_of_le`).
* § 4 the regular case (`A.sing = ∅`, κ ≤ 0): `IsAcausal.isAcausal_precausality`,
  `IsAcausal.isAchronal_precausality` (FutPast's acausality gives both relational clauses, chains
  reducing to single curves, `transGen_curveJoin_iff`), `isCauchySurfaceFor_iff_printed_of_regular`.
* § 5 the instance on `GX.sheetStructure`: `sheetStructure_isSpacelikeSurface_slice` (closed,
  edgeless by the intermediate value theorem on the time coordinate, locally acausal, `C¹`
  through `sheetChart` with `f u = (1, (0, u))`).

## Hypothesis checklist

| paper | here |
|---|---|
| « space-like surface » | ✓ `A.IsSpacelikeSurface` (§ 6.2, DEC-257) |
| « acausal » | ✓ both forms, DEC-269 (a): `A.IsAcausal` and `C.IsAcausal`, `C.IsAchronal`; equal to the curve form alone in the regular case (§ 4), and for κ ≤ 0 without interaction (`GX.BBS.CauchyPrinted`) |
| « intersects every inextendible causal curve in `M` » | ✓ lean-causal's `C.Inextensible ⊤`, for κ ≤ 0 the maximal causal curves of FutPast's `IsCurve` (`GX.InextensibleCurves.inextensible_iff`); « exactly once » is equivalent (§ 3) |
| the Causality of `M` | ✓ any `C` with `C.toPrecausality = A.precausality`, a clause; unique (§ 1) |
| « singular AdS spacetime » (l.2465) | ⚠ weakened: every κ, every singular κ-structure (DEC-214) |

## SCOPE (disclosed)

* **Reading (DEC-269 (a))**: the definition asks for FutPast's acausality and for the relational
  clauses. The two forms of the definition coincide when the structure is regular
  (`isCauchySurfaceFor_iff_printed_of_regular`) and, in `GX.BBS.CauchyPrinted`, for every structure
  without interaction, κ ≤ 0 (`GX.CauchyPrinted.isCauchySurfaceFor_iff_printed`): two curves meeting
  on a singular line concatenate (`GX.CauchyPrinted.isCurve_concat`). At an interaction `x ≪ x`
  (`GX.CauchyPrinted.isCurve_klt_const_iff`), so no Cauchy surface of record contains one.
  The relational form is what the sentence l.2454 uses.
* **Not here**: `bbsrem:ghnongh` (T-bbs-s6-ghnongh) and `bbsrem:defined_cauchy_surfaces_smooth`
  (`GX.CauchySmoothing.defined_cauchy_surfaces_smooth`);
  a globally hyperbolic singular AdS spacetime with a particle
  (`GX.exists_staticParticleCauchy_instance`, `GX.Lorentz`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] (A : SingularKStructure κ M)

/-! ## 1. The definitions, every κ -/

/-- **`bbsdef:space_like_surface_cauchy_surface`** (l.2451, DEC-269 (a)): `S` is a Cauchy surface
of the singular κ-structure `A` for the Causality `C` of `M`: `C` extends `A.precausality`, `S` is a
space-like surface, acausal for FutPast's causal curves and for `C` (no `x ≤ y`, `x ≠ y`, and no
`x ≪ y`, on `S`), and every inextensible causal curve of `C` meets `S` exactly once. -/
def IsCauchySurfaceFor (C : Causal.Causality M) (S : Set M) : Prop :=
  C.toPrecausality = A.precausality ∧ A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧
    C.IsAcausal S ∧ C.IsAchronal S ∧ C.IsCauchySurface S

/-- **`bbsdef:singular_ads_spacetime_globally`** for a given Causality `C` (l.2465): a Cauchy
surface exists. -/
def IsGloballyHyperbolicFor (C : Causal.Causality M) : Prop := ∃ S, A.IsCauchySurfaceFor C S

/-- The printed form of `bbsdef:space_like_surface_cauchy_surface` (l.2451), kept beside the
definition of record: a space-like surface, acausal for FutPast's curves, meeting every
inextensible causal curve of `C`. -/
def IsCauchySurfacePrinted (C : Causal.Causality M) (S : Set M) : Prop :=
  A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧
    ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → (c '' I ∩ S).Nonempty

/-- **`bbsdef:singular_ads_spacetime_globally`** (l.2465, DEC-269 (a)): `A` admits a Cauchy surface
for some Causality extending `A.precausality`. -/
def IsGloballyHyperbolic : Prop := ∃ (C : Causal.Causality M) (S : Set M), A.IsCauchySurfaceFor C S

variable {A}

/-- A lean-causal Causality is determined by its precausality. -/
theorem causality_eq_of_toPrecausality_eq {C C' : Causal.Causality M}
    (h : C.toPrecausality = C'.toPrecausality) : C = C' := by
  cases C; cases C'; cases h; rfl

/-- Global hyperbolicity does not depend on the Causality chosen. -/
theorem IsGloballyHyperbolic.isGloballyHyperbolicFor (h : A.IsGloballyHyperbolic)
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) :
    A.IsGloballyHyperbolicFor C := by
  obtain ⟨C', S, hS⟩ := h
  obtain rfl : C' = C := causality_eq_of_toPrecausality_eq (hS.1.trans hC.symm)
  exact ⟨S, hS⟩

/-- `IsGloballyHyperbolic` is `IsGloballyHyperbolicFor` some extending Causality. -/
theorem isGloballyHyperbolic_iff :
    A.IsGloballyHyperbolic ↔ ∃ C : Causal.Causality M,
      C.toPrecausality = A.precausality ∧ A.IsGloballyHyperbolicFor C := by
  constructor
  · rintro ⟨C, S, hS⟩
    exact ⟨C, hS.1, S, hS⟩
  · rintro ⟨C, -, S, hS⟩
    exact ⟨C, S, hS⟩

/-- The definition of record implies the printed one. -/
theorem IsCauchySurfaceFor.isCauchySurfacePrinted {C : Causal.Causality M} {S : Set M}
    (h : A.IsCauchySurfaceFor C S) : A.IsCauchySurfacePrinted C S :=
  ⟨h.2.1, h.2.2.1, fun I c hc => (h.2.2.2.2.2 I c hc).exists⟩

/-! ## 2. The sentence after the definition -/

/-- **l.2454**: the future `I⁺(S)` and the past `I⁻(S)` of a Cauchy surface are disjoint
(`C.lt` is transitive and `S` is achronal for `C`). -/
theorem IsCauchySurfaceFor.disjoint_Iplus_Iminus {C : Causal.Causality M} {S : Set M}
    (h : A.IsCauchySurfaceFor C S) : Disjoint (C.Iplus ⊤ S) (C.Iminus ⊤ S) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, hxy⟩ ⟨x', hx', hyx'⟩
  exact h.2.2.2.2.1 x hx x' hx' (C.lt_trans hxy hyx')

/-! ## 3. The printed form -/

/-- **« intersects » suffices**: a Cauchy surface is the same as the first five clauses and a
non-empty intersection with every inextensible causal curve; uniqueness of the intersection point
is the relational acausality along the curve. -/
theorem isCauchySurfaceFor_iff_meets {C : Causal.Causality M} {S : Set M} :
    A.IsCauchySurfaceFor C S ↔
      (C.toPrecausality = A.precausality ∧ A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧
        C.IsAcausal S ∧ C.IsAchronal S) ∧
      ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → (c '' I ∩ S).Nonempty := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, fun I c hc => (h6 I c hc).exists⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, h5, fun I c hc => ?_⟩
    obtain ⟨x, hx⟩ := h6 I c hc
    refine ⟨x, hx, fun y hy => ?_⟩
    obtain ⟨⟨s, hs, rfl⟩, hxS⟩ := hx
    obtain ⟨⟨t, ht, rfl⟩, hyS⟩ := hy
    rcases le_total s t with hst | hts
    · exact (h4 _ hxS _ hyS (hc.1.le_of_le hs ht hst)).symm
    · exact h4 _ hyS _ hxS (hc.1.le_of_le ht hs hts)

/-! ## 4. The regular case: the relational clauses follow from FutPast's acausality -/

/-- `KLt κ` is irreflexive on `X_κ`. -/
theorem not_klt_self_of_mem {a : KAmb 2} (ha : a ∈ kModel κ 2) : ¬ KLt κ a a := by
  rintro ⟨-, hm, -⟩
  have h1 : kForm κ a = 1 := ha
  rw [kPolar_self, h1, one_smul, sub_self] at hm
  simp [kMetric] at hm

/-- **Regular case, causal**: with no singular point and `KLe κ` transitive near the diagonal,
FutPast's acausality gives the relational acausality of `A.precausality` (a chain is one curve). -/
theorem IsAcausal.isAcausal_precausality (hA : A.sing = ∅)
    (hT : IsLocTrans κ (KLe κ)) {S : Set M} (hS : A.IsAcausal S) :
    ∀ x ∈ S, ∀ y ∈ S, A.precausality.le ⊤ x y → x = y := by
  intro x hx y hy hxy
  have hn : ∀ z, ¬ A.IsSingLinePoint z := fun z hz => by
    have := hz.1; rw [hA] at this; exact this
  obtain ⟨γ, hγ, -, rfl, rfl⟩ :=
    (A.transGen_curveJoin_iff (isKInvariant_kle κ) hT hn).1 hxy
  by_contra hne
  exact hS γ hγ (fun _ _ => trivial) hx hy ⟨1, ⟨zero_le_one, le_rfl⟩, Ne.symm hne⟩

/-- **Regular case, chronological**: with no singular point and `KLt κ` transitive near the
diagonal, FutPast's acausality gives the achronality of `A.precausality`: a time-like curve with
ends on `S` is constant, and `KLt κ` is irreflexive. -/
theorem IsAcausal.isAchronal_precausality (hA : A.sing = ∅)
    (hT : IsLocTrans κ (KLt κ)) {S : Set M} (hS : A.IsAcausal S) :
    ∀ x ∈ S, ∀ y ∈ S, ¬ A.precausality.lt ⊤ x y := by
  intro x hx y hy hxy
  have hn : ∀ z, ¬ A.IsSingLinePoint z := fun z hz => by
    have := hz.1; rw [hA] at this; exact this
  obtain ⟨γ, hγ, -, rfl, rfl⟩ :=
    (A.transGen_curveJoin_iff (isKInvariant_klt κ) hT hn).1 hxy
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0 := by
    intro s hs
    by_contra hne
    exact hS γ (hγ.mono fun _ _ => KLt.kle) (fun _ _ => trivial) hx hy ⟨s, hs, hne⟩
  obtain ⟨e, -, ε, hε, hw⟩ := hγ.2.1 0 h0 (by rw [hA]; exact notMem_empty _)
  set u := min (ε / 2) 1
  have hu0 : 0 < u := lt_min (by linarith) one_pos
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, min_le_right _ _⟩
  have hu : u ∈ parWin 0 ε := ⟨⟨by linarith, by linarith [min_le_left (ε / 2) 1]⟩, huI⟩
  have hk := (hw 0 ⟨⟨by linarith, by linarith⟩, h0⟩).2 u hu hu0
  rw [hconst u huI] at hk
  exact not_klt_self_of_mem (e (γ 0)).2 hk

/-- `KLe κ` is transitive near the diagonal for every `κ ≤ 0`. -/
theorem isLocTrans_kle_of_nonpos (hκ : κ ≤ 0) : IsLocTrans κ (KLe κ) := by
  rcases hκ.lt_or_eq with h | rfl
  · exact isLocTrans_kle_neg h
  · exact isLocTrans_kle_zero

/-- `KLt κ` is transitive near the diagonal for every `κ ≤ 0`. -/
theorem isLocTrans_klt_of_nonpos (hκ : κ ≤ 0) : IsLocTrans κ (KLt κ) := by
  rcases hκ.lt_or_eq with h | rfl
  · exact isLocTrans_klt_neg h
  · exact isLocTrans_klt_zero

/-- **In a regular structure, κ ≤ 0, the definition of record is the printed one.** -/
theorem isCauchySurfaceFor_iff_printed_of_regular (hκ0 : κ ≤ 0) (hκ : HasChords κ) (hA : A.sing = ∅)
    {S : Set M} :
    A.IsCauchySurfaceFor (A.regularCausality hκ hA) S ↔
      A.IsCauchySurfacePrinted (A.regularCausality hκ hA) S := by
  rw [isCauchySurfaceFor_iff_meets]
  constructor
  · rintro ⟨⟨-, h2, h3, -, -⟩, h6⟩
    exact ⟨h2, h3, h6⟩
  · rintro ⟨h2, h3, h6⟩
    exact ⟨⟨rfl, h2, h3, h3.isAcausal_precausality hA (isLocTrans_kle_of_nonpos hκ0),
      h3.isAchronal_precausality hA (isLocTrans_klt_of_nonpos hκ0)⟩, h6⟩

end SingularChartStructure

/-! ## 5. The instance: the slice `t = 0` of the flat sheet -/

section Instance

/-- The slice `t = 0` of the sheet is closed. -/
theorem isClosed_sheet_slice : IsClosed {p : 𝕄 | p.1 = 0} :=
  isClosed_eq continuous_fst continuous_const

/-- **The slice is edgeless** in `sheetStructure`: a causal curve from `I⁻(x)` to `I⁺(x)` has
ends of negative and positive time, so meets `t = 0`. -/
theorem sheetStructure_isEdgeless_slice : sheetStructure.IsEdgeless {p : 𝕄 | p.1 = 0} := by
  refine ⟨(sheetStructure_isAcausal_slice.isAchronal).isLocallyAchronal, fun x hx => ?_⟩
  refine ⟨univ, univ_mem, ?_⟩
  rintro γ hγ - ⟨γ₀, hγ₀, -, e0, e1⟩ ⟨γ₁, hγ₁, -, f0, f1⟩
  have hx0 : x.1 = 0 := hx
  have hneg : (γ 0).1 < 0 := by
    have h := Causal.minkowski_lt_top_iff.1 (sheet_lt_top_of_isCurve hγ₀)
    rw [e0, e1] at h
    linarith [norm_nonneg (x.2 - (γ 0).2)]
  have hpos : 0 < (γ 1).1 := by
    have h := Causal.minkowski_lt_top_iff.1 (sheet_lt_top_of_isCurve hγ₁)
    rw [f0, f1] at h
    linarith [norm_nonneg ((γ 1).2 - x.2)]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one
    (continuous_fst.comp_continuousOn hγ.1) ⟨hneg.le, hpos.le⟩
  exact ⟨s, hs, hs0⟩

/-- **The slice is a `C¹` embedded space-like surface**: `u ↦ (1, (0, u))` in `sheetChart`. -/
theorem sheetStructure_isSpacelikeC1_slice :
    sheetStructure.IsSpacelikeC1 ({p : 𝕄 | p.1 = 0} ∩ sheetStructure.singᶜ) := by
  intro x _ e he _
  change e ∈ ({sheetChart} : Set _) at he
  rw [mem_singleton_iff] at he
  subst he
  set f : EuclideanSpace ℝ (Fin 2) → KAmb 2 := fun u => (1, (0, u))
  have hf : ∀ u, HasFDerivAt f (((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).prod
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) u := fun u =>
    (hasFDerivAt_const 1 u).prodMk ((hasFDerivAt_const 0 u).prodMk (hasFDerivAt_id u))
  have hcf : Continuous f := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  refine ⟨univ, univ_mem, by simp [sheetChart], univ, isOpen_univ, f,
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn, ?_, ?_, ?_⟩
  · exact (Function.LeftInverse.isEmbedding (f := fun q : KAmb 2 => q.2.2) (g := f)
      (fun _ => rfl) (continuous_snd.comp continuous_snd) hcf).comp
      Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨((0 : ℝ), u), ⟨⟨rfl, notMem_empty _⟩, trivial⟩, rfl⟩
    · rintro ⟨y, ⟨⟨h0, -⟩, -⟩, rfl⟩
      have h0' : y.1 = 0 := h0
      exact ⟨y.2, trivial, by
        show ((1 : ℝ), ((0 : ℝ), y.2)) = (sheetChart y : KAmb 2)
        rw [sheetChart_apply, ← h0']⟩
  · intro u _ v hv
    rw [(hf u).fderiv]
    simp [kMetric, Causal.Flat.minkQ, hv]

/-- **Instance: the slice `t = 0` is a space-like surface** of `sheetStructure`. -/
theorem sheetStructure_isSpacelikeSurface_slice :
    sheetStructure.IsSpacelikeSurface {p : 𝕄 | p.1 = 0} :=
  ⟨isClosed_sheet_slice, sheetStructure_isEdgeless_slice,
    sheetStructure_isAcausal_slice.isLocallyAcausal, sheetStructure_isSpacelikeC1_slice⟩

/-- **Instance of `bbsdef:space_like_surface_cauchy_surface`**: the slice `t = 0` of the flat sheet
is a Cauchy surface of `sheetStructure` for `sheetCausality`. -/
theorem sheetStructure_isCauchySurfaceFor_slice :
    sheetStructure.IsCauchySurfaceFor sheetCausality {p : 𝕄 | p.1 = 0} :=
  ⟨rfl, sheetStructure_isSpacelikeSurface_slice, sheetStructure_isAcausal_slice,
    sheetStructure_isAcausal_slice.isAcausal_precausality rfl isLocTrans_kle_zero,
    sheetStructure_isAcausal_slice.isAchronal_precausality rfl isLocTrans_klt_zero,
    sheetCausality_isCauchySurface_slice⟩

/-- **Instance of `bbsdef:singular_ads_spacetime_globally`**, for the Causality `sheetCausality`. -/
theorem sheetStructure_isGloballyHyperbolicFor :
    sheetStructure.IsGloballyHyperbolicFor sheetCausality :=
  ⟨_, sheetStructure_isCauchySurfaceFor_slice⟩

/-- **Instance of `bbsdef:singular_ads_spacetime_globally`.** -/
theorem sheetStructure_isGloballyHyperbolic : sheetStructure.IsGloballyHyperbolic :=
  ⟨_, _, sheetStructure_isCauchySurfaceFor_slice⟩

/-- **Non-instance**: adding the point `(1, 0)` to the slice breaks acausality, `(0, 0) ≤ (1, 0)`. -/
theorem sheetStructure_not_isCauchySurfaceFor_insert :
    ¬ sheetStructure.IsCauchySurfaceFor sheetCausality
      (insert ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) {p : 𝕄 | p.1 = 0}) := by
  rintro ⟨-, -, -, h, -⟩
  have hle : sheetCausality.le ⊤ (0 : 𝕄) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
    rw [sheetCausality_eq_minkowski, Causal.minkowski_le_top_iff]
    simp
  have := h 0 (Or.inr rfl) _ (Or.inl rfl) hle
  have h1 := congrArg Prod.fst this
  simp at h1

end Instance

end GX
