import GX.BBS.KStructureQuotient
import GX.BBS.HSIsotropicOrient
import GX.BBS.RestrictOpen
import GX.BBS.HSPositive

/-!
# Quotients of singular HS-structures, and a Misner-type de Sitter surface with a closed null leaf

Research target `T-bbs-hs-quotient-misner` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N30
§ 2), BBS § 5.2, `papers/bbs/legacy/labeled/colI_v1.tex` l.2044 and the Misner identification of
l.1349–1355. No ledger label of its own: **not marked**. 0 `sorry`. The quotient of record is
DEC-281's: `SingularChartStructure.quotient` (KStructureQuotient) through the field-for-field
identification of `SingularHSStructure M` with `SingularChartStructure (lorentz 2) (HS 2) M`.

> By assumption, $T$ contains no CCC. Hence, according to Poincaré-Bendixson Theorem: (l.2044)
>
> Glue its two boundary components $S_1$, $S_2$ by an AdS-isometry fixing $c$ pointwise.
> (l.1353–1354)

## Main declarations

* **(i) The bridge.** `GX.SingularHSStructure.toChart`, `GX.SingularHSStructure.ofChart`, mutually
  inverse by `rfl` (`…ofChart_toChart`, `…toChart_ofChart`, `…chartEquiv`); the two `IsIso` are one
  definition (`…isIso_toChart_iff`, `…isIso_ofChart_iff`, `Iff.rfl`); `restrictTo` is
  `restrictOpens` (`…toChart_restrictTo`, `…ofChart_restrictOpens`); `regDeSitter` and `regOpens`
  read through it (`…regDeSitter_ofChart`, `…regOpens_toChart`). So `KStructureQuotient`,
  `KStructureGlue` and `KStructureFamilyGlue` apply to HS-structures as they stand.
* **(ii) The quotient.** `GX.SingularHSStructure.IsQuotientAction`, `…quotient` (DEC-281),
  `orbitMk` a local HS-isomorphism (`…isIso_quotient_of_coe_eq`, `…exists_isIso_quotient`,
  `…exists_isIso_quotient_of_free`), Hausdorff under gx's `IsProperlyDiscontinuous`
  (`…IsQuotientAction.t2Space`). Transport: future causal curves and the oriented leaf relation
  descend along any map which is a local HS-isomorphism at every regular point
  (`…IsFutureCausalCurve.map_of_locally`, `…IsoFutArc.map_of_locally`,
  `…IsoFutLeafRel.map_of_locally`), hence to the quotient (`…IsFutureCausalCurve.quotient`,
  `…IsoFutLeafRel.quotient`).
* **(iii) The instance.** `B_ζ = HS.boost 1 ζ` (the boost of the plane `e₀, e₂`, fixing `e₁`),
  `v = x₀ + x₂` (`GX.dsMisnerV`, `GX.dsMisnerV_boost`: `v ∘ B_ζ = e^ζ v`),
  `Ω = {σ ∈ dS² : v(dsHat σ) > 0}` (`GX.dsMisnerOmega`, open, `B`-invariant),
  `Multiplicative ℤ` acting on `Ω` by `B_{nζ} = B_ζⁿ` (`GX.DSMisner`, `…val_smul_eq_zpow`);
  `log v ∘ dsHat` is equivariant with the translation by `ζ` (`GX.DSMisner.logV_smul`), so the
  action is free and properly discontinuous (`…smul_free`, `…smul_disc`,
  `…properlyDiscontinuousSMul`, `…isProperlyDiscontinuous`). `GX.isQuotientAction_dsMisner`,
  `GX.dsMisnerQuotient` (the quotient of `HS²`'s structure restricted to `Ω`), regular
  (`GX.dsMisnerQuotient_sing`), Hausdorff (`GX.t2Space_dsMisnerOrbits`), an HS-surface
  (`GX.isHSSurface_dsMisnerQuotient`), `orbitMk` a local HS-isomorphism everywhere.
* **(iv) The closed null leaf.** The half-leaf `s ↦ [(s, 1, s)]`, `s > 0`, of `isoLeaf 1 [(0,1,0)]`
  (`GX.dsMisnerLeaf`, `GX.dsHat_dsMisnerLeaf`; it meets `Ω` exactly for `s > 0`:
  `GX.dsMisnerLeaf_mem_iff`) is mapped by `B_a` to itself, `s ↦ e^a s`
  (`GX.boost_one_smul_dsMisnerLeaf`). `r ↦ [(e^{ζr}, 1, e^{ζr})]` is a closed causal curve of the
  quotient (`GX.isClosedCausalCurve_dsMisnerLoop`). The future arcs along the leaf
  (`GX.dsMisner_isoFutArc`) descend to an oriented leaf relation which is not antisymmetric
  (`GX.dsMisnerQuotient_isoFutLeafRel_cycle`), they meet the hypotheses of
  `hasCCC_of_isoFutArc_cycle` (`GX.dsMisnerQuotient_isoFutArc_cycle`, through
  `GX.exists_ne_step_of_transGen`), and it fires (`GX.dsMisnerQuotient_hasCCC`).

## Hypothesis checklist

| roadmap / N30 § 2 | here |
|---|---|
| the quotient of record (DEC-281) | ✓ `SingularHSStructure.quotient := ofChart (A.toChart.quotient Γ h)` |
| `ζ > 0` | ✓ `0 < ζ`; freeness and proper discontinuity are proved for `ζ > 0` only (`ζ < 0` is not treated) |
| `B_ζ` the boost of the plane `e₀, e₁` fixing `e₂`, `v = x₀ + x₁`, the half-leaf `[(s/2, s/2, 1)]` | ⚠ the same up to conjugation by a spatial rotation of `SO₀(1,2)` (SCOPE (a)): `B_ζ = HS.boost 1 ζ` (plane `e₀, e₂`, fixing `e₁`), `v = x₀ + x₂`, the half-leaf `[(s, 1, s)] = isoCurve 1 [(0,1,0)] s` (so `ε = 1`, `isoDir 1 [(0,1,0)] = (1, 0, 1)`, library lemma `isoBasePt_add_smul`); the roadmap leaves the signs to the closer |
| `Ω` open, `B_ζ`-invariant | ✓ `dsMisnerOmega`, `boost_one_smul_mem_dsMisnerOmega` |
| free and properly discontinuous | ✓ both halves of gx's `IsProperlyDiscontinuous`, through mathlib's `ProperlyDiscontinuousSMul` on the locally compact Hausdorff `Ω` |
| « a regular Hausdorff HS-surface » | ✓ `sing = ∅`, `T2Space`, `IsHSSurface` of its regular part |
| `HasCCC` | ✓ an explicit closed causal curve, and separately through `hasCCC_of_isoFutArc_cycle` |
| `x ≠ y` with `IsoFutLeafRel` both ways | ✓ `x = [(1,1,1)]`, `y = [(e^{ζ/2}, 1, e^{ζ/2})]` |

## SCOPE (disclosed)

* **(a) Readings.** The axes. The rotation `R : (t, x, y) ↦ (t, −y, x)` lies in `SO₀(1,2)` and
  sends `e₂` to `−e₁`. Conjugating by `R` takes the boost `HS.boost 1 ζ` of the plane `e₀, e₂` to
  the boost of the plane `e₀, e₁` along `−e₁`, i.e. the `e₀, e₁` boost of rapidity `−ζ`, which
  generates the same group `⟨B_ζ⟩`. Under `R`, `v = x₀ + x₂` becomes `v ∘ R⁻¹ = x₀ − x₁` (the
  roadmap's alternative null coordinate), and the half-leaf `[(s, 1, s)]` becomes `[(s, −s, 1)]`.
  This conjugation is argued here, not formalized: the file's instance is the `e₀, e₂` one.
  A closed causal curve is HSCausal's (`1`-periodic, non-constant, future causal).
* **(b) Nothing printed is asserted or refuted.** The instance shows that the hypothesis
  « `T` contains no CCC » (l.2044), carried as `¬ A.HasCCC` by `isoLeafOrder`, does real work: on
  `Ω/⟨B_ζ⟩` the oriented leaf relation is a preorder which is not a partial order.
* **(c) Not here.** The topology of the quotient beyond Hausdorffness (compactness, its type as a
  surface: not examined); that the leaf `isoFolLeaf` of `[(1,1,1)]` in the quotient is exactly the
  image of the half-leaf (only `Ω ∩ isoLeaf 1 [(0,1,0)] = {s > 0}` is proved,
  `dsMisnerLeaf_mem_iff`); a `Causality` on the quotient.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.KStructureQuotient`, `GX.BBS.HSIsotropicOrient`, `GX.BBS.RestrictOpen`,
`GX.BBS.HSPositive`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The bridge: singular HS-structures are singular `(SO₀(1,2), HS²)`-chart structures -/

namespace SingularHSStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **A singular HS-structure as a singular `(SO₀(1,2), HS²)`-chart structure**: the same four
fields. -/
def toChart (A : SingularHSStructure M) :
    SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M where
  sing := A.sing
  atlas := A.atlas
  compatible := A.compatible
  support_eq := A.support_eq

/-- **A singular `(SO₀(1,2), HS²)`-chart structure as a singular HS-structure**: the same four
fields. -/
def ofChart (B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M) :
    SingularHSStructure M where
  sing := B.sing
  atlas := B.atlas
  compatible := B.compatible
  support_eq := B.support_eq

@[simp] theorem toChart_sing (A : SingularHSStructure M) : A.toChart.sing = A.sing := rfl

@[simp] theorem toChart_atlas (A : SingularHSStructure M) : A.toChart.atlas = A.atlas := rfl

@[simp] theorem ofChart_sing (B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M) :
    (ofChart B).sing = B.sing := rfl

@[simp] theorem ofChart_atlas (B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M) :
    (ofChart B).atlas = B.atlas := rfl

@[simp] theorem ofChart_toChart (A : SingularHSStructure M) : ofChart A.toChart = A := rfl

@[simp] theorem toChart_ofChart (B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M) :
    (ofChart B).toChart = B := rfl

/-- **The bridge as an equivalence** of the two types of structures on `M`. -/
def chartEquiv : SingularHSStructure M ≃ SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M where
  toFun := toChart
  invFun := ofChart
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The two notions of isomorphism agree** (the same definition). -/
theorem isIso_toChart_iff {A : SingularHSStructure M} {B : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N} : A.toChart.IsIso B.toChart φ ↔ A.IsIso B φ :=
  Iff.rfl

theorem isIso_ofChart_iff {A : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M}
    {B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) N}
    {φ : OpenPartialHomeomorph M N} : (ofChart A).IsIso (ofChart B) φ ↔ A.IsIso B φ :=
  Iff.rfl

/-- **The two restrictions to an open set agree**: `restrictTo` (HSPositive) is `restrictOpens`
(RestrictOpen). -/
theorem toChart_restrictTo (A : SingularHSStructure M) (U : TopologicalSpace.Opens M) :
    (A.restrictTo U).toChart = A.toChart.restrictOpens U :=
  rfl

theorem ofChart_restrictOpens (B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M)
    (U : TopologicalSpace.Opens M) : ofChart (B.restrictOpens U) = (ofChart B).restrictTo U :=
  rfl

/-- **The regular de Sitter part, read through the bridge.** -/
theorem regDeSitter_ofChart (B : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) M) :
    (ofChart B).regDeSitter = {x | ∃ e ∈ B.atlas, x ∈ e.source ∧ e x ∈ HS.piece 2 .deSitter} :=
  rfl

theorem regOpens_toChart (A : SingularHSStructure M) : A.toChart.regOpens = A.regOpens := rfl

/-! ## 2. The quotient of a singular HS-structure (DEC-281) -/

variable {Γ : Type*} [Group Γ] [MulAction Γ M] [ContinuousConstSMul Γ M]

variable (Γ) in
/-- **The hypotheses of the quotient**, those of `SingularChartStructure.IsQuotientAction` read
through the bridge. -/
abbrev IsQuotientAction (A : SingularHSStructure M) : Prop := A.toChart.IsQuotientAction Γ

variable (A : SingularHSStructure M)

variable (Γ) in
/-- **The quotient of a singular HS-structure** by a group of HS-isomorphisms (DEC-281):
`SingularChartStructure.quotient` through the bridge. -/
def quotient (h : A.IsQuotientAction Γ) : SingularHSStructure (Orbits Γ M) :=
  ofChart (A.toChart.quotient Γ h)

variable {A}

@[simp] theorem quotient_sing (h : A.IsQuotientAction Γ) :
    (A.quotient Γ h).sing = orbitMk Γ '' A.sing := rfl

theorem toChart_quotient (h : A.IsQuotientAction Γ) :
    (A.quotient Γ h).toChart = A.toChart.quotient Γ h := rfl

/-- **`orbitMk` is a local HS-isomorphism**: every open partial homeomorphism which is `orbitMk`
is an HS-isomorphism of `A` with the quotient. -/
theorem isIso_quotient_of_coe_eq (h : A.IsQuotientAction Γ)
    (ψ : OpenPartialHomeomorph M (Orbits Γ M)) (hψ : (ψ : M → Orbits Γ M) = orbitMk Γ) :
    A.IsIso (A.quotient Γ h) ψ :=
  SingularChartStructure.isIso_quotient_of_coe_eq h ψ hψ

theorem exists_isIso_quotient (h : A.IsQuotientAction Γ) {x : M} (hx : x ∉ A.sing) :
    ∃ ψ : OpenPartialHomeomorph M (Orbits Γ M), x ∈ ψ.source ∧
      (ψ : M → Orbits Γ M) = orbitMk Γ ∧ A.IsIso (A.quotient Γ h) ψ :=
  SingularChartStructure.exists_isIso_quotient h hx

theorem exists_isIso_quotient_of_free (h : A.IsQuotientAction Γ)
    (hfree : ∀ (γ : Γ) (x : M), γ • x = x → γ = 1) (x : M) :
    ∃ ψ : OpenPartialHomeomorph M (Orbits Γ M), x ∈ ψ.source ∧
      (ψ : M → Orbits Γ M) = orbitMk Γ ∧ A.IsIso (A.quotient Γ h) ψ :=
  SingularChartStructure.exists_isIso_quotient_of_free h hfree x

/-- **The quotient is Hausdorff** under gx's `IsProperlyDiscontinuous`. -/
theorem IsQuotientAction.t2Space (h : A.IsQuotientAction Γ)
    (hpd : IsProperlyDiscontinuous Γ M) : T2Space (Orbits Γ M) :=
  SingularChartStructure.IsQuotientAction.t2Space h hpd

/-! ### Transport along a local isomorphism -/

/-- **Future causal curves push forward along a map which is, at every regular point, a local
HS-isomorphism.** -/
theorem IsFutureCausalCurve.map_of_locally {B : SingularHSStructure N} {π : M → N}
    (hπc : Continuous π)
    (hπ : ∀ z ∉ A.sing, ∃ ψ : OpenPartialHomeomorph M N, z ∈ ψ.source ∧ (ψ : M → N) = π ∧
      A.IsIso B ψ)
    {γ : ℝ → M} (hγ : A.IsFutureCausalCurve γ) : B.IsFutureCausalCurve (π ∘ γ) := by
  refine ⟨hπc.comp hγ.1, fun s => ?_⟩
  obtain ⟨e, he, ε, hε, h⟩ := hγ.2 s
  have hse : γ s ∈ e.source := (h s ⟨by linarith, by linarith⟩).1
  have hzA : γ s ∉ A.sing := by
    have : γ s ∈ support A.atlas := mem_support.2 ⟨e, he, hse⟩
    rwa [A.support_eq] at this
  obtain ⟨ψ, hzψ, hψπ, hψ⟩ := hπ (γ s) hzA
  have hzB : π (γ s) ∉ B.sing := by rw [← hψπ, hψ.1 _ hzψ]; exact hzA
  obtain ⟨e', he', hze'⟩ := B.exists_chart hzB
  obtain ⟨g, hg⟩ := hψ.2 _ hzψ hzA e he hse e' he' (by rw [hψπ]; exact hze')
  have hW : ∀ᶠ y in 𝓝 (γ s), π y ∈ e'.source ∧ e' (π y) = g • e y := by
    filter_upwards [hπc.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hze'), hg]
      with y h1 h2
    exact ⟨h1, by rw [← hψπ]; exact h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hγ.1.continuousAt.preimage_mem_nhds hW)
  have hmem : ∀ a ∈ Ioo (s - min ε δ) (s + min ε δ), a ∈ Ioo (s - ε) (s + ε) ∧
      (π (γ a) ∈ e'.source ∧ e' (π (γ a)) = g • e (γ a)) := fun a ha =>
    ⟨⟨by linarith [min_le_left ε δ, ha.1], by linarith [min_le_left ε δ, ha.2]⟩,
      hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.2 ⟨by linarith [min_le_right ε δ, ha.1], by linarith [min_le_right ε δ, ha.2]⟩)⟩
  refine ⟨e', he', min ε δ, lt_min hε hδ, fun s₁ hs₁ => ⟨(hmem s₁ hs₁).2.1, fun s₂ hs₂ h12 => ?_⟩⟩
  simp only [Function.comp_apply]
  rw [(hmem s₁ hs₁).2.2, (hmem s₂ hs₂).2.2, dsLe_smul_iff]
  exact (h s₁ (hmem s₁ hs₁).1).2 s₂ (hmem s₂ hs₂).1 h12

/-- **Future arcs push forward to oriented leaf chains along a map which is, at every regular
point, a local HS-isomorphism.** -/
theorem IsoFutArc.map_of_locally {B : SingularHSStructure N} {π : M → N} {ε : ℝ} {x y : M}
    (hε : ε ^ 2 = 1)
    (hπ : ∀ z ∉ A.sing, ∃ ψ : OpenPartialHomeomorph M N, z ∈ ψ.source ∧ (ψ : M → N) = π ∧
      A.IsIso B ψ)
    (h : A.IsoFutArc ε x y) : B.IsoFutLeafRel ε (π x) (π y) := by
  obtain ⟨e, he, hd, c, a, b, hab, hcc, rfl, rfl, hl, hle⟩ := h
  refine rel_of_local_Icc (R := B.IsoFutLeafRel ε) (f := fun t => π (c t))
    (fun h₁ h₂ => isoFutLeafRel_trans h₁ h₂) hab (fun t₀ ht₀ => ?_)
  have hz := hl t₀ ht₀
  have hzd : e (c t₀) ∈ HS.piece 2 .deSitter := isoLeaf_subset_deSitter hε hd hz.2
  have hzA : c t₀ ∉ A.sing := ((A.mem_regDeSitter_iff).1 ⟨e, he, hz.1, hzd⟩).1
  obtain ⟨ψ, hzψ, hψπ, hψ⟩ := hπ _ hzA
  have hW' : c ⁻¹' ψ.source ∈ 𝓝[Icc a b] t₀ :=
    (hcc t₀ ht₀).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds hzψ)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hW'
  refine ⟨δ, hδ, fun u hu v hv hut hvt huv => ?_⟩
  have hsub : ∀ w ∈ Icc u v, w ∈ Icc a b ∧ c w ∈ ψ.source := fun w hw => by
    have hwI : w ∈ Icc a b := ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
    refine ⟨hwI, hball ⟨?_, hwI⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [(abs_lt.1 hut).1, hw.1], by linarith [(abs_lt.1 hvt).2, hw.2]⟩
  have hud : e (c u) ∈ HS.piece 2 .deSitter := isoLeaf_subset_deSitter hε hd (hl u hu).2
  have hleq : isoLeaf ε (e (c u)) = isoLeaf ε (e (c a)) := isoLeaf_eq_of_mem hε hd (hl u hu).2
  have := hψ.isoFutLeafRel_of_arc hε he huv (hcc.mono (Icc_subset_Icc hu.1 hv.2)) hud
    (fun t ht => ⟨(hsub t ht).2, (hl t (hsub t ht).1).1, hleq ▸ (hl t (hsub t ht).1).2⟩)
    (fun t ht t' ht' htt => hle t (hsub t ht).1 t' (hsub t' ht').1 htt)
  rwa [hψπ] at this

theorem IsoFutLeafRel.map_of_locally {B : SingularHSStructure N} {π : M → N} {ε : ℝ} {x y : M}
    (hε : ε ^ 2 = 1)
    (hπ : ∀ z ∉ A.sing, ∃ ψ : OpenPartialHomeomorph M N, z ∈ ψ.source ∧ (ψ : M → N) = π ∧
      A.IsIso B ψ)
    (h : A.IsoFutLeafRel ε x y) : B.IsoFutLeafRel ε (π x) (π y) := by
  induction h with
  | single h => exact h.map_of_locally hε hπ
  | tail _ h ih => exact isoFutLeafRel_trans ih (h.map_of_locally hε hπ)

/-- Future causal curves of `A` descend to the quotient. -/
theorem IsFutureCausalCurve.quotient (h : A.IsQuotientAction Γ) {γ : ℝ → M}
    (hγ : A.IsFutureCausalCurve γ) : (A.quotient Γ h).IsFutureCausalCurve (orbitMk Γ ∘ γ) :=
  hγ.map_of_locally continuous_quot_mk fun _ hz => exists_isIso_quotient h hz

/-- The oriented leaf relation of `A` descends to the quotient. -/
theorem IsoFutLeafRel.quotient (h : A.IsQuotientAction Γ) {ε : ℝ} (hε : ε ^ 2 = 1) {x y : M}
    (hxy : A.IsoFutLeafRel ε x y) :
    (A.quotient Γ h).IsoFutLeafRel ε (orbitMk Γ x) (orbitMk Γ y) :=
  hxy.map_of_locally hε fun _ hz => exists_isIso_quotient h hz

end SingularHSStructure

/-- **A chain through two distinct points has a step between two distinct points.** -/
theorem exists_ne_step_of_transGen {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) (hne : x ≠ y) :
    ∃ a b, Relation.ReflTransGen R x a ∧ R a b ∧ Relation.ReflTransGen R b y ∧ a ≠ b := by
  induction h with
  | single h => exact ⟨x, _, .refl, h, .refl, hne⟩
  | @tail c d h₁ h₂ ih =>
    by_cases hcd : c = d
    · subst hcd
      exact ih hne
    · exact ⟨c, d, h₁.to_reflTransGen, h₂, .refl, hcd⟩

/-! ## 3. The instance: a Misner-type quotient of `{v > 0} ⊆ dS²` by a boost -/

section Misner

/-- **The null coordinate** `v = x₀ + x₂` of `ℝ^{1,2}`, multiplied by `e^ζ` by `HS.boost 1 ζ`. -/
def dsMisnerV (w : 𝕄) : ℝ := w.1 + w.2 1

theorem continuous_dsMisnerV : Continuous dsMisnerV := by
  unfold dsMisnerV; fun_prop

theorem boost_one_mink3 (a t x y : ℝ) :
    (HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 t x y) =
      mink3 (Real.cosh a * t + Real.sinh a * y) x (Real.cosh a * y + Real.sinh a * t) := by
  apply mink3_ext <;>
  simp [HS.boost, Causal.Flat.stdBoost, Causal.Flat.boost_apply,
    Causal.Flat.boostLin_apply, Causal.Flat.minkB, Causal.Flat.timeUnit, Causal.Flat.spaceUnit,
    EuclideanSpace.inner_single_right] <;> ring

theorem dsMisnerV_boost (a : ℝ) (w : 𝕄) :
    dsMisnerV ((HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) w) = Real.exp a * dsMisnerV w := by
  simp [dsMisnerV, HS.boost, Causal.Flat.stdBoost, Causal.Flat.boost_apply,
    Causal.Flat.boostLin_apply, Causal.Flat.minkB, Causal.Flat.timeUnit, Causal.Flat.spaceUnit,
    ← Real.cosh_add_sinh]
  rw [EuclideanSpace.inner_single_right]; simp; rw [← Real.cosh_add_sinh]; ring

/-- The boosts along the second spatial axis form a one-parameter group. -/
theorem boost_one_add (a b : ℝ) :
    HS.boost (1 : Fin 2) (a + b) = HS.boost (1 : Fin 2) a * HS.boost (1 : Fin 2) b := by
  apply Subtype.ext
  apply LinearEquiv.ext fun w => ?_
  have := congrArg (fun f : 𝕄 →ₗ[ℝ] 𝕄 => f w) (Causal.Flat.boostLin_comp
    Causal.Flat.minkQ_timeUnit (Causal.Flat.minkQ_spaceUnit (1 : Fin 2))
    (Causal.Flat.minkB_timeUnit_spaceUnit (1 : Fin 2)) a b)
  exact this.symm

theorem boost_one_zero : HS.boost (1 : Fin 2) 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext fun w => ?_
  have := congrArg (fun f : 𝕄 →ₗ[ℝ] 𝕄 => f w)
    (Causal.Flat.boostLin_zero (e₀ := Causal.Flat.timeUnit 2)
      (e₁ := Causal.Flat.spaceUnit (1 : Fin 2)))
  exact this

/-- **`Ω = {σ ∈ dS² : v(dsHat σ) > 0}`**, open. -/
def dsMisnerOmega : TopologicalSpace.Opens (HS 2) :=
  ⟨{σ | σ ∈ HS.piece 2 .deSitter ∧ 0 < dsMisnerV (dsHat σ)},
    ContinuousOn.isOpen_inter_preimage
      (fun _ hσ => (continuous_dsMisnerV.continuousAt.comp (continuousAt_dsHat hσ)).continuousWithinAt)
      HS.isOpen_deSitter isOpen_Ioi⟩

theorem mem_dsMisnerOmega {σ : HS 2} :
    σ ∈ dsMisnerOmega ↔ σ ∈ HS.piece 2 .deSitter ∧ 0 < dsMisnerV (dsHat σ) := Iff.rfl

theorem boost_one_smul_mem_dsMisnerOmega (a : ℝ) {σ : HS 2} (hσ : σ ∈ dsMisnerOmega) :
    HS.boost (1 : Fin 2) a • σ ∈ dsMisnerOmega := by
  obtain ⟨hd, hv⟩ := hσ
  refine ⟨(HS.smul_mem_piece_iff _).2 hd, ?_⟩
  rw [dsHat_smul _ hd, dsMisnerV_boost]
  exact mul_pos (Real.exp_pos a) hv

/-- **`Ω` with the action of `ℤ` by `B_ζⁿ`** (a type synonym carrying `ζ`). -/
def DSMisner (_ζ : ℝ) : Type := dsMisnerOmega

namespace DSMisner

variable {ζ : ℝ}

instance : TopologicalSpace (DSMisner ζ) := inferInstanceAs (TopologicalSpace dsMisnerOmega)

instance : T2Space (DSMisner ζ) := inferInstanceAs (T2Space dsMisnerOmega)

instance : LocallyCompactSpace (DSMisner ζ) := dsMisnerOmega.isOpen.locallyCompactSpace

/-- The point of `HS²` under a point of `Ω`. -/
def val (σ : DSMisner ζ) : HS 2 := Subtype.val (p := (· ∈ dsMisnerOmega)) σ

theorem val_mem (σ : DSMisner ζ) : σ.val ∈ dsMisnerOmega := Subtype.prop σ

/-- A point of `Ω` as a point of `DSMisner ζ`. -/
def mk (ζ : ℝ) (σ : HS 2) (hσ : σ ∈ dsMisnerOmega) : DSMisner ζ := (⟨σ, hσ⟩ : dsMisnerOmega)

@[simp] theorem val_mk (σ : HS 2) (hσ : σ ∈ dsMisnerOmega) : (mk ζ σ hσ).val = σ := rfl

theorem ext {σ τ : DSMisner ζ} (h : σ.val = τ.val) : σ = τ := Subtype.ext h

theorem continuous_val : Continuous (val : DSMisner ζ → HS 2) := continuous_subtype_val

/-- **`ℤ` acting on `Ω` by `n • σ = B_ζⁿ σ = B_{nζ} σ`.** -/
instance mulAction : MulAction (Multiplicative ℤ) (DSMisner ζ) where
  smul n σ := mk ζ (HS.boost (1 : Fin 2) (n.toAdd * ζ) • σ.val)
    (boost_one_smul_mem_dsMisnerOmega _ σ.val_mem)
  one_smul σ := ext <| by
    change HS.boost (1 : Fin 2) ((1 : Multiplicative ℤ).toAdd * ζ) • σ.val = σ.val
    rw [toAdd_one, Int.cast_zero, zero_mul, boost_one_zero, one_smul]
  mul_smul a b σ := ext <| by
    change HS.boost (1 : Fin 2) ((a * b).toAdd * ζ) • σ.val =
      HS.boost (1 : Fin 2) (a.toAdd * ζ) • HS.boost (1 : Fin 2) (b.toAdd * ζ) • σ.val
    rw [toAdd_mul, Int.cast_add, add_mul, boost_one_add, mul_smul]

theorem val_smul (n : Multiplicative ℤ) (σ : DSMisner ζ) :
    (n • σ).val = HS.boost (1 : Fin 2) (n.toAdd * ζ) • σ.val := rfl

/-- The action is by `B_ζⁿ`. -/
theorem val_smul_eq_zpow (n : Multiplicative ℤ) (σ : DSMisner ζ) :
    (n • σ).val = HS.boost (1 : Fin 2) ζ ^ n.toAdd • σ.val := by
  rw [val_smul]
  congr 1
  let f : Multiplicative ℝ →* Causal.Flat.lorentz 2 :=
    { toFun := fun a => HS.boost (1 : Fin 2) a.toAdd
      map_one' := boost_one_zero
      map_mul' := fun a b => boost_one_add a.toAdd b.toAdd }
  have h := map_zpow f (Multiplicative.ofAdd ζ) n.toAdd
  rw [← ofAdd_zsmul, zsmul_eq_mul] at h
  exact h

instance : ContinuousConstSMul (Multiplicative ℤ) (DSMisner ζ) :=
  ⟨fun _ => Continuous.subtype_mk ((continuous_const_smul _).comp (continuous_subtype_val)) _⟩

/-- **`log v ∘ dsHat`**, the function which the action translates by `ζ`. -/
def logV (σ : DSMisner ζ) : ℝ := Real.log (dsMisnerV (dsHat σ.val))

theorem continuous_logV : Continuous (logV : DSMisner ζ → ℝ) := by
  refine continuous_iff_continuousAt.2 fun σ => ?_
  obtain ⟨hd, hv⟩ := σ.val_mem
  have h1 : ContinuousAt (fun τ : DSMisner ζ => dsHat τ.val) σ :=
    (continuousAt_dsHat hd).comp continuous_val.continuousAt
  have h2 : ContinuousAt (fun τ : DSMisner ζ => dsMisnerV (dsHat τ.val)) σ :=
    ContinuousAt.comp (g := dsMisnerV) (f := fun τ : DSMisner ζ => dsHat τ.val)
      continuous_dsMisnerV.continuousAt h1
  exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hv.ne') h2

/-- **Equivariance**: `log v (dsHat (n • σ)) = log v (dsHat σ) + n ζ`. -/
theorem logV_smul (n : Multiplicative ℤ) (σ : DSMisner ζ) :
    logV (n • σ) = logV σ + n.toAdd * ζ := by
  obtain ⟨hd, hv⟩ := σ.val_mem
  rw [logV, logV, val_smul, dsHat_smul _ hd, dsMisnerV_boost,
    Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp, add_comm]

theorem eq_one_of_abs_lt {n : Multiplicative ℤ} (hζ : 0 < ζ) (h : |(n.toAdd : ℝ) * ζ| < ζ) :
    n = 1 := by
  rw [abs_mul, abs_of_pos hζ] at h
  have h1 : |(n.toAdd : ℝ)| < 1 := by nlinarith [abs_nonneg (n.toAdd : ℝ)]
  have h2 : |n.toAdd| < 1 := by exact_mod_cast h1
  exact toAdd_eq_zero.1 (Int.abs_lt_one_iff.1 h2)

/-- **The action is free** (`ζ ≠ 0`). -/
theorem smul_free (hζ : 0 < ζ) (n : Multiplicative ℤ) (σ : DSMisner ζ) (h : n • σ = σ) :
    n = 1 := by
  have := logV_smul n σ
  rw [h] at this
  exact eq_one_of_abs_lt hζ (by rw [show (n.toAdd : ℝ) * ζ = 0 by linarith, abs_zero]; exact hζ)

/-- **Proper discontinuity, first half**: `U = {|log v − log v(σ)| < ζ/2}`. -/
theorem smul_disc (hζ : 0 < ζ) (x : DSMisner ζ) : ∃ U ∈ 𝓝 x, ∀ γ : Multiplicative ℤ,
    ((γ • ·) '' U ∩ U).Nonempty → γ • x = x := by
  refine ⟨logV ⁻¹' Ioo (logV x - ζ / 2) (logV x + ζ / 2),
    continuous_logV.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
    fun γ hγ => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
  simp only [mem_preimage, mem_Ioo, logV_smul] at hz hγz
  rw [eq_one_of_abs_lt (n := γ) hζ (abs_lt.2 ⟨by linarith, by linarith⟩), one_smul]

/-- **Mathlib's proper discontinuity** (on compact sets). -/
theorem properlyDiscontinuousSMul (hζ : 0 < ζ) :
    ProperlyDiscontinuousSMul (Multiplicative ℤ) (DSMisner ζ) := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨C, hC⟩ := (hK.union hL).exists_bound_of_continuousOn continuous_logV.continuousOn
  set N : ℤ := ⌈2 * C / ζ⌉
  refine ((Set.finite_Icc (-N) N).preimage Multiplicative.toAdd.injective.injOn).subset ?_
  intro γ hγ
  obtain ⟨_, ⟨k, hk, rfl⟩, hl⟩ := hγ
  have h1 := hC k (Or.inl hk)
  have h2 := hC _ (Or.inr hl)
  rw [logV_smul, Real.norm_eq_abs] at h2
  rw [Real.norm_eq_abs] at h1
  have h3 : |(γ.toAdd : ℝ) * ζ| ≤ 2 * C := by
    have : (γ.toAdd : ℝ) * ζ = (logV k + γ.toAdd * ζ) - logV k := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos hζ] at h3
  have h4 : |(γ.toAdd : ℝ)| ≤ 2 * C / ζ := (le_div_iff₀ hζ).2 h3
  have h5 : |(γ.toAdd : ℝ)| ≤ N := h4.trans (Int.le_ceil _)
  have h6 : |γ.toAdd| ≤ N := by exact_mod_cast h5
  exact ⟨by linarith [neg_abs_le γ.toAdd], (le_abs_self _).trans h6⟩

/-- **The action is properly discontinuous** in gx's sense (both halves). -/
theorem isProperlyDiscontinuous (hζ : 0 < ζ) :
    IsProperlyDiscontinuous (Multiplicative ℤ) (DSMisner ζ) :=
  haveI := properlyDiscontinuousSMul hζ
  IsProperlyDiscontinuous.of_properlyDiscontinuousSMul

end DSMisner

variable (ζ : ℝ)

/-- **The HS-structure of `HS²` restricted to `Ω`.** -/
def dsMisnerStructure : SingularHSStructure (DSMisner ζ) :=
  (SingularHSStructure.ofHSSurface (HS 2)).restrictTo dsMisnerOmega

@[simp] theorem dsMisnerStructure_sing : (dsMisnerStructure ζ).sing = ∅ := rfl

/-- The identity chart of `Ω`. -/
def dsMisnerChart (σ : DSMisner ζ) : OpenPartialHomeomorph (DSMisner ζ) (HS 2) :=
  (OpenPartialHomeomorph.refl (HS 2)).subtypeRestr (s := dsMisnerOmega) ⟨σ⟩

theorem dsMisnerChart_mem (σ : DSMisner ζ) : dsMisnerChart ζ σ ∈ (dsMisnerStructure ζ).atlas :=
  ⟨_, SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl, ⟨σ⟩, rfl⟩

theorem dsMisnerChart_apply (σ τ : DSMisner ζ) : dsMisnerChart ζ σ τ = τ.val := rfl

theorem dsMisnerChart_source (σ : DSMisner ζ) : (dsMisnerChart ζ σ).source = univ := by
  rw [dsMisnerChart, OpenPartialHomeomorph.subtypeRestr_source]
  rfl

/-- Every chart of `dsMisnerStructure ζ` is the inclusion `Ω → HS²`. -/
theorem dsMisnerStructure_atlas_apply {e : OpenPartialHomeomorph (DSMisner ζ) (HS 2)}
    (he : e ∈ (dsMisnerStructure ζ).atlas) (τ : DSMisner ζ) : e τ = τ.val := by
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he₀]
  rfl

variable {ζ}

/-- **The hypotheses of the quotient hold for `Ω` and `⟨B_ζ⟩`** (`ζ > 0`). -/
theorem isQuotientAction_dsMisner (hζ : 0 < ζ) :
    (dsMisnerStructure ζ).IsQuotientAction (Multiplicative ℤ) := by
  refine ⟨fun γ => ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ => ?_⟩, DSMisner.smul_disc hζ,
    fun x _ γ hγ => DSMisner.smul_free hζ γ x hγ⟩
  refine ⟨HS.boost (1 : Fin 2) (γ.toAdd * ζ), Eventually.of_forall fun y => ?_⟩
  change e' (γ • y) = _ • e y
  rw [dsMisnerStructure_atlas_apply _ he', dsMisnerStructure_atlas_apply _ he, DSMisner.val_smul]

/-- **The Misner-type de Sitter surface** `Ω/⟨B_ζ⟩`. -/
def dsMisnerQuotient (hζ : 0 < ζ) : SingularHSStructure (Orbits (Multiplicative ℤ) (DSMisner ζ)) :=
  (dsMisnerStructure ζ).quotient (Multiplicative ℤ) (isQuotientAction_dsMisner hζ)

/-- **It is regular**: no singular point. -/
@[simp] theorem dsMisnerQuotient_sing (hζ : 0 < ζ) : (dsMisnerQuotient hζ).sing = ∅ := by
  simp [dsMisnerQuotient]

/-- **It is Hausdorff.** -/
theorem t2Space_dsMisnerOrbits (hζ : 0 < ζ) :
    T2Space (Orbits (Multiplicative ℤ) (DSMisner ζ)) :=
  (DSMisner.isProperlyDiscontinuous hζ).t2Space

/-- **It is an HS-surface** (`bbsdef:hs_surface_topological_surface_endowed`, `GX.IsHSSurface`):
its regular part, which is all of it. -/
theorem isHSSurface_dsMisnerQuotient (hζ : 0 < ζ) :
    letI := (dsMisnerQuotient hζ).regChartedSpace
    IsHSSurface (dsMisnerQuotient hζ).regOpens :=
  haveI := t2Space_dsMisnerOrbits hζ
  (dsMisnerQuotient hζ).isHSSurface_reg

/-- **`orbitMk` is a local HS-isomorphism at every point.** -/
theorem exists_isIso_dsMisnerQuotient (hζ : 0 < ζ) (x : DSMisner ζ) :
    ∃ ψ : OpenPartialHomeomorph (DSMisner ζ) (Orbits (Multiplicative ℤ) (DSMisner ζ)),
      x ∈ ψ.source ∧ (ψ : DSMisner ζ → _) = orbitMk (Multiplicative ℤ) ∧
      (dsMisnerStructure ζ).IsIso (dsMisnerQuotient hζ) ψ :=
  SingularHSStructure.exists_isIso_quotient_of_free _ (DSMisner.smul_free hζ) x

/-! ### The closed null leaf -/

/-- **The half-leaf** `s ↦ [(s, 1, s)]` of `isoLeaf 1 [(0, 1, 0)]`. -/
abbrev dsMisnerLeaf (s : ℝ) : HS 2 := isoCurve 1 SingularHSStructure.isoBasePt s

theorem dsHat_dsMisnerLeaf (s : ℝ) : dsHat (dsMisnerLeaf s) = mink3 s 1 s := by
  have hQ : Causal.Flat.minkQ (SingularHSStructure.isoBasePt : 𝕄) = 1 := by
    rw [minkQ_coords]; simp [SingularHSStructure.isoBasePt]
  rw [dsMisnerLeaf, dsHat_isoCurve (by norm_num) SingularHSStructure.isoBasePt_mem,
    SingularHSStructure.isoBasePt_add_smul, hQ, Real.sqrt_one, inv_one, one_smul]

theorem dsMisnerLeaf_mem_deSitter (s : ℝ) : dsMisnerLeaf s ∈ HS.piece 2 .deSitter :=
  isoCurve_mem_deSitter (by norm_num) SingularHSStructure.isoBasePt_mem s

/-- **The leaf meets `Ω` in its half `s > 0`.** -/
theorem dsMisnerLeaf_mem_iff {s : ℝ} : dsMisnerLeaf s ∈ dsMisnerOmega ↔ 0 < s := by
  rw [mem_dsMisnerOmega, dsHat_dsMisnerLeaf, dsMisnerV]
  simp only [mink3_fst, mink3_snd_one, dsMisnerLeaf_mem_deSitter, true_and]
  constructor <;> intro h <;> linarith

/-- **`B_a` maps the half-leaf to itself**, `s ↦ e^a s`. -/
theorem boost_one_smul_dsMisnerLeaf (a s : ℝ) :
    HS.boost (1 : Fin 2) a • dsMisnerLeaf s = dsMisnerLeaf (Real.exp a * s) := by
  refine (dsHat_eq_iff ((HS.smul_mem_piece_iff _).2 (dsMisnerLeaf_mem_deSitter s))
    (dsMisnerLeaf_mem_deSitter _)).1 ?_
  rw [dsHat_smul _ (dsMisnerLeaf_mem_deSitter s), dsHat_dsMisnerLeaf, dsHat_dsMisnerLeaf,
    boost_one_mink3, ← Real.cosh_add_sinh]
  congr 1 <;> ring

/-- The point `[(s, 1, s)]` of `Ω`, `s > 0`. -/
def dsMisnerPt (ζ : ℝ) {s : ℝ} (hs : 0 < s) : DSMisner ζ :=
  DSMisner.mk ζ (dsMisnerLeaf s) (dsMisnerLeaf_mem_iff.2 hs)

@[simp] theorem dsMisnerPt_val {s : ℝ} (hs : 0 < s) : (dsMisnerPt ζ hs).val = dsMisnerLeaf s :=
  rfl

/-- **`B_ζⁿ` slides the half-leaf**: `n • [(s, 1, s)] = [(e^{nζ} s, 1, e^{nζ} s)]`. -/
theorem smul_dsMisnerPt (n : Multiplicative ℤ) {s : ℝ} (hs : 0 < s) :
    n • dsMisnerPt ζ hs = dsMisnerPt ζ (mul_pos (Real.exp_pos (n.toAdd * ζ)) hs) :=
  DSMisner.ext (by
    rw [DSMisner.val_smul, dsMisnerPt_val, dsMisnerPt_val, boost_one_smul_dsMisnerLeaf])

/-- **Two points of the half-leaf have the same class iff their parameters differ by a factor
`e^{nζ}`.** -/
theorem orbitMk_dsMisnerPt_eq_iff {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    orbitMk (Multiplicative ℤ) (dsMisnerPt ζ hs) = orbitMk _ (dsMisnerPt ζ ht) ↔
      ∃ n : ℤ, t = Real.exp (n * ζ) * s := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
    rw [smul_dsMisnerPt] at hγ
    have := congrArg DSMisner.val hγ
    simp only [dsMisnerPt_val] at this
    exact ⟨γ.toAdd,
      (isoCurve_injective (by norm_num) SingularHSStructure.isoBasePt_mem this).symm⟩
  · rintro ⟨n, rfl⟩
    have := (orbitMk_smul (Multiplicative.ofAdd n) (dsMisnerPt ζ hs)).symm
    rw [smul_dsMisnerPt] at this
    exact this

/-- **The loop** `r ↦ [(e^{ζr}, 1, e^{ζr})]` of the quotient. -/
def dsMisnerLoop (ζ : ℝ) (r : ℝ) : Orbits (Multiplicative ℤ) (DSMisner ζ) :=
  orbitMk _ (dsMisnerPt ζ (Real.exp_pos (ζ * r)))

/-- Upstairs, `r ↦ [(e^{ζr}, 1, e^{ζr})]` is a future causal curve of `Ω`. -/
theorem isFutureCausalCurve_dsMisnerPt (hζ : 0 < ζ) :
    (dsMisnerStructure ζ).IsFutureCausalCurve fun r => dsMisnerPt ζ (Real.exp_pos (ζ * r)) := by
  refine ⟨?_, fun s => ⟨dsMisnerChart ζ (dsMisnerPt ζ (Real.exp_pos (ζ * s))),
    dsMisnerChart_mem ζ _, 1, one_pos, fun s₁ _ => ⟨by rw [dsMisnerChart_source]; trivial,
      fun s₂ _ h12 => ?_⟩⟩⟩
  · exact Continuous.subtype_mk ((continuous_isoCurve (by norm_num)
      SingularHSStructure.isoBasePt_mem).comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))) _
  · rw [dsMisnerChart_apply, dsMisnerChart_apply, dsMisnerPt_val, dsMisnerPt_val, dsMisnerLeaf,
      dsMisnerLeaf, dsLe_isoCurve_iff (by norm_num) SingularHSStructure.isoBasePt_mem]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h12 hζ.le)

/-- **The loop is a closed causal curve of the quotient.** -/
theorem isClosedCausalCurve_dsMisnerLoop (hζ : 0 < ζ) :
    (dsMisnerQuotient hζ).IsClosedCausalCurve (dsMisnerLoop ζ) := by
  refine ⟨(isFutureCausalCurve_dsMisnerPt hζ).quotient (isQuotientAction_dsMisner hζ),
    fun r => ?_, 0, 1 / 2, fun h => ?_⟩
  · refine (orbitMk_dsMisnerPt_eq_iff _ _).2 ⟨-1, ?_⟩
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  · obtain ⟨n, hn⟩ := (orbitMk_dsMisnerPt_eq_iff _ _).1 h
    rw [← Real.exp_add, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) - 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) - 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n - 1 = 0 := by exact_mod_cast h3
    omega

/-- **`Ω/⟨B_ζ⟩` has a closed causal curve.** -/
theorem dsMisnerQuotient_hasCCC_of_loop (hζ : 0 < ζ) : (dsMisnerQuotient hζ).HasCCC :=
  ⟨_, isClosedCausalCurve_dsMisnerLoop hζ⟩

/-- **A future arc along the half-leaf**, from `[(s, 1, s)]` to `[(t, 1, t)]`, `0 < s ≤ t`. -/
theorem dsMisner_isoFutArc {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (dsMisnerStructure ζ).IsoFutArc 1 (dsMisnerPt ζ hs) (dsMisnerPt ζ (hs.trans_le hst)) := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hb := SingularHSStructure.isoBasePt_mem
  have hleaf : isoLeaf 1 (dsMisnerLeaf s) = isoLeaf 1 SingularHSStructure.isoBasePt :=
    isoLeaf_eq_of_mem hε hb (isoCurve_mem_isoLeaf 1 _ s)
  refine ⟨dsMisnerChart ζ (dsMisnerPt ζ hs), dsMisnerChart_mem ζ _, dsMisnerLeaf_mem_deSitter s,
    fun u => dsMisnerPt ζ (lt_max_of_lt_left hs : 0 < max s u), s, t, hst, ?_, ?_, ?_,
    fun u _ => ⟨by rw [dsMisnerChart_source]; trivial, ?_⟩, fun u _ u' _ h => ?_⟩
  · exact (Continuous.subtype_mk ((continuous_isoCurve hε hb).comp
      (continuous_const.max continuous_id)) _).continuousOn
  · exact DSMisner.ext (by
      show dsMisnerLeaf (max s s) = dsMisnerLeaf s
      rw [max_self])
  · exact DSMisner.ext (by
      show dsMisnerLeaf (max s t) = dsMisnerLeaf t
      rw [max_eq_right hst])
  · rw [dsMisnerChart_apply, dsMisnerChart_apply, dsMisnerPt_val, dsMisnerPt_val, hleaf]
    exact isoCurve_mem_isoLeaf 1 _ _
  · rw [dsMisnerChart_apply, dsMisnerChart_apply, dsMisnerPt_val, dsMisnerPt_val, dsMisnerLeaf,
      dsMisnerLeaf, dsLe_isoCurve_iff hε hb]
    exact max_le_max le_rfl h

/-- **The oriented leaf relation of the quotient is not antisymmetric**: two distinct points of the
closed leaf, `[(1, 1, 1)]` and `[(e^{ζ/2}, 1, e^{ζ/2})]`, precede each other. So the hypothesis
`¬ HasCCC` of `isoLeafOrder` (l.2044) cannot be dropped. -/
theorem dsMisnerQuotient_isoFutLeafRel_cycle (hζ : 0 < ζ) :
    ∃ x y : Orbits (Multiplicative ℤ) (DSMisner ζ),
      (dsMisnerQuotient hζ).IsoFutLeafRel 1 x y ∧ (dsMisnerQuotient hζ).IsoFutLeafRel 1 y x ∧
        x ≠ y := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h := isQuotientAction_dsMisner hζ
  have h1 : (1 : ℝ) ≤ Real.exp (ζ / 2) := Real.one_le_exp (by linarith)
  have h2 : Real.exp (ζ / 2) ≤ Real.exp ζ := Real.exp_le_exp.2 (by linarith)
  refine ⟨orbitMk _ (dsMisnerPt ζ one_pos), orbitMk _ (dsMisnerPt ζ (Real.exp_pos (ζ / 2))),
    SingularHSStructure.IsoFutLeafRel.quotient h hε
      (Relation.TransGen.single (dsMisner_isoFutArc one_pos h1)), ?_, fun he => ?_⟩
  · have := SingularHSStructure.IsoFutLeafRel.quotient h hε
      (Relation.TransGen.single (dsMisner_isoFutArc (Real.exp_pos (ζ / 2)) h2))
    have he : orbitMk (Multiplicative ℤ) (dsMisnerPt ζ (Real.exp_pos ζ)) =
        orbitMk _ (dsMisnerPt ζ one_pos) :=
      (orbitMk_dsMisnerPt_eq_iff _ _).2 ⟨-1, by rw [← Real.exp_add]; simp⟩
    rwa [he] at this
  · obtain ⟨n, hn⟩ := (orbitMk_dsMisnerPt_eq_iff _ _).1 he
    rw [mul_one, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) - 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) - 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n - 1 = 0 := by exact_mod_cast h3
    omega

/-- **The hypotheses of `hasCCC_of_isoFutArc_cycle` hold on the quotient**: a closed chain of
future arcs `x →* u → v →* x` with `u ≠ v`. -/
theorem dsMisnerQuotient_isoFutArc_cycle (hζ : 0 < ζ) :
    ∃ x u v : Orbits (Multiplicative ℤ) (DSMisner ζ),
      Relation.ReflTransGen ((dsMisnerQuotient hζ).IsoFutArc 1) x u ∧
        (dsMisnerQuotient hζ).IsoFutArc 1 u v ∧
          Relation.ReflTransGen ((dsMisnerQuotient hζ).IsoFutArc 1) v x ∧ u ≠ v := by
  obtain ⟨x, y, hxy, hyx, hne⟩ := dsMisnerQuotient_isoFutLeafRel_cycle hζ
  obtain ⟨a, b, hxa, hab, hby, hne'⟩ := exists_ne_step_of_transGen hxy hne
  exact ⟨a, a, b, .refl, hab, hby.trans (hyx.to_reflTransGen.trans hxa), hne'⟩

/-- **`hasCCC_of_isoFutArc_cycle` fires on the Misner-type quotient.** -/
theorem dsMisnerQuotient_hasCCC (hζ : 0 < ζ) : (dsMisnerQuotient hζ).HasCCC := by
  obtain ⟨x, u, v, hxu, huv, hvx, hne⟩ := dsMisnerQuotient_isoFutArc_cycle hζ
  exact SingularHSStructure.hasCCC_of_isoFutArc_cycle hxu huv hvx hne

/-- **The instance at `ζ = 1`.** -/
theorem dsMisnerQuotient_one_hasCCC : (dsMisnerQuotient one_pos).HasCCC :=
  dsMisnerQuotient_hasCCC one_pos

end Misner

end GX
