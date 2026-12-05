import GX.BBS.HSPhotonApexArcs
import GX.BBS.HSFutPast

/-!
# BBS § 5 opening, research: a singular photon with no singularity of degree `≥ 4` is isolated in the photons or lies on an embedded line of photons

Target `T-bbs-photon-singular-local` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N56 § 2, the singular half of the local photon picture). `papers/bbs/legacy/labeled/colI_v1.tex`
l.1866–1873 and `bbsdef:Hcausal` (l.1116). No label is marked: the § 5 opening carries no
`\label`, and this is a local step toward its global statement. Imports the strict
`GX.BBS.HSPhotonApexArcs` and `GX.BBS.HSFutPast` only (no `Causal.*`, DEC-33).

> *Photons:* a photon is a point corresponding in every HS-chart to points in $\partial\HH^2_\pm$.
> Observe that a photon might be singular, *i.e.* corresponds to a light-like singularity (a
> massless particle or an extreme BTZ-like singularity). The set of photons, denoted
> $\mathcal{P}(\Sigma)$, or simply $\mathcal{P}$ in the non-ambiguous situations, is the disjoint
> union of a finite number of isolated points (extreme BTZ-like singularities or cuspidal
> singularities) and of a compact embedded one dimensional manifold, *i.e.* a finite union of
> circles. (l.1866–1873, line breaks dropped)
>
> A singular HS-surface is causal if it admits no singularity of degree $\geq 4$ and no CCC.
> (l.1116)

## Main declarations (all proved, 0 `sorry`, no axiom)

* **(1) The transfer through a link** (HSPhotonApexArcs SCOPE (b)).
  `GX.SingularHSStructure.IsApexLink.mem_photonPart_iff_minkQ`: a point with a link `C` at `p̄` is
  a photon iff `Q(C.pt) = 0`. `GX.SingularHSStructure.photon_transfer_iff`: for the chart
  `φ : M ⇀ 𝔢(L)` of a link (`φ x = p̄`), a point `y` of `φ.source` with `ht (φ y) < π` is a photon
  of `A` iff `φ y` is a photon of `𝔢(L)` (regular points: the chart change is in `SO₀(1,2)`, which
  preserves `∂ℍ²±`; singular points: `y = x`, `φ y = p̄`). `GX.SingularHSStructure.photon_transfer_image`:
  for every `δ ≤ π`, `φ` maps `φ.source ∩ φ⁻¹{ht < δ} ∩ 𝒫(A)` onto
  `φ.target ∩ {ht < δ} ∩ 𝒫(𝔢(L))`.
* **(2) Degree `2`.** `GX.SingularHSStructure.photon_interval_transfer`: an embedded `]−1, 1[`
  through `p̄` equal to the photon part near `p̄` gives an open `U ∋ x` of `M` and an embedding
  `f : ℝ → M`, `f 0 = x`, with `range f = U ∩ 𝒫(A)`. `GX.GammaLinkCircle.DevData.ncard_zeros_of_trivialHolonomy`:
  for `C.HasType (.trivialHolonomy k)` at a light-like point, `B(p, w(·))` has exactly `k` zeros in
  a period (`IsLiftedDev.ncard_chartFiber` with `g = 1`); `…DevData.photon_interval_of_trivialHolonomy_two`.
  `GX.SingularHSStructure.IsApexLink.photon_interval_of_lightlike_two` and
  `…IsApexLink.photon_interval_of_trivialHolonomy_two`: the embedded `ℝ` in every singular
  HS-structure.
* **(3) The types.** `GX.SingularHSStructure.IsApexLink.photon_types`: at a photon with a link at
  `p̄` and no singularity of degree `≥ 4`, every type of the link is `.cuspidal b`,
  `.extremeBTZ b`, `.lightlike b c 2` or `.trivialHolonomy 2`.
* **(4) The assembly.** `GX.SingularHSStructure.IsApexLink.photon_sing_local` (from one link);
  `GX.IsSingularHSSurface.photon_sing_local`: in a singular HS-surface, a singular photon `x` with
  `¬ A.HasHighDegreeAt x` satisfies `(∃ U ∈ 𝓝 x, U ∩ 𝒫 = {x}) ∨ (∃ U open, x ∈ U, ∃ f : ℝ → M,
  IsEmbedding f ∧ f 0 = x ∧ range f = U ∩ 𝒫)`; `GX.IsSingularHSSurface.photon_sing_local_of_isCausal`
  for a causal one.
* **Instances.** `GX.exists_massless_photon_sing_local b c` (type `.lightlike b c 2`, second
  alternative); `GX.exists_cuspExtreme_photon_sing_local b t` (`t = .cuspidal b` or
  `.extremeBTZ b`, first alternative); `GX.exists_regular_photon_sing_local` (the regular link
  `ℓ(p)` at a point `p ∈ ∂ℍ²₊`, type `.trivialHolonomy 2`, every developing data, second
  alternative). Each states every hypothesis of `IsSingularHSSurface.photon_sing_local` at `p̄`.

## Hypothesis checklist

| N56 § 2 / BBS | here |
|---|---|
| « a closed connected positive causal HS-surface » (l.1861) | ⚠ weakened: a singular HS-surface (`IsSingularHSSurface`), no compactness, connectedness or positivity; for (1)–(3) and `IsApexLink.photon_sing_local` only a link at `p̄` in a `SingularHSStructure` |
| « causal » (`bbsdef:Hcausal`) | ⚠ weakened: only its first clause at `x`, `¬ A.HasHighDegreeAt x`; the CCC clause is not used |
| « a photon might be singular, i.e. a light-like singularity » | ✓ `x ∈ A.sing ∩ A.photonPart`; the link is at a light-like point (`mem_photonPart_iff_minkQ`) |
| « isolated points (extreme BTZ-like singularities or cuspidal singularities) » | ✓ the types `.cuspidal b`, `.extremeBTZ b` give the first alternative |
| « a massless particle » on « an embedded one dimensional manifold » | ✓ locally: `.lightlike b c 2` and `.trivialHolonomy 2` give an open `U ∋ x` with `U ∩ 𝒫` an embedded `ℝ` through `x` |

## SCOPE (disclosed)

* **(a)** The global statement (« a finite number of isolated points » and « a finite union of
  circles », T-bbs-photon-global) is not claimed; nor are the regular photons
  (T-bbs-photon-regular-local). The alternatives are stated in the explicit form, with no shared
  definition.
* **(b)** That the two alternatives exclude each other (a point of an embedded `ℝ` is not isolated)
  is not stated here; for `.lightlike` it is `IsApexLink.photon_not_isolated_of_lightlike`.
* **(c)** `.trivialHolonomy 2` at a light-like point is the type of the regular link `ℓ(p)`
  (`hasType_regular`): a point declared singular whose link is regular. `IsSingularHSSurface` does
  not forbid it, so it is covered; it falls in the second alternative.
* **(d)** At a singularity of degree `≥ 4` (excluded by hypothesis) the photon part is `k ≥ 4` arcs
  at `p̄` (HSPhotonApexArcs (5)); that it is then not a 1-manifold is not formalized.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- A point with a link at `p̄` is a photon iff the point of the link is light-like. -/
theorem IsApexLink.mem_photonPart_iff_minkQ {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) :
    x ∈ A.photonPart ↔ Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
  constructor
  · intro hph
    exact (HS.minkQ_eq_zero_iff_mem_bd _).2
      ((mem_photonPart_iff_of_mem_sing h.mem_sing).1 hph L inferInstance C h)
  · intro hp
    refine (mem_photonPart_iff_of_mem_sing h.mem_sing).2 fun L' _ C' hC' => ?_
    have hr := h.region_eq_all hC'
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with hb | hb
    · exact Or.inl (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
    · exact Or.inr (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))

/-- **(1) The transfer, pointwise.** -/
theorem photon_transfer_iff {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)) (hxφ : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0) {y : M} (hy : y ∈ φ.source)
    (hyπ : BiSusp.ht (φ y) < Real.pi) :
    y ∈ A.photonPart ↔ φ y ∈ Δ.suspStructure.photonPart := by
  haveI := C.nonempty
  by_cases hys : y ∈ A.sing
  · have hpole : φ y ∈ BiSusp.poles L := (hφ.1 y hy).2 hys
    have hy0 : BiSusp.ht (φ y) = 0 := by
      rcases hpole with h' | h'
      · exact h'
      · exact absurd h' hyπ.ne
    have hxy : φ y = φ x := by
      rw [BiSusp.eq_north_of_ht hy0, BiSusp.eq_north_of_ht h0]
    have hyx : y = x := φ.injOn hy hxφ hxy
    subst hyx
    have hlink : A.IsApexLink y C := ⟨Δ, φ, hxφ, hφ, h0⟩
    rw [hlink.mem_photonPart_iff_minkQ, BiSusp.eq_north_of_ht h0,
      Δ.isApexLink_north.mem_photonPart_iff_minkQ]
  · have hnp : φ y ∉ BiSusp.poles L := fun h' => hys ((hφ.1 y hy).1 h')
    have hns : φ y ∉ Δ.suspStructure.sing := hnp
    rw [mem_photonPart_iff_of_notMem_sing hys, mem_photonPart_iff_of_notMem_sing hns]
    constructor
    · intro hP e' he' hye'
      obtain ⟨e, he, hye⟩ := A.exists_chart hys
      obtain ⟨g, hg⟩ := hφ.2 y hy hys e he hye e' he' hye'
      rw [hg.self_of_nhds]
      rcases hP e he hye with hb | hb
      · exact Or.inl ((HS.smul_mem_piece_iff _).2 hb)
      · exact Or.inr ((HS.smul_mem_piece_iff _).2 hb)
    · intro hP e he hye
      obtain ⟨e', he', hye'⟩ := Δ.suspStructure.exists_chart hns
      obtain ⟨g, hg⟩ := hφ.2 y hy hys e he hye e' he' hye'
      have hb := hP e' he' hye'
      rw [hg.self_of_nhds] at hb
      rcases hb with hb | hb
      · exact Or.inl ((HS.smul_mem_piece_iff _).1 hb)
      · exact Or.inr ((HS.smul_mem_piece_iff _).1 hb)

/-- **(1) The transfer through a link.** -/
theorem photon_transfer_image {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)) (hxφ : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0) {δ : ℝ} (hδ : δ ≤ Real.pi) :
    φ '' (φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < δ} ∩ A.photonPart) =
      φ.target ∩ {q | BiSusp.ht q < δ} ∩ Δ.suspStructure.photonPart := by
  ext q
  constructor
  · rintro ⟨y, ⟨⟨hy, hyδ⟩, hyph⟩, rfl⟩
    have hyδ' : BiSusp.ht (φ y) < δ := hyδ
    exact ⟨⟨φ.map_source hy, hyδ⟩,
      (photon_transfer_iff Δ φ hxφ hφ h0 hy (hyδ'.trans_le hδ)).1 hyph⟩
  · rintro ⟨⟨hq, hqδ⟩, hqph⟩
    have hqδ' : BiSusp.ht q < δ := hqδ
    have hs := φ.map_target hq
    have hr : φ (φ.symm q) = q := φ.right_inv hq
    refine ⟨φ.symm q, ⟨⟨hs, ?_⟩, ?_⟩, hr⟩
    · show BiSusp.ht (φ (φ.symm q)) < δ
      rw [hr]; exact hqδ'
    · refine (photon_transfer_iff Δ φ hxφ hφ h0 hs (by rw [hr]; exact hqδ'.trans_le hδ)).2 ?_
      rw [hr]; exact hqph

/-- **(2) The transfer of an interval.** -/
theorem photon_interval_transfer {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)) (hxφ : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0)
    (hI : ∃ U ∈ 𝓝 (φ x), ∃ ψ : Ioo (-1 : ℝ) 1 → BiSusp L, IsEmbedding ψ ∧
      ψ ⟨0, by norm_num, by norm_num⟩ = φ x ∧
      U ∩ Δ.suspStructure.photonPart = U ∩ range ψ) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → M, IsEmbedding f ∧ f 0 = x ∧
      range f = U ∩ A.photonPart := by
  obtain ⟨U, hU, ψ, hψ, hψ0, hUψ⟩ := hI
  set o : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩ with ho
  -- the open set `W` about `φ x`
  set W : Set (BiSusp L) := interior U ∩ φ.target ∩ {q | BiSusp.ht q < Real.pi} with hW
  have hWo : IsOpen W := (isOpen_interior.inter φ.open_target).inter
    (isOpen_lt BiSusp.continuous_ht continuous_const)
  have hxW : φ x ∈ W := ⟨⟨mem_interior_iff_mem_nhds.2 hU, φ.map_source hxφ⟩,
    show BiSusp.ht (φ x) < Real.pi by rw [h0]; exact Real.pi_pos⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hWo.preimage hψ.continuous) o
    (show ψ o ∈ W by rw [hψ0]; exact hxW)
  set a := min ε 1 with ha
  have ha0 : 0 < a := lt_min hε one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  -- the shrunk interval `{|v| < a}` and the open set `O` cutting it out
  set S : Set (Ioo (-1 : ℝ) 1) := {v | |(v : ℝ)| < a} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp continuous_subtype_val) continuous_const
  obtain ⟨O, hOo, hOS⟩ := hψ.isInducing.isOpen_iff.1 hSo
  have hoS : o ∈ S := show |(0 : ℝ)| < a by rw [abs_zero]; exact ha0
  have hSW : ∀ v ∈ S, ψ v ∈ W := fun v hv => hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, ho, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hv (min_le_left _ _))
  -- the parametrisation of `ψ '' S` by `ℝ`
  set e := orderIsoIooNegOneOne ℝ
  set t₀ : ℝ := e.symm o
  have hj : ∀ t : ℝ, a * (e (t + t₀) : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
    have h1 := (e (t + t₀)).2
    constructor <;> nlinarith [h1.1, h1.2]
  set j : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨a * (e (t + t₀) : ℝ), hj t⟩ with hjdef
  have hjemb : IsEmbedding j := by
    refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
    have : (Subtype.val ∘ j) = (fun y : ℝ => a * y) ∘ Subtype.val ∘ e.toHomeomorph ∘
        (Homeomorph.addRight t₀) := by
      funext t; rfl
    rw [this]
    exact (Homeomorph.mulLeft₀ a ha0.ne').isEmbedding.comp (IsEmbedding.subtypeVal.comp
      (e.toHomeomorph.isEmbedding.comp (Homeomorph.addRight t₀).isEmbedding))
  have hj0 : j 0 = o := by
    apply Subtype.ext
    show a * (e (0 + t₀) : ℝ) = 0
    rw [zero_add, OrderIso.apply_symm_apply, ho, mul_zero]
  have hjr : range j = S := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      show |a * (e (t + t₀) : ℝ)| < a
      rw [abs_mul, abs_of_pos ha0]
      have h1 := (e (t + t₀)).2
      have : |(e (t + t₀) : ℝ)| < 1 := abs_lt.2 ⟨h1.1, h1.2⟩
      nlinarith
    · intro hv
      have hv' : |(v : ℝ)| < a := hv
      have hw : (v : ℝ) / a ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, lt_div_iff₀ ha0, div_lt_iff₀ ha0]
        constructor <;> linarith [abs_lt.1 hv']
      refine ⟨e.symm ⟨_, hw⟩ - t₀, Subtype.ext ?_⟩
      show a * (e (e.symm ⟨_, hw⟩ - t₀ + t₀) : ℝ) = v
      rw [sub_add_cancel, OrderIso.apply_symm_apply]
      show a * ((v : ℝ) / a) = v
      field_simp
  set g : ℝ → BiSusp L := ψ ∘ j with hgdef
  have hgemb : IsEmbedding g := hψ.comp hjemb
  have hg0 : g 0 = φ x := by rw [hgdef, Function.comp_apply, hj0, hψ0]
  have hgr : range g = ψ '' S := by rw [hgdef, range_comp, hjr]
  -- the open set `U'' = W ∩ O` reads the photons as `range g`
  set U'' := W ∩ O with hU''
  have hU''o : IsOpen U'' := hWo.inter hOo
  have hU''ph : U'' ∩ Δ.suspStructure.photonPart = range g := by
    rw [hgr]
    ext q
    constructor
    · rintro ⟨⟨hqW, hqO⟩, hqph⟩
      have hqU : q ∈ U := interior_subset hqW.1.1
      obtain ⟨-, v, rfl⟩ : q ∈ U ∩ range ψ := hUψ ▸ ⟨hqU, hqph⟩
      refine ⟨v, ?_, rfl⟩
      rw [← hOS]; exact hqO
    · rintro ⟨v, hv, rfl⟩
      have hvW := hSW v hv
      have hvO : ψ v ∈ O := by
        have : v ∈ ψ ⁻¹' O := by rw [hOS]; exact hv
        exact this
      refine ⟨⟨hvW, hvO⟩, ?_⟩
      have : ψ v ∈ U ∩ range ψ := ⟨interior_subset hvW.1.1, v, rfl⟩
      rw [← hUψ] at this
      exact this.2
  have hgt : ∀ t, g t ∈ φ.target := fun t => by
    have : g t ∈ U'' ∩ Δ.suspStructure.photonPart := by rw [hU''ph]; exact ⟨t, rfl⟩
    exact this.1.1.1.2
  -- back to `M`
  set g' : ℝ → φ.target := fun t => ⟨g t, hgt t⟩ with hg'def
  have hg'emb : IsEmbedding g' := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 hgemb
  set f : ℝ → M := Subtype.val ∘ φ.toHomeomorphSourceTarget.symm ∘ g' with hfdef
  have hfval : ∀ t, f t = φ.symm (g t) := fun t => rfl
  have hfemb : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (φ.toHomeomorphSourceTarget.symm.isEmbedding.comp hg'emb)
  refine ⟨φ.source ∩ φ ⁻¹' U'', φ.isOpen_inter_preimage hU''o, ⟨hxφ, hxW, ?_⟩, f, hfemb, ?_, ?_⟩
  · show φ x ∈ O
    rw [← hψ0]
    have : o ∈ ψ ⁻¹' O := by rw [hOS]; exact hoS
    exact this
  · rw [hfval, hg0, φ.left_inv hxφ]
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      rw [hfval]
      have hgt' := hgt t
      have hmem : g t ∈ U'' ∩ Δ.suspStructure.photonPart := by rw [hU''ph]; exact ⟨t, rfl⟩
      have hs := φ.map_target hgt'
      have hr : φ (φ.symm (g t)) = g t := φ.right_inv hgt'
      refine ⟨⟨hs, show φ (φ.symm (g t)) ∈ U'' by rw [hr]; exact hmem.1⟩, ?_⟩
      refine (photon_transfer_iff Δ φ hxφ hφ h0 hs (by rw [hr]; exact hmem.1.1.2)).2 ?_
      rw [hr]; exact hmem.2
    · rintro ⟨⟨hy, hyU⟩, hyph⟩
      have hyU' : φ y ∈ U'' := hyU
      have hph' := (photon_transfer_iff Δ φ hxφ hφ h0 hy hyU'.1.2).1 hyph
      have : φ y ∈ range g := by rw [← hU''ph]; exact ⟨hyU', hph'⟩
      obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩
      rw [hfval, ht, φ.left_inv hy]

end SingularHSStructure

/-! ## 2. Degree `2`: the count for the trivial holonomy -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The count for a trivial holonomy `δᵏ`**: at a light-like `p`, `B(p, w(·))` has exactly `k`
zeros in a period (the count of `ncard_zeros_of_lightlike`, run with `g = 1`). -/
theorem ncard_zeros_of_trivialHolonomy (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    {k : ℤ} (hC : C.HasType (.trivialHolonomy k)) :
    (({z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard : ℕ) : ℤ) = k := by
  obtain ⟨hev, hk2⟩ := hC.trivialHolonomy_two_le
  obtain ⟨θ, -, E, D, f, h, -, -, hf⟩ := hC
  obtain ⟨m, hm⟩ := hev
  set k' : ℕ := m.toNat
  have hk' : (k' : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k' := by omega
  have hg : ∃ x, (1 : GTilde) x = x := ⟨0, GTilde.one_apply 0⟩
  have h' : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k' : ℤ) * 1) := by
    have e : GTilde.delta ^ (2 * (k' : ℤ)) * 1 = f := by rw [mul_one, hk', hf, hm, two_mul]
    rw [e]; exact h
  set σ₀ := dirOf C.pt (jVec C.pt)
  have hT : tangentDirs C.pt = {σ₀, -σ₀} := tangentDirs_eq hp
  have h0 : ∀ σ ∈ tangentDirs C.pt, ∀ A : GammaP C.pt, A • σ = σ := fun σ hσ A =>
    smul_eq_of_null hp hσ A
  have hσ₀ : σ₀ ∈ tangentDirs C.pt := by rw [hT]; exact mem_insert _ _
  have hσ₁ : -σ₀ ∈ tangentDirs C.pt := by rw [hT]; exact mem_insert_of_mem _ rfl
  have n₀ := GammaLinkCircle.IsLiftedDev.ncard_chartFiber h' hk1 hg (h0 σ₀ hσ₀)
  have n₁ := GammaLinkCircle.IsLiftedDev.ncard_chartFiber h' hk1 hg (h0 (-σ₀) hσ₁)
  set T := C.chartFiber σ₀ ∪ C.chartFiber (-σ₀)
  have hdisj : Disjoint (C.chartFiber σ₀) (C.chartFiber (-σ₀)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact neg_ne_self_link C.pt σ₀ (h2.symm.trans h1)
  have hTn : T.ncard = 2 * k' := by
    rw [Set.ncard_union_eq hdisj (Set.finite_of_ncard_ne_zero (by omega))
      (Set.finite_of_ncard_ne_zero (by omega)), n₀, n₁]; ring
  have hfib : ∀ σ ∈ tangentDirs C.pt, ∀ s, Δ.d s = σ ↔ Δ.E s ∈ C.chartFiber σ := fun σ hσ s =>
    Set.ext_iff.1 (Δ.dev.preimage_chartFiber (h0 σ hσ)) s
  have hZT : {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = T.ncard := by
    refine Set.ncard_congr (fun z _ => Δ.E z) ?_ ?_ ?_
    · rintro z ⟨-, hz⟩
      have hd := (Δ.photonB_eq_zero_iff hp z).1 hz
      rw [hT] at hd
      rcases hd with hd | hd
      · exact Or.inl ((hfib σ₀ hσ₀ z).1 hd)
      · exact Or.inr ((hfib (-σ₀) hσ₁ z).1 hd)
    · rintro z z' ⟨hz, -⟩ ⟨hz', -⟩ he
      obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ he
      have h1 : (-1 : ℝ) < n := by linarith [hz.1, hz.2, hz'.1, hz'.2]
      have h2 : (n : ℝ) < 1 := by linarith [hz.1, hz.2, hz'.1, hz'.2]
      have : n = 0 := by
        have : (-1 : ℤ) < n := by exact_mod_cast h1
        have : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [this, Int.cast_zero, add_zero] at hn; exact hn.symm
    · intro x hx
      obtain ⟨s, rfl⟩ := Δ.periodic.surjective x
      have hE : Δ.E (Int.fract s) = Δ.E s := by
        conv_rhs => rw [← Int.fract_add_floor s]
        exact (Δ.periodic.add_int _ _).symm
      refine ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩, hE⟩
      rw [Δ.photonB_eq_zero_iff hp]
      rcases hx with hx | hx
      · rw [← hE] at hx; rw [(hfib σ₀ hσ₀ _).2 hx]; exact hσ₀
      · rw [← hE] at hx; rw [(hfib (-σ₀) hσ₁ _).2 hx]; exact hσ₁
  rw [hZT, hTn]; push_cast; rw [hk', hm]; ring

/-- **The regular link at a light-like point**: near `p̄` the photon part of `𝔢(L)` is an embedded
open interval through `p̄`, for a circle of type `.trivialHolonomy 2` at a light-like point. -/
theorem photon_interval_of_trivialHolonomy_two (Δ : C.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hC : C.HasType (.trivialHolonomy 2)) :
    haveI := C.nonempty
    ∃ U ∈ 𝓝 (BiSusp.north L), ∃ ψ : Ioo (-1 : ℝ) 1 → BiSusp L, IsEmbedding ψ ∧
      ψ ⟨0, by norm_num, by norm_num⟩ = BiSusp.north L ∧
      U ∩ Δ.suspStructure.photonPart = U ∩ range ψ := by
  have hn := Δ.ncard_zeros_of_trivialHolonomy hp hC
  exact Δ.photon_interval_of_ncard_two hp (by exact_mod_cast hn)

end GammaLinkCircle.DevData

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **(2) Degree `2`, light-like type, in every singular HS-structure**: a point with a link at `p̄`
of type `.lightlike b c 2` (a massless particle) has an open neighbourhood whose photon part is
the range of an embedding of `ℝ` sending `0` to it. -/
theorem IsApexLink.photon_interval_of_lightlike_two {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) {b c : Bool}
    (hC : C.HasType (.lightlike b c 2)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → M, IsEmbedding f ∧ f 0 = x ∧
      range f = U ∩ A.photonPart := by
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := id h
  haveI := C.nonempty
  refine photon_interval_transfer Δ φ hxφ hφ h0 ?_
  rw [BiSusp.eq_north_of_ht h0]
  exact Δ.photon_interval_of_lightlike_two hC

/-- **(2) Degree `2`, trivial holonomy, in every singular HS-structure**: a point with a link at
`p̄` of type `.trivialHolonomy 2` at a light-like point has an open neighbourhood whose photon part
is the range of an embedding of `ℝ` sending `0` to it. -/
theorem IsApexLink.photon_interval_of_trivialHolonomy_two {x : M} {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (h : A.IsApexLink x C)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hC : C.HasType (.trivialHolonomy 2)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → M, IsEmbedding f ∧ f 0 = x ∧
      range f = U ∩ A.photonPart := by
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := id h
  haveI := C.nonempty
  refine photon_interval_transfer Δ φ hxφ hφ h0 ?_
  rw [BiSusp.eq_north_of_ht h0]
  exact Δ.photon_interval_of_trivialHolonomy_two hp hC

/-! ## 3. The types of a singular photon -/

/-- **(3) The types of a singular photon with no singularity of degree `≥ 4`**: every type of a
link at `p̄` of such a point is `.cuspidal b`, `.extremeBTZ b`, `.lightlike b c 2` or
`.trivialHolonomy 2`. -/
theorem IsApexLink.photon_types {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : A.IsApexLink x C) (hph : x ∈ A.photonPart) (hhd : ¬ A.HasHighDegreeAt x)
    {t : LinkType} (ht : C.HasType t) :
    (∃ b, t = .cuspidal b) ∨ (∃ b, t = .extremeBTZ b) ∨ (∃ b c, t = .lightlike b c 2) ∨
      t = .trivialHolonomy 2 := by
  have hp := h.mem_photonPart_iff_minkQ.1 hph
  have hnh : ¬ t.IsHighDegree := fun hh =>
    hhd ⟨L, inferInstance, C, h, by rwa [GammaLinkCircle.hasType_iff.1 ht]⟩
  have hreg : HS.region C.pt = .bdPlus ∨ HS.region C.pt = .bdMinus := by
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with hb | hb
    · exact Or.inl (HS.region_eq_of_mem hb)
    · exact Or.inr (HS.region_eq_of_mem hb)
  obtain ⟨θ, -, E, D, f, hL, hpt⟩ := id ht
  rcases t with ⟨b, a⟩ | _ | _ | _ | b | b | ⟨b, k⟩ | ⟨b, c, k⟩ | k
  · exfalso
    have hr := hpt.1
    cases b <;> rcases hreg with h' | h' <;> rw [h'] at hr <;> cases hr
  · exfalso; have hr := hpt.1; rcases hreg with h' | h' <;> rw [h'] at hr <;> cases hr
  · exfalso; have hr := hpt.1; rcases hreg with h' | h' <;> rw [h'] at hr <;> cases hr
  · exfalso; have hr := hpt.1; rcases hreg with h' | h' <;> rw [h'] at hr <;> cases hr
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exfalso
    have hr : HS.region C.pt = .deSitter := by cases b <;> exact hpt.1
    rcases hreg with h' | h' <;> rw [h'] at hr <;> cases hr
  · obtain ⟨⟨m, hm⟩, hk2⟩ := GammaLinkCircle.HasType.degree_even (Or.inr ht)
    have hk4 : ¬ 4 ≤ k := hnh
    have : k = 2 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨b, c, by rw [this]⟩))
  · obtain ⟨⟨m, hm⟩, hk2⟩ := ht.trivialHolonomy_two_le
    have hk4 : ¬ 4 ≤ k := hnh
    have : k = 2 := by omega
    exact Or.inr (Or.inr (Or.inr (by rw [this])))

/-! ## 4. The assembly -/

/-- **(4) A singular photon with a link at `p̄` and no singularity of degree `≥ 4`** is isolated in
the photon part, or has an open neighbourhood whose photon part is an embedded `ℝ` through it. -/
theorem IsApexLink.photon_sing_local {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) (hph : x ∈ A.photonPart)
    (hhd : ¬ A.HasHighDegreeAt x) :
    (∃ U ∈ 𝓝 x, U ∩ A.photonPart = {x}) ∨
      (∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → M, IsEmbedding f ∧ f 0 = x ∧
        range f = U ∩ A.photonPart) := by
  have hT := C.hasType_linkType
  rcases h.photon_types hph hhd hT with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, c, hb⟩ | hb <;> rw [hb] at hT
  · exact Or.inl (h.photon_isolated_of_cuspExtreme ⟨b, Or.inl rfl⟩ hT)
  · exact Or.inl (h.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hT)
  · exact Or.inr (h.photon_interval_of_lightlike_two hT)
  · exact Or.inr (h.photon_interval_of_trivialHolonomy_two (h.mem_photonPart_iff_minkQ.1 hph) hT)

end SingularHSStructure

namespace IsSingularHSSurface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **(4) The singular photons of a singular HS-surface, locally** (l.1866–1873, N56 § 2): a
singular photon at which there is no singularity of degree `≥ 4` is isolated in the photon part, or
has an open neighbourhood whose photon part is the range of an embedding of `ℝ` through it. -/
theorem photon_sing_local (hA : IsSingularHSSurface M A) {x : M} (hx : x ∈ A.sing)
    (hph : x ∈ A.photonPart) (hhd : ¬ A.HasHighDegreeAt x) :
    (∃ U ∈ 𝓝 x, U ∩ A.photonPart = {x}) ∨
      (∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → M, IsEmbedding f ∧ f 0 = x ∧
        range f = U ∩ A.photonPart) := by
  obtain ⟨L, _, C, h⟩ := hA.hasApexLinks x hx
  exact h.photon_sing_local hph hhd

/-- **(4) In a causal singular HS-surface** (`bbsdef:Hcausal`, only its first clause is used): every
singular photon is isolated in the photon part or lies on an embedded `ℝ` of photons, open in it. -/
theorem photon_sing_local_of_isCausal (hA : IsSingularHSSurface M A) (hc : A.IsCausal) {x : M}
    (hx : x ∈ A.sing) (hph : x ∈ A.photonPart) :
    (∃ U ∈ 𝓝 x, U ∩ A.photonPart = {x}) ∨
      (∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → M, IsEmbedding f ∧ f 0 = x ∧
        range f = U ∩ A.photonPart) :=
  hA.photon_sing_local hx hph (hc.1 x hx)

end IsSingularHSSurface

/-! ## 5. Instances -/

/-- **Instance (second alternative)**: for each `b`, `c`, the apex `p̄` of the suspension of a
massless-particle circle (type `.lightlike b c 2`) satisfies every hypothesis of
`IsSingularHSSurface.photon_sing_local` and lies on an embedded `ℝ` of photons. -/
theorem exists_massless_photon_sing_local (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.lightlike b c 2) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      @BiSusp.north L C.nonempty ∈ Δ.suspStructure.sing ∧
      @BiSusp.north L C.nonempty ∈ Δ.suspStructure.photonPart ∧
      ¬ Δ.suspStructure.HasHighDegreeAt (@BiSusp.north L C.nonempty) ∧
      ∃ U : Set (BiSusp L), IsOpen U ∧ @BiSusp.north L C.nonempty ∈ U ∧
        ∃ f : ℝ → BiSusp L, IsEmbedding f ∧ f 0 = @BiSusp.north L C.nonempty ∧
          range f = U ∩ Δ.suspStructure.photonPart := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := exists_massless_photon_interval b c
  haveI := C.nonempty
  have hl := Δ.isApexLink_north
  have hs := hl.mem_sing
  have hlt : C.linkType = .lightlike b c 2 := GammaLinkCircle.hasType_iff.1 hC
  refine ⟨L, inferInstance, C, Δ, hC, Δ.isSingularHSSurface, hs,
    hl.mem_photonPart_iff_minkQ.2 (Δ.ncard_zeros_of_lightlike hC).1,
    Δ.not_hasHighDegreeAt (by rw [hlt]; simp [LinkType.IsHighDegree]) _ hs,
    hl.photon_interval_of_lightlike_two hC⟩

/-- **Instance (first alternative)**: for each `b` and each `t ∈ {.cuspidal b, .extremeBTZ b}`, the
apex `p̄` of the suspension of a circle of type `t` satisfies every hypothesis of
`IsSingularHSSurface.photon_sing_local` and is isolated in the photon part. -/
theorem exists_cuspExtreme_photon_sing_local (b : Bool) (t : LinkType)
    (ht : t = .cuspidal b ∨ t = .extremeBTZ b) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType t ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      @BiSusp.north L C.nonempty ∈ Δ.suspStructure.sing ∧
      @BiSusp.north L C.nonempty ∈ Δ.suspStructure.photonPart ∧
      ¬ Δ.suspStructure.HasHighDegreeAt (@BiSusp.north L C.nonempty) ∧
      ∃ U ∈ 𝓝 (@BiSusp.north L C.nonempty),
        U ∩ Δ.suspStructure.photonPart = {@BiSusp.north L C.nonempty} := by
  obtain ⟨L, _, C, Δ, hl, hce, hC, hiso⟩ := exists_isApexLink_cuspExtreme b t ht
  haveI := C.nonempty
  have hs := hl.mem_sing
  have hlt : C.linkType = t := GammaLinkCircle.hasType_iff.1 hC
  refine ⟨L, inferInstance, C, Δ, hC, Δ.isSingularHSSurface, hs,
    hl.mem_photonPart_iff_minkQ.2 (GammaLinkCircle.cuspExtreme_data hce hC).1,
    Δ.not_hasHighDegreeAt (by
      rw [hlt]; rcases ht with rfl | rfl <;> simp [LinkType.IsHighDegree]) _ hs, hiso⟩

/-- **Instance (the trivial holonomy `δ²`)**: at a light-like point `p` (one exists in `∂ℍ²₊`), the
regular link `ℓ(p)` has type `.trivialHolonomy 2`, and for every developing data the apex `p̄` of
its suspension satisfies every hypothesis of `IsSingularHSSurface.photon_sing_local` and lies on an
embedded `ℝ` of photons. -/
theorem exists_regular_photon_sing_local :
    ∃ p : HS 2, Causal.Flat.minkQ (p : 𝕄) = 0 ∧
      (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) ∧
      ∀ Δ : (GammaLinkCircle.regular p).DevData,
        IsSingularHSSurface (BiSusp (Link p)) Δ.suspStructure ∧
        @BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty ∈ Δ.suspStructure.sing ∧
        @BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty ∈
          Δ.suspStructure.photonPart ∧
        ¬ Δ.suspStructure.HasHighDegreeAt
          (@BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty) ∧
        ∃ U : Set (BiSusp (Link p)), IsOpen U ∧
          @BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty ∈ U ∧
          ∃ f : ℝ → BiSusp (Link p), IsEmbedding f ∧
            f 0 = @BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty ∧
            range f = U ∩ Δ.suspStructure.photonPart := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .bdPlus
  have hr : HS.region p = .bdPlus := HS.region_eq_of_mem hp
  have hC : (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) :=
    hasType_regular ⟨by rw [hr]; decide, by rw [hr]; decide⟩
  have hq : Causal.Flat.minkQ (p : 𝕄) = 0 := hp.1
  refine ⟨p, hq, hC, fun Δ => ?_⟩
  haveI := (GammaLinkCircle.regular p).nonempty
  have hl := Δ.isApexLink_north
  have hs := hl.mem_sing
  have hlt : (GammaLinkCircle.regular p).linkType = .trivialHolonomy 2 :=
    GammaLinkCircle.hasType_iff.1 hC
  exact ⟨Δ.isSingularHSSurface, hs, hl.mem_photonPart_iff_minkQ.2 hq,
    Δ.not_hasHighDegreeAt (by rw [hlt]; simp [LinkType.IsHighDegree]) _ hs,
    hl.photon_interval_of_trivialHolonomy_two hq hC⟩

end GX
