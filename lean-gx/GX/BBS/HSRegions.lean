import GX.BBS.PositiveEvery
import GX.BBS.EllipticAngle
import GX.BBS.HSIsotropicFoliation

/-!
# BBS § 5 opening: the photons, the hyperbolic regions and the de Sitter regions of a singular HS-surface

Target `T-bbs-hs-regions` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N51 § 4).
`papers/bbs/legacy/labeled/colI_v1.tex` l.1862–1890 (the opening of § 5, no ledger label).
No label is marked: the § 5 opening carries no `\label`, and this file proves the vocabulary,
not a labelled statement.

> It decomposes in three regions: […] *Photons:* a photon is a point corresponding in every
> HS-chart to points in $\partial\HH^2_\pm$. Observe that a photon might be singular, *i.e.*
> corresponds to a light-like singularity (a massless particle or an extreme BTZ-like
> singularity). (l.1863–1868)
>
> *Hyperbolic regions:* They are the connected components of the open subset $\HH^2(\Sigma)$ of
> $\Sigma$ corresponding to the time-like regions $\HH^2_\pm$ of $\HS^2$. (l.1875–1877)
>
> *De Sitter regions:* They are the connected components of the open subset $\dS^2(\Sigma)$ of
> $\Sigma$ corresponding to the time-like regions $\dS^2$ of $\HS^2$. (l.1884–1886)

## Main declarations (all proved, 0 `sorry`)

For `A : GX.SingularHSStructure M` and `b : Bool` (`GX.hypPiece b`, `b = true` future):
* **The parts.** `GX.SingularHSStructure.regPiece A P` (the regular points read in the piece `P`
  of `HS²` by a chart; `regPiece .deSitter = regDeSitter`, `GX.SingularHSStructure.regPiece_deSitter`),
  `GX.SingularHSStructure.singPiece A P` (the singular points with a link at `p̄` whose point is
  in `P`), `GX.SingularHSStructure.hypPart A b` (`ℍ²±(Σ)`), `GX.SingularHSStructure.dsPart A`
  (`dS²(Σ)`), `GX.SingularHSStructure.photonPart A` (`𝒫(Σ)`, the rest).
* **Chart and link independence.** `GX.SingularHSStructure.mem_regPiece_iff` (every chart);
  `GX.SingularHSStructure.IsApexLink.region_eq` (two links at `p̄` of one point, one time-like:
  the same piece, through the move of `GX.GammaLinkCircle.DevData.exists_transfer`);
  `GX.SingularHSStructure.mem_singPiece_hypPiece_iff` (every link);
  `GX.SingularHSStructure.IsApexLink.mem_sing` (a point with a link is singular).
* **The partition.** `GX.SingularHSStructure.disjoint_hypPart`,
  `GX.SingularHSStructure.disjoint_hypPart_dsPart`, `GX.SingularHSStructure.mem_parts`
  (every point is in one of the four), and the photons as the complement.
  Regular photons: `GX.SingularHSStructure.mem_photonPart_iff_of_notMem_sing` (every chart reads
  `∂ℍ²±`) and `GX.SingularHSStructure.mem_photonPart_iff_isPhoton` (`GX.IsPhoton` on `Σ ∖ 𝒮`,
  through `GX.SingularHSStructure.hasGroupoid_reg`). Singular photons:
  `GX.SingularHSStructure.mem_photonPart_iff_of_mem_sing` (a singular point is a photon iff every
  link at `p̄` is at a light-like point) and `GX.IsSingularHSSurface.photon_sing_lightlike` (on a
  singular HS-surface such a link exists, `GX.IsSingularHSSurface.hasApexLinks`; l.1867).
* **Openness.** `GX.SingularHSStructure.isOpen_hypPart`, `GX.SingularHSStructure.isOpen_dsPart`,
  `GX.SingularHSStructure.isClosed_photonPart`;
  the core at the apex, `GX.GammaLinkCircle.DevData.exists_ht_lt_region` (near `p̄` the regular
  points of `𝔢(L)` read in the piece of `p`).
* **The regions.** `GX.SingularHSStructure.hypRegions A b`, `GX.SingularHSStructure.dsRegions A`:
  the connected components; connected, pairwise disjoint, covering their part
  (`…sUnion_hypRegions`, `…pairwiseDisjoint_hypRegions`, and the `ds` forms), open on a locally
  connected `Σ` (`…isOpen_of_mem_hypRegions`), hence on every singular HS-surface
  (`GX.IsSingularHSSurface.isOpen_of_mem_hypRegions`, `…isOpen_of_mem_dsRegions`, through
  `GX.IsTopologicalSurface.locallyConnectedSpace`). The paper's alternative description of the
  de Sitter regions (l.1887–1888, the components of `Σ ∖ 𝒫` that are not hyperbolic regions):
  `GX.SingularHSStructure.dsRegions_eq` (through `GX.connectedComponentIn_union_open_left`).
* **Instances.** `GX.SingularHSStructure.hypPart_ofHSSurface_hs2`, `…dsPart_ofHSSurface_hs2`,
  `…photonPart_ofHSSurface_hs2` (`HS²` itself: the pieces); `GX.exists_susp_elliptic_hypPart`
  (the suspension of a time-like elliptic circle of any cone angle: `p̄ ∈ ℍ²₊(Σ)`,
  `−p̄ ∈ ℍ²₋(Σ)`); `GX.exists_susp_spacelike_dsPart` (a degree-2 space-like circle at
  `isoBasePt`: `p̄, −p̄ ∈ dS²(Σ)`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « $\Sigma$ a closed connected positive causal HS-surface » (l.1863) | ⚠ weakened: the parts are defined, disjoint and open for every `SingularHSStructure`; only the singular-photon clause and the openness of the regions (through local connectedness) use `IsSingularHSSurface`, nothing uses compactness, positivity or causality |
| « corresponding in every HS-chart » | ✓ regular points: every chart (`mem_regPiece_iff`); singular points: every link at `p̄` for time-like ones (`mem_singPiece_hypPiece_iff`) |
| « the open subset » | ✓ proved (`isOpen_hypPart`, `isOpen_dsPart`) |
| « connected components » | ✓ `connectedComponentIn` |

## SCOPE (disclosed)

* **(a) Degree 0 (DEC-213 definitional choice).** A singular point is in `dsPart` as soon as one
  link at `p̄` is at a point of `dS²`. Whether a degree-`0` point could also have a link at a
  light-like point is not known (`GX.BBS.HSApexDegree` SCOPE (a), T-bbs-apex-degree-zero); the
  definition gives `dsPart` precedence, so the four parts partition `Σ` by construction. A
  time-like link and a de Sitter link at one point are excluded (`IsApexLink.minkQ_lt_zero`).
* **(b)** The paper's further claims on these sets (the photons a finite union of circles and
  points, the regions hyperbolic or de Sitter surfaces with their boundaries) are not claimed here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Near the apex `p̄`, the regular points of `𝔢(L)` read in the piece of `p` -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Near `p̄` the regular points of `𝔢(L)` read in the piece of `p`**: if `p` lies in an open
piece `P`, there is a height `δ` such that every regular point of height `< δ` is read in `P` by
every cone chart (`g • arcPt p w t` with `g ∈ Γ_p`, `t` small, uniformly over a period). -/
theorem exists_ht_lt_region (Δ : C.DevData) {P : HSPiece} (hP : IsOpen (HS.piece 2 P))
    (hp : C.pt ∈ HS.piece 2 P) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ q : BiSusp L, BiSusp.ht q < δ → q ∉ BiSusp.poles L →
      ∀ e ∈ Δ.suspAtlas, q ∈ e.source → e q ∈ HS.piece 2 P := by
  have hT : Tendsto (fun z : ℝ × ℝ => arcPt C.pt (Δ.vlift z.2) z.1)
      (𝓝 (0 : ℝ) ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 C.pt) :=
    tendsto_arcPt_of_bounded (S := Prod.snd) (T := Prod.fst) Δ.continuous_vlift
      Δ.tpMk_vlift_ne ((eventually_principal.2 fun _ h => h).prod_inr _) tendsto_fst
  have h1 := eventually_prod_principal_iff.1 (hT (hP.mem_nhds hp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (ε / 2) (Real.pi / 2), lt_min (by linarith) (by linarith [Real.pi_pos]),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun q hq hqp e he hqe => ?_⟩
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective q
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  have h0 := BiSusp.notMem_poles_iff.1 hqp
  rw [BiSusp.ht_mk] at h0 hq
  have hE : Δ.E (Int.fract s) = Δ.E s := by
    rw [← Δ.periodic.add_int (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  rw [← hE] at hqe ⊢
  obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he
    (ŝ := fun _ => Int.fract s) continuous_const (τ := fun _ => t) h0.1 h0.2 hqe
  rw [hg.self_of_nhds, HS.smul_mem_piece_iff]
  refine hball ?_ (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
  linarith [min_le_left (ε / 2) (Real.pi / 2)]

end GammaLinkCircle.DevData

/-! ## 2. The parts of a singular HS-surface -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)

/-- The regular points read in the piece `P` of `HS²` by some chart of `A` (by every chart:
`GX.SingularHSStructure.mem_regPiece_iff`). -/
def regPiece (P : HSPiece) : Set M :=
  {x | ∃ e ∈ A.atlas, x ∈ e.source ∧ e x ∈ HS.piece 2 P}

/-- The points with a link at `p̄` (`GX.SingularHSStructure.IsApexLink`) whose point `p` lies in
the piece `P` (necessarily singular: `GX.SingularHSStructure.IsApexLink.mem_sing`). -/
def singPiece (P : HSPiece) : Set M :=
  {x | ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    C.pt ∈ HS.piece 2 P}

/-- **`ℍ²±(Σ)`** (l.1875–1877), `b = true` future: the regular points read in `ℍ²±`, and the
singular points with a link at `p̄` at a point of `ℍ²±`. -/
def hypPart (b : Bool) : Set M := A.regPiece (hypPiece b) ∪ A.singPiece (hypPiece b)

/-- **`dS²(Σ)`** (l.1884–1886): the regular de Sitter points (`GX.SingularHSStructure.regDeSitter`)
and the singular points with a link at `p̄` at a point of `dS²`. SCOPE (a). -/
def dsPart : Set M := A.regDeSitter ∪ A.singPiece .deSitter

/-- **The photons `𝒫(Σ)`** (l.1866–1868): the points in neither `ℍ²₊(Σ)`, `ℍ²₋(Σ)` nor `dS²(Σ)`. -/
def photonPart : Set M := (A.hypPart true ∪ A.hypPart false ∪ A.dsPart)ᶜ

/-- **The hyperbolic regions** (l.1875), future (`b = true`) or past: the connected components of
`ℍ²±(Σ)`. -/
def hypRegions (b : Bool) : Set (Set M) :=
  {U | ∃ x ∈ A.hypPart b, U = connectedComponentIn (A.hypPart b) x}

/-- **The de Sitter regions** (l.1884): the connected components of `dS²(Σ)`. -/
def dsRegions : Set (Set M) :=
  {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x}

variable {A}

theorem regPiece_deSitter : A.regPiece .deSitter = A.regDeSitter := rfl

/-- **The piece of a regular point does not depend on the chart.** -/
theorem mem_regPiece_iff {P : HSPiece} {x : M} :
    x ∈ A.regPiece P ↔ x ∉ A.sing ∧ ∀ e ∈ A.atlas, x ∈ e.source → e x ∈ HS.piece 2 P := by
  constructor
  · rintro ⟨e, he, hx, hd⟩
    refine ⟨fun hs => ?_, fun e' he' hx' => ?_⟩
    · have : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
      rw [A.support_eq] at this
      exact this hs
    · obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx hx'
      rw [hg.self_of_nhds]
      exact (HS.smul_mem_piece_iff g).2 hd
  · rintro ⟨hs, h⟩
    obtain ⟨e, he, hx⟩ := A.exists_chart hs
    exact ⟨e, he, hx, h e he hx⟩

/-- A point with a link at `p̄` is singular. -/
theorem IsApexLink.mem_sing {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : A.IsApexLink x C) : x ∈ A.sing := by
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  refine (hφ.1 x hx).1 ?_
  show φ x ∈ BiSusp.poles L
  exact Or.inl h0

/-- **Two links at `p̄` of one point, one at a time-like point: their points lie in the same piece**
(the move `B • p′ = p` of `GX.GammaLinkCircle.DevData.exists_transfer`, and `GX.HS.region_smul`). -/
theorem IsApexLink.region_eq {x : M} {L₁ L₂ : Type} [TopologicalSpace L₁] [TopologicalSpace L₂]
    {C₁ : GammaLinkCircle L₁} {C₂ : GammaLinkCircle L₂} (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hp : Causal.Flat.minkQ (C₁.pt : 𝕄) < 0) :
    HS.region C₂.pt = HS.region C₁.pt := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  have hp₂ := h₁.minkQ_lt_zero h₂ hp
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, h0⟩ := h₁.exists_isIso_north h₂
  obtain ⟨B, hB, -⟩ := Δ₁.exists_transfer Δ₂ hN hφ h0
    (fun θ E D f _ h y => h.apply_ne_of_timelike hp₂ y)
  rw [← hB, HS.region_smul]

/-! ## 3. The partition -/

/-- The points of `ℍ²±` are time-like. -/
theorem _root_.GX.minkQ_lt_zero_of_mem_hypPiece {σ : HS 2} {b : Bool}
    (h : σ ∈ HS.piece 2 (hypPiece b)) : Causal.Flat.minkQ (σ : 𝕄) < 0 := by
  cases b
  · have h' : Causal.Flat.IsFutureTimelike (-(σ : 𝕄)) := h
    simpa using h'.2
  · exact (show Causal.Flat.IsFutureTimelike (σ : 𝕄) from h).2

/-- `ℍ²±` is open. -/
theorem _root_.GX.isOpen_piece_hypPiece (b : Bool) : IsOpen (HS.piece 2 (hypPiece b)) := by
  cases b
  · exact HS.isOpen_hypMinus
  · exact HS.isOpen_hypPlus

theorem regPiece_subset_compl_sing (P : HSPiece) : A.regPiece P ⊆ A.singᶜ :=
  fun _ hx => (mem_regPiece_iff.1 hx).1

theorem singPiece_subset_sing (P : HSPiece) : A.singPiece P ⊆ A.sing := by
  rintro x ⟨L, _, C, hC, -⟩
  exact hC.mem_sing

/-- Two charts at a regular point read it in the same piece. -/
theorem region_chart_eq {e e' : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    (he' : e' ∈ A.atlas) {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    HS.region (e' x) = HS.region (e x) := by
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx hx'
  rw [hg.self_of_nhds, HS.region_smul]

/-- A regular point is in `regPiece P` iff one chart (any chart) reads it in `P`. -/
theorem mem_regPiece_iff_region {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) {x : M}
    (hx : x ∈ e.source) {P : HSPiece} : x ∈ A.regPiece P ↔ HS.region (e x) = P := by
  rw [← HS.mem_piece_iff_region]
  exact ⟨fun h => (mem_regPiece_iff.1 h).2 e he hx, fun h => ⟨e, he, hx, h⟩⟩

theorem disjoint_regPiece {P Q : HSPiece} (hPQ : P ≠ Q) :
    Disjoint (A.regPiece P) (A.regPiece Q) := by
  refine Set.disjoint_left.2 fun x hP hQ => hPQ ?_
  obtain ⟨e, he, hx, hd⟩ := hP
  rw [← HS.region_eq_of_mem hd, ← HS.region_eq_of_mem ((mem_regPiece_iff.1 hQ).2 e he hx)]

/-- **A time-like singular point is read on one side through every link at `p̄`.** -/
theorem mem_singPiece_hypPiece_iff {x : M} {b : Bool} :
    x ∈ A.singPiece (hypPiece b) ↔
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C) ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C →
          C.pt ∈ HS.piece 2 (hypPiece b) := by
  constructor
  · rintro ⟨L, _, C, hC, hp⟩
    refine ⟨⟨L, inferInstance, C, hC⟩, fun L' _ C' hC' => ?_⟩
    rw [HS.mem_piece_iff_region, hC.region_eq hC' (minkQ_lt_zero_of_mem_hypPiece hp),
      HS.region_eq_of_mem hp]
  · rintro ⟨⟨L, _, C, hC⟩, h⟩
    exact ⟨L, inferInstance, C, hC, h L inferInstance C hC⟩

/-- A singular point with a link at a point of `dS²` has no link at a time-like point. -/
theorem singPiece_deSitter_not_timelike {x : M} (hx : x ∈ A.singPiece .deSitter)
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hC : A.IsApexLink x C) :
    ¬ Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
  obtain ⟨L', _, C', hC', hp⟩ := hx
  intro hlt
  have := hC.minkQ_lt_zero hC' hlt
  exact absurd (show 0 < Causal.Flat.minkQ (C'.pt : 𝕄) from hp) (not_lt.2 this.le)

theorem disjoint_singPiece_hypPiece : Disjoint (A.singPiece (hypPiece true))
    (A.singPiece (hypPiece false)) := by
  refine Set.disjoint_left.2 fun x h₁ h₂ => ?_
  obtain ⟨L, _, C, hC, hp⟩ := h₁
  obtain ⟨L', _, C', hC', hp'⟩ := h₂
  have h := hC.region_eq hC' (minkQ_lt_zero_of_mem_hypPiece hp)
  rw [HS.region_eq_of_mem hp, HS.region_eq_of_mem hp'] at h
  exact absurd h (by decide)

theorem disjoint_singPiece_hypPiece_deSitter (b : Bool) :
    Disjoint (A.singPiece (hypPiece b)) (A.singPiece .deSitter) := by
  refine Set.disjoint_left.2 fun x h₁ h₂ => ?_
  obtain ⟨L, _, C, hC, hp⟩ := h₁
  exact singPiece_deSitter_not_timelike h₂ hC (minkQ_lt_zero_of_mem_hypPiece hp)

/-- **`ℍ²₊(Σ)` and `ℍ²₋(Σ)` are disjoint.** -/
theorem disjoint_hypPart : Disjoint (A.hypPart true) (A.hypPart false) := by
  refine Set.disjoint_left.2 fun x h₁ h₂ => ?_
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Set.disjoint_left.1 (A.disjoint_regPiece (by decide)) h₁ h₂
  · exact A.regPiece_subset_compl_sing _ h₁ (A.singPiece_subset_sing _ h₂)
  · exact A.regPiece_subset_compl_sing _ h₂ (A.singPiece_subset_sing _ h₁)
  · exact Set.disjoint_left.1 A.disjoint_singPiece_hypPiece h₁ h₂

/-- **`ℍ²±(Σ)` and `dS²(Σ)` are disjoint.** -/
theorem disjoint_hypPart_dsPart (b : Bool) : Disjoint (A.hypPart b) A.dsPart := by
  refine Set.disjoint_left.2 fun x h₁ h₂ => ?_
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Set.disjoint_left.1 (A.disjoint_regPiece (by cases b <;> decide)) h₁ h₂
  · exact A.regPiece_subset_compl_sing _ h₁ (A.singPiece_subset_sing _ h₂)
  · exact A.regPiece_subset_compl_sing _ h₂ (A.singPiece_subset_sing _ h₁)
  · exact Set.disjoint_left.1 (A.disjoint_singPiece_hypPiece_deSitter b) h₁ h₂

/-- **The four parts cover `Σ`** (pairwise disjoint: `disjoint_hypPart`, `disjoint_hypPart_dsPart`,
and `photonPart` is the complement of the other three). -/
theorem mem_parts (x : M) :
    x ∈ A.hypPart true ∨ x ∈ A.hypPart false ∨ x ∈ A.dsPart ∨ x ∈ A.photonPart := by
  by_cases h : x ∈ A.hypPart true ∪ A.hypPart false ∪ A.dsPart
  · rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **A regular point is a photon iff every chart reads it in `∂ℍ²±`** (l.1866–1867). -/
theorem mem_photonPart_iff_of_notMem_sing {x : M} (hx : x ∉ A.sing) :
    x ∈ A.photonPart ↔
      ∀ e ∈ A.atlas, x ∈ e.source → e x ∈ HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus := by
  obtain ⟨e₀, he₀, hx₀⟩ := A.exists_chart hx
  have hs : ∀ P, x ∉ A.singPiece P := fun P h => hx (A.singPiece_subset_sing P h)
  have key : x ∈ A.photonPart ↔ HS.region (e₀ x) = .bdPlus ∨ HS.region (e₀ x) = .bdMinus := by
    simp only [photonPart, hypPart, dsPart, ← regPiece_deSitter, mem_compl_iff, mem_union,
      hs, or_false, mem_regPiece_iff_region he₀ hx₀, hypPiece]
    cases HS.region (e₀ x) <;> simp
  rw [key]
  constructor
  · intro h e he hxe
    rw [mem_union, HS.mem_piece_iff_region, HS.mem_piece_iff_region,
      A.region_chart_eq he₀ he hx₀ hxe]
    exact h
  · intro h
    rcases h e₀ he₀ hx₀ with h | h
    · exact Or.inl (HS.region_eq_of_mem h)
    · exact Or.inr (HS.region_eq_of_mem h)

/-- The HS-structure of `Σ ∖ 𝒮` (no Hausdorffness needed). -/
theorem hasGroupoid_reg (A : SingularHSStructure M) :
    letI := A.regChartedSpace
    HasGroupoid A.regOpens (gxGroupoid (Causal.Flat.lorentz 2) (HS 2)) := by
  letI := A.regChartedSpace
  refine ⟨fun {f f'} hf hf' => ?_⟩
  obtain ⟨e, he, h, rfl⟩ := hf
  obtain ⟨e', he', h', rfl⟩ := hf'
  refine symm_trans_mem_gxGroupoid fun x hx => ?_
  have hx1 : (x : M) ∈ e.source := by
    have := hx.1
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  have hx2 : (x : M) ∈ e'.source := by
    have := hx.2
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx1 hx2
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-- **The regular photons are the photons of the HS-surface `Σ ∖ 𝒮`** (`GX.IsPhoton`,
PhotonCircles). -/
theorem mem_photonPart_iff_isPhoton (x : A.regOpens) :
    letI := A.regChartedSpace
    haveI := A.hasGroupoid_reg
    (x : M) ∈ A.photonPart ↔ IsPhoton x := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  rw [isPhoton_iff, A.mem_photonPart_iff_of_notMem_sing x.2]
  have hr : hsRegion x = HS.region (A.chartFor x x) := rfl
  rw [hr]
  constructor
  · intro h
    rcases h _ (A.chartFor_mem x) (A.mem_chartFor_source x) with h | h
    · exact Or.inl (HS.region_eq_of_mem h)
    · exact Or.inr (HS.region_eq_of_mem h)
  · intro h e he hxe
    rw [mem_union, HS.mem_piece_iff_region, HS.mem_piece_iff_region,
      A.region_chart_eq (A.chartFor_mem x) he (A.mem_chartFor_source x) hxe]
    exact h

/-- **A singular point is a photon iff every link at `p̄` is at a light-like point** (l.1867,
« a photon might be singular, *i.e.* corresponds to a light-like singularity »). -/
theorem mem_photonPart_iff_of_mem_sing {x : M} (hx : x ∈ A.sing) :
    x ∈ A.photonPart ↔ ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C → C.pt ∈ HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus := by
  have hr : ∀ P, x ∉ A.regPiece P := fun P h => A.regPiece_subset_compl_sing P h hx
  constructor
  · intro h L _ C hC
    have hm := HS.mem_piece_region C.pt
    simp only [photonPart, hypPart, dsPart, ← regPiece_deSitter, mem_compl_iff, mem_union, hr,
      false_or, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases hreg : HS.region C.pt <;> rw [hreg] at hm
    · exact absurd ⟨L, inferInstance, C, hC, hm⟩ h1
    · exact absurd ⟨L, inferInstance, C, hC, hm⟩ h2
    · exact absurd ⟨L, inferInstance, C, hC, hm⟩ h3
    · exact Or.inl hm
    · exact Or.inr hm
  · intro h hm
    have hbd : ∀ P, P ≠ .bdPlus → P ≠ .bdMinus → x ∉ A.singPiece P := by
      rintro P h1 h2 ⟨L, _, C, hC, hp⟩
      rcases h L inferInstance C hC with h' | h'
      · exact h1 ((HS.region_eq_of_mem hp).symm.trans (HS.region_eq_of_mem h'))
      · exact h2 ((HS.region_eq_of_mem hp).symm.trans (HS.region_eq_of_mem h'))
    rcases hm with (hm | hm) | hm
    · rcases hm with hm | hm
      · exact hr _ hm
      · exact hbd _ (by decide) (by decide) hm
    · rcases hm with hm | hm
      · exact hr _ hm
      · exact hbd _ (by decide) (by decide) hm
    · rcases hm with hm | hm
      · exact hr _ hm
      · exact hbd _ (by decide) (by decide) hm

/-! ## 4. Openness -/

theorem isOpen_regPiece {P : HSPiece} (hP : IsOpen (HS.piece 2 P)) : IsOpen (A.regPiece P) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨e, he, hx, hd⟩
  exact ⟨e.source ∩ e ⁻¹' HS.piece 2 P, fun y hy => ⟨e, he, hy.1, hy.2⟩,
    e.isOpen_inter_preimage hP, hx, hd⟩

/-- **At a singular point with a link at `p̄` at a point of an open piece `P`**, a neighbourhood
consists of the point and of regular points read in `P`. -/
theorem exists_isOpen_of_mem_singPiece {P : HSPiece} (hP : IsOpen (HS.piece 2 P)) {x : M}
    (hx : x ∈ A.singPiece P) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ A.regPiece P ∪ {x} := by
  obtain ⟨L, _, C, ⟨Δ, φ, hxφ, hφ, h0⟩, hp⟩ := hx
  haveI := C.nonempty
  obtain ⟨δ, hδ, hδπ, hreg⟩ := Δ.exists_ht_lt_region hP hp
  refine ⟨φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < δ},
    φ.isOpen_inter_preimage (isOpen_lt BiSusp.continuous_ht continuous_const),
    ⟨hxφ, show BiSusp.ht (φ x) < δ by rw [h0]; exact hδ⟩, fun y hy => ?_⟩
  by_cases hys : y ∈ A.sing
  · right
    have hpole : φ y ∈ BiSusp.poles L := (hφ.1 y hy.1).2 hys
    have hy0 : BiSusp.ht (φ y) = 0 := by
      rcases hpole with h | h
      · exact h
      · exact absurd (h ▸ hy.2 : Real.pi < δ) (not_lt.2 hδπ.le)
    have hxy : φ y = φ x := by
      rw [BiSusp.eq_north_of_ht hy0, BiSusp.eq_north_of_ht h0]
    exact φ.injOn hy.1 hxφ hxy
  · left
    obtain ⟨e, he, hye⟩ := A.exists_chart hys
    have hnp : φ y ∉ BiSusp.poles L := fun h => hys ((hφ.1 y hy.1).1 h)
    have hsupp : φ y ∈ support Δ.suspAtlas := by rw [Δ.support_suspAtlas]; exact hnp
    obtain ⟨e', he', hye'⟩ := mem_support.1 hsupp
    obtain ⟨g, hg⟩ := hφ.2 y hy.1 hys e he hye e' he' hye'
    have h1 := hreg (φ y) hy.2 hnp e' he' hye'
    rw [hg.self_of_nhds, HS.smul_mem_piece_iff] at h1
    exact ⟨e, he, hye, h1⟩

theorem isOpen_union_singPiece {P : HSPiece} (hP : IsOpen (HS.piece 2 P)) :
    IsOpen (A.regPiece P ∪ A.singPiece P) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x (hx | hx)
  · exact ⟨A.regPiece P, subset_union_left, A.isOpen_regPiece hP, hx⟩
  · obtain ⟨U, hU, hxU, hsub⟩ := A.exists_isOpen_of_mem_singPiece hP hx
    refine ⟨U, fun y hy => ?_, hU, hxU⟩
    rcases hsub hy with h | h
    · exact Or.inl h
    · rw [mem_singleton_iff.1 h]; exact Or.inr hx

/-- **`ℍ²±(Σ)` is open.** -/
theorem isOpen_hypPart (b : Bool) : IsOpen (A.hypPart b) :=
  A.isOpen_union_singPiece (isOpen_piece_hypPiece b)

/-- **`dS²(Σ)` is open.** -/
theorem isOpen_dsPart : IsOpen A.dsPart :=
  A.isOpen_union_singPiece HS.isOpen_deSitter

/-- The photons form a closed set. -/
theorem isClosed_photonPart : IsClosed A.photonPart :=
  (((A.isOpen_hypPart true).union (A.isOpen_hypPart false)).union A.isOpen_dsPart).isClosed_compl

/-! ## 5. The regions -/

theorem isOpen_of_mem_hypRegions [LocallyConnectedSpace M] {b : Bool} {U : Set M}
    (hU : U ∈ A.hypRegions b) : IsOpen U := by
  obtain ⟨x, -, rfl⟩ := hU
  exact (A.isOpen_hypPart b).connectedComponentIn

theorem isOpen_of_mem_dsRegions [LocallyConnectedSpace M] {U : Set M} (hU : U ∈ A.dsRegions) :
    IsOpen U := by
  obtain ⟨x, -, rfl⟩ := hU
  exact A.isOpen_dsPart.connectedComponentIn

theorem isConnected_of_mem_hypRegions {b : Bool} {U : Set M} (hU : U ∈ A.hypRegions b) :
    IsConnected U := by
  obtain ⟨x, hx, rfl⟩ := hU
  exact isConnected_connectedComponentIn_iff.2 hx

theorem isConnected_of_mem_dsRegions {U : Set M} (hU : U ∈ A.dsRegions) : IsConnected U := by
  obtain ⟨x, hx, rfl⟩ := hU
  exact isConnected_connectedComponentIn_iff.2 hx

theorem sUnion_hypRegions (b : Bool) : ⋃₀ A.hypRegions b = A.hypPart b := by
  ext y
  constructor
  · rintro ⟨U, ⟨x, -, rfl⟩, hy⟩
    exact connectedComponentIn_subset _ _ hy
  · intro hy
    exact ⟨_, ⟨y, hy, rfl⟩, mem_connectedComponentIn hy⟩

theorem sUnion_dsRegions : ⋃₀ A.dsRegions = A.dsPart := by
  ext y
  constructor
  · rintro ⟨U, ⟨x, -, rfl⟩, hy⟩
    exact connectedComponentIn_subset _ _ hy
  · intro hy
    exact ⟨_, ⟨y, hy, rfl⟩, mem_connectedComponentIn hy⟩

theorem pairwiseDisjoint_hypRegions (b : Bool) : (A.hypRegions b).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ hne
  refine Set.disjoint_left.2 fun z hz hz' => hne ?_
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

theorem pairwiseDisjoint_dsRegions : A.dsRegions.PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ hne
  refine Set.disjoint_left.2 fun z hz hz' => hne ?_
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

/-- The component in `u ∪ v` of a point of `u`, for `u, v` open and disjoint, is its component
in `u`. -/
theorem _root_.GX.connectedComponentIn_union_open_left {X : Type*} [TopologicalSpace X]
    {u v : Set X} (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v) {x : X} (hx : x ∈ u) :
    connectedComponentIn (u ∪ v) x = connectedComponentIn u x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hc := isPreconnected_connectedComponentIn (F := u ∪ v) (x := x)
  have hsub : connectedComponentIn (u ∪ v) x ⊆ u :=
    hc.subset_left_of_subset_union hu hv huv (connectedComponentIn_subset _ _)
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
  exact hc.subset_connectedComponentIn (mem_connectedComponentIn (Or.inl hx)) hsub

theorem compl_photonPart : A.photonPartᶜ = A.hypPart true ∪ A.hypPart false ∪ A.dsPart := by
  rw [photonPart, compl_compl]

/-- **The de Sitter regions are the components of `Σ ∖ 𝒫` that are not hyperbolic regions**
(l.1887–1888, « Alternatively, they are the connected components of $\Sigma \setminus \mathcal{P}$
that are not hyperbolic regions »). -/
theorem dsRegions_eq : A.dsRegions = {U | ∃ x ∈ A.photonPartᶜ,
    U = connectedComponentIn A.photonPartᶜ x ∧ U ∉ A.hypRegions true ∧ U ∉ A.hypRegions false} := by
  have hH := (A.isOpen_hypPart true).union (A.isOpen_hypPart false)
  have hHd : Disjoint (A.hypPart true ∪ A.hypPart false) A.dsPart :=
    Disjoint.union_left (A.disjoint_hypPart_dsPart true) (A.disjoint_hypPart_dsPart false)
  have hF : A.photonPartᶜ = A.dsPart ∪ (A.hypPart true ∪ A.hypPart false) := by
    rw [compl_photonPart, union_comm]
  have hcompHyp : ∀ b, ∀ y ∈ A.hypPart b,
      connectedComponentIn A.photonPartᶜ y = connectedComponentIn (A.hypPart b) y := by
    intro b y hy
    have e : A.photonPartᶜ = A.hypPart b ∪ (A.hypPart (!b) ∪ A.dsPart) := by
      rw [compl_photonPart]; cases b <;> ext z <;> simp only [mem_union, Bool.not_true,
        Bool.not_false] <;> tauto
    rw [e]
    refine connectedComponentIn_union_open_left (A.isOpen_hypPart b)
      ((A.isOpen_hypPart _).union A.isOpen_dsPart) (Disjoint.union_right ?_
        (A.disjoint_hypPart_dsPart b)) hy
    cases b
    · exact A.disjoint_hypPart.symm
    · exact A.disjoint_hypPart
  ext U
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxF : x ∈ A.photonPartᶜ := by rw [compl_photonPart]; exact Or.inr hx
    refine ⟨x, hxF, ?_, ?_, ?_⟩
    · rw [hF, connectedComponentIn_union_open_left A.isOpen_dsPart hH hHd.symm hx]
    all_goals
      rintro ⟨y, hy, hU⟩
      have hxU : x ∈ connectedComponentIn (A.hypPart _) y := hU ▸ mem_connectedComponentIn hx
      exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart _)
        (connectedComponentIn_subset _ _ hxU) hx
  · rintro ⟨x, hxF, rfl, h1, h2⟩
    rw [compl_photonPart] at hxF
    rcases hxF with (hx | hx) | hx
    · exact absurd ⟨x, hx, hcompHyp true x hx⟩ h1
    · exact absurd ⟨x, hx, hcompHyp false x hx⟩ h2
    · refine ⟨x, hx, ?_⟩
      rw [hF, connectedComponentIn_union_open_left A.isOpen_dsPart hH hHd.symm hx]

/-! ## 6. The instance `HS²` -/

theorem regPiece_ofHSSurface_hs2 (P : HSPiece) :
    (ofHSSurface (HS 2)).regPiece P = HS.piece 2 P := by
  ext x
  constructor
  · rintro ⟨e, he, -, hd⟩
    have he' : e = OpenPartialHomeomorph.refl (HS 2) := chartedSpaceSelf_atlas.1 he
    subst he'
    exact hd
  · intro hx
    exact ⟨OpenPartialHomeomorph.refl (HS 2), chartedSpaceSelf_atlas.2 rfl, mem_univ _, hx⟩

theorem singPiece_ofHSSurface (N : Type*) [TopologicalSpace N] [ChartedSpace (HS 2) N]
    [IsHSSurface N] (P : HSPiece) : (ofHSSurface N).singPiece P = ∅ :=
  eq_empty_of_subset_empty ((ofHSSurface N).singPiece_subset_sing P)

/-- **Instance**: in `HS²`, `ℍ²±(Σ) = ℍ²±`. -/
theorem hypPart_ofHSSurface_hs2 (b : Bool) :
    (ofHSSurface (HS 2)).hypPart b = HS.piece 2 (hypPiece b) := by
  rw [hypPart, regPiece_ofHSSurface_hs2, singPiece_ofHSSurface, union_empty]

/-- **Instance**: in `HS²`, `dS²(Σ) = dS²`. -/
theorem dsPart_ofHSSurface_hs2 : (ofHSSurface (HS 2)).dsPart = HS.piece 2 .deSitter := by
  rw [dsPart, ← regPiece_deSitter, regPiece_ofHSSurface_hs2, singPiece_ofHSSurface, union_empty]

/-- **Instance**: in `HS²`, the photons are `∂ℍ²₊ ∪ ∂ℍ²₋`. -/
theorem photonPart_ofHSSurface_hs2 :
    (ofHSSurface (HS 2)).photonPart = HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus := by
  ext σ
  rw [photonPart, hypPart_ofHSSurface_hs2, hypPart_ofHSSurface_hs2, dsPart_ofHSSurface_hs2]
  simp only [mem_compl_iff, mem_union, HS.mem_piece_iff_region, hypPiece]
  cases HS.region σ <;> simp

end SingularHSStructure

/-! ## 7. Singular HS-surfaces: links, singular photons, local connectedness -/

namespace IsSingularHSSurface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **Every singular point of a singular HS-surface has a link at `p̄`** (a link at `−p̄` is turned
by the flip, `GX.SingularHSStructure.isApexLink_antipode_of_south`). -/
theorem hasApexLinks (hA : IsSingularHSSurface M A) : A.HasApexLinks := by
  intro x hx
  obtain ⟨L, _, C, Δ, φ, hxφ, hφ⟩ := hA.2.2 x hx
  haveI := C.nonempty
  have hpole : φ x ∈ BiSusp.poles L := (hφ.1 x hxφ).2 hx
  rcases hpole with h | h
  · exact ⟨L, inferInstance, C, Δ, φ, hxφ, hφ, h⟩
  · exact ⟨L, inferInstance, C.antipode,
      SingularHSStructure.isApexLink_antipode_of_south Δ hxφ hφ (BiSusp.eq_south_of_ht h)⟩

/-- **A singular photon of a singular HS-surface is a light-like singularity** (l.1867): it has a
link at `p̄`, and every link at `p̄` is at a point of `∂ℍ²₊ ∪ ∂ℍ²₋`. -/
theorem photon_sing_lightlike (hA : IsSingularHSSurface M A) {x : M} (hx : x ∈ A.sing)
    (hph : x ∈ A.photonPart) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C →
        C.pt ∈ HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus :=
  ⟨hA.hasApexLinks x hx, (SingularHSStructure.mem_photonPart_iff_of_mem_sing hx).1 hph⟩

/-- A topological surface is locally connected. -/
theorem _root_.GX.IsTopologicalSurface.locallyConnectedSpace (h : IsTopologicalSurface M) :
    LocallyConnectedSpace M := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M :=
    { atlas := range fun x => (h.exists_chart x).choose
      chartAt := fun x => (h.exists_chart x).choose
      mem_chart_source := fun x => (h.exists_chart x).choose_spec
      chart_mem_atlas := fun x => mem_range_self x }
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M

/-- **The hyperbolic regions of a singular HS-surface are open.** -/
theorem isOpen_of_mem_hypRegions (hA : IsSingularHSSurface M A) {b : Bool} {U : Set M}
    (hU : U ∈ A.hypRegions b) : IsOpen U := by
  haveI := hA.1.locallyConnectedSpace
  exact A.isOpen_of_mem_hypRegions hU

/-- **The de Sitter regions of a singular HS-surface are open.** -/
theorem isOpen_of_mem_dsRegions (hA : IsSingularHSSurface M A) {U : Set M}
    (hU : U ∈ A.dsRegions) : IsOpen U := by
  haveI := hA.1.locallyConnectedSpace
  exact A.isOpen_of_mem_dsRegions hU

end IsSingularHSSurface

/-! ## 8. Instances: two suspensions -/

/-- **Instance (time-like)**: at a point of `ℍ²₊`, for every cone angle `θ > 0`, the suspension
`𝔢(L)` of an elliptic `(Γ_p, ℓ(p))`-circle (`GX.exists_elliptic_coneAngle`) is a singular
HS-surface with `p̄ ∈ ℍ²₊(Σ)` and `−p̄ ∈ ℍ²₋(Σ)`. -/
theorem exists_susp_elliptic_hypPart {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = θ ∧
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        (haveI := C.nonempty
         BiSusp.north L ∈ Δ.suspStructure.hypPart true ∧
          BiSusp.south L ∈ Δ.suspStructure.hypPart false) := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .hypPlus
  have hq : Causal.Flat.minkQ (p : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  obtain ⟨L, _, C, hpt, hang, -⟩ := exists_elliptic_coneAngle hq hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  refine ⟨L, inferInstance, C, Δ, hpt ▸ hp, hang, Δ.isSingularHSSurface, ?_, ?_⟩
  · exact Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hpt ▸ hp⟩
  · refine Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    show C.antipode.pt ∈ HS.piece 2 .hypMinus
    rw [GammaLinkCircle.antipode_pt, HS.neg_mem_hypMinus_iff, hpt]
    exact hp

/-- **Instance (space-like)**: at `isoBasePt ∈ dS²`, for every `k ≥ 1`, the suspension of a
positive space-like `(Γ_p, ℓ(p))`-circle of degree `2k` (`GX.exists_spacelike_degree_two_mul`) is a
singular HS-surface with `p̄, −p̄ ∈ dS²(Σ)`. -/
theorem exists_susp_spacelike_dsPart {k : ℕ} (hk : 1 ≤ k) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikePositive ∧
        (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
          IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g) ∧
            (∃ x, g x = x) ∧ GTilde.IsHyperbolic g) ∧
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        (haveI := C.nonempty
         BiSusp.north L ∈ Δ.suspStructure.dsPart ∧ BiSusp.south L ∈ Δ.suspStructure.dsPart) := by
  obtain ⟨⟨L, _, C, θ, E, D, g, hpt, hθ, hD, hfix, hhyp, hpos⟩, -⟩ :=
    exists_spacelike_degree_two_mul SingularHSStructure.isoBasePt_mem hk
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  refine ⟨L, inferInstance, C, Δ, hpt, hpos, ⟨θ, E, D, g, hθ, hD, hfix, hhyp⟩,
    Δ.isSingularHSSurface, ?_, ?_⟩
  · exact Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north,
      hpt ▸ SingularHSStructure.isoBasePt_mem⟩
  · refine Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    show 0 < Causal.Flat.minkQ ((C.antipode.pt : HS 2) : 𝕄)
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg, hpt]
    exact SingularHSStructure.isoBasePt_mem

end GX
