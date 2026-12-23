import GX.BBS.VertexOwnFutures
import GX.BBS.ClassisingPrinted
import GX.BBS.HSThierry

/-!
# BBS § 5.2: in a Big Bang, `e(Σ)` is the causal future of the vertex, and every singular line of `e(Σ)` is time-like or light-like and is run by causal curves from the vertex; the dual for a Big Crunch

Target `T-bbs-big-bang-future` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 §§ 5 and 8 (c);
DEC-293, DEC-328, DEC-331, DEC-334). 0 `sorry`, standard axioms only.

* **`bbsrem:theorem_despite_terminology_inspired`** — `papers/bbs/legacy/labeled/colI_v1.tex`, l.2198–2212. The
  statement of record is its one mathematical sentence, l.2202–2204 (DEC-334). The other sentences are not certified.

> For example, in what is called a Big Bang, the spacetime is entirely contained in the future of the
> singularity, and the singularity lines can be seen as massive particles or ``photons'' emitted by the
> initial singularity. (l.2202–2204)
>
> \textit{Big Bang and Big Crunch: } There is no de Sitter region, and only one hyperbolic region, which is a
> singular hyperbolic sphere - if the time-like region is a future one, the singularity is called a Big Bang; if
> the time-like region is a past one, the singularity is a Big Crunch. (l.2187–2189)

## The sentences of the remark

| l. | sentence | what it is | here |
|---|---|---|---|
| 2199–2202 | no « pretention of relevance for physics »; the names give « a reasonable intuition » | opinion | not certified |
| 2202 | « what is called a Big Bang » | terminology, fixed at l.2187–2188 | `SingularHSStructure.IsBigBangCrunch true` |
| 2202–2203 | « the spacetime is entirely contained in the future of the singularity » | mathematics | `bigBang_future`, clauses 1 and 2 |
| 2203–2204 | « the singularity lines […] emitted by the initial singularity » | mathematics | `bigBang_future`, clauses 3 to 5 |
| 2203 | « can be seen as massive particles or ``photons'' » | a picture, of the types of the lines | clauses 4 and 5; SCOPE (b) |
| 2206–2211 | the sphere « could be relaxed […] » | opinion, with a comparison referred to [mess-notes] | not certified, SCOPE (g) |

## Main declarations

Names in `GX.BigBangFuture`. `A` is the HS-structure on `Σ`, `B` a lifted structure of `A` with
`IsLiftedSingularHSSurface S B`, `x` the vertex of `e(Σ)`, `κ = −1`, the curves are the own curves of `e(Σ)`.

* **`bigBang_future`**, for `A.IsBigBangCrunch true`:
  1. `J⁺(x) = e(Σ)`, and `J⁻(x) = {x}`;
  2. `I⁺(x)` is the cone over the complement of the cuspidal points; it is `e(Σ) ∖ {x}` if and only if there is no
     cuspidal point; `I⁻(x) = ∅`;
  3. `x` is an interaction (it is on no singular line); the ray over each singular point of `Σ` is a singular line;
     the singular lines are the connected non-empty subsets of these rays;
  4. over a singular point that is not cuspidal, the ray is time-like, with one class `{timelike true θ, timelike
     false θ}`, `θ > 0`, at all its points; for every `r > 0`, one own time-like curve starts at `x`, ends at
     `[σ, r]`, and runs `x` and the points `[σ, s]`, `0 < s ≤ r`, once each;
  5. over a cuspidal point, which is a singular point, the ray is light-like, of line type `.extremeBTZ false`, outside
     `I⁺(x)`; the same with an own causal curve.
* **`bigCrunch_past`**: the dual, for `A.IsBigBangCrunch false`; the curves end at `x`.
* **`exists_spacetime`**: for `Σ ≃ₜ Sph2`, such a `B` exists, and `e(Σ)` is a singular AdS spacetime for each of them.
* **`exists_isCurveV`**: for a Big Bang, each point is the end of a causal curve of record from `x`, that is
  DEC-269 (c), `IsCurveV`: the first clause of 1 does not depend on DEC-331.
* **`lineType_cases`**: a point of `e(Σ)` on a singular line is time-like or extreme BTZ-like, never
  light-like of a degree `k`.
* **The surface** (§§ 1, 2): `parts`: the photons of `Σ` are the cuspidal points, the rest is the hyperbolic region;
  `hasType_cuspidal_of_dsPart_eq_empty`, `noHighDegree_of_dsPart_eq_empty`, `linkType_of_not_cuspidal`.
* **Instances** (§ 8): `instance_hypDouble`, the double of any hyperbolic triangle, a sphere with three singular
  points, none cuspidal (such triangles exist: `GX.exists_hypTriangle_iff`); `instance_hypDouble_neg`, the dual;
  `exists_cuspidal_instance`, for each sign a surface whose only singular point is cuspidal,
  not a closed one; `exists_lightlike_ray`, clauses 1, 2 and 5 on it.

## The proof

A photon `σ` with a link `L` at `p ∈ ∂ℍ²±`: near `σ` there are points of `dS²(Σ)` as soon as `B(p, w) > 0` for one
direction `w` of `L`; this holds for every light-like type but the cuspidal ones (`exists_photonB_pos`). So without de
Sitter part the photons are the cuspidal points, `GX.Thierry.bigBang_picture` applies without a hypothesis on degrees,
and `causPart true = Σ`; `GX.BBS.VertexOwnFutures` gives the futures and the curves. The vertex: a local
model `e(𝔢(L))` there would have a singular line through its vertex, half of it run by causal curves towards the
vertex, whereas along every ray of `e(Σ)` the radius does not decrease (`r_le_of_curve`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « a Big Bang » (l.2187–2188): no de Sitter region, only one hyperbolic region, a future one | ✓ `A.IsBigBangCrunch true` (DEC-293) |
| « a singular hyperbolic sphere » (l.2188), « homeomorphic to the sphere » (l.2176) | ⚠ weakened: not used; in `exists_spacetime` only |
| « closed […] connected » (l.1862), « causal », « positive » (l.2176) | ⚠ weakened: none is used |
| « singular HS-surface » (l.2176) | ✓ `IsLiftedSingularHSSurface S B`, `B.toSingular = A`; `B` exists by `exists_spacetime` on a sphere, in general on a paracompact `Σ` (`GX.IsSingularHSSurface.exists_lifted`) |
| « the spacetime » (l.2202) | ⚠ reading: `e(Σ)`, SCOPE (a) |
| « the future » (l.2203) | ⚠ reading DEC-334: `J⁺`; `I⁺` is computed beside it, SCOPE (c) |
| « the singularity », « the initial singularity » (l.2203–2204) | ✓ the vertex; nothing precedes it: `J⁻(x) = {x}`, `I⁻(x) = ∅` |
| « the singularity lines » (l.2203) | ✓ `IsSingularLine`: all of them (`isSingularLine_iff`) |
| « massive particles » (l.2203, l.535) | ✓ time-like lines |
| « photons » (l.2203) | ⚠ reading DEC-334: the light-like lines, over the singular photons of `Σ` (l.1866–1869), SCOPE (b) |
| « emitted by » (l.2204) | ⚠ reading: run by future causal curves from the vertex, time-like for a time-like line |

## SCOPE (disclosed)

* **(a) The spacetime is `e(Σ)`**, the model of a neighbourhood of an interaction (l.1029), with its own vertex and
  its own curves (DEC-331). For another singular AdS spacetime with such an interaction nothing is said.
* **(b) « Photons ».** The word is taken as in § 5: a photon of `Σ` is a point over `∂ℍ²±`, and a singular one is « a massless
  particle or an extreme BTZ-like singularity » (l.1866–1869). Here the photons are the cuspidal points (`parts`), all
  singular, and their lines are extreme BTZ-like (l.1011–1012, l.1935). A light-like line of degree `2`, the photon of
  l.536 and l.1459–1460, does not occur (`lineType_cases`).
* **(c) `J⁺` or `I⁺`.** L.1036–1037 have both, « the future » `I⁺` and the causal future `J⁺`. With `I⁺` the first clause
  holds, up to the vertex, if and only if there is no cuspidal point.
* **(d) A whole ray** is not run by one curve on `[0, 1]`, only its initial segments, one for each `r > 0`.
* **(e) Points declared singular.** That a singular point of `ℍ²(Σ)` has cone angle `2π`, or more than `2π`, is not
  excluded; the conclusion is the same. That a Big Bang has a singular point is not claimed.
* **(f) The cuspidal instance** is an open part of `𝔢(L)`, by hand an open disc, so not a sphere. That a closed surface of a
  Big Bang can have a cuspidal point is not proved here.
* **(g) Not certified**: the opinions of l.2199–2202 and l.2206–2211, and in the latter « as it is the case in the regular
  case », on the initial singularity of spacetimes without particles, referred to [mess-notes].

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `parts`, `ownCausalFuture_eq` and
`ownChronFuture_eq` extend `probe_causPart_univ` and `probe_bigBang_future` of
`campaign/T-bbs-vertex-own-futures/AUDIT-1.json`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace BigBangFuture

open HSAnnulusFill (IsCuspidalAt)
open PhotonSides (bdPart)

/-! ## 1. Light-like points of a surface without de Sitter part -/

section Cuspidal

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S} {x : S}

/-- **A light-like circle which is not cuspidal has a direction `w` with `B(p, w) > 0`**: extreme BTZ-like,
of degree `≥ 1`, or of trivial holonomy. -/
theorem exists_photonB_pos {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {t : LinkType} (hC : C.HasType t)
    (ht : (∃ b, t = .extremeBTZ b) ∨ (∃ b c k, t = .lightlike b c k) ∨ ∃ k, t = .trivialHolonomy k) :
    ∃ s, 0 < Δ.photonB s := by
  rcases ht with ⟨b, rfl⟩ | ht
  · exact ⟨0, PhotonSides.photonB_pos_of_extremeBTZ Δ hC 0⟩
  have hS : ∀ {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde},
      C.IsLiftedDev θ E D f → PairType C.pt θ D f t → range D = univ := by
    intro θ E D f h hT
    rcases ht with ⟨b, c, k, rfl⟩ | ⟨k, rfl⟩
    · have : ∃ g : GTilde, 1 ≤ k ∧ (∃ x, g x = x) ∧ f = GTilde.delta ^ k * g := by
        cases c
        · obtain ⟨-, h1, g, h2, -, h3, -⟩ := hT; exact ⟨g, h1, h2, h3⟩
        · obtain ⟨-, h1, g, h2, -, h3, -⟩ := hT; exact ⟨g, h1, h2, h3⟩
      obtain ⟨g, h1, h2, h3⟩ := this
      exact h.range_eq_univ (by omega) h2 h3
    · have hk := (GammaLinkCircle.HasType.trivialHolonomy_two_le hC).2
      exact h.range_eq_univ (k := k) (g := 1) (by omega) ⟨0, rfl⟩ (by rw [mul_one]; exact hT.2.2)
  obtain ⟨σ, hσ⟩ := exists_nullPairing_neg hp
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have hr : range D = univ := by
    rcases Δ.isLiftedDev_or hDc hD hf with h | h
    · exact hS h (hC.pairType hθ h)
    · have := hS h (hC.pairType hθ h)
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ := (this ▸ mem_univ y : y ∈ range _)
      exact ⟨-s, hs⟩
  obtain ⟨y, hy⟩ := linkCover_surjective C.pt θ (-σ)
  obtain ⟨s, rfl⟩ := (hr ▸ mem_univ y : y ∈ range D)
  refine ⟨s, ?_⟩
  obtain ⟨c, hc, he⟩ := PhotonSides.photonB_eq_norm_mul Δ hp s
  rw [← hD s, hy, nullPairing_neg_link] at he
  exact pos_of_mul_pos_right (by rw [← he]; linarith) hc.le

/-- **A photon with a link, on a surface without de Sitter part, is cuspidal.** -/
theorem hasType_cuspidal_of_dsPart_eq_empty (hds : A.dsPart = ∅) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) (hx : x ∈ A.photonPart) :
    ∃ b, C.HasType (.cuspidal b) := by
  have hp := h.mem_photonPart_iff_minkQ.1 hx
  haveI := C.nonempty
  obtain ⟨Δ, φ, hφ⟩ := PhotonSides.exists_lightChart_of_isApexLink h hx
  have hno : ¬ ∃ s, 0 < Δ.photonB s := by
    rintro ⟨s, hs⟩
    let c : ℝ → BiSusp L := fun u => BiSusp.mk (Δ.E s) (projIcc 0 Real.pi Real.pi_pos.le u)
    have hc : Continuous c :=
      BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
    have hc0 : c 0 = φ x := by
      rw [BiSusp.eq_north_of_ht hφ.ht_eq]
      exact BiSusp.eq_north_of_ht (by simp [c, BiSusp.ht_mk])
    have hF : Continuous fun u : ℝ => PhotonSides.lightF Δ.photonB Δ.photonQ s u := by
      unfold PhotonSides.lightF; fun_prop
    have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), c u ∈ φ.target :=
      hc.continuousAt.eventually (φ.open_target.mem_nhds (hc0 ▸ φ.map_source hφ.mem_source))
    have e2 : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < PhotonSides.lightF Δ.photonB Δ.photonQ s u :=
      hF.continuousAt.eventually (lt_mem_nhds (by simpa [PhotonSides.lightF] using hs))
    have e3 : ∀ᶠ u in 𝓝 (0 : ℝ), u < Real.pi := gt_mem_nhds Real.pi_pos
    obtain ⟨u, ⟨h1, h2, h3⟩, h0⟩ :=
      (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hu : ((projIcc 0 Real.pi Real.pi_pos.le u : Icc (0 : ℝ) Real.pi) : ℝ) = u := by
      rw [projIcc_of_mem _ ⟨le_of_lt h0, h3.le⟩]
    have : φ.symm (c u) ∈ A.dsPart :=
      (hφ.mem_dsPart_iff (φ.map_target h1) (s := s)
        (t := projIcc 0 Real.pi Real.pi_pos.le u) (by rw [hu]; exact h0) (by rw [hu]; exact h3)
        (φ.right_inv h1)).2 (by rw [hu]; exact h2)
    rw [hds] at this
    exact this
  have hC := C.hasType_linkType
  have key := fun h' => hno (exists_photonB_pos Δ hp hC h')
  have hdS : HS.region C.pt ≠ .deSitter := fun hr =>
    absurd hp (ne_of_gt (show 0 < Causal.Flat.minkQ (C.pt : 𝕄) from HS.mem_piece_iff_region.2 hr))
  rcases hlt : C.linkType with ⟨b, a⟩ | _ | _ | _ | b | b | ⟨b, k⟩ | ⟨b, c, k⟩ | k
  · exact absurd hp (GammaLinkCircle.coneAngle_eq_of_linkType hlt).2.ne
  · rw [hlt] at hC; obtain ⟨θ, -, E, D, f, -, hT⟩ := hC; exact absurd hT.1 hdS
  · rw [hlt] at hC; obtain ⟨θ, -, E, D, f, -, hT⟩ := hC; exact absurd hT.1 hdS
  · rw [hlt] at hC; obtain ⟨θ, -, E, D, f, -, hT⟩ := hC; exact absurd hT.1 hdS
  · exact ⟨b, hlt ▸ hC⟩
  · exact (key (Or.inl ⟨b, hlt⟩)).elim
  · rw [hlt] at hC; obtain ⟨θ, -, E, D, f, -, hT⟩ := hC
    cases b <;> exact absurd hT.1 hdS
  · exact (key (Or.inr (Or.inl ⟨b, c, k, hlt⟩))).elim
  · exact (key (Or.inr (Or.inr ⟨k, hlt⟩))).elim

/-- **Without de Sitter part no photon has degree `≥ 4`.** -/
theorem noHighDegree_of_dsPart_eq_empty (hds : A.dsPart = ∅) :
    ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := by
  rintro x - hx ⟨L, _, C, hC, hd⟩
  obtain ⟨b, hb⟩ := hasType_cuspidal_of_dsPart_eq_empty hds hC hx
  rw [GammaLinkCircle.hasType_iff.1 hb] at hd
  exact hd

/-- No de Sitter point if and only if no de Sitter region. -/
theorem dsPart_eq_empty_iff : A.dsPart = ∅ ↔ A.dsRegions = ∅ := by
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun U hU => ?_
    obtain ⟨y, hy, -⟩ := hU
    rw [h] at hy; exact hy
  · intro h; rw [← A.sUnion_dsRegions, h, sUnion_empty]

theorem hypPart_eq_empty_of_hypRegions {b : Bool} (h : A.hypRegions b = ∅) : A.hypPart b = ∅ := by
  rw [← A.sUnion_hypRegions, h, sUnion_empty]

end Cuspidal

/-! ## 2. The parts of the surface of a Big Bang -/

section Parts

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S} {b : Bool}

/-- **The surface of a Big Bang (`b = true`) or of a Big Crunch (`b = false`)**: no de Sitter part, no
hyperbolic part of the other sign; the hyperbolic part of sign `b` is the complement of the cuspidal
points; the photons are the cuspidal points, all of sign `b`. No hypothesis on degrees, closed causal
curves or positivity. -/
theorem parts (hA : IsSingularHSSurface S A) (h : A.IsBigBangCrunch b) :
    A.dsPart = ∅ ∧ A.hypPart (!b) = ∅ ∧ A.hypPart b = {σ | IsCuspidalAt A σ}ᶜ ∧
      A.photonPart = {σ | IsCuspidalAt A σ} ∧ {σ | IsCuspidalAt A σ} ⊆ A.sing ∧
      (∀ σ, IsCuspidalAt A σ → ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        A.IsApexLink σ C → C.HasType (.cuspidal b)) ∧
      bdPart A b = {σ | IsCuspidalAt A σ} ∧ bdPart A (!b) = ∅ := by
  obtain ⟨hds, hnb, V, hV⟩ := id h
  have hds' := dsPart_eq_empty_iff.2 hds
  have hnb' := hypPart_eq_empty_of_hypRegions hnb
  obtain ⟨h1, h2, -⟩ := Thierry.bigBang_picture hA (noHighDegree_of_dsPart_eq_empty hds') h hV
  have hVb : V = A.hypPart b := by rw [← A.sUnion_hypRegions, hV, sUnion_singleton]
  have hyp : A.hypPart b = {σ | IsCuspidalAt A σ}ᶜ := by rw [← hVb, ← h1, compl_compl]
  have hph : A.photonPart = {σ | IsCuspidalAt A σ} := by
    have : A.photonPart = (A.hypPart b)ᶜ := by
      unfold SingularHSStructure.photonPart
      rw [hds', union_empty]
      cases b
      · rw [show A.hypPart true = ∅ from hnb', empty_union]
      · rw [show A.hypPart false = ∅ from hnb', union_empty]
    rw [this, hyp, compl_compl]
  have hsing : {σ | IsCuspidalAt A σ} ⊆ A.sing := by
    rintro σ ⟨L, _, C, hC, -⟩; exact hC.mem_sing
  -- the sign: every cuspidal point is in the closure of `ℍ²(Σ)` of sign `b`
  have hsign : ∀ σ ∈ A.photonPart, ∀ c, σ ∈ bdPart A c → c = b := by
    intro σ hσ c hc
    by_contra hcb
    have hcl : σ ∈ closure V := by
      rcases HSAnnulusFill.mem_hypCompletion_iff.1 (h2 ▸ mem_univ σ : σ ∈ _) with k | k
      · exact subset_closure k
      · exact k.1
    obtain ⟨W, hW, hd⟩ := PhotonSides.exists_nhds_disjoint_hypPart hc
    obtain ⟨y, hyW, hyV⟩ := mem_closure_iff_nhds.1 hcl W hW
    refine Set.disjoint_left.1 hd hyW ?_
    rw [show (!c) = b by cases b <;> cases c <;> simp_all, ← hVb]; exact hyV
  have hbdph : ∀ c, bdPart A c ⊆ A.photonPart := by
    intro c σ hσ
    rcases hσ with ⟨e, he, hx, hP⟩ | ⟨L, _, C, hC, hP⟩
    · have hns := (A.mem_regPiece_iff.1 ⟨e, he, hx, hP⟩).1
      refine (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hns).2 fun e' he' hx' => ?_
      have := (A.mem_regPiece_iff.1 ⟨e, he, hx, hP⟩).2 e' he' hx'
      cases c
      · exact Or.inr this
      · exact Or.inl this
    · refine hC.mem_photonPart_iff_minkQ.2 ?_
      cases c <;> exact hP.1
  refine ⟨hds', hnb', hyp, hph, hsing, ?_, ?_, ?_⟩
  · intro σ hσ L _ C hC
    have hσ' : σ ∈ A.photonPart := hph ▸ hσ
    obtain ⟨c, hc⟩ := hasType_cuspidal_of_dsPart_eq_empty hds' hC hσ'
    exact hsign σ hσ' c (PhotonSides.cuspidal_germ hC hc).2.1 ▸ hc
  · refine Subset.antisymm (hph ▸ hbdph b) fun σ hσ => ?_
    have hσ' : σ ∈ A.photonPart := hph ▸ hσ
    obtain ⟨c, hc⟩ := PhotonSides.exists_mem_bdPart hA hσ'
    exact hsign σ hσ' c hc ▸ hc
  · refine eq_empty_iff_forall_notMem.2 fun σ hσ => ?_
    have := hsign σ (hbdph _ hσ) _ hσ
    cases b <;> simp at this

/-- **The type of the singular points of a Big Bang or Big Crunch**: a singular point which is not
cuspidal has only time-like links, of the sign of the hyperbolic region, all of one cone angle. -/
theorem linkType_of_not_cuspidal (hA : IsSingularHSSurface S A) (h : A.IsBigBangCrunch b) {σ : S}
    (hσ : σ ∈ A.sing) (hc : ¬ IsCuspidalAt A σ) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hC : A.IsApexLink σ C) :
    Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ C.linkType = .timelike b C.coneAngle := by
  obtain ⟨-, -, h3, -⟩ := parts hA h
  have hm : σ ∈ A.hypPart b := h3 ▸ hc
  have hs := hm.resolve_left fun h' => A.regPiece_subset_compl_sing _ h' hσ
  have hpt := (SingularHSStructure.mem_singPiece_hypPiece_iff.1 hs).2 L _ C hC
  have hQ := minkQ_lt_zero_of_mem_hypPiece hpt
  obtain ⟨c, hcC⟩ := GammaLinkCircle.exists_linkType_eq_timelike hQ
  obtain ⟨θ, -, E, D, f, -, hT⟩ := GammaLinkCircle.hasType_iff.2 hcC
  have e : hypPiece c = hypPiece b := hT.1.symm.trans (HS.region_eq_of_mem hpt)
  have : c = b := by cases b <;> cases c <;> first | rfl | exact absurd e (by decide)
  exact ⟨hQ, this ▸ hcC⟩

end Parts

/-! ## 3. The future and the past of the vertex -/

section Futures

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {b : Bool}
  {x : Susp S}

/-- `ℍ²±(Σ) ∪ ∂ℍ²±(Σ)` is `Σ` for the sign of the region, and empty for the other sign. -/
theorem causPart_eq (hB : IsLiftedSingularHSSurface S B) (h : B.toSingular.IsBigBangCrunch b) :
    B.causPart b = univ ∧ B.causPart (!b) = ∅ := by
  obtain ⟨-, h2, h3, -, -, -, h7, h8⟩ := parts hB.isSingularHSSurface h
  exact ⟨by rw [LiftedSingularHSStructure.causPart, h3, h7, compl_union_self],
    by rw [LiftedSingularHSStructure.causPart, h2, h8, empty_union]⟩

omit [TopologicalSpace S] in
theorem suspCone_univ (hx : x ∈ (Susp.O : Set (Susp S))) :
    ({x} : Set (Susp S)) ∪ suspCone univ = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ (Susp.O : Set (Susp S))
  · exact Or.inl (Susp.eq_of_mem_O hz hx)
  · exact Or.inr (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨Susp.notMem_O_iff.1 hz, trivial⟩)

/-- **A Big Bang: `J⁺(x) = e(Σ)` and `J⁻(x) = {x}`**, `x` the vertex. -/
theorem ownCausalFuture_eq (hB : IsLiftedSingularHSSurface S B)
    (h : B.toSingular.IsBigBangCrunch true) (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownCausalFuture (-1) x = univ ∧ B.ownCausalPast (-1) x = {x} := by
  obtain ⟨h1, h2⟩ := causPart_eq hB h
  refine ⟨?_, ?_⟩
  · rw [LiftedSingularHSStructure.ownCausalFuture_vertex hB hx, h1]; exact suspCone_univ hx
  · rw [LiftedSingularHSStructure.ownCausalPast_vertex hB hx, show B.causPart false = ∅ from h2]
    simp [suspCone]

/-- **A Big Crunch: `J⁻(x) = e(Σ)` and `J⁺(x) = {x}`.** -/
theorem ownCausalPast_eq (hB : IsLiftedSingularHSSurface S B)
    (h : B.toSingular.IsBigBangCrunch false) (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownCausalPast (-1) x = univ ∧ B.ownCausalFuture (-1) x = {x} := by
  obtain ⟨h1, h2⟩ := causPart_eq hB h
  refine ⟨?_, ?_⟩
  · rw [LiftedSingularHSStructure.ownCausalPast_vertex hB hx, h1]; exact suspCone_univ hx
  · rw [LiftedSingularHSStructure.ownCausalFuture_vertex hB hx, show B.causPart true = ∅ from h2]
    simp [suspCone]

omit [TopologicalSpace S] in
theorem suspCone_compl_eq_iff (hx : x ∈ (Susp.O : Set (Susp S))) (K : Set S) :
    suspCone Kᶜ = {x}ᶜ ↔ K = ∅ := by
  have h1 : (0 : ℝ≥0) < 1 := one_pos
  constructor
  · intro k
    refine eq_empty_iff_forall_notMem.2 fun σ hσ => ?_
    have : Susp.mk (σ, 1) ∈ suspCone Kᶜ := by
      rw [k]; intro he
      exact Susp.notMem_O_iff.2 (show (0 : ℝ≥0) < (Susp.mk (σ, 1)).r from h1) (he ▸ hx)
    exact (LiftedSingularHSStructure.mem_suspCone_iff.1 this).2
      (by rw [Susp.dir_mk_of_pos h1]; exact hσ)
  · rintro rfl
    ext z
    rw [LiftedSingularHSStructure.mem_suspCone_iff]
    constructor
    · rintro ⟨h2, -⟩ rfl; exact Susp.notMem_O_iff.2 h2 hx
    · intro hz
      exact ⟨Susp.notMem_O_iff.1 fun hO => hz (Susp.eq_of_mem_O hO hx), by simp⟩

/-- **A Big Bang: `I⁺(x)`** is the cone over the complement of the cuspidal points, all of `e(Σ) ∖ {x}` if and
only if there is none; `I⁻(x) = ∅`. -/
theorem ownChronFuture_eq (hB : IsLiftedSingularHSSurface S B)
    (h : B.toSingular.IsBigBangCrunch true) (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronFuture (-1) x = suspCone {σ | IsCuspidalAt B.toSingular σ}ᶜ ∧
      (B.ownChronFuture (-1) x = {x}ᶜ ↔ ∀ σ, ¬ IsCuspidalAt B.toSingular σ) ∧
      B.ownChronPast (-1) x = ∅ := by
  obtain ⟨-, h2, h3, -⟩ := parts hB.isSingularHSSurface h
  have e : B.ownChronFuture (-1) x = suspCone {σ | IsCuspidalAt B.toSingular σ}ᶜ := by
    rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx, h3]
  refine ⟨e, by rw [e, suspCone_compl_eq_iff hx, eq_empty_iff_forall_notMem]; rfl, ?_⟩
  rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx,
    show B.toSingular.hypPart false = ∅ from h2]
  simp [suspCone]

/-- **A Big Crunch: `I⁻(x)`**, and `I⁺(x) = ∅`. -/
theorem ownChronPast_eq (hB : IsLiftedSingularHSSurface S B)
    (h : B.toSingular.IsBigBangCrunch false) (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronPast (-1) x = suspCone {σ | IsCuspidalAt B.toSingular σ}ᶜ ∧
      (B.ownChronPast (-1) x = {x}ᶜ ↔ ∀ σ, ¬ IsCuspidalAt B.toSingular σ) ∧
      B.ownChronFuture (-1) x = ∅ := by
  obtain ⟨-, h2, h3, -⟩ := parts hB.isSingularHSSurface h
  have e : B.ownChronPast (-1) x = suspCone {σ | IsCuspidalAt B.toSingular σ}ᶜ := by
    rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx, h3]
  refine ⟨e, by rw [e, suspCone_compl_eq_iff hx, eq_empty_iff_forall_notMem]; rfl, ?_⟩
  rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx,
    show B.toSingular.hypPart true = ∅ from h2]
  simp [suspCone]

end Futures

/-! ## 4. The rays over the singular points -/

section Rays

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {b : Bool}
  {x : Susp S} {σ : S}

/-- One circle `L` is a link of `σ` at `p̄` and gives the link `𝔢(L)` of every point of the ray. -/
theorem exists_ray_link (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) (hσ : σ ∈ B.sing) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      B.toSingular.IsApexLink σ C ∧
        ∀ z ∈ suspCone ({σ} : Set S), (B.kSuspStructure κ).IsSingLinePointVia z Δ := by
  obtain ⟨L, _, C, Δ, φ, hσφ, hφ⟩ := hB.2.2 σ hσ
  haveI := C.nonempty
  have hi : B.toSingular.IsIso Δ.suspStructure φ := by
    rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso
  have hv : ∀ z ∈ suspCone ({σ} : Set S), (B.kSuspStructure κ).IsSingLinePointVia z Δ := by
    rintro _ ⟨⟨σ', r⟩, ⟨rfl, hr⟩, rfl⟩
    exact B.isSingLinePointVia_ray κ hσ hσφ hφ hr
  rcases (hφ.1 σ hσφ).2 hσ with h0 | h0
  · exact ⟨L, _, C, Δ, ⟨Δ, φ, hσφ, hi, h0⟩, hv⟩
  · exact ⟨L, _, C.antipode, Δ.antipode, SingularHSStructure.isApexLink_antipode_of_south Δ hσφ hi
      (BiSusp.eq_south_of_ht h0), fun z hz => (hv z hz).antipode⟩

omit [TopologicalSpace S] in
theorem suspCone_singleton_eq (σ : S) :
    suspCone ({σ} : Set S) = (fun r : ℝ≥0 => Susp.mk (σ, r)) '' Ioi 0 := by
  ext z
  constructor
  · rintro ⟨⟨σ', r⟩, ⟨rfl, hr⟩, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨(σ, r), ⟨rfl, hr⟩, rfl⟩

/-- A ray without the vertex is connected. -/
theorem isConnected_ray (σ : S) : IsConnected (suspCone ({σ} : Set S)) := by
  rw [suspCone_singleton_eq]
  exact isConnected_Ioi.image _
    (Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)).continuousOn

/-- **The ray over a singular point is a singular line** (every `Σ`, every `κ`). -/
theorem isSingularLine_ray (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) (hσ : σ ∈ B.sing) :
    (B.kSuspStructure κ).IsSingularLine (suspCone {σ}) := by
  obtain ⟨L, _, C, Δ, -, hv⟩ := exists_ray_link hB κ hσ
  have hs : suspCone ({σ} : Set S) ⊆ (B.kSuspStructure κ).sing := by
    rintro _ ⟨⟨σ', r⟩, ⟨rfl, hr⟩, rfl⟩
    exact B.mk_mem_kSuspSing κ hσ r
  exact ⟨isConnected_ray σ, hs, fun z hz => ⟨hs hz, L, _, C, Δ, hv z hz⟩⟩

/-- **A ray over a point which is not cuspidal is time-like**, with one cone angle. -/
theorem ray_timelike (hB : IsLiftedSingularHSSurface S B) (h : B.toSingular.IsBigBangCrunch b)
    (κ : ℝ) (hσ : σ ∈ B.sing) (hc : ¬ IsCuspidalAt B.toSingular σ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ z ∈ suspCone ({σ} : Set S),
      (B.kSuspStructure κ).HasLineClass z (LinkType.timelike b θ).antiClass ∧
        (B.kSuspStructure κ).HasLineType z .timelike ∧ (B.kSuspStructure κ).HasLinkSign z (-1) := by
  obtain ⟨L, _, C, Δ, hC, hv⟩ := exists_ray_link hB κ hσ
  obtain ⟨hQ, ht⟩ := linkType_of_not_cuspidal hB.isSingularHSSurface h hσ hc hC
  refine ⟨C.coneAngle, GammaLinkCircle.coneAngle_pos_of_timelike hQ, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact ⟨L, _, C, Δ, hv z hz, by rw [ht, (GammaLinkCircle.coneAngle_eq_of_linkType ht).1]⟩
  · exact ⟨L, _, C, Δ, hv z hz, by rw [ht]; rfl⟩
  · exact ⟨L, _, C, Δ, hv z hz, sign_neg hQ⟩

/-- **A ray over a cuspidal point is light-like**: an extreme BTZ-like line, past in a Big Bang, future
in a Big Crunch. -/
theorem ray_lightlike (hB : IsLiftedSingularHSSurface S B) (h : B.toSingular.IsBigBangCrunch b)
    (κ : ℝ) (hc : IsCuspidalAt B.toSingular σ) :
    ∀ z ∈ suspCone ({σ} : Set S),
      (B.kSuspStructure κ).HasLineClass z (LinkType.cuspidal b).antiClass ∧
        (B.kSuspStructure κ).HasLineType z (.extremeBTZ !b) ∧
        (B.kSuspStructure κ).HasLinkSign z 0 := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := parts hB.isSingularHSSurface h
  obtain ⟨L, _, C, Δ, hC, hv⟩ := exists_ray_link hB κ (h5 hc)
  have ht := h6 σ hc L _ C hC
  have ht' := GammaLinkCircle.hasType_iff.1 ht
  have hQ := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inl rfl⟩ ht).1
  refine fun z hz => ⟨⟨L, _, C, Δ, hv z hz, by rw [ht']⟩, ⟨L, _, C, Δ, hv z hz, ?_⟩,
    ⟨L, _, C, Δ, hv z hz, by rw [hQ, sign_zero]⟩⟩
  rw [ht']; cases b <;> rfl

/-- **The singular set of `e(Σ)`** (every `Σ`, every `κ`): the vertex and the rays over `𝒮`. -/
theorem sing_eq (κ : ℝ) (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.kSuspStructure κ).sing = insert x (⋃ σ ∈ B.sing, suspCone {σ}) := by
  ext z
  constructor
  · intro hz
    by_cases hO : z ∈ (Susp.O : Set (Susp S))
    · exact Or.inl (Susp.eq_of_mem_O hO hx)
    · have hr := Susp.notMem_O_iff.1 hO
      exact Or.inr (mem_iUnion₂.2 ⟨z.dir, (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).1 hz,
        LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩⟩)
  · rintro (rfl | hz)
    · exact Or.inl hx
    · obtain ⟨σ, hσ, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨hr, hd⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
      exact (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).2 (by rw [show z.dir = σ from hd]; exact hσ)

/-- A connected set of singular points off the vertex lies in one ray. -/
theorem subset_ray_of_isPreconnected (hB : IsLiftedSingularHSSurface S B) {κ : ℝ} {ℓ : Set (Susp S)}
    (hℓ : IsPreconnected ℓ) (hs : ℓ ⊆ (B.kSuspStructure κ).sing)
    (hO : ∀ z ∈ ℓ, z ∉ (Susp.O : Set (Susp S))) {z₀ : Susp S} (hz₀ : z₀ ∈ ℓ) :
    z₀.dir ∈ B.sing ∧ ℓ ⊆ suspCone {z₀.dir} := by
  have hd : ∀ z ∈ ℓ, z.dir ∈ B.sing := fun z hz =>
    (LiftedSingularHSStructure.mem_kSuspSing_iff_dir (Susp.notMem_O_iff.1 (hO z hz))).1 (hs hz)
  have hc : ContinuousOn (fun z : Susp S => z.dir) ℓ := fun z hz =>
    (Susp.continuousAt_dir (Susp.notMem_O_iff.1 (hO z hz))).continuousWithinAt
  refine ⟨hd z₀ hz₀, fun z hz => LiftedSingularHSStructure.mem_suspCone_iff.2
    ⟨Susp.notMem_O_iff.1 (hO z hz), ?_⟩⟩
  exact hℓ.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2 hB.2.1) hc hd hz hz₀

end Rays

/-! ## 5. The vertex is an interaction -/

section Vertex

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {b : Bool}
  {x : Susp S} {σ : S}

/-- Along a causal curve of record in the ray over a point of `causPart b`, the radius does not decrease
(`b = true`), does not increase (`b = false`). -/
theorem r_le_of_curve (hB : IsLiftedSingularHSSurface S B) {κ : ℝ} (hσ : σ ∈ B.sing)
    (hb : σ ∈ B.causPart b) {γ : ℝ → Susp S} (hγ : (B.kSuspStructure κ).IsCurve (KLe κ) γ)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    ((γ (if b then 0 else 1)).r : ℝ) ≤ (γ (if b then 1 else 0)).r := by
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  have hc : CausCone b (ω σ) := (LiftedSingularHSStructure.IsDir.causCone_iff hω (Or.inl ⟨hσ, rfl⟩) b).2 hb
  obtain ⟨L, _, C, Δ, φ, hσφ, hφ, hw⟩ := hω σ hσ
  rw [hw] at hc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  cases b
  · exact B.r_antitoneOn_of_isCurve_ray κ hσ hσφ hφ hc hγ hray h0 h1 zero_le_one
  · exact B.r_monotoneOn_of_isCurve_ray κ hσ hσφ hφ hc hγ hray h0 h1 zero_le_one

open GammaLinkCircle.DevData in
/-- In the model `e(𝔢(L))`, `p` not space-like, one of the two halves of the singular line is run by
causal curves of record towards (`c = false`) or away from (`c = true`) the vertex. -/
theorem exists_pole_curves {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) ≤ 0) (c : Bool) :
    ∃ q ∈ BiSusp.poles L, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      ∃ γ : ℝ → Susp (BiSusp L), (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLe (-1)) γ ∧
        γ (if c then 0 else 1) = Susp.mk (q, Real.toNNReal t₁) ∧
        γ (if c then 1 else 0) = Susp.mk (q, Real.toNNReal t₂) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc t₁ t₂, γ s = Susp.mk (q, Real.toNNReal t) := by
  haveI := C.nonempty
  obtain ⟨q, hqp, hq⟩ : ∃ q ∈ BiSusp.poles L, q ∈ Δ.causPart c := by
    have hN : BiSusp.north L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inl rfl
    have hS : BiSusp.south L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inr rfl
    have key : CausCone c (C.pt : 𝕄) ∨ CausCone c (-(C.pt : 𝕄)) := by
      rcases minkQ_pos_or_isFutureCausal_or_neg (C.pt : 𝕄) with h | h | h
      · exact absurd hp (not_le.2 h)
      · cases c
        · exact Or.inr (by show Causal.Flat.IsFutureCausal (- -(C.pt : 𝕄)); rwa [neg_neg])
        · exact Or.inl h
      · cases c
        · exact Or.inl h
        · exact Or.inr h
    rcases key with h | h
    · exact ⟨_, hN, (Δ.north_mem_causPart_iff c).2 ((mem_closedPiece_iff _ _).2 h)⟩
    · exact ⟨_, hS, (Δ.south_mem_causPart_iff c).2
        ((mem_closedPiece_iff _ _).2 (by rw [coe_neg_sphere]; exact h))⟩
  obtain ⟨w, hw, hdev⟩ := Δ.devVal_ray_pole_caus (κ := -1) hqp hq
  refine ⟨q, hqp, fun t₁ t₂ h1 h12 => ?_⟩
  have h2 : 0 < t₂ := h1.trans h12
  -- the radius at the parameter `s`
  let ρ : ℝ → ℝ := fun s => if c then t₁ + (t₂ - t₁) * s else t₂ - (t₂ - t₁) * s
  have hρc : Continuous ρ := by
    unfold ρ; cases c <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hρ : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ∈ Icc t₁ t₂ := by
    intro s hs
    have := mul_nonneg (sub_pos.2 h12).le hs.1
    have := mul_nonneg (sub_pos.2 h12).le (sub_nonneg.2 hs.2)
    unfold ρ; cases c <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      exact ⟨by nlinarith, by nlinarith⟩
  have hK : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ →
      KLe (-1) (kStraight (-1) (ρ s₁ • w)) (kStraight (-1) (ρ s₂ • w)) := by
    intro s₁ hs₁ s₂ hs₂ hs
    have hm := mul_lt_mul_of_pos_left hs (sub_pos.2 h12)
    let v : ℝ → ℝ := fun s => if c then ρ s / t₂ else 1 - ρ s / t₂
    have hv : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ Icc (0 : ℝ) 1 := by
      intro s hs'
      have a1 : 0 ≤ ρ s / t₂ := div_nonneg (h1.le.trans (hρ s hs').1) h2.le
      have a2 : ρ s / t₂ ≤ 1 := (div_le_one h2).2 (hρ s hs').2
      unfold v; cases c <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨by linarith, by linarith⟩
    have hvr : ∀ s, radPar c t₂ (v s) = ρ s := by
      intro s
      unfold radPar v; cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
      · field_simp; ring
      · field_simp
    have hvv : v s₁ < v s₂ := by
      unfold v ρ; cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
      · have := (div_lt_div_iff_of_pos_right h2).2 (show t₂ - (t₂ - t₁) * s₂ < t₂ - (t₂ - t₁) * s₁ by linarith)
        linarith
      · exact (div_lt_div_iff_of_pos_right h2).2 (by linarith)
    have := kle_radial hw h2 (hv s₁ hs₁) (hv s₂ hs₂) hvv
    rwa [hvr, hvr] at this
  let γ : ℝ → Susp (BiSusp L) := fun s => Susp.mk (q, Real.toNNReal (ρ s))
  have hsing : ∀ s, γ s ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun s =>
    Or.inr ⟨(q, Real.toNNReal (ρ s)), ⟨hqp, trivial⟩, rfl⟩
  have hM : Δ.IsCurve (-1) (KLe (-1)) γ := by
    refine ⟨(Susp.continuous_mk.comp (continuous_const.prodMk
      (continuous_real_toNNReal.comp hρc))).continuousOn,
      fun s _ hns => absurd (hsing s) hns, fun s _ _ => ?_⟩
    refine ⟨1, one_pos, fun s₁ hs₁ s₂ hs₂ hs _ q₁ q₂ hq₁ hq₂ => ?_⟩
    rw [hdev _ (h1.le.trans (hρ s₁ hs₁.2).1) q₁ hq₁, hdev _ (h1.le.trans (hρ s₂ hs₂.2).1) q₂ hq₂]
    exact hK s₁ hs₁.2 s₂ hs₂.2 hs
  refine ⟨γ, isCurve_structure_of_model Δ (isKInvariant_kle (-1)) hM, ?_, ?_,
    fun s hs => ⟨ρ s, hρ s hs, rfl⟩⟩
  · cases c <;> simp [γ, ρ]
  · cases c <;> simp [γ, ρ]

/-- **The vertex of a Big Bang or of a Big Crunch is an interaction**: it is on no singular line. -/
theorem isInteraction_vertex (hB : IsLiftedSingularHSSurface S B)
    (h : B.toSingular.IsBigBangCrunch b) (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.kSuspStructure (-1)).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  refine ⟨Or.inl hx, ?_⟩
  rintro ⟨-, L, _, C, Δ, φ, hxφ, hO, hφ⟩
  haveI := C.nonempty
  obtain ⟨hcaus, -⟩ := causPart_eq hB h
  -- a small half of the singular line, pulled back to `e(Σ)`
  have hsmall : ∀ q : BiSusp L, ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) R, Susp.mk (q, Real.toNNReal t) ∈ φ.target := by
    intro q
    have hc : Continuous fun t : ℝ => Susp.mk (q, Real.toNNReal t) :=
      Susp.continuous_mk.comp (continuous_const.prodMk continuous_real_toNNReal)
    have h0 : Susp.mk (q, Real.toNNReal 0) = φ x :=
      Susp.eq_of_mem_O (Susp.mk_mem_O.2 (by simp)) hO
    have := hc.continuousAt.preimage_mem_nhds (x := 0)
      (φ.open_target.mem_nhds (by rw [h0]; exact φ.map_source hxφ))
    obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.1 this
    refine ⟨R / 2, by linarith, fun t ht => hb ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  -- the points of that half are singular points of `e(Σ)` off the vertex
  have hpt : ∀ q ∈ BiSusp.poles L, ∀ t : ℝ, 0 < t → Susp.mk (q, Real.toNNReal t) ∈ φ.target →
      φ.symm (Susp.mk (q, Real.toNNReal t)) ∈ (B.kSuspStructure (-1)).sing ∧
        φ.symm (Susp.mk (q, Real.toNNReal t)) ∉ (Susp.O : Set (Susp S)) := by
    intro q hq t ht hT
    refine ⟨(hφ.1 _ (φ.map_target hT)).1 ?_, fun hz => ?_⟩
    · rw [φ.right_inv hT]; exact Or.inr ⟨(q, _), ⟨hq, trivial⟩, rfl⟩
    · have e := congrArg φ (Susp.eq_of_mem_O hz hx)
      rw [φ.right_inv hT] at e
      rw [← e, Susp.mk_mem_O] at hO
      exact absurd hO (Real.toNNReal_pos.2 ht).ne'
  -- `p` is not space-like, since no ray of `e(Σ)` is
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) ≤ 0 := by
    obtain ⟨R, hR, hT⟩ := hsmall (BiSusp.north L)
    have hN : BiSusp.north L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inl rfl
    obtain ⟨h1, h2⟩ := hpt _ hN R hR (hT R ⟨hR.le, le_rfl⟩)
    set z := φ.symm (Susp.mk (BiSusp.north L, Real.toNNReal R))
    have hvz : (B.kSuspStructure (-1)).IsSingLinePointVia z Δ := by
      refine hφ.isSingLinePointVia_of (φ.map_target (hT R ⟨hR.le, le_rfl⟩)) ?_
      rw [φ.right_inv (hT R ⟨hR.le, le_rfl⟩)]
      exact (Δ.isSingLinePointVia_ray_north (-1) (Real.toNNReal_pos.2 hR)).2.2
    have hr := Susp.notMem_O_iff.1 h2
    have hσ := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).1 h1
    have hzr : z ∈ suspCone ({z.dir} : Set S) := LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩
    by_contra hn
    have hs1 : SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = 1 := sign_pos (not_le.1 hn)
    by_cases hc : IsCuspidalAt B.toSingular z.dir
    · have := (hvz.hasLinkSign_iff 0).1 (ray_lightlike hB h (-1) hc z hzr).2.2
      rw [hs1] at this; exact absurd this (by decide)
    · obtain ⟨θ, -, hθ⟩ := ray_timelike hB h (-1) hσ hc
      have := (hvz.hasLinkSign_iff (-1)).1 (hθ z hzr).2.2
      rw [hs1] at this; exact absurd this (by decide)
  -- causal curves of `e(𝔢(L))` against the direction of the rays of `e(Σ)`
  obtain ⟨q, hq, hcurve⟩ := exists_pole_curves Δ hp (!b)
  obtain ⟨R, hR, hT⟩ := hsmall q
  let F : ℝ → ℝ := fun t => ((φ.symm (Susp.mk (q, Real.toNNReal t))).r : ℝ)
  have hF : ∀ t ∈ Ioo (0 : ℝ) R, F R ≤ F t := by
    intro t ht
    obtain ⟨γ, hγ, e1, e2, hval⟩ := hcurve t R ht.1 ht.2
    have hγT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.target := fun s hs => by
      obtain ⟨u, hu, e⟩ := hval s hs
      rw [e]; exact hT u ⟨ht.1.le.trans hu.1, hu.2⟩
    obtain ⟨hΓ, -⟩ := hφ.isCurve_symm_comp (isKInvariant_kle (-1)) Subset.rfl hγ
      fun s hs => ⟨φ.symm (γ s), φ.map_target (hγT s hs), φ.right_inv (hγT s hs)⟩
    have hsg : ∀ s ∈ Icc (0 : ℝ) 1, (φ.symm ∘ γ) s ∈ (B.kSuspStructure (-1)).sing ∧
        (φ.symm ∘ γ) s ∉ (Susp.O : Set (Susp S)) := fun s hs => by
      obtain ⟨u, hu, e⟩ := hval s hs
      simp only [Function.comp_apply, e]
      exact hpt q hq u (ht.1.trans_le hu.1) (hT u ⟨ht.1.le.trans hu.1, hu.2⟩)
    obtain ⟨k1, k2⟩ := subset_ray_of_isPreconnected hB (κ := -1)
      (ℓ := (φ.symm ∘ γ) '' Icc (0 : ℝ) 1) (isPreconnected_Icc.image _ hΓ.1)
      (by rintro _ ⟨s, hs, rfl⟩; exact (hsg s hs).1) (by rintro _ ⟨s, hs, rfl⟩; exact (hsg s hs).2)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have := r_le_of_curve hB k1 (b := b) (hcaus ▸ mem_univ _) hΓ fun s hs => k2 ⟨s, hs, rfl⟩
    cases b
    · simp only [Function.comp_apply, Bool.false_eq_true, if_false, Bool.not_false, if_true] at this e1 e2
      rw [e1, e2] at this; exact this
    · simp only [Function.comp_apply, Bool.false_eq_true, if_false, Bool.not_true, if_true] at this e1 e2
      rw [e1, e2] at this; exact this
  have hFc : ContinuousWithinAt F (Ioo 0 R) 0 := by
    have hc : Continuous fun t : ℝ => Susp.mk (q, Real.toNNReal t) :=
      Susp.continuous_mk.comp (continuous_const.prodMk continuous_real_toNNReal)
    have := (φ.continuousAt_symm (hT 0 ⟨le_rfl, hR.le⟩)).comp (f := fun t : ℝ => Susp.mk (q, Real.toNNReal t)) hc.continuousAt
    exact ((NNReal.continuous_coe.comp Susp.continuous_r).continuousAt.comp this).continuousWithinAt
  have hF0 : F 0 = 0 := by
    have h0 : Susp.mk (q, Real.toNNReal 0) = φ x :=
      Susp.eq_of_mem_O (Susp.mk_mem_O.2 (by simp)) hO
    show ((φ.symm (Susp.mk (q, Real.toNNReal 0))).r : ℝ) = 0
    rw [h0, φ.left_inv hxφ]
    exact NNReal.coe_eq_zero.2 hx
  have hFR : 0 < F R := NNReal.coe_pos.2 (Susp.notMem_O_iff.1 (hpt q hq R hR (hT R ⟨hR.le, le_rfl⟩)).2)
  have : F R ≤ F 0 := by
    haveI : (𝓝[Ioo 0 R] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hR
    exact ge_of_tendsto hFc (eventually_nhdsWithin_of_forall hF)
  linarith

/-- **The singular lines of `e(Σ)`, `Σ` the surface of a Big Bang or of a Big Crunch**: the connected
non-empty subsets of the rays over the singular points. -/
theorem isSingularLine_iff (hB : IsLiftedSingularHSSurface S B)
    (h : B.toSingular.IsBigBangCrunch b) (ℓ : Set (Susp S)) :
    (B.kSuspStructure (-1)).IsSingularLine ℓ ↔
      IsConnected ℓ ∧ ∃ σ ∈ B.sing, ℓ ⊆ suspCone {σ} := by
  constructor
  · intro hℓ
    obtain ⟨z, hz⟩ := hℓ.1.1
    obtain ⟨k1, k2⟩ := subset_ray_of_isPreconnected hB hℓ.1.2 hℓ.2.1
      (fun y hy hO => (isInteraction_vertex hB h hO).2 ℓ hℓ hy) hz
    exact ⟨hℓ.1, _, k1, k2⟩
  · rintro ⟨hc, σ, hσ, hs⟩
    have := isSingularLine_ray hB (-1) hσ
    exact ⟨hc, hs.trans this.2.1, fun y hy => this.2.2 y (hs hy)⟩

end Vertex

/-! ## 6. The rays are run by curves from the vertex -/

section Emission

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {σ : S}

omit [TopologicalSpace S] in
/-- The radial curve from the vertex to `[σ, r]` runs exactly the points `[σ, s]`, `0 < s ≤ r`, and the
vertex, once each. -/
theorem rayCurve_true_spec (hx : x ∈ (Susp.O : Set (Susp S))) (σ : S) {r : ℝ≥0} (hr : 0 < r) :
    LiftedSingularHSStructure.rayCurve true σ r 0 = x ∧
      LiftedSingularHSStructure.rayCurve true σ r 1 = Susp.mk (σ, r) ∧
      LiftedSingularHSStructure.rayCurve true σ r '' Icc 0 1 =
        insert x ((fun s : ℝ≥0 => Susp.mk (σ, s)) '' Ioc 0 r) ∧
      InjOn (LiftedSingularHSStructure.rayCurve true σ r) (Icc 0 1) := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have h0 : LiftedSingularHSStructure.rayCurve true σ r 0 = x :=
    Susp.eq_of_mem_O (by simpa using LiftedSingularHSStructure.rayCurve_start true σ (r : ℝ)) hx
  have hv : ∀ s : ℝ, LiftedSingularHSStructure.rayCurve true σ r s =
      Susp.mk (σ, Real.toNNReal (s * r)) := fun s => rfl
  have hrad : ∀ s ∈ Icc (0 : ℝ) 1, ((LiftedSingularHSStructure.rayCurve true σ r s).r : ℝ) = s * r :=
    fun s hs => by rw [hv, Susp.r_mk]; exact Real.coe_toNNReal _ (mul_nonneg hs.1 hr'.le)
  refine ⟨h0, by simpa using LiftedSingularHSStructure.rayCurve_end true σ r, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inl h0
      · refine Or.inr ⟨Real.toNNReal (s * r), ⟨Real.toNNReal_pos.2 (mul_pos hs0 hr'), ?_⟩, rfl⟩
        exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_left hr'.le hs.2)
    · rintro (rfl | ⟨s, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
      · refine ⟨s / r, ⟨div_nonneg s.2 hr'.le, (div_le_one hr').2 (NNReal.coe_le_coe.2 h2)⟩, ?_⟩
        rw [hv, div_mul_cancel₀ _ hr'.ne', Real.toNNReal_coe]
  · intro s hs s' hs' e
    have := congrArg (fun z : Susp S => (z.r : ℝ)) e
    simp only [hrad s hs, hrad s' hs'] at this
    exact mul_right_cancel₀ hr'.ne' this

omit [TopologicalSpace S] in
/-- The dual: the radial curve from `[σ, r]` to the vertex. -/
theorem rayCurve_false_spec (hx : x ∈ (Susp.O : Set (Susp S))) (σ : S) {r : ℝ≥0} (hr : 0 < r) :
    LiftedSingularHSStructure.rayCurve false σ r 0 = Susp.mk (σ, r) ∧
      LiftedSingularHSStructure.rayCurve false σ r 1 = x ∧
      LiftedSingularHSStructure.rayCurve false σ r '' Icc 0 1 =
        insert x ((fun s : ℝ≥0 => Susp.mk (σ, s)) '' Ioc 0 r) ∧
      InjOn (LiftedSingularHSStructure.rayCurve false σ r) (Icc 0 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := rayCurve_true_spec hx σ hr
  have e : ∀ s : ℝ, LiftedSingularHSStructure.rayCurve false σ r s =
      LiftedSingularHSStructure.rayCurve true σ r (1 - s) := fun s => rfl
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨by rw [e, sub_zero, h1], by rw [e, sub_self, h0], ?_, ?_⟩
  · rw [← h2]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨1 - s, hI s hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨1 - s, hI s hs, by rw [e, sub_sub_cancel]⟩
  · intro s hs s' hs' k
    rw [e, e] at k
    have := h3 (hI s hs) (hI s' hs') k
    linarith

end Emission

/-! ## 7. The theorem -/

section Main

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S}
  {B : LiftedSingularHSStructure S} {b : Bool} {x : Susp S}

/-- **The types of the singular lines of `e(Σ)`, `Σ` the surface of a Big Bang or of a Big Crunch**:
time-like, or extreme BTZ-like, at every point of `e(Σ)` that is on a singular line. None is light-like of
degree `2`, the « photons » of l.536 and l.1459. -/
theorem lineType_cases (hB : IsLiftedSingularHSSurface S B) (h : B.toSingular.IsBigBangCrunch b)
    {z : Susp S} {τ : LineType} (hz : (B.kSuspStructure (-1)).HasLineType z τ) :
    (τ = .timelike ∨ τ = .extremeBTZ !b) ∧ ∀ k, τ ≠ .lightlike k := by
  obtain ⟨L, _, C, Δ, hv, hτ⟩ := id hz
  haveI := C.nonempty
  have hzs : z ∈ (B.kSuspStructure (-1)).sing := by
    obtain ⟨φ, hzφ, hO, hφ⟩ := hv
    exact (hφ.1 z hzφ).1 (Or.inl hO)
  have hzO : z ∉ (Susp.O : Set (Susp S)) := fun hO =>
    (SingularChartStructure.isInteraction_iff.1 (isInteraction_vertex hB h hO)).2
      ⟨hzs, L, _, C, Δ, hv⟩
  have hr := Susp.notMem_O_iff.1 hzO
  have hσ := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).1 hzs
  have hzr : z ∈ suspCone ({z.dir} : Set S) :=
    LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩
  have key : τ = .timelike ∨ τ = .extremeBTZ !b := by
    by_cases hc : IsCuspidalAt B.toSingular z.dir
    · exact Or.inr (hz.unique (ray_lightlike hB h (-1) hc z hzr).2.1)
    · obtain ⟨θ, -, hθ⟩ := ray_timelike hB h (-1) hσ hc
      exact Or.inl (hz.unique (hθ z hzr).2.1)
  exact ⟨key, by rintro k rfl; rcases key with e | e <;> cases e⟩

/-- **« In what is called a Big Bang, the spacetime is entirely contained in the future of the
singularity, and the singularity lines can be seen as massive particles or “photons” emitted by the
initial singularity »** (l.2202–2204). `x` is the vertex of `e(Σ)`, `κ = −1`, the futures are those of the own
curves of `e(Σ)` (DEC-331). In order: `J⁺(x)` and `J⁻(x)`; `I⁺(x)` and `I⁻(x)`; the singular lines; the time-like ones and
the curves that run them from `x`; the light-like ones, over the cuspidal points, likewise. « Photons » is read as
« light-like singular lines », which are here of degree `0` (module docstring, SCOPE (b)). -/
theorem bigBang_future (hB : IsLiftedSingularHSSurface S B) (hBA : B.toSingular = A)
    (h : A.IsBigBangCrunch true) (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.ownCausalFuture (-1) x = univ ∧ B.ownCausalPast (-1) x = {x}) ∧
    (B.ownChronFuture (-1) x = suspCone {σ | IsCuspidalAt A σ}ᶜ ∧
      (B.ownChronFuture (-1) x = {x}ᶜ ↔ ∀ σ, ¬ IsCuspidalAt A σ) ∧
      B.ownChronPast (-1) x = ∅) ∧
    ((B.kSuspStructure (-1)).IsInteraction x ∧
      (∀ σ ∈ A.sing, (B.kSuspStructure (-1)).IsSingularLine (suspCone {σ})) ∧
      ∀ ℓ : Set (Susp S), (B.kSuspStructure (-1)).IsSingularLine ℓ ↔
        IsConnected ℓ ∧ ∃ σ ∈ A.sing, ℓ ⊆ suspCone {σ}) ∧
    (∀ σ ∈ A.sing, ¬ IsCuspidalAt A σ →
      (∃ θ : ℝ, 0 < θ ∧ ∀ z ∈ suspCone ({σ} : Set S),
        (B.kSuspStructure (-1)).HasLineClass z (LinkType.timelike true θ).antiClass ∧
          (B.kSuspStructure (-1)).HasLineType z .timelike ∧
          (B.kSuspStructure (-1)).HasLinkSign z (-1)) ∧
      ∀ r : ℝ≥0, 0 < r → ∃ Γ : ℝ → Susp S, B.IsOwnCurve (-1) (KLt (-1)) Γ ∧ Γ 0 = x ∧
        Γ 1 = Susp.mk (σ, r) ∧
        Γ '' Icc 0 1 = insert x ((fun s : ℝ≥0 => Susp.mk (σ, s)) '' Ioc 0 r) ∧
        InjOn Γ (Icc 0 1)) ∧
    (∀ σ, IsCuspidalAt A σ → σ ∈ A.sing ∧
      (∀ z ∈ suspCone ({σ} : Set S),
        (B.kSuspStructure (-1)).HasLineClass z (LinkType.cuspidal true).antiClass ∧
          (B.kSuspStructure (-1)).HasLineType z (.extremeBTZ false) ∧
          (B.kSuspStructure (-1)).HasLinkSign z 0 ∧ z ∉ B.ownChronFuture (-1) x) ∧
      ∀ r : ℝ≥0, 0 < r → ∃ Γ : ℝ → Susp S, B.IsOwnCurve (-1) (KLe (-1)) Γ ∧ Γ 0 = x ∧
        Γ 1 = Susp.mk (σ, r) ∧
        Γ '' Icc 0 1 = insert x ((fun s : ℝ≥0 => Susp.mk (σ, s)) '' Ioc 0 r) ∧
        InjOn Γ (Icc 0 1)) := by
  subst hBA
  obtain ⟨-, -, h3, -, h5, -⟩ := parts hB.isSingularHSSurface h
  have hI := ownChronFuture_eq hB h hx
  refine ⟨ownCausalFuture_eq hB h hx, hI, ⟨isInteraction_vertex hB h hx,
    fun σ hσ => isSingularLine_ray hB (-1) hσ, isSingularLine_iff hB h⟩, fun σ hσ hc => ⟨?_, ?_⟩,
    fun σ hc => ⟨h5 hc, fun z hz => ?_, ?_⟩⟩
  · exact ray_timelike hB h (-1) hσ hc
  · intro r hr
    obtain ⟨k1, k2, k3, k4⟩ := rayCurve_true_spec hx σ hr
    exact ⟨_, LiftedSingularHSStructure.isOwnCurve_rayCurve_klt hB (b := true)
      (by rw [h3]; exact hc) (NNReal.coe_pos.2 hr), k1, k2, k3, k4⟩
  · obtain ⟨k1, k2, k3⟩ := ray_lightlike hB h (-1) hc z hz
    refine ⟨k1, k2, k3, fun hz' => ?_⟩
    rw [hI.1] at hz'
    have e := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz).2
    exact (LiftedSingularHSStructure.mem_suspCone_iff.1 hz').2 (by rw [show z.dir = σ from e]; exact hc)
  · intro r hr
    obtain ⟨k1, k2, k3, k4⟩ := rayCurve_true_spec hx σ hr
    exact ⟨_, LiftedSingularHSStructure.isOwnCurve_rayCurve_kle hB (b := true)
      (by rw [(causPart_eq hB h).1]; trivial) (NNReal.coe_pos.2 hr), k1, k2, k3, k4⟩

/-- **The dual, a Big Crunch** (l.2188–2189): `e(Σ)` is the causal past of the vertex, and the singular lines are run
by causal curves which end at it. The clauses are in the order of `bigBang_future`. -/
theorem bigCrunch_past (hB : IsLiftedSingularHSSurface S B) (hBA : B.toSingular = A)
    (h : A.IsBigBangCrunch false) (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.ownCausalPast (-1) x = univ ∧ B.ownCausalFuture (-1) x = {x}) ∧
    (B.ownChronPast (-1) x = suspCone {σ | IsCuspidalAt A σ}ᶜ ∧
      (B.ownChronPast (-1) x = {x}ᶜ ↔ ∀ σ, ¬ IsCuspidalAt A σ) ∧
      B.ownChronFuture (-1) x = ∅) ∧
    ((B.kSuspStructure (-1)).IsInteraction x ∧
      (∀ σ ∈ A.sing, (B.kSuspStructure (-1)).IsSingularLine (suspCone {σ})) ∧
      ∀ ℓ : Set (Susp S), (B.kSuspStructure (-1)).IsSingularLine ℓ ↔
        IsConnected ℓ ∧ ∃ σ ∈ A.sing, ℓ ⊆ suspCone {σ}) ∧
    (∀ σ ∈ A.sing, ¬ IsCuspidalAt A σ →
      (∃ θ : ℝ, 0 < θ ∧ ∀ z ∈ suspCone ({σ} : Set S),
        (B.kSuspStructure (-1)).HasLineClass z (LinkType.timelike false θ).antiClass ∧
          (B.kSuspStructure (-1)).HasLineType z .timelike ∧
          (B.kSuspStructure (-1)).HasLinkSign z (-1)) ∧
      ∀ r : ℝ≥0, 0 < r → ∃ Γ : ℝ → Susp S, B.IsOwnCurve (-1) (KLt (-1)) Γ ∧
        Γ 0 = Susp.mk (σ, r) ∧ Γ 1 = x ∧
        Γ '' Icc 0 1 = insert x ((fun s : ℝ≥0 => Susp.mk (σ, s)) '' Ioc 0 r) ∧
        InjOn Γ (Icc 0 1)) ∧
    (∀ σ, IsCuspidalAt A σ → σ ∈ A.sing ∧
      (∀ z ∈ suspCone ({σ} : Set S),
        (B.kSuspStructure (-1)).HasLineClass z (LinkType.cuspidal false).antiClass ∧
          (B.kSuspStructure (-1)).HasLineType z (.extremeBTZ true) ∧
          (B.kSuspStructure (-1)).HasLinkSign z 0 ∧ z ∉ B.ownChronPast (-1) x) ∧
      ∀ r : ℝ≥0, 0 < r → ∃ Γ : ℝ → Susp S, B.IsOwnCurve (-1) (KLe (-1)) Γ ∧
        Γ 0 = Susp.mk (σ, r) ∧ Γ 1 = x ∧
        Γ '' Icc 0 1 = insert x ((fun s : ℝ≥0 => Susp.mk (σ, s)) '' Ioc 0 r) ∧
        InjOn Γ (Icc 0 1)) := by
  subst hBA
  obtain ⟨-, -, h3, -, h5, -⟩ := parts hB.isSingularHSSurface h
  have hI := ownChronPast_eq hB h hx
  refine ⟨ownCausalPast_eq hB h hx, hI, ⟨isInteraction_vertex hB h hx,
    fun σ hσ => isSingularLine_ray hB (-1) hσ, isSingularLine_iff hB h⟩, fun σ hσ hc => ⟨?_, ?_⟩,
    fun σ hc => ⟨h5 hc, fun z hz => ?_, ?_⟩⟩
  · exact ray_timelike hB h (-1) hσ hc
  · intro r hr
    obtain ⟨k1, k2, k3, k4⟩ := rayCurve_false_spec hx σ hr
    exact ⟨_, LiftedSingularHSStructure.isOwnCurve_rayCurve_klt hB (b := false)
      (by rw [h3]; exact hc) (NNReal.coe_pos.2 hr), k1, k2, k3, k4⟩
  · obtain ⟨k1, k2, k3⟩ := ray_lightlike hB h (-1) hc z hz
    refine ⟨k1, k2, k3, fun hz' => ?_⟩
    rw [hI.1] at hz'
    have e := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz).2
    exact (LiftedSingularHSStructure.mem_suspCone_iff.1 hz').2 (by rw [show z.dir = σ from e]; exact hc)
  · intro r hr
    obtain ⟨k1, k2, k3, k4⟩ := rayCurve_false_spec hx σ hr
    exact ⟨_, LiftedSingularHSStructure.isOwnCurve_rayCurve_kle hB (b := false)
      (by rw [(causPart_eq hB h).1]; trivial) (NNReal.coe_pos.2 hr), k1, k2, k3, k4⟩

/-- **In a Big Bang every point is reached from the vertex by a causal curve of record**, the vertex clause being
read in some local model (DEC-269 (c), `IsCurveV`), as for the curves of any singular AdS spacetime. -/
theorem exists_isCurveV {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S}
    (hB : IsLiftedSingularHSSurface S B) (h : B.toSingular.IsBigBangCrunch true)
    (hx : x ∈ (Susp.O : Set (Susp S))) (z : Susp S) :
    ∃ Γ : ℝ → Susp S, (B.kSuspStructure (-1)).IsCurveV (KLe (-1)) Γ ∧ Γ 0 = x ∧ Γ 1 = z := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := ((ownCausalFuture_eq hB h hx).1 ▸ mem_univ z : z ∈ B.ownCausalFuture (-1) x)
  exact ⟨Γ, hΓ.isCurveV hB fun y hy =>
    (SingularChartStructure.isInteraction_iff.1 (isInteraction_vertex hB h hy)).2, h0, h1⟩

/-- **The spacetime.** For `Σ` a singular HS-surface homeomorphic to the sphere there are lifts `B` as in
`bigBang_future`, `bigCrunch_past`, and `e(Σ)` is then a singular AdS spacetime, for every such `B`. -/
theorem exists_spacetime {S : Type} [TopologicalSpace S] {A : SingularHSStructure S}
    (hA : IsSingularHSSurface S A) (hs : Nonempty (S ≃ₜ Sph2)) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧
      ∀ B : LiftedSingularHSStructure S, IsLiftedSingularHSSurface S B →
        IsSingularAdSSpacetime (Susp S) (B.kSuspStructure (-1)) := by
  obtain ⟨f⟩ := hs
  haveI : CompactSpace S := f.symm.compactSpace
  exact ⟨hA.exists_lifted_of_compact, fun B hB =>
    LiftedSingularHSStructure.isSingularKSpacetime (-1) hB f⟩

end Main

/-! ## 8. Instances -/

section Instances

/-- **Instance, three massive particles**: the double of every hyperbolic triangle, whose three singular points are
not cuspidal; `bigBang_future` applies, with `I⁺(x) = e(Σ) ∖ {x}`. -/
theorem instance_hypDouble (t : HypTriangle) :
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      t.coneStructure.toHS.IsBigBangCrunch true ∧
      (∀ σ, ¬ IsCuspidalAt t.coneStructure.toHS σ) ∧
      Function.Injective t.vertex ∧ t.coneStructure.toHS.sing = range t.vertex ∧
      ∃ B : LiftedSingularHSStructure t.HypDouble, B.toSingular = t.coneStructure.toHS ∧
        IsLiftedSingularHSSurface t.HypDouble B ∧
        IsSingularAdSSpacetime (Susp t.HypDouble) (B.kSuspStructure (-1)) ∧
        ∀ x ∈ (Susp.O : Set (Susp t.HypDouble)), B.ownCausalFuture (-1) x = univ ∧
          B.ownChronFuture (-1) x = {x}ᶜ := by
  obtain ⟨h1, h2, -, -, -, -, -, h3, h4, -⟩ := t.double_thierryBigBang
  have hc : ∀ σ, ¬ IsCuspidalAt t.coneStructure.toHS σ := by
    obtain ⟨-, -, k, -⟩ := parts h1 h3
    rw [← SingularHSStructure.sUnion_hypRegions, h4, sUnion_singleton] at k
    intro σ hσ
    exact (k ▸ mem_univ σ : σ ∈ {σ | IsCuspidalAt t.coneStructure.toHS σ}ᶜ) hσ
  obtain ⟨⟨B, hBA, hB⟩, hsp⟩ := exists_spacetime h1 h2
  refine ⟨h1, h2, h3, hc, t.vertex_injective, rfl, B, hBA, hB, hsp B hB, fun x hx => ?_⟩
  obtain ⟨⟨k1, -⟩, ⟨-, k2, -⟩, -⟩ := bigBang_future hB hBA h3 hx
  exact ⟨k1, k2.2 hc⟩

/-- **Instance, the dual**: the antipodal double, a Big Crunch. -/
theorem instance_hypDouble_neg (t : HypTriangle) :
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS.neg ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      t.coneStructure.toHS.neg.IsBigBangCrunch false ∧ t.coneStructure.toHS.neg.sing.Nonempty ∧
      ∃ B : LiftedSingularHSStructure t.HypDouble, B.toSingular = t.coneStructure.toHS.neg ∧
        IsLiftedSingularHSSurface t.HypDouble B ∧
        IsSingularAdSSpacetime (Susp t.HypDouble) (B.kSuspStructure (-1)) ∧
        ∀ x ∈ (Susp.O : Set (Susp t.HypDouble)), B.ownCausalPast (-1) x = univ := by
  obtain ⟨h1, h2, -, -, -, -, -, h3, -⟩ := t.double_thierryBigCrunch
  obtain ⟨⟨B, hBA, hB⟩, hsp⟩ := exists_spacetime h1 h2
  exact ⟨h1, h2, h3, ⟨t.vertex 0, 0, rfl⟩, B, hBA, hB, hsp B hB,
    fun x hx => (bigCrunch_past hB hBA h3 hx).1.1⟩

/-- **Instance with a cuspidal point**, both signs: in `𝔢(L)`, `L` cuspidal, the hyperbolic region next to `p̄`
with `p̄` added. An open subset of `𝔢(L)`; that it is a sphere is not claimed. -/
theorem exists_cuspidal_instance (b : Bool) :
    ∃ (S : Type) (_ : TopologicalSpace S) (A : SingularHSStructure S)
      (B : LiftedSingularHSStructure S) (σ : S), IsSingularHSSurface S A ∧ A.IsBigBangCrunch b ∧
      A.sing = {σ} ∧ IsCuspidalAt A σ ∧ B.toSingular = A ∧ IsLiftedSingularHSSurface S B := by
  obtain ⟨L, _, C, Δ, hC, hA, -, -, H, hH, hP, -, -, hNH⟩ := PhotonSides.exists_cuspidal_punctured b
  haveI := C.nonempty
  haveI : T2Space (BiSusp L) := hA.1.t2Space
  set A₀ := Δ.suspStructure with hA₀
  set N : BiSusp L := BiSusp.north L with hN
  have hQ := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inl rfl⟩ hC).1
  have hNl : A₀.IsApexLink N C := Δ.isApexLink_north
  have hHh : H ⊆ A₀.hypPart b := PhotonSides.hypRegions_subset hH
  have hHo : IsOpen H := hA.isOpen_of_mem_hypRegions hH
  have hHc := A₀.isConnected_of_mem_hypRegions hH
  -- `H` has no singular point
  have hHs : ∀ y ∈ H, y ∉ A₀.sing := by
    intro y hy hys
    have hyp : y ∈ A₀.photonPart := by
      have hys' : y ∈ BiSusp.poles L := hys
      rw [BiSusp.poles_eq] at hys'
      rcases hys' with rfl | rfl
      · exact hNl.mem_photonPart_iff_minkQ.2 hQ
      · refine Δ.isApexLink_south.mem_photonPart_iff_minkQ.2 ?_
        rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg, hQ]
    exact PhotonSides.notMem_hypAll_of_photon hyp (PhotonSides.hypPart_subset_hypAll b (hHh hy))
  obtain ⟨V, hVo, hNV, -, hVH⟩ := hP.nhds
  have hUo : IsOpen (insert N H) := by
    have : insert N H = V ∪ H := by
      ext y; constructor
      · rintro (rfl | h)
        · exact Or.inl hNV
        · exact Or.inr h
      · rintro (h | h)
        · by_cases hy : y = N
          · exact Or.inl hy
          · exact Or.inr (hVH ⟨h, hy⟩)
        · exact Or.inr h
    rw [this]; exact hVo.union hHo
  let U : TopologicalSpace.Opens (BiSusp L) := ⟨insert N H, hUo⟩
  let σ : U := ⟨N, Or.inl rfl⟩
  let A := A₀.restrictTo U
  have hU : Nonempty U := ⟨σ⟩
  have hiso := A₀.isIso_restrictTo U hU
  have hsing : A.sing = {σ} := by
    ext u
    constructor
    · intro hu
      rcases u.2 with h | h
      · exact Subtype.ext h
      · exact absurd hu (hHs _ h)
    · rintro rfl; exact hNl.mem_sing
  have hlink : A.IsApexLink σ C := SingularHSStructure.IsApexLink.of_isIso hiso trivial hNl
  have hreg : ∀ (u : U) (P : HSPiece), u ∈ A.regPiece P → (u : BiSusp L) ∈ A₀.regPiece P := by
    rintro u P ⟨_, ⟨e, he, h, rfl⟩, hu, hP⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hu
    exact ⟨e, he, hu, hP⟩
  have hsingP : ∀ (u : U) (P : HSPiece), u ∈ A.singPiece P → C.pt ∈ HS.piece 2 P := by
    intro u P hu
    have : u = σ := by
      have := A.singPiece_subset_sing P hu
      rw [hsing] at this; exact this
    subst this
    exact (SingularHSStructure.mem_singPiece_iff_forall.1 hu).2 L _ C hlink
  have hsurf : IsSingularHSSurface U A := by
    refine ⟨hA.1.ofOpens U, ?_, fun u hu => ?_⟩
    · rw [hsing]; infer_instance
    · rw [hsing] at hu
      obtain ⟨Δ', φ, h1, h2, -⟩ := hlink
      exact ⟨L, _, C, Δ', φ, by rw [show u = σ from hu]; exact h1, h2⟩
  have hnotreg : ∀ u : U, u ≠ σ → (u : BiSusp L) ∈ H := fun u hu =>
    u.2.resolve_left fun h => hu (Subtype.ext h)
  have hds : A.dsPart = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
    rcases hu with hu | hu
    · have hne : u ≠ σ := by
        rintro rfl
        exact A.regPiece_subset_compl_sing _ hu hlink.mem_sing
      exact Set.disjoint_left.1 (A₀.disjoint_hypPart_dsPart b) (hHh (hnotreg u hne)) (Or.inl (hreg u _ hu))
    · exact absurd hQ (ne_of_gt (show 0 < _ from hsingP u _ hu))
  have hsn : ∀ (u : U) c, u ∉ A.singPiece (hypPiece c) := fun u c hu =>
    absurd hQ (minkQ_lt_zero_of_mem_hypPiece (hsingP u _ hu)).ne
  have hnb : A.hypPart (!b) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
    have hu := hu.resolve_right (hsn u _)
    have hne : u ≠ σ := by
      rintro rfl
      exact A.regPiece_subset_compl_sing _ hu hlink.mem_sing
    have h1 := hHh (hnotreg u hne)
    have h2 : (u : BiSusp L) ∈ A₀.hypPart (!b) := Or.inl (hreg u _ hu)
    cases b
    · exact Set.disjoint_left.1 A₀.disjoint_hypPart h2 h1
    · exact Set.disjoint_left.1 A₀.disjoint_hypPart h1 h2
  have hb : A.hypPart b = Subtype.val ⁻¹' H := by
    ext u
    constructor
    · intro hu
      refine hnotreg u ?_
      rintro rfl
      exact A.regPiece_subset_compl_sing _ (hu.resolve_right (hsn _ _)) hlink.mem_sing
    · intro hu
      have h1 := (hHh hu).resolve_right fun h => hHs _ hu (A₀.singPiece_subset_sing _ h)
      obtain ⟨e, he, hue, hP⟩ := h1
      exact Or.inl ⟨e.subtypeRestr hU, ⟨e, he, hU, rfl⟩,
        by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hue, hP⟩
  have hconn : IsConnected (A.hypPart b) := by
    rw [hb]
    exact hHc.preimage_of_isOpenMap Subtype.val_injective U.2.isOpenMap_subtype_val
      fun y hy => ⟨⟨y, Or.inr hy⟩, rfl⟩
  have hBB : A.IsBigBangCrunch b := by
    refine ⟨dsPart_eq_empty_iff.1 hds, ?_, A.hypPart b, ?_⟩
    · refine eq_empty_iff_forall_notMem.2 fun W hW => ?_
      obtain ⟨y, hy, -⟩ := hW
      rw [hnb] at hy; exact hy
    · ext W
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hconn.isPreconnected.connectedComponentIn hy
      · rintro rfl
        obtain ⟨y, hy⟩ := hconn.nonempty
        exact ⟨y, hy, (hconn.isPreconnected.connectedComponentIn hy).symm ▸ rfl⟩
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  haveI : SecondCountableTopology (BiSusp L) := C.suspHomeomorph.secondCountableTopology
  haveI : LocallyCompactSpace U := U.2.locallyCompactSpace
  haveI : ParacompactSpace U := inferInstance
  obtain ⟨B, hBA, hB⟩ := hsurf.exists_lifted
  exact ⟨U, inferInstance, A, B, σ, hsurf, hBB, hsing, ⟨L, _, C, hlink, b, hC⟩, hBA, hB⟩

/-- **Instance, a light-like ray**: a Big Bang surface whose only singular point is cuspidal. The singular set
of `e(Σ)` is the vertex with one ray, light-like, of type extreme BTZ-like; `J⁺` of the vertex is `e(Σ)`, and
the complement of `I⁺` is the vertex with that ray. No singular line is time-like, or light-like of degree
`k`, for any `k`. -/
theorem exists_lightlike_ray :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (σ : S) (x : Susp S),
      IsLiftedSingularHSSurface S B ∧ B.toSingular.IsBigBangCrunch true ∧
      x ∈ (Susp.O : Set (Susp S)) ∧ B.sing = {σ} ∧ IsCuspidalAt B.toSingular σ ∧
      (B.kSuspStructure (-1)).sing = insert x (suspCone {σ}) ∧
      B.ownCausalFuture (-1) x = univ ∧ (B.ownChronFuture (-1) x)ᶜ = insert x (suspCone {σ}) ∧
      ∀ (z : Susp S) (τ : LineType), (B.kSuspStructure (-1)).HasLineType z τ →
        τ = .extremeBTZ false ∧ τ ≠ .timelike ∧ ∀ k, τ ≠ .lightlike k := by
  obtain ⟨S, _, A, B, σ, -, h, hs, hc, rfl, hB⟩ := exists_cuspidal_instance true
  have hs' : B.sing = {σ} := hs
  have hx : Susp.mk (σ, 0) ∈ (Susp.O : Set (Susp S)) := Susp.mk_mem_O.2 rfl
  obtain ⟨⟨k1, -⟩, ⟨k2, -⟩, -⟩ := bigBang_future hB rfl h hx
  have hcs : {τ | IsCuspidalAt B.toSingular τ} = {σ} := by
    obtain ⟨-, -, -, -, h5, -⟩ := parts hB.isSingularHSSurface h
    refine Subset.antisymm (h5.trans hs.subset) ?_
    rintro _ rfl; exact hc
  refine ⟨S, _, B, σ, _, hB, h, hx, hs', hc, ?_, k1, ?_, fun z τ hz => ?_⟩
  · rw [sing_eq (-1) hx, hs', biUnion_singleton]
  · rw [k2, hcs]
    ext z
    rw [mem_compl_iff, LiftedSingularHSStructure.mem_suspCone_iff, mem_insert_iff,
      LiftedSingularHSStructure.mem_suspCone_iff]
    constructor
    · intro hz
      by_cases hO : z ∈ (Susp.O : Set (Susp S))
      · exact Or.inl (Susp.eq_of_mem_O hO hx)
      · have hr := Susp.notMem_O_iff.1 hO
        exact Or.inr ⟨hr, by_contra fun hd => hz ⟨hr, hd⟩⟩
    · rintro (rfl | ⟨-, hd⟩) ⟨hr, hd'⟩
      · exact Susp.notMem_O_iff.2 hr hx
      · exact hd' hd
  · obtain ⟨-, h2⟩ := lineType_cases hB h hz
    obtain ⟨L, _, C, Δ, hv, -⟩ := id hz
    have hzs : z ∈ (B.kSuspStructure (-1)).sing := by
      obtain ⟨φ, hzφ, hO, hφ⟩ := hv
      exact (hφ.1 z hzφ).1 (Or.inl hO)
    rw [sing_eq (-1) hx, hs', biUnion_singleton] at hzs
    have e : τ = .extremeBTZ false := by
      rcases hzs with rfl | hzs
      · exact absurd ⟨Or.inl hx, L, _, C, Δ, hv⟩
          (SingularChartStructure.isInteraction_iff.1 (isInteraction_vertex hB h hx)).2
      · exact hz.unique (ray_lightlike hB h (-1) hc z hzs).2.1
    exact ⟨e, by rw [e]; exact fun k => (by cases k), h2⟩

end Instances

end BigBangFuture

end GX
