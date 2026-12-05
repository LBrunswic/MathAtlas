import GX.BBS.HSIsotropicApex
import GX.BBS.HSIsotropicOrient

/-!
# The isotropic leaves ending at a space-like apex of `𝔢(L)` are whole leaves, and with the apex they form one class

Research target `T-bbs-ds-isotropic-apex-leaf` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N50 § 3), item (ii) of `T-bbs-ds-isotropic-spacelike` in the model `𝔢(L)`, BBS § 5.2,
`papers/bbs/legacy/labeled/colI_v1.tex` l.2026–2028. No ledger label of its own: pseudo-label
`BBS:l2027:isotropic-apex-leaf`, **not marked** (the master records research results). 0 `sorry`.

> Since we assume that $\Sigma$ is causal, space-like singularities have degree $2$, and these
> foliations extend continuously on sigularities (but not differentially) as regular oriented
> foliations. (l.2027–2028)

## Main declarations

Throughout `C : GammaLinkCircle L`, `p = C.pt ∈ dS²`, `Δ : C.DevData`, `B = Δ.suspStructure`,
`ε² = 1`, `n = isoDir ε p`.

* **(1) The apex segments.** `GX.GammaLinkCircle.DevData.apexSeg Δ ε`: the points of
  `B.regDeSitter` read by a chart of `B` on the `ε`-leaf of `p`; chart-independent
  (`…mem_apexSeg_iff`). It lies over `C.isoL ε` (`…apexSeg_subset`); over `σ ∈ C.isoL ε` it is the
  initial segment `0 < t < t*(σ)` (`…apexTime`, `…apexTime_spec`, `…apexSeg_eq`), with
  `t*(σ) = π/2 + arctan λ` for `W σ = b n + λ p` in any chart (`…apexTime_eq`), so `λ` is
  chart-independent (`…lift_coeff_eq`). The HS² half: `GX.arcPt_mem_isoLeaf_iff_pos`,
  `GX.cos_add_mul_sin_pos_iff`.
* **(2) Saturation.** A leaf of `B.isoFoliation` meeting `apexSeg` stays in it, over the same point
  of `L` (`…isoLeafRel_apexSeg`); the points over one `σ` are one leaf
  (`…isoFolLeaf_eq_apexRadial`); `apexSeg` is the union of exactly `#(C.isoL ε)` leaves
  (`…sUnion_apexLeaves`, `…ncard_apexLeaves`).
* **(3) The relation extended by the apex** (DEC-213). `…ApexLeafRel`, an equivalence relation
  (`…apexLeafRel_equivalence`, the `Setoid` `…apexSetoid` on `B.regDeSitter ∪ {p̄}`); the class of
  `p̄` is `{p̄} ∪ apexSeg` (`…apexLeafRel_apexNorth_iff`, `…apexLeafRel_iff_of_mem_apexSeg`), the
  other classes are the leaves `isoFolLeaf` (`…apexLeafRel_iff_of_notMem_apexSeg`).
* **(4) Degree `2`.** `…apexClass_of_degree_two`: the class of `p̄` is `p̄` and exactly two leaves,
  over the future and the past point of `existsUnique_isoL_of_degree_two`. Orientation: the future
  leaf starts at `p̄` (`…isoFutArc_of_chartFiber_future`), the past leaf ends there
  (`…isoFutArc_of_chartFiber_past`), for `IsoFutArc`.
* **Instances.** `GX.exists_apexClass_degree_two` (a positive and a negative space-like link of
  degree `2`, every `Δ`, both `ε`: two leaves), `GX.exists_apexLeaves_degree_four` (four leaves),
  `GX.apexLeaf_instance` (at `p₀ = [(0, 1, 0)]`).

## Hypothesis checklist

| roadmap block / N50 § 3 | here |
|---|---|
| `C.pt ∈ dS²`, `Δ : C.DevData`, `ε² = 1`, `B = Δ.suspStructure` | ✓ as stated |
| `apexSeg`, chart-independent | ✓ (`Γ_p` fixes `p` and keeps `isoLeaf ε p`) |
| `apexSeg ⊆ ⋃ σ ∈ isoL ε, {[σ, t] ∣ 0 < t < π}`; over `σ` an initial segment `0 < t < t*(σ)` | ✓ |
| `W σ = c n + λ p`, `c > 0`, `λ` chart-independent | ⚠ weakened to `c ≠ 0`: `c > 0` over the future point, `c < 0` over the past point (SCOPE (a)) |
| saturation, same `σ`; points over one `σ` pairwise related; `#(isoL ε)` leaves | ✓ |
| extended relation an equivalence; classes | ✓ (DEC-213) |
| degree `2`: the apex and exactly two leaves, future one starts, past one ends | ✓ |

## SCOPE (disclosed)

* **(a) The sign of `c`.** The block writes `W σ = c n + λ p`, `c > 0`. Over the past point of
  `isoL ε` the lift has direction `[−n]`, so `c < 0` there; every statement here holds for both
  signs (`c ≠ 0`), and the orientation statements split on the sign. This is a slip of the
  planner's note, in the proof sketch, not in a statement of the paper.
* **(b) Definitional choices (DEC-213).** The apex is `p̄ = [σ, 0]` (`GammaLinkCircle.apexNorth`,
  equal to `BiSusp.north L` without an instance argument, `…mk_zero_eq_apexNorth`); the extended
  relation is the one of the block. « Starts at / ends at the apex » is read as: along the
  segment, increasing `t` is future directed (`IsoFutArc`) over the future point and past directed
  over the past point, and `[σ, 0] = p̄`.
* **(c) Not here.** Item (iii) of `T-bbs-ds-isotropic-spacelike`: a foliation chart at the apex
  (continuity of the extended foliation there). The apex `−p̄` (`t = π`) is not treated (the block
  asks only `p̄`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on
`GX.BBS.HSIsotropicApex` and `GX.BBS.HSIsotropicOrient` (no `Causal.*` import, DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ### The HS² half: where a radial segment along an isotropic direction leaves the leaf -/

section HS2

variable {ε : ℝ} {p : HS 2}

/-- **The sign of `cos t + a sin t` on `]0, π[`**: positive exactly before `π/2 + arctan a`. -/
theorem cos_add_mul_sin_pos_iff (a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht : t < Real.pi) :
    0 < Real.cos t + a * Real.sin t ↔ t < Real.pi / 2 + Real.arctan a := by
  set α := Real.arctan a with hα
  have hcα : 0 < Real.cos α := Real.cos_arctan_pos a
  have htan : Real.tan α = a := Real.tan_arctan a
  have hsα : Real.sin α = a * Real.cos α := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcα.ne']
  have h1 : Real.cos (t - α) = Real.cos α * (Real.cos t + a * Real.sin t) := by
    rw [Real.cos_sub, hsα]; ring
  have hα1 := Real.neg_pi_div_two_lt_arctan a
  have hα2 := Real.arctan_lt_pi_div_two a
  constructor
  · intro hK
    by_contra hT
    replace hT := not_lt.1 hT
    have : Real.cos (t - α) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [h1] at this
    nlinarith
  · intro hT
    have : 0 < Real.cos (t - α) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [h1] at this
    exact pos_of_mul_pos_right this hcα.le

/-- On the leaf, the point at angle `t` of the segment of `w = b n + a p` is the point of parameter
`b sin t / (cos t + a sin t)` of the leaf curve. -/
theorem arcPt_eq_isoCurve (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {w : 𝕄} {a b t : ℝ}
    (hw : w = b • isoDir ε (p : 𝕄) + a • (p : 𝕄)) (hpos : 0 < Real.cos t + a * Real.sin t) :
    arcPt p w t = isoCurve ε p (b * Real.sin t / (Real.cos t + a * Real.sin t)) := by
  set K := Real.cos t + a * Real.sin t
  set n := isoDir ε (p : 𝕄)
  have hv0 := add_smul_ne_zero (p := p) (tpMk_isoDir_ne_zero hε hp) (b * Real.sin t / K)
  have hK : K * (b * Real.sin t / K) = b * Real.sin t := by field_simp
  have he : arcVec p w t = K • ((p : 𝕄) + (b * Real.sin t / K) • n) := by
    rw [arcVec, hw, smul_add (K : ℝ), smul_smul, hK]
    module
  rw [arcPt, he, rayNormalize_smul_of_pos _ hv0 hpos]
  rfl

/-- **The segment of `w = b n + a p` (`b ≠ 0`) lies on the `ε`-leaf of `p` exactly where
`cos t + a sin t > 0`.** -/
theorem arcPt_mem_isoLeaf_iff_pos (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {w : 𝕄}
    {a b t : ℝ} (hw : w = b • isoDir ε (p : 𝕄) + a • (p : 𝕄)) (hb : b ≠ 0) :
    arcPt p w t ∈ isoLeaf ε p ↔ 0 < Real.cos t + a * Real.sin t := by
  refine ⟨fun h => ?_, arcPt_mem_isoLeaf_of_eq hε hp hw⟩
  have hq := minkQ_pos_of_mem_deSitter hp
  set n := isoDir ε (p : 𝕄)
  have hnB : Causal.Flat.minkB (p : 𝕄) n = 0 := (isIsoNull_isoDir hε hq).2.2.2
  have hwT : tpMk p w ≠ 0 := by
    have e1 : tpMk p w = tpMk p (b • n) := (tpMk_eq_tpMk_iff p).2 ⟨a, hw⟩
    rw [e1, tpMk_smul']
    exact smul_ne_zero hb (tpMk_isoDir_ne_zero hε hp)
  by_contra hK
  replace hK := not_lt.1 hK
  obtain ⟨s, hs⟩ := h
  have hv1 := add_smul_ne_zero (p := p) (tpMk_isoDir_ne_zero hε hp) s
  have hv2 := arcVec_ne_zero p hwT t
  have h1 := congrArg (fun τ : HS 2 => Causal.Flat.minkB (p : 𝕄) (τ : 𝕄)) hs
  simp only at h1
  rw [coe_rayNormalize _ hv1, arcPt, coe_rayNormalize _ hv2, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkB_smul_right] at h1
  have hB1 : Causal.Flat.minkB (p : 𝕄) ((p : 𝕄) + s • n) = Causal.Flat.minkQ (p : 𝕄) := by
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hnB,
      ← Causal.Flat.minkQ_eq_minkB]
    ring
  have hB2 : Causal.Flat.minkB (p : 𝕄) (arcVec p w t) =
      (Real.cos t + a * Real.sin t) * Causal.Flat.minkQ (p : 𝕄) := by
    rw [arcVec, hw, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, hnB, ← Causal.Flat.minkQ_eq_minkB]
    ring
  rw [hB1, hB2] at h1
  have i1 := inv_pos.2 (norm_pos_iff.2 hv1)
  have i2 := inv_pos.2 (norm_pos_iff.2 hv2)
  nlinarith [mul_pos i1 hq, mul_nonneg i2.le hq.le, mul_nonpos_iff.2 (Or.inr ⟨hK, (mul_pos i2 hq).le⟩)]

/-- A lift of the future isotropic direction is `b n + a p` with `b > 0`. -/
theorem exists_eq_isoDir_add_of_dirOf_eq (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {w : 𝕄} (hw : tpMk p w ≠ 0) (h : dirOf p w = dirOf p (isoDir ε (p : 𝕄))) :
    ∃ b a : ℝ, 0 < b ∧ w = b • isoDir ε (p : 𝕄) + a • (p : 𝕄) := by
  obtain ⟨c, hc, hT⟩ := exists_pos_smul_of_dirOf_eq hw (tpMk_isoDir_ne_zero hε hp) h
  obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 hT
  exact ⟨c, m, hc, hm⟩

/-- A lift of the past isotropic direction is `b n + a p` with `b < 0`. -/
theorem exists_eq_isoDir_add_of_dirOf_eq_neg (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {w : 𝕄} (hw : tpMk p w ≠ 0) (h : dirOf p w = dirOf p (-isoDir ε (p : 𝕄))) :
    ∃ b a : ℝ, b < 0 ∧ w = b • isoDir ε (p : 𝕄) + a • (p : 𝕄) := by
  obtain ⟨c, hc, hT⟩ := exists_pos_smul_of_dirOf_eq hw (tpMk_neg_isoDir_ne_zero hε hp) h
  obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 hT
  exact ⟨-c, m, by linarith, by rw [hm, smul_neg, neg_smul]⟩

end HS2

/-! ### The apex segments of `𝔢(L)` -/

section Apex

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The apex `p̄`** of `𝔢(L)` (`t = 0`), `BiSusp.north` without an instance argument. -/
def GammaLinkCircle.apexNorth (C : GammaLinkCircle L) : BiSusp L :=
  BiSusp.mk (Classical.choice C.nonempty) ⟨0, le_rfl, Real.pi_pos.le⟩

/-- **The radial segment** `{[σ, t] | 0 < t < T}` of `BiSusp S`. -/
def BiSusp.apexRadial {S : Type*} (σ : S) (T : ℝ) : Set (BiSusp S) :=
  {x | ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ (t : ℝ) < T ∧ BiSusp.mk σ t = x}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **The isotropic points at the apex**: the regular de Sitter points of `𝔢(L)` read by a chart
on the `ε`-leaf of `p = C.pt`. -/
def apexSeg (ε : ℝ) : Set (BiSusp L) :=
  {y | y ∈ Δ.suspStructure.regDeSitter ∧
    ∃ e ∈ Δ.suspStructure.atlas, y ∈ e.source ∧ e y ∈ isoLeaf ε C.pt}

variable {Δ} {ε : ℝ}

/-- **Chart independence.** -/
theorem mem_apexSeg_iff (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspStructure.atlas)
    {y : BiSusp L} (hy : y ∈ e.source) : y ∈ Δ.apexSeg ε ↔ e y ∈ isoLeaf ε C.pt := by
  constructor
  · rintro ⟨-, e', he', hy', hl⟩
    obtain ⟨g, hg⟩ := Δ.suspAtlas_eventually_eq_smul he' he ⟨hy', hy⟩
    rw [hg.self_of_nhds]
    have h := smul_isoLeaf hε (g : Causal.Flat.lorentz 2) hp
    rw [gammaP_smul_pt] at h
    rw [← h]
    exact mem_image_of_mem _ hl
  · intro h
    exact ⟨⟨e, he, hy, isoLeaf_subset_deSitter hε hp h⟩, e, he, hy, h⟩

/-- Every point of `L` lies in the source of the base chart of a chart of `suspAtlas`. -/
theorem exists_chart_mem (Δ : C.DevData) (σ : L) :
    ∃ (c : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (_ : IsConeLift c W),
      Δ.IsLiftOf c W ∧ σ ∈ c.source := by
  have hm : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx : BiSusp.mk σ ⟨Real.pi / 2, hm⟩ ∉ Δ.suspStructure.sing := by
    show _ ∉ BiSusp.poles L
    rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]
    exact ⟨by simp only; linarith [Real.pi_pos], by simp only; linarith [Real.pi_pos]⟩
  obtain ⟨e, ⟨c, W, hW, hl, rfl⟩, hxe⟩ := Δ.suspStructure.exists_chart hx
  obtain ⟨q, hq, hqx⟩ := hxe
  have hqe : q = (σ, ⟨Real.pi / 2, hm⟩) := BiSusp.mk'_injOn_regSet ⟨trivial, hq.2⟩
    ⟨trivial, by simp only; linarith [Real.pi_pos], by simp only; linarith [Real.pi_pos]⟩ hqx
  refine ⟨c, W, hW, hl, ?_⟩
  have := hq.1
  rw [hqe] at this
  exact this

/-- **The apex segments lie over the isotropic points of `L`.** -/
theorem apexSeg_subset (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    Δ.apexSeg ε ⊆ ⋃ σ ∈ C.isoL ε, BiSusp.apexRadial σ Real.pi := by
  rintro y ⟨-, e, ⟨c, W, hW, hl, rfl⟩, hy, hle⟩
  obtain ⟨q, hq, rfl⟩ := hy
  have hd := dirOf_mem_isoLinkDirs_of_arcPt_mem_isoLeaf hε hp (hW.tpMk_ne _ hq.1) hq.2.1 hq.2.2 hle
  rw [hW.dirOf_eq _ hq.1] at hd
  have hσ : q.1 ∈ C.isoL ε :=
    (C.mem_isoL_iff_of_mem_maximalAtlas hp hε (Δ.mem_maximalAtlas_of_mem_suspAtlas hW hl) hq.1).2 hd
  exact mem_biUnion hσ ⟨q.2, hq.2.1, hq.2.2, rfl⟩

/-- **The exit time read in one chart**: if `W σ = b n + a p` (`b ≠ 0`) for a lift `W` of a chart
of `suspAtlas` over `σ`, then `[σ, t] ∈ apexSeg` iff `t < π/2 + arctan a` (`0 < t < π`). -/
theorem mk_mem_apexSeg_iff_of_lift (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {c : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hW : IsConeLift c W)
    (hl : Δ.IsLiftOf c W) {σ : L} (hσc : σ ∈ c.source) {a b : ℝ} (hb : b ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) (t : Icc (0 : ℝ) Real.pi)
    (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi) :
    BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < Real.pi / 2 + Real.arctan a := by
  have hmem : BiSusp.mk σ t ∈ (suspChart c W hW).source := ⟨(σ, t), ⟨hσc, ht0, htπ⟩, rfl⟩
  rw [mem_apexSeg_iff hp hε ⟨c, W, hW, hl, rfl⟩ hmem]
  show arcPt C.pt (W σ) t ∈ _ ↔ _
  rw [arcPt_mem_isoLeaf_iff_pos hε hp hWσ hb, cos_add_mul_sin_pos_iff a ht0 htπ]

/-- Over a point of `C.isoL ε`, every lift of every chart of `suspAtlas` is `b n + a p`,
`b ≠ 0`. -/
theorem exists_lift_coeff (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {c : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hW : IsConeLift c W)
    (hl : Δ.IsLiftOf c W) {σ : L} (hσc : σ ∈ c.source) (hσ : σ ∈ C.isoL ε) :
    ∃ b a : ℝ, b ≠ 0 ∧ W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄) := by
  have hmax := Δ.mem_maximalAtlas_of_mem_suspAtlas hW hl
  have hd : c σ ∈ isoLinkDirs ε C.pt := (C.mem_isoL_iff_of_mem_maximalAtlas hp hε hmax hσc).1 hσ
  rw [← hW.dirOf_eq σ hσc] at hd
  rcases hd with h | h
  · obtain ⟨b, a, hb, h'⟩ := exists_eq_isoDir_add_of_dirOf_eq hε hp (hW.tpMk_ne σ hσc) h
    exact ⟨b, a, hb.ne', h'⟩
  · obtain ⟨b, a, hb, h'⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hε hp (hW.tpMk_ne σ hσc)
      (mem_singleton_iff.1 h)
    exact ⟨b, a, hb.ne, h'⟩

/-- **Over an isotropic point, an initial segment.** -/
theorem exists_apexTime (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    (hσ : σ ∈ C.isoL ε) :
    ∃ T : ℝ, T ∈ Ioo 0 Real.pi ∧ ∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < Real.pi →
      (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < T) := by
  obtain ⟨c, W, hW, hl, hσc⟩ := Δ.exists_chart_mem σ
  obtain ⟨b, a, hb, hWσ⟩ := Δ.exists_lift_coeff hp hε hW hl hσc hσ
  exact ⟨Real.pi / 2 + Real.arctan a, ⟨by linarith [Real.neg_pi_div_two_lt_arctan a],
    by linarith [Real.arctan_lt_pi_div_two a]⟩,
    Δ.mk_mem_apexSeg_iff_of_lift hp hε hW hl hσc hb hWσ⟩

/-- The exit time is unique: two times in `]0, π[` cutting the same initial segment agree. -/
theorem eq_of_forall_mk_mem_apexSeg_iff {σ : L} {T T' : ℝ} (hT : T ∈ Ioo 0 Real.pi)
    (hT' : T' ∈ Ioo 0 Real.pi)
    (h : ∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < Real.pi →
      (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < T))
    (h' : ∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < Real.pi →
      (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < T')) : T = T' := by
  have key : ∀ {T T' : ℝ}, T ∈ Ioo 0 Real.pi → T' ∈ Ioo 0 Real.pi →
      (∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < Real.pi →
        (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < T)) →
      (∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < Real.pi →
        (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < T')) → ¬ T < T' := by
    intro T T' hT hT' h h' hlt
    have hm : (T + T') / 2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [hT.1, hT'.1], by linarith [hT.2, hT'.2]⟩
    have h0 : 0 < (T + T') / 2 := by linarith [hT.1, hT'.1]
    have hπ : (T + T') / 2 < Real.pi := by linarith [hT.2, hT'.2]
    have := (h ⟨_, hm⟩ h0 hπ).1 ((h' ⟨_, hm⟩ h0 hπ).2 (by simp only; linarith))
    simp only at this
    linarith
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd hlt (key hT hT' h h')
  · exact heq
  · exact absurd hgt (key hT' hT h' h)

/-! ### Helpers on the points of `BiSusp L` and the cone charts -/

theorem _root_.GX.BiSusp.eq_of_mk_eq_mk_of_pos {S : Type*} [TopologicalSpace S] {σ σ' : S}
    {t t' : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi)
    (h : BiSusp.mk σ t = BiSusp.mk σ' t') : σ = σ' ∧ t = t' := by
  rcases BiSusp.mk_eq_mk.1 h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h ht0.ne'
  · exact absurd h htπ.ne

theorem _root_.GX.BiSusp.apexRadial_mono {S : Type*} (σ : S) {T T' : ℝ} (h : T ≤ T') :
    BiSusp.apexRadial σ T ⊆ BiSusp.apexRadial σ T' := by
  rintro x ⟨t, ht0, htT, rfl⟩
  exact ⟨t, ht0, htT.trans_le h, rfl⟩

/-- A point of the source of a cone chart is a regular `[σ, t]`, read on the segment of `c σ`. -/
theorem exists_of_mem_suspChart_source {c : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄}
    (hW : IsConeLift c W) {z : BiSusp L} (hz : z ∈ (suspChart c W hW).source) :
    ∃ q ∈ BiSusp.regSet c.source, BiSusp.mk' q = z ∧
      tpMk C.pt ((suspChart c W hW z : HS 2) : 𝕄) ≠ 0 ∧
        dirOf C.pt ((suspChart c W hW z : HS 2) : 𝕄) = c q.1 := by
  have ht := (suspChart c W hW).map_source hz
  obtain ⟨q, hq, rfl⟩ := hz
  refine ⟨q, hq, rfl, ht.1, ?_⟩
  show dirOf C.pt (arcPt C.pt (W q.1) q.2 : 𝕄) = _
  rw [dirOf_arcPt C.pt (hW.tpMk_ne _ hq.1) hq.2.1 hq.2.2, hW.dirOf_eq _ hq.1]

/-! ### The time `t*(σ)` at which the segment over `σ` leaves the leaf of `p` -/

open Classical in
/-- **The exit time `t*(σ)`**: for `σ ∈ C.isoL ε`, the points `[σ, t]` of `apexSeg` are exactly
those with `0 < t < t*(σ)` (`GX.GammaLinkCircle.DevData.apexTime_spec`); `0` off `C.isoL ε`. -/
def apexTime (Δ : C.DevData) (ε : ℝ) (σ : L) : ℝ :=
  if h : ∃ T : ℝ, T ∈ Ioo 0 Real.pi ∧ ∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) →
      (t : ℝ) < Real.pi → (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < T) then h.choose else 0

theorem apexTime_spec (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    (hσ : σ ∈ C.isoL ε) :
    Δ.apexTime ε σ ∈ Ioo 0 Real.pi ∧ ∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) →
      (t : ℝ) < Real.pi → (BiSusp.mk σ t ∈ Δ.apexSeg ε ↔ (t : ℝ) < Δ.apexTime ε σ) := by
  have h := Δ.exists_apexTime hp hε hσ
  rw [apexTime, dif_pos h]
  exact h.choose_spec

/-- **`t*(σ) = π/2 + arctan λ`**, read in any chart of `suspAtlas` over `σ` with
`W σ = b n + λ p`. -/
theorem apexTime_eq (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {c : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hW : IsConeLift c W)
    (hl : Δ.IsLiftOf c W) {σ : L} (hσc : σ ∈ c.source) {a b : ℝ} (hb : b ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) :
    Δ.apexTime ε σ = Real.pi / 2 + Real.arctan a := by
  have hσ : σ ∈ C.isoL ε := by
    have hmax := Δ.mem_maximalAtlas_of_mem_suspAtlas hW hl
    refine (C.mem_isoL_iff_of_mem_maximalAtlas hp hε hmax hσc).2 ?_
    rw [← hW.dirOf_eq σ hσc, hWσ]
    have e1 : tpMk C.pt (b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) =
        tpMk C.pt (b • isoDir ε (C.pt : 𝕄)) := (tpMk_eq_tpMk_iff C.pt).2 ⟨a, rfl⟩
    rw [dirOf_congr C.pt e1]
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · right
      rw [mem_singleton_iff, show b • isoDir ε (C.pt : 𝕄) = (-b) • -isoDir ε (C.pt : 𝕄) by
        rw [smul_neg, neg_smul, neg_neg]]
      exact dirOf_smul_of_pos C.pt (tpMk_neg_isoDir_ne_zero hε hp) (by linarith)
    · left
      exact dirOf_smul_of_pos C.pt (tpMk_isoDir_ne_zero hε hp) hpos
  have hs := Δ.apexTime_spec hp hε hσ
  exact Δ.eq_of_forall_mk_mem_apexSeg_iff hs.1 ⟨by linarith [Real.neg_pi_div_two_lt_arctan a],
    by linarith [Real.arctan_lt_pi_div_two a]⟩ hs.2
    (Δ.mk_mem_apexSeg_iff_of_lift hp hε hW hl hσc hb hWσ)

/-- **`λ` does not depend on the chart**: two lifts over `σ` of charts of `suspAtlas`,
`W σ = b n + λ p` and `W' σ = b' n + λ' p`, have `λ = λ'`. -/
theorem lift_coeff_eq (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {c c' : OpenPartialHomeomorph L (Link C.pt)} {W W' : L → 𝕄} (hW : IsConeLift c W)
    (hW' : IsConeLift c' W') (hl : Δ.IsLiftOf c W) (hl' : Δ.IsLiftOf c' W') {σ : L}
    (hσc : σ ∈ c.source) (hσc' : σ ∈ c'.source) {a b a' b' : ℝ} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄))
    (hWσ' : W' σ = b' • isoDir ε (C.pt : 𝕄) + a' • (C.pt : 𝕄)) : a = a' := by
  have h := (Δ.apexTime_eq hp hε hW hl hσc hb hWσ).symm.trans
    (Δ.apexTime_eq hp hε hW' hl' hσc' hb' hWσ')
  exact Real.arctan_injective (by linarith)

/-- **(1) The apex segments**: over each `σ ∈ C.isoL ε`, the initial segment `0 < t < t*(σ)`. -/
theorem apexSeg_eq (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    Δ.apexSeg ε = ⋃ σ ∈ C.isoL ε, BiSusp.apexRadial σ (Δ.apexTime ε σ) := by
  apply Subset.antisymm
  · intro y hy
    have h := Δ.apexSeg_subset hp hε hy
    simp only [mem_iUnion] at h ⊢
    obtain ⟨σ, hσ, t, ht0, htπ, rfl⟩ := h
    exact ⟨σ, hσ, t, ht0, ((Δ.apexTime_spec hp hε hσ).2 t ht0 htπ).1 hy, rfl⟩
  · intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨σ, hσ, t, ht0, htT, rfl⟩ := hy
    have hs := Δ.apexTime_spec hp hε hσ
    exact (hs.2 t ht0 (htT.trans hs.1.2)).2 htT

/-! ### (2) Saturation -/

/-- **One arc step from an apex segment stays on it, over the same point of `L`.** -/
theorem isoArc_apexSeg (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {x y : BiSusp L}
    (hx : x ∈ Δ.apexSeg ε) (h : Δ.suspStructure.IsoArc ε x y) {σ : L}
    (hxσ : x ∈ BiSusp.apexRadial σ Real.pi) :
    y ∈ Δ.apexSeg ε ∧ y ∈ BiSusp.apexRadial σ Real.pi := by
  obtain ⟨e, he, -, c, a, b, hcc, rfl, rfl, hc⟩ := h
  have hl : isoLeaf ε (e (c a)) = isoLeaf ε C.pt :=
    isoLeaf_eq_of_mem hε hp ((mem_apexSeg_iff hp hε he (hc a left_mem_uIcc).1).1 hx)
  have hall : ∀ u ∈ uIcc a b, c u ∈ Δ.apexSeg ε := fun u hu =>
    (mem_apexSeg_iff hp hε he (hc u hu).1).2 (hl ▸ (hc u hu).2)
  refine ⟨hall b right_mem_uIcc, ?_⟩
  obtain ⟨cL, W, hW, hlW, rfl⟩ := he
  set e := suspChart cL W hW
  set f : ℝ → Link C.pt := fun u => dirOf C.pt ((e (c u) : HS 2) : 𝕄)
  have hmaps : MapsTo f (uIcc a b) (isoLinkDirs ε C.pt) := by
    intro u hu
    obtain ⟨q, hq, hqc, -, hd⟩ := exists_of_mem_suspChart_source hW (hc u hu).1
    have hle : e (c u) ∈ isoLeaf ε C.pt := hl ▸ (hc u hu).2
    rw [← hqc] at hle
    have := dirOf_mem_isoLinkDirs_of_arcPt_mem_isoLeaf hε hp (hW.tpMk_ne _ hq.1) hq.2.1 hq.2.2 hle
    rw [hW.dirOf_eq _ hq.1] at this
    show dirOf C.pt ((e (c u) : HS 2) : 𝕄) ∈ _
    rw [hd]
    exact this
  have hcont : ContinuousOn f (uIcc a b) := by
    have h1 : ContinuousOn (fun u => ((e (c u) : HS 2) : 𝕄)) (uIcc a b) :=
      continuous_subtype_val.comp_continuousOn
        (e.continuousOn.comp hcc fun u hu => (hc u hu).1)
    exact (continuousOn_dirOf C.pt).comp h1 fun u hu =>
      (exists_of_mem_suspChart_source hW (hc u hu).1).choose_spec.2.2.1
  have hfin : (isoLinkDirs ε C.pt).Finite := (Set.finite_singleton _).insert _
  haveI := hfin.to_subtype
  have hconst : f a = f b :=
    isPreconnected_uIcc.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2 inferInstance) hcont
      hmaps left_mem_uIcc right_mem_uIcc
  obtain ⟨qa, hqa, hqac, -, hda⟩ := exists_of_mem_suspChart_source hW (hc a left_mem_uIcc).1
  obtain ⟨qb, hqb, hqbc, -, hdb⟩ := exists_of_mem_suspChart_source hW (hc b right_mem_uIcc).1
  obtain ⟨t, ht0, htπ, hxt⟩ := hxσ
  have hqa' : qa = (σ, t) := BiSusp.mk'_injOn_regSet ⟨trivial, hqa.2⟩ ⟨trivial, ht0, htπ⟩
    (hqac.trans hxt.symm)
  have hσb : qb.1 = σ := by
    have h1 : cL qb.1 = cL qa.1 := by
      rw [← hdb, ← hda]; exact hconst.symm
    have h2 := cL.injOn hqb.1 hqa.1 h1
    rw [h2, hqa']
  refine ⟨qb.2, hqb.2.1, hqb.2.2, ?_⟩
  rw [← hqbc, ← hσb]
  rfl

/-- **(2) Saturation**: a leaf of the regular part meeting an apex segment stays on it, over the
same point of `L`. -/
theorem isoLeafRel_apexSeg (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {x y : BiSusp L}
    (hx : x ∈ Δ.apexSeg ε) (h : Δ.suspStructure.IsoLeafRel ε x y) {σ : L}
    (hxσ : x ∈ BiSusp.apexRadial σ Real.pi) :
    y ∈ Δ.apexSeg ε ∧ y ∈ BiSusp.apexRadial σ Real.pi := by
  induction h with
  | single hxy => exact Δ.isoArc_apexSeg hp hε hx hxy hxσ
  | tail _ hyz ih => exact Δ.isoArc_apexSeg hp hε ih.1 hyz ih.2

theorem mem_apexSeg_of_isoLeafRel (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {x y : BiSusp L} (hx : x ∈ Δ.apexSeg ε) (h : Δ.suspStructure.IsoLeafRel ε x y) :
    y ∈ Δ.apexSeg ε := by
  have h1 := Δ.apexSeg_subset hp hε hx
  simp only [mem_iUnion] at h1
  obtain ⟨σ, -, hxσ⟩ := h1
  exact (Δ.isoLeafRel_apexSeg hp hε hx h hxσ).1

/-- **The points over one isotropic point are on one leaf** (one radial arc in one cone chart). -/
theorem isoLeafRel_of_mem_apexRadial (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {σ : L} (hσ : σ ∈ C.isoL ε) {x y : BiSusp L}
    (hx : x ∈ BiSusp.apexRadial σ (Δ.apexTime ε σ))
    (hy : y ∈ BiSusp.apexRadial σ (Δ.apexTime ε σ)) : Δ.suspStructure.IsoLeafRel ε x y := by
  obtain ⟨cL, W, hW, hl, hσc⟩ := Δ.exists_chart_mem σ
  have he : suspChart cL W hW ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  have hs := Δ.apexTime_spec hp hε hσ
  obtain ⟨t, ht0, htT, rfl⟩ := hx
  obtain ⟨t', ht0', htT', rfl⟩ := hy
  have hπ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  set cf : ℝ → BiSusp L := fun u => BiSusp.mk σ (projIcc 0 Real.pi hπ u)
  have hcf : Continuous cf :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hrange : ∀ u ∈ uIcc (t : ℝ) t', 0 < u ∧ u < Δ.apexTime ε σ := fun u hu => by
    rcases Set.mem_uIcc.1 hu with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmem : ∀ u ∈ uIcc (t : ℝ) t', cf u ∈ (suspChart cL W hW).source ∧ cf u ∈ Δ.apexSeg ε :=
    fun u hu => by
      obtain ⟨hu0, huT⟩ := hrange u hu
      have huπ : u < Real.pi := huT.trans hs.1.2
      have hu : u ∈ Icc (0 : ℝ) Real.pi := ⟨hu0.le, huπ.le⟩
      have hcfu : cf u = BiSusp.mk σ ⟨u, hu⟩ := by
        simp only [cf, projIcc_of_mem _ hu]
      rw [hcfu]
      exact ⟨⟨(σ, ⟨u, hu⟩), ⟨hσc, hu0, huπ⟩, rfl⟩, (hs.2 ⟨u, hu⟩ hu0 huπ).2 huT⟩
  have hct : cf t = BiSusp.mk σ t := by simp only [cf, projIcc_val]
  have hct' : cf t' = BiSusp.mk σ t' := by simp only [cf, projIcc_val]
  have hxl : (suspChart cL W hW) (BiSusp.mk σ t) ∈ isoLeaf ε C.pt := by
    rw [← hct]
    exact (mem_apexSeg_iff hp hε he (hmem t left_mem_uIcc).1).1 (hmem t left_mem_uIcc).2
  refine Relation.TransGen.single ⟨suspChart cL W hW, he, isoLeaf_subset_deSitter hε hp hxl, cf,
    t, t', hcf.continuousOn, hct, hct', fun u hu => ⟨(hmem u hu).1, ?_⟩⟩
  rw [isoLeaf_eq_of_mem hε hp hxl]
  exact (mem_apexSeg_iff hp hε he (hmem u hu).1).1 (hmem u hu).2

/-- **Each apex segment is a whole leaf** of the `ε`-foliation of the regular part. -/
theorem isoFolLeaf_eq_apexRadial (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    (hσ : σ ∈ C.isoL ε) {x : BiSusp L} (hx : x ∈ BiSusp.apexRadial σ (Δ.apexTime ε σ)) :
    Δ.suspStructure.isoFolLeaf ε x = BiSusp.apexRadial σ (Δ.apexTime ε σ) := by
  have hs := Δ.apexTime_spec hp hε hσ
  have hxS : x ∈ Δ.apexSeg ε := by
    rw [Δ.apexSeg_eq hp hε]; exact mem_biUnion hσ hx
  ext y
  constructor
  · intro h
    obtain ⟨hyS, t, ht0, htπ, rfl⟩ :=
      Δ.isoLeafRel_apexSeg hp hε hxS h (BiSusp.apexRadial_mono σ hs.1.2.le hx)
    exact ⟨t, ht0, (hs.2 t ht0 htπ).1 hyS, rfl⟩
  · intro hy
    exact Δ.isoLeafRel_of_mem_apexRadial hp hε hσ hx hy

theorem apexRadial_nonempty (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    (hσ : σ ∈ C.isoL ε) : (BiSusp.apexRadial σ (Δ.apexTime ε σ)).Nonempty := by
  have hs := (Δ.apexTime_spec hp hε hσ).1
  refine ⟨_, ⟨⟨Δ.apexTime ε σ / 2, by linarith [hs.1], by linarith [hs.1, hs.2]⟩,
    by simp only; linarith [hs.1], by simp only; linarith [hs.1], rfl⟩⟩

/-- **The apex leaves** are the radial segments over the points of `C.isoL ε`. -/
theorem apexLeaves_eq (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x} =
      (fun σ => BiSusp.apexRadial σ (Δ.apexTime ε σ)) '' C.isoL ε := by
  ext ℓ
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Δ.apexSeg_eq hp hε] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨σ, hσ, hxσ⟩ := hx
    exact ⟨σ, hσ, (Δ.isoFolLeaf_eq_apexRadial hp hε hσ hxσ).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨x, hx⟩ := Δ.apexRadial_nonempty hp hε hσ
    refine ⟨x, ?_, (Δ.isoFolLeaf_eq_apexRadial hp hε hσ hx).symm⟩
    rw [Δ.apexSeg_eq hp hε]
    exact mem_biUnion hσ hx

/-- **`apexSeg` is the union of its leaves.** -/
theorem sUnion_apexLeaves (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    ⋃₀ {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x} = Δ.apexSeg ε := by
  rw [Δ.apexLeaves_eq hp hε, sUnion_image, Δ.apexSeg_eq hp hε]

theorem apexRadial_injOn (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    InjOn (fun σ => BiSusp.apexRadial σ (Δ.apexTime ε σ)) (C.isoL ε) := by
  intro σ hσ σ' hσ' h
  obtain ⟨x, hx⟩ := Δ.apexRadial_nonempty hp hε hσ
  have hx' : x ∈ BiSusp.apexRadial σ' (Δ.apexTime ε σ') := by
    simp only at h; rw [← h]; exact hx
  obtain ⟨t, ht0, htT, rfl⟩ := hx
  obtain ⟨t', -, -, h'⟩ := hx'
  exact (BiSusp.eq_of_mk_eq_mk_of_pos ht0 (htT.trans (Δ.apexTime_spec hp hε hσ).1.2)
    h'.symm).1

/-- **(2) `#(C.isoL ε)` leaves**: `apexSeg` is the union of exactly `#(C.isoL ε)` leaves. -/
theorem ncard_apexLeaves (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = (C.isoL ε).ncard := by
  rw [Δ.apexLeaves_eq hp hε, (Δ.apexRadial_injOn hp hε).ncard_image]

/-! ### (3) The relation extended by the apex (DEC-213) -/

/-- The left end of a leaf chain is a regular de Sitter point (no label needed). -/
theorem regDeSitter_of_isoLeafRel {x y : BiSusp L} (h : Δ.suspStructure.IsoLeafRel ε x y) :
    x ∈ Δ.suspStructure.regDeSitter := by
  induction h with
  | single h =>
    obtain ⟨e, he, hd, c, a, b, -, rfl, -, hc⟩ := h
    exact ⟨e, he, (hc a left_mem_uIcc).1, hd⟩
  | tail _ _ ih => exact ih

theorem apexNorth_mem_poles (C : GammaLinkCircle L) : C.apexNorth ∈ BiSusp.poles L :=
  Or.inl rfl

theorem apexNorth_notMem_regDeSitter : C.apexNorth ∉ Δ.suspStructure.regDeSitter := fun h =>
  ((Δ.suspStructure.mem_regDeSitter_iff).1 h).1 (apexNorth_mem_poles C)

/-- `[σ, 0]` is the apex, for every `σ`. -/
theorem mk_zero_eq_apexNorth (C : GammaLinkCircle L) (σ : L) :
    BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ = C.apexNorth :=
  BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

variable (Δ) in
/-- **The leaf relation extended by the apex** (DEC-213, a definitional choice): `x = y`, or one
leaf of the regular part, or both in `{p̄} ∪ apexSeg`. -/
def ApexLeafRel (ε : ℝ) (x y : BiSusp L) : Prop :=
  x = y ∨ Δ.suspStructure.IsoLeafRel ε x y ∨
    (x ∈ insert C.apexNorth (Δ.apexSeg ε) ∧ y ∈ insert C.apexNorth (Δ.apexSeg ε))

theorem mem_apexSeg_of_isoLeafRel_of_mem_insert (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hε : ε ^ 2 = 1) {x y : BiSusp L} (h : Δ.suspStructure.IsoLeafRel ε x y)
    (hy : y ∈ insert C.apexNorth (Δ.apexSeg ε)) : x ∈ Δ.apexSeg ε ∧ y ∈ Δ.apexSeg ε := by
  rcases hy with rfl | hy
  · exact absurd (SingularHSStructure.isoLeafRel_regDeSitter hε h).2 (Δ.apexNorth_notMem_regDeSitter)
  · exact ⟨Δ.mem_apexSeg_of_isoLeafRel hp hε hy (SingularHSStructure.isoLeafRel_symm hε h), hy⟩

theorem apexLeafRel_equivalence (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    Equivalence (Δ.ApexLeafRel ε) := by
  refine ⟨fun x => Or.inl rfl, fun {x y} h => ?_, fun {x y z} h₁ h₂ => ?_⟩
  · rcases h with rfl | h | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (SingularHSStructure.isoLeafRel_symm hε h))
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · rcases h₁ with rfl | h₁ | ⟨hx, hy⟩
    · exact h₂
    · rcases h₂ with rfl | h₂ | ⟨hy, hz⟩
      · exact Or.inr (Or.inl h₁)
      · exact Or.inr (Or.inl (SingularHSStructure.isoLeafRel_trans h₁ h₂))
      · exact Or.inr (Or.inr ⟨Or.inr (Δ.mem_apexSeg_of_isoLeafRel_of_mem_insert hp hε h₁ hy).1,
          hz⟩)
    · rcases h₂ with rfl | h₂ | ⟨-, hz⟩
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx, Or.inr (Δ.mem_apexSeg_of_isoLeafRel_of_mem_insert hp hε
          (SingularHSStructure.isoLeafRel_symm hε h₂) hy).1⟩)
      · exact Or.inr (Or.inr ⟨hx, hz⟩)

/-- **(3) The extended relation is an equivalence relation** on `regDeSitter ∪ {p̄}`. -/
def apexSetoid (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    Setoid ↥(Δ.suspStructure.regDeSitter ∪ {C.apexNorth}) where
  r x y := Δ.ApexLeafRel ε x y
  iseqv := ⟨fun x => (Δ.apexLeafRel_equivalence hp hε).refl x,
    fun h => (Δ.apexLeafRel_equivalence hp hε).symm h,
    fun h₁ h₂ => (Δ.apexLeafRel_equivalence hp hε).trans h₁ h₂⟩

/-- **(3) The class of the apex** is `{p̄} ∪ apexSeg`. -/
theorem apexLeafRel_apexNorth_iff {y : BiSusp L} :
    Δ.ApexLeafRel ε C.apexNorth y ↔ y ∈ insert C.apexNorth (Δ.apexSeg ε) := by
  constructor
  · rintro (rfl | h | ⟨-, h⟩)
    · exact mem_insert _ _
    · exact absurd (Δ.regDeSitter_of_isoLeafRel h) Δ.apexNorth_notMem_regDeSitter
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨mem_insert _ _, h⟩)

/-- **(3)** The class of a point of `apexSeg` is that of the apex. -/
theorem apexLeafRel_iff_of_mem_apexSeg (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {x y : BiSusp L} (hx : x ∈ Δ.apexSeg ε) :
    Δ.ApexLeafRel ε x y ↔ y ∈ insert C.apexNorth (Δ.apexSeg ε) := by
  constructor
  · rintro (rfl | h | ⟨-, h⟩)
    · exact Or.inr hx
    · exact Or.inr (Δ.mem_apexSeg_of_isoLeafRel hp hε hx h)
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨Or.inr hx, h⟩)

/-- **(3) The other classes are the leaves** `isoFolLeaf`. -/
theorem apexLeafRel_iff_of_notMem_apexSeg {x y : BiSusp L} (hx : x ∈ Δ.suspStructure.regDeSitter)
    (hx' : x ∉ Δ.apexSeg ε) : Δ.ApexLeafRel ε x y ↔ y ∈ Δ.suspStructure.isoFolLeaf ε x := by
  constructor
  · rintro (rfl | h | ⟨h, -⟩)
    · exact SingularHSStructure.isoLeafRel_refl hx
    · exact h
    · rcases h with rfl | h
      · exact absurd hx Δ.apexNorth_notMem_regDeSitter
      · exact absurd h hx'
  · intro h
    exact Or.inr (Or.inl h)

/-! ### (4) Degree `2`: the apex and two leaves, one future and one past -/

theorem chartFiber_subset_isoL_future :
    C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) ⊆ C.isoL ε := by
  rw [C.isoL_eq_union]; exact subset_union_left

theorem chartFiber_subset_isoL_past :
    C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) ⊆ C.isoL ε := by
  rw [C.isoL_eq_union]; exact subset_union_right

/-- **(4) Degree `2`**: the class of the apex for the extended relation is the apex and exactly two
leaves, the segment over the future point and the segment over the past point of
`GX.GammaLinkCircle.IsLiftedDev.existsUnique_isoL_of_degree_two`. -/
theorem apexClass_of_degree_two {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L} {D : ℝ → ℝ} {g : GTilde}
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) (hg : ∃ x, g x = x)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    ∃ σf σp : L, σf ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) ∧
      σp ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) ∧ σf ≠ σp ∧
      C.isoL ε = {σf, σp} ∧
      {y | Δ.ApexLeafRel ε C.apexNorth y} = insert C.apexNorth
        (BiSusp.apexRadial σf (Δ.apexTime ε σf) ∪ BiSusp.apexRadial σp (Δ.apexTime ε σp)) ∧
      Disjoint (BiSusp.apexRadial σf (Δ.apexTime ε σf)) (BiSusp.apexRadial σp (Δ.apexTime ε σp)) ∧
      (∀ x ∈ BiSusp.apexRadial σf (Δ.apexTime ε σf),
        Δ.suspStructure.isoFolLeaf ε x = BiSusp.apexRadial σf (Δ.apexTime ε σf)) ∧
      (∀ x ∈ BiSusp.apexRadial σp (Δ.apexTime ε σp),
        Δ.suspStructure.isoFolLeaf ε x = BiSusp.apexRadial σp (Δ.apexTime ε σp)) ∧
      {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = 2 := by
  obtain ⟨⟨σf, hf, -⟩, ⟨σp, hpp, -⟩, hcard⟩ := h.existsUnique_isoL_of_degree_two hg hp hε
  have hf' : σf ∈ C.isoL ε := chartFiber_subset_isoL_future hf
  have hp' : σp ∈ C.isoL ε := chartFiber_subset_isoL_past hpp
  have hne : σf ≠ σp := by
    rintro rfl
    exact dirOf_isoDir_ne_neg hε hp (hf.symm.trans hpp)
  have hL : C.isoL ε = {σf, σp} := by
    symm
    refine Set.eq_of_subset_of_ncard_le (insert_subset hf' (singleton_subset_iff.2 hp')) ?_
      (Set.finite_of_ncard_pos (by omega))
    rw [hcard, Set.ncard_pair hne]
  have hdisj := (Δ.apexRadial_injOn hp hε)
  refine ⟨σf, σp, hf, hpp, hne, hL, ?_, ?_, fun x hx => Δ.isoFolLeaf_eq_apexRadial hp hε hf' hx,
    fun x hx => Δ.isoFolLeaf_eq_apexRadial hp hε hp' hx, ?_⟩
  · ext y
    rw [mem_setOf_eq, apexLeafRel_apexNorth_iff, Δ.apexSeg_eq hp hε, hL, biUnion_pair]
  · refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨t, ht0, htT, rfl⟩ := hx
    obtain ⟨t', -, -, h'⟩ := hx'
    exact (BiSusp.eq_of_mk_eq_mk_of_pos ht0 (htT.trans (Δ.apexTime_spec hp hε hf').1.2)
      h'.symm).1
  · rw [Δ.ncard_apexLeaves hp hε, h.existsUnique_isoL_of_degree_two hg hp hε |>.2.2]

/-! ### The time orientation along the apex leaves -/

/-- An arc `u ↦ [σ, v u]` along which the leaf parameter increases is a future arc. -/
theorem isoFutArc_mk_of_mono (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    {cL : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hW : IsConeLift cL W)
    (hl : Δ.IsLiftOf cL W) (hσc : σ ∈ cL.source) {a b : ℝ}
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) {v : ℝ → ℝ} (hv : Continuous v)
    {lo hi : ℝ} (hlohi : lo ≤ hi)
    (hvr : ∀ u ∈ Icc lo hi, 0 < v u ∧ v u < Real.pi ∧ 0 < Real.cos (v u) + a * Real.sin (v u))
    (hmono : ∀ u ∈ Icc lo hi, ∀ u' ∈ Icc lo hi, u ≤ u' →
      b * Real.sin (v u) / (Real.cos (v u) + a * Real.sin (v u)) ≤
        b * Real.sin (v u') / (Real.cos (v u') + a * Real.sin (v u'))) :
    Δ.suspStructure.IsoFutArc ε (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le (v lo)))
      (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le (v hi))) := by
  set e := suspChart cL W hW
  have he : e ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  set s : ℝ → ℝ := fun u => b * Real.sin (v u) / (Real.cos (v u) + a * Real.sin (v u))
  set cf : ℝ → BiSusp L := fun u => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le (v u))
  have hcf : Continuous cf :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk (continuous_projIcc.comp hv))
  have hval : ∀ u ∈ Icc lo hi, cf u ∈ e.source ∧ e (cf u) = isoCurve ε C.pt (s u) := by
    intro u hu
    obtain ⟨h0, hπ, hK⟩ := hvr u hu
    have hm : v u ∈ Icc (0 : ℝ) Real.pi := ⟨h0.le, hπ.le⟩
    refine ⟨⟨(σ, projIcc 0 Real.pi Real.pi_pos.le (v u)), ⟨hσc, ?_, ?_⟩, rfl⟩, ?_⟩
    · rw [coe_projIcc_of_mem hm]; exact h0
    · rw [coe_projIcc_of_mem hm]; exact hπ
    · show arcPt C.pt (W σ) (projIcc 0 Real.pi Real.pi_pos.le (v u) : ℝ) = _
      rw [coe_projIcc_of_mem hm]
      exact arcPt_eq_isoCurve hε hp hWσ hK
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hlohi⟩
  have hx : e (cf lo) = isoCurve ε C.pt (s lo) := (hval lo hlo).2
  have hleaf : isoLeaf ε (e (cf lo)) = isoLeaf ε C.pt := by
    rw [hx]; exact isoLeaf_eq_of_mem hε hp (isoCurve_mem_isoLeaf ε C.pt _)
  refine ⟨e, he, by rw [hx]; exact isoCurve_mem_deSitter hε hp _, cf, lo, hi, hlohi,
    hcf.continuousOn, rfl, rfl, fun u hu => ⟨(hval u hu).1, ?_⟩, fun u hu u' hu' huu => ?_⟩
  · rw [hleaf, (hval u hu).2]; exact isoCurve_mem_isoLeaf ε C.pt _
  · rw [(hval u hu).2, (hval u' hu').2]
    exact (dsLe_isoCurve_iff hε hp).2 (hmono u hu u' hu' huu)

/-- `sin u cos u' ≤ sin u' cos u` for `u ≤ u' ≤ u + π`. -/
theorem sin_mul_cos_le_of_le {u u' : ℝ} (h : u ≤ u') (h' : u' ≤ u + Real.pi) :
    Real.sin u * Real.cos u' ≤ Real.sin u' * Real.cos u := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := u' - u) (by linarith) (by linarith)
  rw [Real.sin_sub] at this
  linarith

/-- The common data of the two orientation statements: a chart over `σ` and the lift
`W σ = b n + a p`, with `t*(σ) = π/2 + arctan a`. -/
theorem exists_chart_lift_of_chartFiber (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {σ : L} {d : Link C.pt} (hd : d = dirOf C.pt (isoDir ε (C.pt : 𝕄)) ∨
      d = dirOf C.pt (-isoDir ε (C.pt : 𝕄))) (hσ : σ ∈ C.chartFiber d) :
    ∃ (cL : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (_ : IsConeLift cL W),
      Δ.IsLiftOf cL W ∧ σ ∈ cL.source ∧ dirOf C.pt (W σ) = d := by
  obtain ⟨cL, W, hW, hl, hσc⟩ := Δ.exists_chart_mem σ
  have hmax := Δ.mem_maximalAtlas_of_mem_suspAtlas hW hl
  have hfix : ∀ A : GammaP C.pt, A • d = d := by
    rcases hd with rfl | rfl
    · exact smul_eq_of_mem_isoLinkDirs hε hp (Or.inl rfl)
    · exact smul_eq_of_mem_isoLinkDirs hε hp (Or.inr rfl)
  refine ⟨cL, W, hW, hl, hσc, ?_⟩
  rw [hW.dirOf_eq σ hσc]
  exact (C.mem_chartFiber_iff_of_mem_maximalAtlas hfix hmax hσc).1 hσ

/-- **The future leaf starts at the apex**: over the future point, `t ↦ [σ, t]`, `0 < t < t*(σ)`,
is future directed. -/
theorem isoFutArc_of_chartFiber_future (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {σ : L} (hσ : σ ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))))
    {t t' : Icc (0 : ℝ) Real.pi} (ht : 0 < (t : ℝ)) (htt : (t : ℝ) ≤ t')
    (ht' : (t' : ℝ) < Δ.apexTime ε σ) :
    Δ.suspStructure.IsoFutArc ε (BiSusp.mk σ t) (BiSusp.mk σ t') := by
  obtain ⟨cL, W, hW, hl, hσc, hd⟩ := Δ.exists_chart_lift_of_chartFiber hp hε (Or.inl rfl) hσ
  obtain ⟨b, a, hb, hWσ⟩ := exists_eq_isoDir_add_of_dirOf_eq hε hp (hW.tpMk_ne σ hσc) hd
  have hσL := chartFiber_subset_isoL_future hσ
  have hs := Δ.apexTime_spec hp hε hσL
  have he : suspChart cL W hW ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  have hK : ∀ u ∈ Icc (t : ℝ) t', 0 < u ∧ u < Real.pi ∧ 0 < Real.cos u + a * Real.sin u := by
    intro u hu
    have hu0 : 0 < u := ht.trans_le hu.1
    have huπ : u < Real.pi := (hu.2.trans_lt ht').trans hs.1.2
    have hm : u ∈ Icc (0 : ℝ) Real.pi := ⟨hu0.le, huπ.le⟩
    have hS := (hs.2 ⟨u, hm⟩ hu0 huπ).2 (hu.2.trans_lt ht')
    have hmem : BiSusp.mk σ ⟨u, hm⟩ ∈ (suspChart cL W hW).source :=
      ⟨(σ, ⟨u, hm⟩), ⟨hσc, hu0, huπ⟩, rfl⟩
    rw [mem_apexSeg_iff hp hε he hmem] at hS
    exact ⟨hu0, huπ, (arcPt_mem_isoLeaf_iff_pos hε hp hWσ hb.ne').1 hS⟩
  have h := Δ.isoFutArc_mk_of_mono hp hε hW hl hσc hWσ (v := id) continuous_id htt hK
    (fun u hu u' hu' huu => by
      obtain ⟨-, -, h1⟩ := hK u hu
      obtain ⟨-, -, h2⟩ := hK u' hu'
      simp only [id]
      rw [div_le_div_iff₀ h1 h2]
      have := sin_mul_cos_le_of_le huu (by linarith [hu.1, hu'.2, (hK u' hu').2.1, (hK u hu).1])
      nlinarith)
  simpa only [id, projIcc_val] using h

/-- **The past leaf ends at the apex**: over the past point, `t ↦ [σ, t]`, `0 < t < t*(σ)`, is
past directed. -/
theorem isoFutArc_of_chartFiber_past (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {σ : L} (hσ : σ ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))))
    {t t' : Icc (0 : ℝ) Real.pi} (ht : 0 < (t : ℝ)) (htt : (t : ℝ) ≤ t')
    (ht' : (t' : ℝ) < Δ.apexTime ε σ) :
    Δ.suspStructure.IsoFutArc ε (BiSusp.mk σ t') (BiSusp.mk σ t) := by
  obtain ⟨cL, W, hW, hl, hσc, hd⟩ := Δ.exists_chart_lift_of_chartFiber hp hε (Or.inr rfl) hσ
  obtain ⟨b, a, hb, hWσ⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hε hp (hW.tpMk_ne σ hσc) hd
  have hσL := chartFiber_subset_isoL_past hσ
  have hs := Δ.apexTime_spec hp hε hσL
  have he : suspChart cL W hW ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  have hK : ∀ u ∈ Icc (t : ℝ) t', 0 < u ∧ u < Real.pi ∧ 0 < Real.cos u + a * Real.sin u := by
    intro u hu
    have hu0 : 0 < u := ht.trans_le hu.1
    have huπ : u < Real.pi := (hu.2.trans_lt ht').trans hs.1.2
    have hm : u ∈ Icc (0 : ℝ) Real.pi := ⟨hu0.le, huπ.le⟩
    have hS := (hs.2 ⟨u, hm⟩ hu0 huπ).2 (hu.2.trans_lt ht')
    have hmem : BiSusp.mk σ ⟨u, hm⟩ ∈ (suspChart cL W hW).source :=
      ⟨(σ, ⟨u, hm⟩), ⟨hσc, hu0, huπ⟩, rfl⟩
    rw [mem_apexSeg_iff hp hε he hmem] at hS
    exact ⟨hu0, huπ, (arcPt_mem_isoLeaf_iff_pos hε hp hWσ hb.ne).1 hS⟩
  set v : ℝ → ℝ := fun u => (t : ℝ) + t' - u
  have hvI : ∀ u ∈ Icc (t : ℝ) t', v u ∈ Icc (t : ℝ) t' := fun u hu =>
    ⟨by simp only [v]; linarith [hu.2], by simp only [v]; linarith [hu.1]⟩
  have h := Δ.isoFutArc_mk_of_mono hp hε hW hl hσc hWσ (v := v) (by fun_prop) htt
    (fun u hu => hK (v u) (hvI u hu))
    (fun u hu u' hu' huu => by
      obtain ⟨h1a, h1b, h1⟩ := hK (v u) (hvI u hu)
      obtain ⟨h2a, h2b, h2⟩ := hK (v u') (hvI u' hu')
      rw [div_le_div_iff₀ h1 h2]
      have hvv : v u' ≤ v u := by simp only [v]; linarith
      have := sin_mul_cos_le_of_le hvv (by linarith)
      nlinarith)
  have e1 : v t = t' := by simp only [v]; ring
  have e2 : v t' = t := by simp only [v]; ring
  rw [e1, e2, projIcc_val, projIcc_val] at h
  exact h

end GammaLinkCircle.DevData

end Apex

/-! ### Instances -/

section Instances

/-- **Degree `2`, both signs, both labels, every developing datum**: a positive and a negative
space-like link of degree `2` at `p`; for every `Δ` and both `ε`, the class of the apex is the apex
and two radial segments, two leaves. -/
theorem exists_apexClass_degree_two {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.IsSpacelikePositive ∧ ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 → ∃ σf σp : L, σf ≠ σp ∧
        C.isoL ε = {σf, σp} ∧
        {y | Δ.ApexLeafRel ε C.apexNorth y} = insert C.apexNorth
          (BiSusp.apexRadial σf (Δ.apexTime ε σf) ∪ BiSusp.apexRadial σp (Δ.apexTime ε σp)) ∧
        {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = 2) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.IsSpacelikeNegative ∧ ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 → ∃ σf σp : L, σf ≠ σp ∧
        C.isoL ε = {σf, σp} ∧
        {y | Δ.ApexLeafRel ε C.apexNorth y} = insert C.apexNorth
          (BiSusp.apexRadial σf (Δ.apexTime ε σf) ∪ BiSusp.apexRadial σp (Δ.apexTime ε σp)) ∧
        {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = 2) := by
  obtain ⟨⟨L, tL, C, θ, E, D, g, hpt, -, hC, hfix, -, hpos⟩,
    ⟨L', tL', C', θ', E', D', g', hpt', -, hC', hfix', -, hneg⟩⟩ :=
    exists_spacelike_degree_two_mul hp (k := 1) le_rfl
  rw [Nat.cast_one, mul_one] at hC hC'
  refine ⟨⟨L, tL, C, hpt, hpos, fun Δ ε hε => ?_⟩, ⟨L', tL', C', hpt', hneg, fun Δ ε hε => ?_⟩⟩
  · obtain ⟨σf, σp, -, -, hne, hL, hcl, -, -, -, hn⟩ :=
      Δ.apexClass_of_degree_two hC hfix (hpt ▸ hp) hε
    exact ⟨σf, σp, hne, hL, hcl, hn⟩
  · obtain ⟨σf, σp, -, -, hne, hL, hcl, -, -, -, hn⟩ :=
      Δ.apexClass_of_degree_two hC' hfix' (hpt' ▸ hp) hε
    exact ⟨σf, σp, hne, hL, hcl, hn⟩

/-- **Degree `4`**: four leaves end at the apex, for every developing datum and both labels. -/
theorem exists_apexLeaves_degree_four {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.IsSpacelikePositive ∧ ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = 4 := by
  obtain ⟨⟨L, tL, C, θ, E, D, g, hpt, -, hC, hfix, -, hpos⟩, -⟩ :=
    exists_spacelike_degree_two_mul hp (k := 2) (by norm_num)
  refine ⟨L, tL, C, hpt, hpos, fun Δ ε hε => ?_⟩
  rw [Δ.ncard_apexLeaves (hpt ▸ hp) hε, hC.ncard_isoL (by norm_num) hfix (hpt ▸ hp) hε]

/-- **The instance at `p₀ = [(0, 1, 0)]`**: degree `2` (both signs) and degree `4`. -/
theorem apexLeaf_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikePositive ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = 2) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikePositive ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        {ℓ | ∃ x ∈ Δ.apexSeg ε, ℓ = Δ.suspStructure.isoFolLeaf ε x}.ncard = 4) := by
  obtain ⟨⟨L, tL, C, hpt, hpos, h⟩, -⟩ :=
    exists_apexClass_degree_two SingularHSStructure.isoBasePt_mem
  refine ⟨⟨L, tL, C, hpt, hpos, fun Δ ε hε => ?_⟩,
    exists_apexLeaves_degree_four SingularHSStructure.isoBasePt_mem⟩
  obtain ⟨-, -, -, -, -, hn⟩ := h Δ ε hε
  exact hn

end Instances

end GX
