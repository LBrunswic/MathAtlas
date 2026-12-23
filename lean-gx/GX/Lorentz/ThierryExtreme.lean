import GX.Lorentz.ThierryRealised
import GX.BBS.HSCuspExtreme
import GX.BBS.HSApexDegreeZero

/-!
# BBS `bbsthm:thierry` (2), second alternative, research: the suspension of an extreme BTZ-like circle is a disc with an extreme BTZ-like point removed

Target `T-bbs-thierry-extreme-realised` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N52 § 4). `papers/bbs/legacy/labeled/colI_v1.tex` l.2184–2185 (case (2) of `bbsthm:thierry`) and
l.886–891 (the extreme BTZ-like singularities). Imports strict `GX` modules only
(`GX.Lorentz.ThierryRealised`, `GX.BBS.HSCuspExtreme`, `GX.BBS.HSApexDegreeZero`; DEC-33).

**No label is marked.** `bbsthm:thierry` is the classification; this file proves that the second
alternative of its case (2) occurs, in the case predicates of `GX.BBS.HSThierryCases` read as
ruled by **DEC-293** (`ThierryHoles`; « disk » is `GX.IsOpenDisk`; « a disk with an extreme
BTZ-like singularity removed » is the second alternative of `IsHoleRegion`: `x ∉ U`, `x` extreme
BTZ-like, `insert x U` an open disc).

> (2) *Interaction of black holes or white holes:* There is no past or no future hyperbolic
> region, and every de Sitter region is a either a disk containing a unique BTZ-like
> singularity, or a disk with an extreme BTZ-like singularity removed. (l.2184–2185)

## Main declarations (all proved, 0 `sorry`)

* **The null normalised lift.** At a light-like `p` and a lift `w` with `B(p, w) ≠ 0`:
  `GX.extremeU p w = B(p, w)⁻¹ w − Q(w)/(2B(p, w)²) p`, with `B(p, u) = 1` and `Q(u) = 0`
  (`GX.minkB_extremeU`, `GX.minkQ_extremeU`); the segment through `w` is the segment through
  `extremeU p w`, reparametrised by `suspAngle (B(p, w)) (Q(w)/(2B(p, w)))`
  (`GX.arcPt_eq_extremeU`). This is the light-like analogue of `GX.thierryU`: the crossing angle
  `tan t = −2B(p, w)/Q(w)` of N52 § 4 becomes `π/2` for every direction.
* **The region of a point of a normalised segment** (`GX.region_arcPt_extreme`): for `p` light-like
  and `b`-future (`cond b p (−p)` future causal), `B(p, u) = 1`, `Q(u) = 0`, the point at angle
  `t ∈ [0, π]` is de Sitter iff `0 < t < π/2`, in `ℍ²` of the sign `!b` iff `π/2 < t < π`, never
  in `ℍ²` of the sign `b` (`Q = sin 2t`).
* **The extreme BTZ-like lift.** `GX.GammaLinkCircle.DevData.minkB_vlift_pos_of_extremeBTZ`: for a
  circle of type `.extremeBTZ b` every developing data has `B(p, w(s)) > 0` (the developed image
  `{B(p, ·) > 0}` is read on `L` through the `Γ_p`-invariant set, `IsDevAlong.preimage_eq`, so it
  does not depend on the developing map); `…exists_extreme_reparam` (the reparametrisation
  `G = BiSusp.reparamHomeo`), `…exists_extreme_parts` (`dS²(Σ) = G⁻¹{0 < t < π/2}`,
  `ℍ²_{!b}(Σ) = G⁻¹{π/2 < t < π}`, `ℍ²_b(Σ) = ∅`; the apices `p̄`, `−p̄` are photons:
  `…apices_mem_photonPart`).
* **The apices are photons.** `GX.SingularHSStructure.IsApexLink.mem_photonPart_of_null`: a point
  with a link at `p̄` at a light-like point is in neither `ℍ²±(Σ)` nor `dS²(Σ)` (through
  `GX.SingularHSStructure.mem_singPiece_iff_forall`, HSApexDegreeZero);
  `GX.GammaLinkCircle.extremeBTZ_pt` (an extreme BTZ-like `p` is light-like and `b`-future).
* **Discs and annuli in `BiSusp S`.** `GX.BiSusp.isOpenDisk_ht_lt_pi_div_two` (`{t < π/2}`),
  `GX.BiSusp.isConnected_ht_Ioo` (`{c < t < d}`, `0 ≤ c < d ≤ π`).
* **Assembly** **`GX.GammaLinkCircle.DevData.extreme_thierryHoles`**: for every circle of type
  `.extremeBTZ b` and every developing data, `𝔢(L)` is a singular HS-surface `≃ₜ 𝕊²`, causal,
  positive in both readings, singular at `p̄, −p̄` only, with at most one hyperbolic region of each
  sign (one of the sign `!b`, none of the sign `b`), in case (2) (DEC-293), with exactly one de
  Sitter region `U`: `p̄ ∉ U`, `−p̄ ∉ U`, `insert p̄ U` an open disc, `p̄` extreme BTZ-like, so `U`
  is in the second alternative of `IsHoleRegion`.
* **Instance** `GX.exists_extreme_thierryHoles` (each `b`, at a point of `∂ℍ²_b`, the extreme
  BTZ-like circle of `GX.exists_hasType_extremeBTZ`), and `GX.exists_extreme_thierryHoles_bdPlus`
  (at a point of `∂ℍ²₊`, the instance requirement of the target).

## Hypothesis checklist

| BBS / N52 § 4 | here |
|---|---|
| « singular causal positive HS-surface, homeomorphic to the sphere » (l.2176) | ✓ proved, not assumed (`IsSingularHSSurface`, `≃ₜ Sph2`, `IsCausal`, `IsPositive`, `IsPositiveGlue`, from `GX.GammaLinkCircle.DevData.cuspExtreme_hsSphere`) |
| « at most one past … at most one future hyperbolic component » | ✓ `AtMostOneHypRegion` |
| (2) « no past or no future hyperbolic region » | ✓ with DEC-293's clauses (`ThierryHoles`): none of the sign `b`, one of the sign `!b`, one de Sitter region |
| (2) « a disk with an extreme BTZ-like singularity removed » | ✓ the second alternative of `IsHoleRegion` (`x = p̄ ∉ U`, `IsExtremeBTZLikeAt p̄`, `insert p̄ U` an open disc) |
| N52 § 4 « an annulus about the photon `p̄` » | ✓ `p̄` is a photon (`photonPart`), and is not in `U`; that `U` is homeomorphic to `Circle × ℝ` is not claimed (SCOPE (b)) |
| N52 § 4 « one past hyperbolic region » (`p ∈ ∂ℍ²₊`) | ✓ `hypRegions (!b) = {V}`, `b = true` |
| N52 § 4 « the crossing angle ... normalised » | ✓ `π/2` after `G` (`exists_extreme_parts`) |
| « every `Δ` » | ✓ `extreme_thierryHoles` holds for every developing data |

## SCOPE (disclosed)

* **(a)** `bbsthm:thierry` itself (the classification) is not proved here (`GX.BBS.HSThierryCases`
  SCOPE (a)); this file only realises the second alternative of case (2).
* **(b)** The de Sitter region `U` is shown connected with `insert p̄ U` an open disc, which is
  what `IsHoleRegion` asks; the homeomorphism `U ≃ₜ Circle × ℝ` is not built, and the past
  hyperbolic region is shown connected, not a disc.
* **(c)** Causality is the library's `SingularHSStructure.IsCausal` (no causal closed curve, no
  Misner or degree `≥ 4` line), proved by `cuspExtreme_hsSphere`; no time function on the regular
  part is built here (none is needed for `IsCausal`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports above (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The null normalised lift at a light-like point -/

section Lift

variable (p : HS 2)

/-- **The null normalised lift** at a light-like `p`: `B(p, w)⁻¹ w − Q(w)/(2B(p, w)²) p`, with
`B(p, ·) = 1` and `Q = 0` (`minkB_extremeU`, `minkQ_extremeU`). -/
def extremeU (w : 𝕄) : 𝕄 :=
  (Causal.Flat.minkB (p : 𝕄) w)⁻¹ • w +
    (-Causal.Flat.minkQ w / (2 * Causal.Flat.minkB (p : 𝕄) w ^ 2)) • (p : 𝕄)

variable {p}

theorem minkB_extremeU (hP : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄}
    (hB : Causal.Flat.minkB (p : 𝕄) w ≠ 0) : Causal.Flat.minkB (p : 𝕄) (extremeU p w) = 1 := by
  rw [extremeU, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hP, mul_zero, add_zero,
    inv_mul_cancel₀ hB]

theorem minkQ_extremeU (hP : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄}
    (hB : Causal.Flat.minkB (p : 𝕄) w ≠ 0) : Causal.Flat.minkQ (extremeU p w) = 0 := by
  rw [extremeU, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, hP,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm w]
  field_simp
  ring

/-- **A segment read through the null normalised lift.** -/
theorem arcPt_eq_extremeU {w : 𝕄} (hw : tpMk p w ≠ 0) (hB : 0 < Causal.Flat.minkB (p : 𝕄) w)
    {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    arcPt p w t = arcPt p (extremeU p w) (suspAngle (Causal.Flat.minkB (p : 𝕄) w)
      (Causal.Flat.minkQ w / (2 * Causal.Flat.minkB (p : 𝕄) w)) t) := by
  have h := arcPt_eq_arcPt_suspAngle p hw (inv_pos.2 hB) (rfl : extremeU p w = _) ht
  rw [h]
  congr 2
  · rw [inv_inv]
  · field_simp

/-- **`2 cos t sin t > 0` on `[0, π]`** exactly on `]0, π/2[`. -/
theorem extreme_cos_mul_sin_pos_iff {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    0 < Real.cos t * Real.sin t ↔ 0 < t ∧ t < Real.pi / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ht
  have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  constructor
  · intro h
    have hs : Real.sin t ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl 0 h
    have hc : 0 < Real.cos t := pos_of_mul_pos_left h hs0
    refine ⟨lt_of_le_of_ne h0 fun e => hs (by rw [← e, Real.sin_zero]), ?_⟩
    by_contra hn
    push Not at hn
    exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith)))
  · rintro ⟨h2, h3⟩
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩)
      (Real.sin_pos_of_pos_of_lt_pi h2 (by linarith))

/-- **`2 cos t sin t < 0` on `[0, π]`** exactly on `]π/2, π[`. -/
theorem extreme_cos_mul_sin_neg_iff {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    Real.cos t * Real.sin t < 0 ↔ Real.pi / 2 < t ∧ t < Real.pi := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ht
  have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  constructor
  · intro h
    have hs : Real.sin t ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl 0 h
    have hc : Real.cos t < 0 := by
      by_contra hn; push Not at hn; nlinarith [mul_nonneg hn hs0]
    refine ⟨?_, lt_of_le_of_ne h1 fun e => hs (by rw [e, Real.sin_pi])⟩
    by_contra hn
    push Not at hn
    exact absurd hc (not_lt.2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hn⟩))
  · rintro ⟨h2, h3⟩
    exact mul_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) h3)

/-- **The region of a point of a null normalised segment**: for `p` light-like and `b`-future
(`cond b p (−p)` future causal), `B(p, u) = 1`, `Q(u) = 0`, the point at angle `t ∈ [0, π]` is
de Sitter iff `0 < t < π/2`, in `ℍ²` of the sign `!b` iff `π/2 < t < π`, and never in `ℍ²` of
the sign `b`. -/
theorem region_arcPt_extreme (hP : Causal.Flat.minkQ (p : 𝕄) = 0) {b : Bool}
    (hb : Causal.Flat.IsFutureCausal (cond b (p : 𝕄) (-(p : 𝕄)))) {u : 𝕄}
    (hB : Causal.Flat.minkB (p : 𝕄) u = 1) (hQ : Causal.Flat.minkQ u = 0) {t : ℝ}
    (ht : t ∈ Icc 0 Real.pi) :
    (arcPt p u t ∈ HS.piece 2 .deSitter ↔ 0 < t ∧ t < Real.pi / 2) ∧
      (arcPt p u t ∈ HS.piece 2 (hypPiece (!b)) ↔ Real.pi / 2 < t ∧ t < Real.pi) ∧
      arcPt p u t ∉ HS.piece 2 (hypPiece b) := by
  have hu0 : tpMk p u ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
    rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hP, mul_zero] at hB
    exact zero_ne_one hB
  set v := arcVec p u t with hvdef
  have hv0 : v ≠ 0 := arcVec_ne_zero p hu0 t
  have hcoe : (arcPt p u t : 𝕄) = ‖v‖⁻¹ • v := coe_rayNormalize _ hv0
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  have hQv : Causal.Flat.minkQ v = 2 * (Real.cos t * Real.sin t) := by
    rw [hvdef, arcVec, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hB, hQ, hP]
    ring
  have hBv : Causal.Flat.minkB v (p : 𝕄) = Real.sin t := by
    rw [hvdef, arcVec, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hP, Causal.Flat.minkB_comm, hB]
    ring
  have hQa : Causal.Flat.minkQ (arcPt p u t : 𝕄) = ‖v‖⁻¹ ^ 2 * Causal.Flat.minkQ v := by
    rw [hcoe, Causal.Flat.minkQ_smul]
  have hTL : ∀ ε' : Bool, ThierryTL ε' (arcPt p u t : 𝕄) ↔ ThierryTL ε' v := by
    intro ε'
    refine ⟨fun h => ?_, fun h => hcoe ▸ h.smul hn⟩
    have := h.smul (inv_pos.2 hn)
    rwa [hcoe, smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at this
  have hneg : Causal.Flat.minkQ v < 0 ↔ Real.pi / 2 < t ∧ t < Real.pi := by
    rw [hQv, ← extreme_cos_mul_sin_neg_iff ht]
    constructor <;> intro h <;> linarith
  have hband : Real.pi / 2 < t ∧ t < Real.pi → ThierryTL (!b) v := by
    intro hb'
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hb'.2
    have hq := hneg.2 hb'
    cases b
    · show Causal.Flat.IsFutureTimelike v
      refine Causal.Flat.isFutureTimelike_of_minkB_neg hq hb ?_
      show Causal.Flat.minkB v (-(p : 𝕄)) < 0
      rw [Causal.Flat.minkB_neg_right, hBv]
      linarith
    · show Causal.Flat.IsFutureTimelike (-v)
      refine Causal.Flat.isFutureTimelike_of_minkB_neg (by rwa [Causal.Flat.minkQ_neg]) hb ?_
      show Causal.Flat.minkB (-v) (p : 𝕄) < 0
      rw [Causal.Flat.minkB_neg_left, hBv]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · show 0 < Causal.Flat.minkQ (arcPt p u t : 𝕄) ↔ _
    rw [hQa, ← extreme_cos_mul_sin_pos_iff ht, hQv]
    have h2 : 0 < ‖v‖⁻¹ ^ 2 := by positivity
    constructor
    · intro h
      have h3 : 0 < 2 * (Real.cos t * Real.sin t) := pos_of_mul_pos_right h h2.le
      linarith
    · intro h; positivity
  · rw [mem_piece_hypPiece_iff_thierryTL, hTL]
    exact ⟨fun h => hneg.1 h.minkQ_neg, hband⟩
  · rw [mem_piece_hypPiece_iff_thierryTL, hTL]
    intro h
    have h' := hband (hneg.1 h.minkQ_neg)
    cases b
    · exact absurd h.1 (by have := h'.1; simp only [Bool.not_false, cond_true] at this; simp only [cond_false, Prod.fst_neg]; linarith)
    · exact absurd h.1 (by have := h'.1; simp only [Bool.not_true, cond_false, Prod.fst_neg] at this; simp only [cond_true]; linarith)

end Lift

/-! ## 2. Discs and annuli of `BiSusp S` cut out by the height -/

namespace BiSusp

variable {S : Type*} [TopologicalSpace S]

/-- **The hemisphere `{t < π/2}` about `p̄` is an open disc.** -/
theorem isOpenDisk_ht_lt_pi_div_two (φ : S ≃ₜ Circle) :
    IsOpenDisk {y : BiSusp S | ht y < Real.pi / 2} := by
  have e : {y : BiSusp S | ht y < Real.pi / 2} =
      BiSusp.homeomorphSph2 φ ⁻¹' {x : Sph2 | (0 : ℝ) < (x : Euc3).fst} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage]
    show _ ↔ (0 : ℝ) < (BiSusp.toSph2 φ y : Euc3).fst
    rw [fst_toSph2, ← Real.cos_pi_div_two]
    have hπ := Real.pi_pos
    exact (StrictAntiOn.lt_iff_gt Real.strictAntiOn_cos (a := Real.pi / 2) (b := ht y)
      ⟨by linarith, by linarith⟩ (ht_mem y)).symm
  rw [e]
  exact (isOpenDisk_sph2Cap le_rfl zero_lt_one).preimage_homeomorph _

/-- **A band `{c < t < d}` is connected** (for a connected `S`, `0 ≤ c < d ≤ π`). -/
theorem isConnected_ht_Ioo [ConnectedSpace S] {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    (hd : d ≤ Real.pi) : IsConnected {y : BiSusp S | c < ht y ∧ ht y < d} := by
  set f : S × ℝ → BiSusp S := fun q => mk q.1 (projIcc 0 Real.pi Real.pi_pos.le q.2)
  have hf : Continuous f :=
    continuous_mk'.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hI : IsConnected (univ ×ˢ Ioo c d : Set (S × ℝ)) :=
    isConnected_univ.prod (isConnected_Ioo hcd)
  convert hI.image f hf.continuousOn using 1
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨σ, t, rfl⟩ := mk_surjective y
    refine ⟨(σ, t), ⟨trivial, h1, h2⟩, ?_⟩
    show mk σ (projIcc 0 Real.pi Real.pi_pos.le t) = mk σ t
    rw [projIcc_val]
  · rintro ⟨⟨σ, t⟩, ⟨-, h1, h2⟩, rfl⟩
    have htm : t ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have e : ht (f (σ, t)) = t := by
      show ((projIcc 0 Real.pi Real.pi_pos.le t : Icc 0 Real.pi) : ℝ) = t
      rw [projIcc_of_mem _ htm]
    show c < ht (f (σ, t)) ∧ ht (f (σ, t)) < d
    rw [e]
    exact ⟨h1, h2⟩

end BiSusp

/-! ## 3. The extreme BTZ-like `𝔢(L)`: its parts -/

namespace SingularHSStructure

/-- **A point with a link at `p̄` at a light-like point is a photon**: it is in neither `ℍ²±(Σ)`
nor `dS²(Σ)` (every link at `p̄` is in one piece, `IsApexLink.region_eq_all`). -/
theorem IsApexLink.mem_photonPart_of_null {M : Type*} [TopologicalSpace M]
    {A : SingularHSStructure M} {x : M} {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'}
    (hC' : A.IsApexLink x C') (hQ : Causal.Flat.minkQ (C'.pt : 𝕄) = 0) : x ∈ A.photonPart := by
  have hs : x ∈ A.sing := hC'.mem_sing
  have hreg : ∀ P, x ∉ A.regPiece P := fun P h => A.regPiece_subset_compl_sing P h hs
  have hsg : ∀ P, x ∈ A.singPiece P → C'.pt ∈ HS.piece 2 P := fun P h =>
    (mem_singPiece_iff_forall.1 h).2 L' inferInstance C' hC'
  have hhyp : ∀ b' : Bool, x ∉ A.hypPart b' := by
    rintro b' (h | h)
    · exact hreg _ h
    · have := (mem_piece_hypPiece_iff_thierryTL.1 (hsg _ h)).minkQ_neg
      rw [hQ] at this
      exact lt_irrefl 0 this
  rintro ((h | h) | h)
  · exact hhyp true h
  · exact hhyp false h
  · rcases h with h | h
    · exact hreg .deSitter h
    · have : 0 < Causal.Flat.minkQ (C'.pt : 𝕄) := hsg _ h
      rw [hQ] at this
      exact lt_irrefl 0 this

end SingularHSStructure

namespace GammaLinkCircle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- An extreme BTZ-like circle at `p`: `p` light-like and `b`-future. -/
theorem extremeBTZ_pt {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧
      Causal.Flat.IsFutureCausal (cond b (C.pt : 𝕄) (-(C.pt : 𝕄))) := by
  cases b
  · obtain ⟨θ, hθ, E, D, f, h, hr, -⟩ := hC
    have hp : C.pt ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hr
    refine ⟨hp.1, ?_, ?_⟩
    · show 0 ≤ (-(C.pt : 𝕄)).1
      simp only [Prod.fst_neg]; linarith [hp.2]
    · show Causal.Flat.minkQ (-(C.pt : 𝕄)) ≤ 0
      rw [Causal.Flat.minkQ_neg, hp.1]
  · obtain ⟨θ, hθ, E, D, f, h, hr, -⟩ := hC
    have hp : C.pt ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hr
    exact ⟨hp.1, hp.2.le, hp.1.le⟩

namespace DevData

/-- **The lifted developing map of an extreme BTZ-like circle pairs positively with `p`**, for
every developing data: `B(p, w(s)) > 0`. -/
theorem minkB_vlift_pos_of_extremeBTZ (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b))
    (s : ℝ) : 0 < Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s) := by
  have hQ := (extremeBTZ_pt hC).1
  set S : Set (Link C.pt) := {σ | 0 < nullPairing C.pt σ}
  have hS : ∀ (A : GammaP C.pt) σ, A • σ ∈ S ↔ σ ∈ S := fun A σ => by
    show 0 < nullPairing C.pt (A • σ : Link C.pt) ↔ 0 < nullPairing C.pt σ
    rw [nullPairing_smul]
    have hn : 0 < ‖GammaP.tangent A σ‖⁻¹ := inv_pos.2 (norm_pos_iff.2
      ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _)))
    exact ⟨fun h => pos_of_mul_pos_right h hn.le, fun h => mul_pos hn h⟩
  obtain ⟨θ, hθ, E, D, f, h, hpt⟩ := hC
  have himg : linkCover C.pt θ '' range D = S := by
    cases b
    · obtain ⟨hr, -, -, hi⟩ := hpt
      have hp' : C.pt ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hr
      rw [hi, iPlus_of_bdMinus hp', lightDomain_deSitter_eq hQ, nullNonneg_sdiff]
    · obtain ⟨hr, -, -, hi⟩ := hpt
      have hp' : C.pt ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hr
      rw [hi, iMinus_of_bdPlus hp', lightDomain_deSitter_eq hQ, nullNonneg_sdiff]
  have hall : ∀ x : L, x ∈ {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ S} := by
    intro x
    obtain ⟨s', rfl⟩ := h.1.surjective x
    have h1 : s' ∈ (linkCover C.pt θ ∘ D) ⁻¹' S := by
      show linkCover C.pt θ (D s') ∈ S
      rw [← himg]; exact mem_image_of_mem _ (mem_range_self s')
    rw [h.2.2.2.1.preimage_eq hS] at h1
    exact h1
  have h2 : s ∈ Δ.d ⁻¹' S := by
    rw [Δ.dev.preimage_eq hS]; exact hall _
  have h3 : 0 < nullPairing C.pt (Δ.d s) := h2
  rw [← Δ.dirOf_vlift s, nullPairing_dirOf C.pt hQ (Δ.tpMk_vlift_ne s)] at h3
  exact pos_of_mul_pos_right h3 (inv_pos.2 (norm_pos_iff.2 (Δ.tpMk_vlift_ne s))).le

/-- **The segments of an extreme BTZ-like `𝔢(L)`, reparametrised**: a homeomorphism `G` of
`𝔢(L)` fixing the heights `0` and `π` such that every cone chart reads a regular point `q` in the
region of the point at angle `ht (G q)` on a segment through a null normalised lift `u`
(`B(p, u) = 1`, `Q(u) = 0`). -/
theorem exists_extreme_reparam (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    ∃ G : BiSusp L ≃ₜ BiSusp L, (∀ y, BiSusp.ht (G y) = 0 ↔ BiSusp.ht y = 0) ∧
      (∀ y, BiSusp.ht (G y) = Real.pi ↔ BiSusp.ht y = Real.pi) ∧
      ∀ q ∉ BiSusp.poles L, ∀ e ∈ Δ.suspAtlas, q ∈ e.source → ∃ u : 𝕄,
        Causal.Flat.minkB (C.pt : 𝕄) u = 1 ∧ Causal.Flat.minkQ u = 0 ∧
        HS.region (e q) = HS.region (arcPt C.pt u (BiSusp.ht (G q))) := by
  have hQ := (extremeBTZ_pt hC).1
  have hB := Δ.minkB_vlift_pos_of_extremeBTZ hC
  have hfa : Continuous fun s => Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s) := by
    have := Δ.continuous_vlift
    unfold Causal.Flat.minkB
    fun_prop
  have hfb : Continuous fun s => Causal.Flat.minkQ (Δ.vlift s) /
      (2 * Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s)) :=
    (Causal.Flat.continuous_minkQ.comp Δ.continuous_vlift).div (continuous_const.mul hfa)
      fun s => by have := hB s; positivity
  obtain ⟨aL, haL, haE⟩ := Δ.periodic.exists_descend hfa fun s => by
    simp only [Δ.vlift_add_one, minkB_gammaP C.pt]
  obtain ⟨bL, hbL, hbE⟩ := Δ.periodic.exists_descend hfb fun s => by
    simp only [Δ.vlift_add_one, minkB_gammaP C.pt,
      Causal.Flat.lorentz.minkQ_apply (Δ.hol : Causal.Flat.lorentz 2).2]
  have ha0 : ∀ σ, 0 < aL σ := fun σ => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [haE]
    exact hB s
  have hG : ∀ σ t, BiSusp.ht (BiSusp.reparamHomeo haL hbL ha0 (BiSusp.mk σ t)) =
      suspAngle (aL σ) (bL σ) t := fun σ t => by
    rw [BiSusp.reparamHomeo_apply, BiSusp.reparam_mk, BiSusp.ht_mk]
  refine ⟨BiSusp.reparamHomeo haL hbL ha0, fun y => ?_, fun y => ?_, fun q hq e he hqe => ?_⟩
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    rw [hG, BiSusp.ht_mk]
    exact suspAngle_eq_zero_iff (ha0 σ) _ t.2
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    rw [hG, BiSusp.ht_mk]
    exact suspAngle_eq_pi_iff (ha0 σ) _ t.2
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective q
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    have h0 := BiSusp.notMem_poles_iff.1 hq
    rw [BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s)
      continuous_const (τ := fun _ => t) h0.1 h0.2 hqe
    refine ⟨extremeU C.pt (Δ.vlift s), minkB_extremeU hQ (hB s).ne',
      minkQ_extremeU hQ (hB s).ne', ?_⟩
    rw [hg.self_of_nhds, HS.region_smul, hG, haE, hbE,
      arcPt_eq_extremeU (Δ.tpMk_vlift_ne s) (hB s) t.2]


/-- **The apices of an extreme BTZ-like `𝔢(L)` are photons**: neither `p̄` nor `−p̄` is in
`dS²(Σ)` or in `ℍ²±(Σ)` (every link at either is at a light-like point). -/
theorem apices_mem_photonPart (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    BiSusp.north L ∈ Δ.suspStructure.photonPart ∧ BiSusp.south L ∈ Δ.suspStructure.photonPart := by
  haveI := C.nonempty
  have hQ := (extremeBTZ_pt hC).1
  refine ⟨Δ.isApexLink_north.mem_photonPart_of_null hQ, Δ.isApexLink_south.mem_photonPart_of_null ?_⟩
  rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg, hQ]

/-- **The parts of an extreme BTZ-like `𝔢(L)`**, through the reparametrisation `G`: `dS²(Σ)` is
the punctured cone `{0 < t′ < π/2}` about `p̄`, `ℍ²(Σ)` of the sign `!b` is `{π/2 < t′ < π}`, and
there is no point of `ℍ²(Σ)` of the sign `b`. -/
theorem exists_extreme_parts (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    ∃ G : BiSusp L ≃ₜ BiSusp L, G (BiSusp.north L) = BiSusp.north L ∧
      G (BiSusp.south L) = BiSusp.south L ∧
      Δ.suspStructure.dsPart = G ⁻¹' {y | 0 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi / 2} ∧
      Δ.suspStructure.hypPart (!b) =
        G ⁻¹' {y | Real.pi / 2 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi} ∧
      Δ.suspStructure.hypPart b = ∅ := by
  haveI := C.nonempty
  obtain ⟨hQ, hb⟩ := extremeBTZ_pt hC
  have hπ := Real.pi_pos
  obtain ⟨G, h0, hπG, hreg⟩ := Δ.exists_extreme_reparam hC
  have hGN : G (BiSusp.north L) = BiSusp.north L := BiSusp.eq_north_of_ht ((h0 _).2 rfl)
  have hGS : G (BiSusp.south L) = BiSusp.south L := BiSusp.eq_south_of_ht ((hπG _).2 rfl)
  set A := Δ.suspStructure
  obtain ⟨hNph, hSph⟩ := Δ.apices_mem_photonPart hC
  have hNds : BiSusp.north L ∉ A.dsPart := fun h => hNph (Or.inr h)
  have hSds : BiSusp.south L ∉ A.dsPart := fun h => hSph (Or.inr h)
  have hNh : ∀ b' : Bool, BiSusp.north L ∉ A.hypPart b' := fun b' h => hNph (by
    cases b'
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h))
  have hSh : ∀ b' : Bool, BiSusp.south L ∉ A.hypPart b' := fun b' h => hSph (by
    cases b'
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h))
  have key : ∀ y ∉ BiSusp.poles L, ∃ u : 𝕄, Causal.Flat.minkB (C.pt : 𝕄) u = 1 ∧
      Causal.Flat.minkQ u = 0 ∧
      ∀ P : HSPiece, y ∈ A.regPiece P ↔ arcPt C.pt u (BiSusp.ht (G y)) ∈ HS.piece 2 P := by
    intro y hy
    obtain ⟨e, he, hye⟩ := A.exists_chart (x := y) hy
    obtain ⟨u, hB, hQu, hr⟩ := hreg y hy e he hye
    refine ⟨u, hB, hQu, fun P => ?_⟩
    rw [SingularHSStructure.mem_regPiece_iff_region he hye, hr, HS.mem_piece_iff_region]
  have hregpart : ∀ y ∉ BiSusp.poles L, ∀ P : HSPiece,
      y ∈ A.regPiece P ∪ A.singPiece P ↔ y ∈ A.regPiece P := fun y hy P =>
    ⟨fun h => h.resolve_right fun h' => hy (A.singPiece_subset_sing P h'), Or.inl⟩
  refine ⟨G, hGN, hGS, ?_, ?_, ?_⟩
  · ext y
    by_cases hy : y ∈ BiSusp.poles L
    · rw [BiSusp.poles_eq] at hy
      rcases hy with rfl | rfl
      · refine iff_of_false hNds ?_
        rw [mem_preimage, hGN]
        rintro ⟨h1, -⟩
        exact lt_irrefl _ h1
      · refine iff_of_false hSds ?_
        rw [mem_preimage, hGS]
        rintro ⟨-, h2⟩
        exact absurd h2 (by show ¬ Real.pi < Real.pi / 2; linarith)
    · obtain ⟨u, hB, hQu, hk⟩ := key y hy
      show y ∈ A.regPiece .deSitter ∪ A.singPiece .deSitter ↔ _
      rw [hregpart y hy, hk, (region_arcPt_extreme hQ hb hB hQu (BiSusp.ht_mem _)).1]
      rfl
  · ext y
    by_cases hy : y ∈ BiSusp.poles L
    · rw [BiSusp.poles_eq] at hy
      rcases hy with rfl | rfl
      · refine iff_of_false (hNh _) ?_
        rw [mem_preimage, hGN]
        rintro ⟨h1, -⟩
        exact absurd h1 (by show ¬ Real.pi / 2 < 0; linarith)
      · refine iff_of_false (hSh _) ?_
        rw [mem_preimage, hGS]
        rintro ⟨-, h2⟩
        exact lt_irrefl _ h2
    · obtain ⟨u, hB, hQu, hk⟩ := key y hy
      show y ∈ A.regPiece (hypPiece (!b)) ∪ A.singPiece (hypPiece (!b)) ↔ _
      rw [hregpart y hy, hk, (region_arcPt_extreme hQ hb hB hQu (BiSusp.ht_mem _)).2.1]
      rfl
  · refine eq_empty_iff_forall_notMem.2 fun y hyb => ?_
    by_cases hy : y ∈ BiSusp.poles L
    · rw [BiSusp.poles_eq] at hy
      rcases hy with rfl | rfl
      · exact hNh _ hyb
      · exact hSh _ hyb
    · obtain ⟨u, hB, hQu, hk⟩ := key y hy
      have h1 : y ∈ A.regPiece (hypPiece b) := (hregpart y hy _).1 hyb
      rw [hk] at h1
      exact (region_arcPt_extreme hQ hb hB hQu (BiSusp.ht_mem _)).2.2 h1

/-! ## 4. The extreme BTZ-like HS-sphere is in case (2), second alternative -/

/-- **The extreme BTZ-like HS-sphere is in case (2) of `bbsthm:thierry`, second alternative**
(l.2184–2185, DEC-293), for every circle `L` of type `.extremeBTZ b` and every developing data:
`𝔢(L)` is a causal positive singular HS-surface homeomorphic to `𝕊²`, singular at `p̄, −p̄`, with
at most one hyperbolic region of each sign: one of the sign `!b` and none of the sign `b`; its one
de Sitter region `U` misses `p̄` and `−p̄`, `insert p̄ U` is an open disc and `p̄` is extreme
BTZ-like: a disc with an extreme BTZ-like singularity removed. -/
theorem extreme_thierryHoles (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      Δ.suspStructure.sing = {BiSusp.north L, BiSusp.south L} ∧
      Δ.suspStructure.AtMostOneHypRegion ∧ Δ.suspStructure.ThierryHoles ∧
      Δ.suspStructure.hypRegions b = ∅ ∧ (∃ V, Δ.suspStructure.hypRegions (!b) = {V}) ∧
      ∃ U : Set (BiSusp L), Δ.suspStructure.dsRegions = {U} ∧ BiSusp.north L ∉ U ∧
        BiSusp.south L ∉ U ∧ IsOpenDisk (insert (BiSusp.north L) U) ∧
        Δ.suspStructure.IsExtremeBTZLikeAt (BiSusp.north L) ∧
        Δ.suspStructure.IsHoleRegion U ∧
        BiSusp.north L ∈ Δ.suspStructure.photonPart ∧
        BiSusp.south L ∈ Δ.suspStructure.photonPart := by
  haveI := C.nonempty
  have hπ := Real.pi_pos
  obtain ⟨h1, h2, h3, h4, h4', h5, hN, -, -, -⟩ := Δ.cuspExtreme_hsSphere ⟨b, Or.inr rfl⟩ hC
  obtain ⟨G, hGN, hGS, hds, hhyp, hhypb⟩ := Δ.exists_extreme_parts hC
  obtain ⟨hNph, hSph⟩ := Δ.apices_mem_photonPart hC
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φ.symm.surjective.connectedSpace φ.symm.continuous
  set A := Δ.suspStructure
  set U := G ⁻¹' {y : BiSusp L | 0 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi / 2} with hUdef
  set V := G ⁻¹' {y : BiSusp L | Real.pi / 2 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi}
  have hUc : IsConnected U := by
    have := (BiSusp.isConnected_ht_Ioo (S := L) le_rfl (by linarith : (0 : ℝ) < Real.pi / 2)
      (by linarith)).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hVc : IsConnected V := by
    have := (BiSusp.isConnected_ht_Ioo (S := L) (by linarith : (0 : ℝ) ≤ Real.pi / 2)
      (by linarith : Real.pi / 2 < Real.pi) le_rfl).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hdsR : A.dsRegions = {U} := by
    show {W | ∃ x ∈ A.dsPart, W = connectedComponentIn A.dsPart x} = _
    rw [hds]
    exact thierry_components_eq_singleton hUc
  have hhR : A.hypRegions (!b) = {V} := by
    show {W | ∃ x ∈ A.hypPart (!b), W = connectedComponentIn (A.hypPart (!b)) x} = _
    rw [hhyp]
    exact thierry_components_eq_singleton hVc
  have hhRb : A.hypRegions b = ∅ := by
    show {W | ∃ x ∈ A.hypPart b, W = connectedComponentIn (A.hypPart b) x} = _
    rw [hhypb]
    exact thierry_components_empty
  have hNU : BiSusp.north L ∉ U := by
    rintro ⟨h, -⟩
    rw [hGN] at h
    exact lt_irrefl _ h
  have hSU : BiSusp.south L ∉ U := by
    rintro ⟨-, h⟩
    rw [hGS] at h
    exact absurd h (by show ¬ Real.pi < Real.pi / 2; linarith)
  have hins : insert (BiSusp.north L) U = G ⁻¹' {y : BiSusp L | BiSusp.ht y < Real.pi / 2} := by
    ext y
    simp only [mem_insert_iff, mem_preimage, mem_setOf_eq, hUdef]
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · rw [hGN]; show (0 : ℝ) < Real.pi / 2; linarith
      · exact h
    · intro h
      by_cases hy : y = BiSusp.north L
      · exact Or.inl hy
      · refine Or.inr ⟨lt_of_le_of_ne (BiSusp.ht_mem _).1 fun e => hy ?_, h⟩
        have := BiSusp.eq_north_of_ht e.symm
        rw [← hGN] at this
        exact G.injective this
  have hdisk : IsOpenDisk (insert (BiSusp.north L) U) := by
    rw [hins]
    exact (BiSusp.isOpenDisk_ht_lt_pi_div_two φ).preimage_homeomorph G
  have hext : A.IsExtremeBTZLikeAt (BiSusp.north L) := ⟨L, inferInstance, C, hN, b, hC⟩
  have hhole : A.IsHoleRegion U := Or.inr ⟨BiSusp.north L, hNU, hext, hdisk⟩
  refine ⟨h1, h2, h3, h4, h4', h5, fun b' => ?_, ⟨?_, ?_, ?_⟩, hhRb, ⟨V, hhR⟩,
    U, hdsR, hNU, hSU, hdisk, hext, hhole, hNph, hSph⟩
  · by_cases hb' : b' = b
    · subst hb'; rw [hhRb]; exact subsingleton_empty
    · have : b' = !b := by cases b <;> cases b' <;> simp_all
      subst this; rw [hhR]; exact subsingleton_singleton
  · cases b
    · exact Or.inr ⟨hhRb, V, by rw [show A.hypRegions true = {V} from hhR]; rfl⟩
    · exact Or.inl ⟨hhRb, V, by rw [show A.hypRegions false = {V} from hhR]; rfl⟩
  · rw [hdsR]; exact singleton_nonempty _
  · rw [hdsR]
    rintro U' rfl
    exact hhole

end DevData
end GammaLinkCircle

/-! ## 5. The instance -/

/-- **Instance**: for each `b`, at a point `p` of `∂ℍ²_b`, an extreme BTZ-like circle of type
`.extremeBTZ b` (`exists_hasType_extremeBTZ`) and developing data whose suspension is a causal
positive singular HS-sphere in case (2), its de Sitter region a disc with the extreme BTZ-like
`p̄` removed. -/
theorem exists_extreme_thierryHoles (b : Bool) :
    ∃ p : HS 2, HS.region p = bdPiece b ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        C.pt = p ∧ C.HasType (.extremeBTZ b) ∧
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧
        Δ.suspStructure.IsPositiveGlue ∧ Δ.suspStructure.AtMostOneHypRegion ∧
        Δ.suspStructure.ThierryHoles ∧
        ∃ U : Set (BiSusp L), Δ.suspStructure.dsRegions = {U} ∧
          @BiSusp.north L C.nonempty ∉ U ∧
          IsOpenDisk (insert (@BiSusp.north L C.nonempty) U) ∧
          Δ.suspStructure.IsExtremeBTZLikeAt (@BiSusp.north L C.nonempty) := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) (bdPiece b)
  have hr := HS.region_eq_of_mem hp
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_extremeBTZ hr
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h1, h2, h3, h4, h4', -, h7, h8, -, -, U, hU, hNU, -, hD, hE, -⟩ :=
    Δ.extreme_thierryHoles hC
  exact ⟨p, hr, L, inferInstance, C, Δ, hCp, hC, h1, h2, h3, h4, h4', h7, h8, U, hU, hNU, hD, hE⟩

/-- **The instance requirement of the target**: at a point of `∂ℍ²₊`, the extreme BTZ-like future
circle; its suspension is in case (2), second alternative, with one past hyperbolic region and
no future one. -/
theorem exists_extreme_thierryHoles_bdPlus :
    ∃ p : HS 2, HS.region p = .bdPlus ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        C.pt = p ∧ C.HasType (.extremeBTZ true) ∧
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧
        Δ.suspStructure.IsPositiveGlue ∧ Δ.suspStructure.ThierryHoles ∧
        Δ.suspStructure.hypRegions true = ∅ ∧ (∃ V, Δ.suspStructure.hypRegions false = {V}) ∧
        ∃ U : Set (BiSusp L), Δ.suspStructure.dsRegions = {U} ∧
          @BiSusp.north L C.nonempty ∉ U ∧
          IsOpenDisk (insert (@BiSusp.north L C.nonempty) U) ∧
          Δ.suspStructure.IsExtremeBTZLikeAt (@BiSusp.north L C.nonempty) := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) HSPiece.bdPlus
  have hr := HS.region_eq_of_mem hp
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_extremeBTZ (b := true) hr
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h1, h2, h3, h4, h4', -, -, h8, h9, h10, U, hU, hNU, -, hD, hE, -⟩ :=
    Δ.extreme_thierryHoles hC
  exact ⟨p, hr, L, inferInstance, C, Δ, hCp, hC, h1, h2, h3, h4, h4', h8, h9, h10, U, hU, hNU,
    hD, hE⟩

end GX
