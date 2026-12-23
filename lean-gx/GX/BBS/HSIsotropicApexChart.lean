import GX.BBS.HSIsotropicApexLeaf
import GX.BBS.HSLabelPair
import GX.BBS.HSBTZGauge
import GX.Lorentz.DSTriangleApex

/-!
# The foliation chart at a degree-`2` space-like apex of `𝔢(L)`: the label pair read over a period, twisted by the holonomy at the seam

Research target `T-bbs-ds-isotropic-apex-chart` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N53 § 6), item (iii) of `T-bbs-ds-isotropic-spacelike`, BBS § 5.2,
`papers/bbs/legacy/labeled/colI_v1.tex` l.2027–2028. No ledger label of its own: pseudo-label
`BBS:l2027:isotropic-apex-chart`, **not marked** (the master records research results). 0 `sorry`.

> Future oriented isotropic directions defines two oriented line fields on the regular part of
> $T$, defining two oriented foliations. Since we assume that $\Sigma$ is causal, space-like
> singularities have degree $2$, and these foliations extend continuously on sigularities (but
> not differentially) as regular oriented foliations. (l.2025–2028)

## Main declarations

Throughout `C : GammaLinkCircle L`, `p = C.pt ∈ dS²`, `C.linkType.degree = 2`, `Δ : C.DevData`
(holonomy `ρ`, lift `w`), `ε² = 1`, `Φ = Δ.apexLabelPair ε hε s₀ s₁ δ`.

* **The labels over a period.** `GX.isoLabelExt` (`ι_η` on all of `HS²`);
  `GX.GammaLinkCircle.DevData.periodLabel Δ η hη s₀ δ`: `[E s, t] ↦ ι_η [cos t p + sin t w(s₀ + {s − s₀})]`
  (`t ≤ δ`), continuous on all of `𝔢(L)` when `s₀` is a seam (`…IsSeam`: `d s₀` is
  `(−η)`-isotropic) and `δ` a good radius (`…IsApexRadius`, `…exists_isApexRadius`):
  `…continuous_periodLabel`; `p̄ ↦ ι_η p` (`…periodLabel_apexNorth`); in every chart,
  `A · ι_η ∘ e` with `A ∈ Γ_p`, one of two `A` near a point (`…eventually_periodLabel`).
* **The pair** `…apexLabelPair` (`ε`-label from the seam `s₀`, `(−ε)`-label from the seam `s₁`) and
  the chart data `…ApexChartData` (`s₁` the first `ε`-isotropic point after the `(−ε)`-isotropic
  `s₀`, a common radius, the side property); they exist in degree `2` (`…exists_apexChartData`).
  The twisted form of record: `(ι_ε y, ρ · ι_{−ε} y)` over the quadrant `[s₀, s₁)` following the
  seam, `(ι_ε y, ι_{−ε} y)` over `[s₁, s₀ + 1)`, `y = [cos t p + sin t w(s)]`
  (`…apexLabelPair_mk_of_lt`, `…apexLabelPair_mk_of_le`).
* **The chart.** `…ApexChartData.injOn` (injective on `{ht ≤ δ}`, degree `2`),
  `…ApexChartData.eventually_mem_image` (the image of the tube is a neighbourhood of `Φ p̄`),
  **`…ApexChartData.exists_isOpenEmbedding`**: on an open neighbourhood `U` of `p̄`, `Φ` is a
  homeomorphism onto an open subset of `∂ℍ²₊ × ∂ℍ²₊`. Assembled: **`…DevData.apexChart`**.
* **Leaves to fibres.** `…IsApexRadius.periodLabel_eq_of_isoArcBelow`, `…periodLabel_eq_of_transGen`
  (`ε`-arcs below `δ`, `…IsoArcBelow`, keep the second factor); `…periodLabel_of_mem_apexSeg` (the
  class `{p̄} ∪ apexSeg ε` of T-bbs-ds-isotropic-apex-leaf goes to the fibre of `ι_{−ε} p`).
* **Time orientation** (DEC-280 (b)). `GX.exists_strictMono_bdAngle_smul` (`SO₀(1,2)` acts on
  `∂ℍ²₊` by increasing maps in the angle chart `GX.bdAngle`), `GX.exists_bdAngle_isoCurve` (along
  the future `ε`-leaf, `ι_ε` turns in the direction `ε`), `…IsApexRadius.eventually_periodLabel_isoCurve`.
* **The heart: sides.** `GX.eventually_minkB_isoDir_side`: near `p`, `B(isoDir ε y, p) = −c B(y, n₊)`,
  `c > 0`; with `GX.eq_frame_decomp` (the null frame `(p, n₊, n₋)`), it gives
  `…ApexChartData.sign_pattern` and `…ApexChartData.sign_ne` (the twisted quadrant and the rest of
  the period never share a side pattern).
* **Degree `2`.** `…exists_lift_of_degree_two`, `…injOn_d_of_degree_two`,
  `…exists_mem_Ico_d_eq` (a period starting at a `Γ_p`-fixed direction develops bijectively).
* **Instances.** `GX.exists_apexChart_degree_two` (a positive and a negative space-like `L` of degree
  `2` at every `p ∈ dS²`, `exists_spacelike_degree_two_mul` at `k = 1`; every `Δ`, both `ε`),
  `GX.apexChart_instance` (at `isoBasePt`), `…exists_isoArcBelow_ne` (non-trivial arcs below `δ`).

## Hypothesis checklist

| roadmap block / N53 § 6 | here |
|---|---|
| `p ∈ dS²`, `L` of degree `2`, `p̄` the apex of `𝔢(L)` | ✓ `C.pt ∈ dS²`, `C.linkType.degree = 2`, every `Δ` |
| period `[s₀, s₀ + 1)` from the `(−ε)`-isotropic point of `L` | ✓ `s₀` any `(−ε)`-isotropic parameter (`IsSeam ε s₀`) |
| « the `ε`-label replaced by `g⁻¹ • ι_ε` on the quadrant following the seam » | ⚠ corrected: it is the `(−ε)`-label that jumps at this seam, by `ρ`; the pair of record twists `ι_{−ε}` by `ρ` on `[s₀, s₁)` (SCOPE (a)) |
| homeomorphism of a neighbourhood of `p̄` onto an open subset of `∂ℍ²₊ × ∂ℍ²₊` | ✓ `exists_isOpenEmbedding` |
| `ε`-leaves and the class of `p̄` to fibres | ✓ `· × {v}`, below `δ` (SCOPE (b)) |
| time orientation (DEC-280 (b)) | ⚠ pointwise only: near each point one of two increasing branches; not a neighbourhood, not across the seam (SCOPE (c)) |
| « not differentially » (l.2028) | ✗ not formalized (SCOPE (d)) |

## SCOPE (disclosed)

* **(a) The twist of record.** On the `(−ε)`-isotropic seam the `ε`-label is constant (`ι_ε p`,
  `ρ`-fixed) and the `(−ε)`-label jumps by `ρ`. So the label read across that seam that needs the
  twist is `ι_{−ε}`, by `ρ` on the quadrant `[s₀, s₁)` following it (equivalently `ρ⁻¹` on the
  quadrant before it), up to the first `ε`-isotropic point `s₁`, where `ι_{−ε} = ι_{−ε} p` is
  `ρ`-fixed. The block's « ε-label replaced by `g⁻¹ • ι_ε` » swaps `ε` and `−ε` (and `g`, `g⁻¹`), in
  the planner's note, not in a statement of the paper. Each label is read over the period starting
  at its own seam, which is the same map.
* **(b) Below `δ`.** The leaves are the arcs below the radius `δ` of the chart (`IsoArcBelow`): a leaf
  of `𝔢(L)` may leave the tube and come back; inside the chart it is the plaque structure.
* **(c) Orientation at a seam.** Along a future `ε`-leaf the first factor is `bdAngle ∘ F ∘ G`, `F`
  increasing, `εG` increasing, for one of two `F` (the two sides of the `ε`-seam, where both agree);
  that they glue into one increasing function across the seam crossing is not formalized here: it is
  `GX.GammaLinkCircle.DevData.ApexChartData.apexOrientation` (`GX.BBS.HSIsotropicApexOrient`).
* **(d) Not here.** The non-differentiability along the `ε`-leaf of `p` (« but not differentially »);
  the apex `−p̄`; the `(−ε)`-leaves (the same lemma with `−ε`, not stated); the global foliation of a
  singular HS-surface (the chart is in the model `𝔢(L)`). A chart at a point of such a surface whose
  coordinates straighten both foliations is `GX.ApexFlowBox.exists_isFlowBox` (`GX.BBS.HSApexFlowBox`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSIsotropicApexLeaf`, `GX.BBS.HSLabelPair`, `GX.BBS.HSBTZGauge`, `GX.Lorentz.DSTriangleApex`
(no `Causal.*` import, DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The label `ι_η` on all of `HS²` -/

section Ext

variable {η : ℝ}

/-- **`ι_η` extended to `HS²`**: `ι_η y` on `dS² ∪ ∂ℍ²±`, and the junk value `ι_η [(0, 1, 0)]`
elsewhere. -/
@[irreducible] def isoLabelExt (η : ℝ) (hη : η ^ 2 = 1) (y : HS 2) : HS.piece 2 .bdPlus :=
  haveI := Classical.propDecidable (y ∈ HS.closedDS)
  if h : y ∈ HS.closedDS then iota η hη ⟨y, h⟩ else dsLabel η hη isoBaseDS

theorem isoLabelExt_of_mem (hη : η ^ 2 = 1) {y : HS 2} (h : y ∈ HS.closedDS) :
    isoLabelExt η hη y = iota η hη ⟨y, h⟩ := by
  unfold isoLabelExt
  exact dif_pos h

theorem isoLabelExt_of_deSitter (hη : η ^ 2 = 1) (y : HS.piece 2 .deSitter) :
    isoLabelExt η hη y = dsLabel η hη y :=
  isoLabelExt_of_mem hη (mem_closedDS_of_mem_deSitter y.2)

theorem continuousAt_isoLabelExt (hη : η ^ 2 = 1) {y : HS 2} (hy : y ∈ HS.piece 2 .deSitter) :
    ContinuousAt (isoLabelExt η hη) y := by
  have hon : ContinuousOn (isoLabelExt η hη) (HS.piece 2 .deSitter) := by
    rw [continuousOn_iff_continuous_restrict]
    have e : (HS.piece 2 .deSitter).restrict (isoLabelExt η hη) = dsLabel η hη := by
      funext z
      exact isoLabelExt_of_deSitter hη z
    rw [e]
    exact continuous_dsLabel hη
  exact hon.continuousAt (HS.isOpen_deSitter.mem_nhds hy)

theorem isoLabelExt_smul (hη : η ^ 2 = 1) (A : Causal.Flat.lorentz 2) {y : HS 2}
    (hy : y ∈ HS.closedDS) : isoLabelExt η hη (A • y) = A • isoLabelExt η hη y := by
  rw [isoLabelExt_of_mem hη hy, isoLabelExt_of_mem hη ((HS.smul_mem_closedDS_iff A).2 hy),
    ← iota_smul hη A ⟨y, hy⟩]
  rfl

end Ext

/-! ## 2. The clamp -/

/-- `t ↦ max 0 (min t (min δ (π − t)))`: the identity on `[0, δ]` (`δ ≤ π/2`), `0` at `0` and `π`,
values in `[0, δ]`. -/
def apexClamp (δ t : ℝ) : ℝ := max 0 (min t (min δ (Real.pi - t)))

theorem continuous_apexClamp (δ : ℝ) : Continuous (apexClamp δ) := by
  unfold apexClamp
  fun_prop

theorem apexClamp_zero (δ : ℝ) : apexClamp δ 0 = 0 := by
  unfold apexClamp
  exact max_eq_left (min_le_left _ _)

theorem apexClamp_pi (δ : ℝ) : apexClamp δ Real.pi = 0 := by
  unfold apexClamp
  rw [sub_self]
  exact max_eq_left ((min_le_right _ _).trans (min_le_right _ _))

theorem apexClamp_of_le {δ t : ℝ} (hδ : δ ≤ Real.pi / 2) (h0 : 0 ≤ t) (ht : t ≤ δ) :
    apexClamp δ t = t := by
  unfold apexClamp
  have : min t (min δ (Real.pi - t)) = t :=
    min_eq_left (le_min ht (by linarith [Real.pi_pos]))
  rw [this, max_eq_right h0]

theorem apexClamp_mem {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : apexClamp δ t ∈ Icc 0 δ :=
  ⟨le_max_left _ _, max_le hδ ((min_le_right _ _).trans (min_le_left _ _))⟩

/-! ## 2b. The null frame `(p, n₊, n₋)` at `p ∈ dS²` -/

section Frame

variable {ε : ℝ} {p : HS 2}

/-- `B(n₊, n₋) ≠ 0` for the two isotropic vectors `n₊ = isoDir ε p`, `n₋ = isoDir (−ε) p`. -/
theorem minkB_isoDir_neg_ne_zero (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄)) ≠ 0 := by
  intro h0
  have hq := minkQ_pos_of_mem_deSitter hp
  have h1 := isIsoNull_isoDir hε hq
  have h2 := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  obtain ⟨c, hc⟩ := Causal.Flat.eq_smul_of_null_orth h1.2.1 h1.2.2.1 h2.2.1 h0
  have hc1 : c = 1 := by
    have := congrArg Prod.fst hc
    rw [isoDir_fst, Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [hc1, one_smul] at hc
  have hm1 : dirOf p (isoDir ε (p : 𝕄)) ∈ isoLinkDirs ε p := Or.inl rfl
  have hm2 : dirOf p (isoDir ε (p : 𝕄)) ∈ isoLinkDirs (-ε) p := by
    rw [← hc]; exact Or.inl rfl
  exact Set.disjoint_left.1 (disjoint_isoLinkDirs hε hp) hm1 hm2

/-- **The decomposition in the null frame**: `v = (B(v,p)/Q(p)) p + (B(v,n₋)/N) n₊ + (B(v,n₊)/N) n₋`,
`N = B(n₊, n₋)`. -/
theorem eq_frame_decomp (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) (v : 𝕄) :
    v = (Causal.Flat.minkB v (p : 𝕄) / Causal.Flat.minkQ (p : 𝕄)) • (p : 𝕄) +
      (Causal.Flat.minkB v (isoDir (-ε) (p : 𝕄)) /
        Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄))) • isoDir ε (p : 𝕄) +
      (Causal.Flat.minkB v (isoDir ε (p : 𝕄)) /
        Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄))) • isoDir (-ε) (p : 𝕄) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hN := minkB_isoDir_neg_ne_zero hε hp
  set P : 𝕄 := (p : 𝕄)
  set n₁ := isoDir ε P
  set n₂ := isoDir (-ε) P
  set N := Causal.Flat.minkB n₁ n₂
  have h1 := isIsoNull_isoDir hε hq
  have h2 := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  have hQ1 : Causal.Flat.minkB n₁ n₁ = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h1.2.1
  have hQ2 : Causal.Flat.minkB n₂ n₂ = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h2.2.1
  have hP1 : Causal.Flat.minkB n₁ P = 0 := by rw [Causal.Flat.minkB_comm]; exact h1.2.2.2
  have hP2 : Causal.Flat.minkB n₂ P = 0 := by rw [Causal.Flat.minkB_comm]; exact h2.2.2.2
  have hPP : Causal.Flat.minkB P P = Causal.Flat.minkQ P := (Causal.Flat.minkQ_eq_minkB P).symm
  have h21 : Causal.Flat.minkB n₂ n₁ = N := Causal.Flat.minkB_comm _ _
  rw [← sub_eq_zero]
  set r := v - ((Causal.Flat.minkB v P / Causal.Flat.minkQ P) • P +
    (Causal.Flat.minkB v n₂ / N) • n₁ + (Causal.Flat.minkB v n₁ / N) • n₂) with hr
  have hrP : Causal.Flat.minkB P r = 0 := by
    rw [Causal.Flat.minkB_comm]
    simp only [hr, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_add_left,
      Causal.Flat.minkB_smul_left, hP1, hP2, hPP]
    field_simp; ring
  have hr1 : Causal.Flat.minkB r n₁ = 0 := by
    simp only [hr, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_add_left,
      Causal.Flat.minkB_smul_left, hQ1, h21, Causal.Flat.minkB_comm P n₁, hP1]
    field_simp; ring
  have hr2 : Causal.Flat.minkB r n₂ = 0 := by
    simp only [hr, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_add_left,
      Causal.Flat.minkB_smul_left, hQ2, Causal.Flat.minkB_comm P n₂, hP2]
    field_simp; ring
  obtain ⟨f0, f1, f01, -, -, -⟩ := GammaP.dsFrame hp
  set e₀ := GammaP.dsE₀ p
  set j := jVec p
  have f00 : Causal.Flat.minkB e₀ e₀ = -1 := by rw [← Causal.Flat.minkQ_eq_minkB, f0]
  have f11 : Causal.Flat.minkB j j = 1 := by rw [← Causal.Flat.minkQ_eq_minkB, f1]
  have f10 : Causal.Flat.minkB j e₀ = 0 := by rw [Causal.Flat.minkB_comm, f01]
  have dr := perp_decomp hp hrP
  have d1 := perp_decomp hp (Causal.Flat.minkB_comm P n₁ ▸ hP1)
  have d2 := perp_decomp hp (Causal.Flat.minkB_comm P n₂ ▸ hP2)
  set R₀ := -Causal.Flat.minkB r e₀
  set R₁ := Causal.Flat.minkB r j
  set A₁ := -Causal.Flat.minkB n₁ e₀
  set C₁ := Causal.Flat.minkB n₁ j
  set A₂ := -Causal.Flat.minkB n₂ e₀
  set C₂ := Causal.Flat.minkB n₂ j
  have expand : ∀ a b c d : ℝ, Causal.Flat.minkB (a • e₀ + b • j) (c • e₀ + d • j) =
      -(a * c) + b * d := fun a b c d => by
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, f00, f11, f01, f10]
    ring
  have e1 : -(R₀ * A₁) + R₁ * C₁ = 0 := by rw [← expand, ← dr, ← d1]; exact hr1
  have e2 : -(R₀ * A₂) + R₁ * C₂ = 0 := by rw [← expand, ← dr, ← d2]; exact hr2
  have z1 : -(A₁ * A₁) + C₁ * C₁ = 0 := by rw [← expand, ← d1]; exact hQ1
  have z2 : -(A₂ * A₂) + C₂ * C₂ = 0 := by rw [← expand, ← d2]; exact hQ2
  have zN : -(A₁ * A₂) + C₁ * C₂ = N := by rw [← expand, ← d1, ← d2]
  clear_value R₀ R₁ A₁ C₁ A₂ C₂
  have hD : A₂ * C₁ - A₁ * C₂ ≠ 0 := by
    intro hD
    have : N ^ 2 = (A₂ * C₁ - A₁ * C₂) ^ 2 := by
      rw [← zN]; linear_combination (-(A₂ * A₂) + C₂ * C₂) * z1
    rw [hD] at this
    exact hN (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [this]; ring))
  have hR₀ : R₀ = 0 := by
    have : R₀ * (A₂ * C₁ - A₁ * C₂) = 0 := by linear_combination C₂ * e1 - C₁ * e2
    exact (mul_eq_zero.1 this).resolve_right hD
  have hR₁ : R₁ = 0 := by
    have : R₁ * (A₂ * C₁ - A₁ * C₂) = 0 := by linear_combination A₂ * e1 - A₁ * e2
    exact (mul_eq_zero.1 this).resolve_right hD
  rw [dr, hR₀, hR₁, zero_smul, zero_smul, add_zero]

/-- **The Gram identity** in the null frame:
`Q(v) Q(p) N = B(v,p)² N + 2 Q(p) B(v,n₋) B(v,n₊)`. -/
theorem minkQ_frame (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) (v : 𝕄) :
    Causal.Flat.minkQ v * Causal.Flat.minkQ (p : 𝕄) *
        Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄)) =
      Causal.Flat.minkB v (p : 𝕄) ^ 2 * Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄)) +
        2 * Causal.Flat.minkQ (p : 𝕄) * Causal.Flat.minkB v (isoDir (-ε) (p : 𝕄)) *
          Causal.Flat.minkB v (isoDir ε (p : 𝕄)) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hN := minkB_isoDir_neg_ne_zero hε hp
  have h1 := isIsoNull_isoDir hε hq
  have h2 := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  have hd := eq_frame_decomp hε hp v
  set P : 𝕄 := (p : 𝕄)
  set n₁ := isoDir ε P
  set n₂ := isoDir (-ε) P
  set N := Causal.Flat.minkB n₁ n₂
  have hQ1 : Causal.Flat.minkB n₁ n₁ = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h1.2.1
  have hQ2 : Causal.Flat.minkB n₂ n₂ = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h2.2.1
  have hP1 : Causal.Flat.minkB n₁ P = 0 := by rw [Causal.Flat.minkB_comm]; exact h1.2.2.2
  have hP2 : Causal.Flat.minkB n₂ P = 0 := by rw [Causal.Flat.minkB_comm]; exact h2.2.2.2
  have hPP : Causal.Flat.minkB P P = Causal.Flat.minkQ P := (Causal.Flat.minkQ_eq_minkB P).symm
  have h21 : Causal.Flat.minkB n₂ n₁ = N := Causal.Flat.minkB_comm _ _
  rw [Causal.Flat.minkQ_eq_minkB]
  conv_lhs => rw [hd]
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hQ1, hQ2, hP1, hP2, hPP, h21,
    Causal.Flat.minkB_comm P n₁, Causal.Flat.minkB_comm P n₂]
  field_simp
  ring

theorem continuous_vol3_left_mid (w : 𝕄) : Continuous fun q : 𝕄 × 𝕄 => vol3 q.1 q.2 w := by
  have : (fun q : 𝕄 × 𝕄 => vol3 q.1 q.2 w) = fun q => q.1.1 * (q.2.2 0 * w.2 1 - q.2.2 1 * w.2 0) -
      q.1.2 0 * (q.2.1 * w.2 1 - q.2.2 1 * w.1) + q.1.2 1 * (q.2.1 * w.2 0 - q.2.2 0 * w.1) :=
    funext fun q => vol3_eq q.1 q.2 w
  rw [this]
  fun_prop

/-- **The side of the `ε`-isotropic direction near `p`** (the heart of the injectivity): for
`y ∈ dS²` near `p`, `B(isoDir ε y, p) = −c · B(y, isoDir ε p)` with `c > 0`. So the end of the
`ε`-leaf of `y`, `ι_{−ε} y`, lies on the side `B(·, p) ≷ 0` opposite to the side of `y` with respect
to the `ε`-leaf of `p`. -/
theorem eventually_minkB_isoDir_side (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    ∀ᶠ y in 𝓝 p, y ∈ HS.piece 2 .deSitter → ∃ c : ℝ, 0 < c ∧
      Causal.Flat.minkB (isoDir ε (y : 𝕄)) (p : 𝕄) =
        -c * Causal.Flat.minkB (y : 𝕄) (isoDir ε (p : 𝕄)) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hN := minkB_isoDir_neg_ne_zero hε hp
  have h1 := isIsoNull_isoDir hε hq
  have h2 := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  set P : 𝕄 := (p : 𝕄) with hPdef
  set q := Causal.Flat.minkQ P
  set n₁ := isoDir ε P
  set n₂ := isoDir (-ε) P
  set N := Causal.Flat.minkB n₁ n₂
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  -- the explicit isotropic vector
  set α : HS 2 → ℝ := fun y => Causal.Flat.minkB (dsHat y) P
  set β : HS 2 → ℝ := fun y => Causal.Flat.minkB (dsHat y) n₁
  set κ : HS 2 → ℝ := fun y => -(2 * β y) / (Real.sqrt q + α y)
  set m : HS 2 → 𝕄 := fun y => n₁ + (-(κ y ^ 2 * q) / (2 * N)) • n₂ + κ y • P
  have hPhat : dsHat p = (Real.sqrt q)⁻¹ • P := rfl
  have hα0 : α p = Real.sqrt q := by
    simp only [α, hPhat, Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB]
    field_simp
    rw [hsq2]
  have hβ0 : β p = 0 := by
    simp only [β, hPhat, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_comm P n₁, h1.2.2.2.symm]
    rw [Causal.Flat.minkB_comm]; simp [h1.2.2.2]
  have hcd : ContinuousAt dsHat p := continuousAt_dsHat hp
  have hαc : ContinuousAt α p := (continuous_minkB_left P).continuousAt.comp hcd
  have hβc : ContinuousAt β p := (continuous_minkB_left n₁).continuousAt.comp hcd
  have hden : Real.sqrt q + α p ≠ 0 := by rw [hα0]; linarith
  have hκc : ContinuousAt κ p := ((continuousAt_const.mul hβc).neg).div
    (continuousAt_const.add hαc) hden
  have hκ0 : κ p = 0 := by simp only [κ, hβ0]; simp
  have hmc : ContinuousAt m p := by
    refine (continuousAt_const.add (ContinuousAt.smul ?_ continuousAt_const)).add
      (hκc.smul continuousAt_const)
    exact ((hκc.pow 2).mul continuousAt_const).neg.div continuousAt_const
      (mul_ne_zero two_ne_zero hN)
  have hm0 : m p = n₁ := by simp only [m, hκ0]; simp
  -- the eventual conditions
  have ev1 : ∀ᶠ y in 𝓝 p, y ∈ HS.piece 2 .deSitter := HS.isOpen_deSitter.mem_nhds hp
  have ev2 : ∀ᶠ y in 𝓝 p, 0 < Real.sqrt q + α y :=
    (continuousAt_const.add hαc).eventually (lt_mem_nhds (by
      show 0 < Real.sqrt q + α p
      rw [hα0]; linarith))
  have ev3 : ∀ᶠ y in 𝓝 p, 0 < (m y).1 := by
    have : ContinuousAt (fun y => (m y).1) p := continuous_fst.continuousAt.comp hmc
    exact this.eventually (lt_mem_nhds (by
      show 0 < (m p).1
      rw [hm0, isoDir_fst]; norm_num))
  have ev4 : ∀ᶠ y in 𝓝 p, 0 < ε * vol3 (dsHat y) (m y) (mink3 1 0 0) := by
    have hv : ContinuousAt (fun y => vol3 (dsHat y) (m y) (mink3 1 0 0)) p :=
      ContinuousAt.comp (g := fun r : 𝕄 × 𝕄 => vol3 r.1 r.2 (mink3 1 0 0))
        (f := fun y => (dsHat y, m y)) (continuous_vol3_left_mid _).continuousAt (hcd.prodMk hmc)
    have hc : ContinuousAt (fun y => ε * vol3 (dsHat y) (m y) (mink3 1 0 0)) p :=
      continuousAt_const.mul hv
    refine hc.eventually (lt_mem_nhds ?_)
    show 0 < ε * vol3 (dsHat p) (m p) (mink3 1 0 0)
    rw [hm0]
    have hQh : 0 < Causal.Flat.minkQ (dsHat p) := by
      rw [hPhat, Causal.Flat.minkQ_smul]; positivity
    have := vol3_isoDir_pos hε hQh isFutureTimelike_et
    rwa [hPhat, isoDir_smul (inv_pos.2 hsq)] at this
  filter_upwards [ev1, ev2, ev3, ev4] with y hy1 hy2 hy3 hy4
  intro _
  have hQy : Causal.Flat.minkQ (dsHat y) = 1 := minkQ_dsHat hy1
  set ŷ := dsHat y with hŷ
  have hgram := minkQ_frame hε hp ŷ
  rw [hQy] at hgram
  -- `m y` is a future isotropic direction at `ŷ`
  have hQ1 : Causal.Flat.minkB n₁ n₁ = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h1.2.1
  have hQ2 : Causal.Flat.minkB n₂ n₂ = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h2.2.1
  have hP1 : Causal.Flat.minkB n₁ P = 0 := by rw [Causal.Flat.minkB_comm]; exact h1.2.2.2
  have hP2 : Causal.Flat.minkB n₂ P = 0 := by rw [Causal.Flat.minkB_comm]; exact h2.2.2.2
  have hPP : Causal.Flat.minkB P P = q := (Causal.Flat.minkQ_eq_minkB P).symm
  have h21 : Causal.Flat.minkB n₂ n₁ = N := Causal.Flat.minkB_comm _ _
  set a := α y
  set b := β y
  set g := Causal.Flat.minkB ŷ n₂
  change 1 * q * N = a ^ 2 * N + 2 * q * g * b at hgram
  have hden : Real.sqrt q + a ≠ 0 := hy2.ne'
  have hmQ : Causal.Flat.minkQ (m y) = 0 := by
    rw [Causal.Flat.minkQ_eq_minkB]
    simp only [m, Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hQ1, hQ2, hP1, hP2, hPP, h21,
      Causal.Flat.minkB_comm P n₁, Causal.Flat.minkB_comm P n₂]
    field_simp
    ring
  have hmB : Causal.Flat.minkB ŷ (m y) = 0 := by
    simp only [m, κ, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right]
    change b + -((-(2 * b) / (Real.sqrt q + a)) ^ 2 * q) / (2 * N) * g +
      -(2 * b) / (Real.sqrt q + a) * a = 0
    field_simp
    linear_combination b * hgram + b * N * hsq2
  have hm0' : m y ≠ 0 := fun h => by rw [h] at hy3; simp at hy3
  have hiso : IsIsoNull ŷ (m y) :=
    ⟨(HS.fst_pos_iff_isFutureCausal hm0' hmQ).1 hy3, hmQ, hm0', hmB⟩
  obtain ⟨c, hc, hmc'⟩ := (isIsoNull_and_pos_iff hε (by rw [hQy]; norm_num)
    isFutureTimelike_et).1 ⟨hiso, hy4⟩
  have hk : 0 < (Real.sqrt (Causal.Flat.minkQ (y : 𝕄)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hy1))
  have hŷy : ŷ = (Real.sqrt (Causal.Flat.minkQ (y : 𝕄)))⁻¹ • (y : 𝕄) := rfl
  rw [hŷy, isoDir_smul hk] at hmc'
  have hBm : Causal.Flat.minkB (m y) P = κ y * q := by
    simp only [m, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, hP1, hP2, hPP]
    ring
  have hbk : b = (Real.sqrt (Causal.Flat.minkQ (y : 𝕄)))⁻¹ * Causal.Flat.minkB (y : 𝕄) n₁ := by
    change Causal.Flat.minkB ŷ n₁ = _
    rw [hŷy, Causal.Flat.minkB_smul_left]
  refine ⟨2 * q * (Real.sqrt (Causal.Flat.minkQ (y : 𝕄)))⁻¹ / (c * (Real.sqrt q + a)),
    by positivity, ?_⟩
  have hB2 : Causal.Flat.minkB (isoDir ε (y : 𝕄)) P = c⁻¹ * Causal.Flat.minkB (m y) P := by
    rw [hmc', Causal.Flat.minkB_smul_left]
    field_simp
  rw [hB2, hBm]
  change c⁻¹ * (-(2 * b) / (Real.sqrt q + a) * q) = _
  rw [hbk]
  field_simp

/-- `ι_η y`, as a vector, is `isoDir (−η) y` (on `dS² ∪ ∂ℍ²±`). -/
theorem coe_isoLabelExt {η : ℝ} (hη : η ^ 2 = 1) {y : HS 2} (hy : y ∈ HS.closedDS) :
    (((isoLabelExt η hη y : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = isoDir (-η) (y : 𝕄) := by
  rw [isoLabelExt_of_mem hη hy, iota_congr (neg_neg η).symm hη (neg_sq_eq_one (neg_sq_eq_one hη)),
    ← coe_isoField_eq_iota (neg_sq_eq_one hη) ⟨y, hy⟩, coe_isoField' (neg_sq_eq_one hη) hy]

/-- `Γ_p` keeps the side `B(·, p)` up to a positive factor. -/
theorem minkB_gammaP_smul (A : GammaP p) (u : HS 2) : ∃ c : ℝ, 0 < c ∧
    Causal.Flat.minkB (((A : Causal.Flat.lorentz 2) • u : HS 2) : 𝕄) (p : 𝕄) =
      c * Causal.Flat.minkB (u : 𝕄) (p : 𝕄) := by
  set A' : 𝕄 ≃ₗ[ℝ] 𝕄 := ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
  have hAu : A' (u : 𝕄) ≠ 0 := (LinearEquiv.map_ne_zero_iff A').2 (raySphere_ne_zero u)
  refine ⟨‖A' (u : 𝕄)‖⁻¹, inv_pos.2 (norm_pos_iff.2 hAu), ?_⟩
  rw [coe_hs_smul, Causal.Flat.minkB_smul_left]
  congr 1
  have hp : A' (p : 𝕄) = (p : 𝕄) := A.2
  conv_lhs => rw [← hp]
  exact Causal.Flat.lorentz.minkB_apply (A : Causal.Flat.lorentz 2).2 _ _

/-- On the segment `[cos t p + sin t w]`, `0 < t < π`, the form against `n ⊥ p` is a positive
multiple of `B(w, n)`. -/
theorem minkB_arcPt {w : 𝕄} (hw : tpMk p w ≠ 0) {t : ℝ} (ht : 0 < t) (ht' : t < Real.pi) {n : 𝕄}
    (hn : Causal.Flat.minkB (p : 𝕄) n = 0) : ∃ c : ℝ, 0 < c ∧
      Causal.Flat.minkB ((arcPt p w t : HS 2) : 𝕄) n = c * Causal.Flat.minkB w n := by
  have hv := arcVec_ne_zero p hw t
  refine ⟨‖arcVec p w t‖⁻¹ * Real.sin t, mul_pos (inv_pos.2 (norm_pos_iff.2 hv))
    (Real.sin_pos_of_pos_of_lt_pi ht ht'), ?_⟩
  rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkB_smul_left, arcVec,
    Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, hn]
  ring

/-- **The `(−ε)`-isotropic directions are the zeros of `B(·, n₋)`.** -/
theorem minkB_isoDir_neg_eq_zero_iff (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : tpMk p w ≠ 0) :
    Causal.Flat.minkB w (isoDir (-ε) (p : 𝕄)) = 0 ↔ dirOf p w ∈ isoLinkDirs (-ε) p := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hε' := neg_sq_eq_one hε
  have h2 := isIsoNull_isoDir hε' hq
  constructor
  · intro h0
    have hd := eq_frame_decomp hε hp w
    rw [h0, zero_div, zero_smul, add_zero] at hd
    set b := Causal.Flat.minkB w (isoDir ε (p : 𝕄)) /
      Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄))
    have hT : tpMk p w = tpMk p (b • isoDir (-ε) (p : 𝕄)) :=
      (tpMk_eq_tpMk_iff p).2 ⟨Causal.Flat.minkB w (p : 𝕄) / Causal.Flat.minkQ (p : 𝕄), by
        conv_lhs => rw [hd]
        abel⟩
    have hb : b ≠ 0 := by
      intro hb0; rw [hT, hb0, zero_smul] at hw; exact hw (by simp [tpMk])
    rcases lt_or_gt_of_ne hb with hb | hb
    · right
      rw [dirOf_congr p hT, show b • isoDir (-ε) (p : 𝕄) = (-b) • -isoDir (-ε) (p : 𝕄) by
        rw [neg_smul, smul_neg, neg_neg], dirOf_smul_of_pos p (tpMk_neg_isoDir_ne_zero hε' hp)
        (by linarith)]
      rfl
    · left
      rw [dirOf_congr p hT, dirOf_smul_of_pos p (tpMk_isoDir_ne_zero hε' hp) hb]
  · intro h
    have hQ2 : Causal.Flat.minkB (isoDir (-ε) (p : 𝕄)) (isoDir (-ε) (p : 𝕄)) = 0 := by
      rw [← Causal.Flat.minkQ_eq_minkB]; exact h2.2.1
    have hP2 : Causal.Flat.minkB (p : 𝕄) (isoDir (-ε) (p : 𝕄)) = 0 := h2.2.2.2
    obtain ⟨b, a, -, hba⟩ : ∃ b a : ℝ, b ≠ 0 ∧ w = b • isoDir (-ε) (p : 𝕄) + a • (p : 𝕄) := by
      rcases h with h | h
      · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq hε' hp hw h
        exact ⟨b, a, hb.ne', hba⟩
      · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hε' hp hw
          (mem_singleton_iff.1 h)
        exact ⟨b, a, hb.ne, hba⟩
    rw [hba, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left,
      hQ2, hP2]
    ring

/-- **Two directions with positively proportional frame coordinates are equal.** -/
theorem dirOf_eq_of_minkB_isoDir (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {w w' : 𝕄}
    (hw : tpMk p w ≠ 0) {c : ℝ} (hc : 0 < c)
    (h₁ : Causal.Flat.minkB w' (isoDir ε (p : 𝕄)) = c * Causal.Flat.minkB w (isoDir ε (p : 𝕄)))
    (h₂ : Causal.Flat.minkB w' (isoDir (-ε) (p : 𝕄)) =
      c * Causal.Flat.minkB w (isoDir (-ε) (p : 𝕄))) :
    dirOf p w' = dirOf p w := by
  set v := w' - c • w
  have hd := eq_frame_decomp hε hp v
  have hv1 : Causal.Flat.minkB v (isoDir ε (p : 𝕄)) = 0 := by
    simp only [v, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_smul_left, h₁]; ring
  have hv2 : Causal.Flat.minkB v (isoDir (-ε) (p : 𝕄)) = 0 := by
    simp only [v, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_smul_left, h₂]; ring
  rw [hv1, hv2, zero_div, zero_smul, zero_smul, add_zero, add_zero] at hd
  have hT : tpMk p w' = tpMk p (c • w) :=
    (tpMk_eq_tpMk_iff p).2 ⟨_, by rw [← hd]; simp only [v]; abel⟩
  rw [dirOf_congr p hT, dirOf_smul_of_pos p hw hc]

/-- A lift of a `(−ε)`-isotropic direction has `B(w, n₊) = b N`, `b > 0` over `[n₋]`, `b < 0`
over `[−n₋]`. -/
theorem minkB_of_mem_isoLinkDirs_neg (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : tpMk p w ≠ 0) :
    (dirOf p w = dirOf p (isoDir (-ε) (p : 𝕄)) → ∃ b : ℝ, 0 < b ∧
      Causal.Flat.minkB w (isoDir ε (p : 𝕄)) =
        b * Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄))) ∧
    (dirOf p w = dirOf p (-isoDir (-ε) (p : 𝕄)) → ∃ b : ℝ, b < 0 ∧
      Causal.Flat.minkB w (isoDir ε (p : 𝕄)) =
        b * Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄))) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have h1 := isIsoNull_isoDir hε hq
  have hP1 : Causal.Flat.minkB (p : 𝕄) (isoDir ε (p : 𝕄)) = 0 := h1.2.2.2
  have key : ∀ b a : ℝ, w = b • isoDir (-ε) (p : 𝕄) + a • (p : 𝕄) →
      Causal.Flat.minkB w (isoDir ε (p : 𝕄)) =
        b * Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄)) := fun b a h => by
    rw [h, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left,
      hP1, Causal.Flat.minkB_comm (isoDir (-ε) (p : 𝕄))]
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq (neg_sq_eq_one hε) hp hw h
    exact ⟨b, hb, key b a hba⟩
  · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg (neg_sq_eq_one hε) hp hw h
    exact ⟨b, hb, key b a hba⟩

theorem sign_eq_of_eq_mul {a b c : ℝ} (hc : 0 < c) (h : a = c * b) :
    SignType.sign a = SignType.sign b := by
  rw [h, sign_mul, sign_pos hc, one_mul]

theorem sign_eq_neg_of_eq_neg_mul {a b c : ℝ} (hc : 0 < c) (h : a = -c * b) :
    SignType.sign a = -SignType.sign b := by
  rw [h, sign_mul, sign_neg (neg_neg_of_pos hc)]
  simp

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem sign_eq_of_ne_zero_on {f : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (h0 : ∀ x ∈ S, f x ≠ 0) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have key : ∀ a ∈ S, ∀ b ∈ S, f a < 0 → f b < 0 := fun a ha b hb hfa => by
    by_contra hfb
    obtain ⟨c, hc, hc0⟩ := hS.intermediate_value ha hb hf
      (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨hfa.le, not_lt.1 hfb⟩)
    exact h0 c hc hc0
  rcases lt_or_gt_of_ne (h0 a ha) with h1 | h1
  · rw [sign_neg h1, sign_neg (key a ha b hb h1)]
  · have h2 : 0 < f b := by
      rcases lt_or_gt_of_ne (h0 b hb) with h2 | h2
      · exact absurd (key b hb a ha h2) (not_lt.2 h1.le)
      · exact h2
    rw [sign_pos h1, sign_pos h2]

end Frame

/-! ## 2c. The angle chart of `∂ℍ²₊`, and the time orientation of the label pair of `dS²` -/

section Angle

/-- **The angle chart of `∂ℍ²₊`**: `x ↦ (1, cos 2πx, sin 2πx)`. -/
def bdAngle (x : ℝ) : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.proj x)

theorem coe_bdAngle (x : ℝ) : (((bdAngle x : HS.piece 2 .bdPlus) : HS 2) : 𝕄) =
    mink3 1 (Real.cos (2 * Real.pi * x)) (Real.sin (2 * Real.pi * x)) := by
  rw [bdAngle, coe_rp1ToBdPlus, RP1.proj, Circle.coe_exp]
  congr 1
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]

/-- **`SO₀(1,2)` preserves the orientation of `∂ℍ²₊`**: every `A` lifts, in the angle chart, to a
strictly increasing map (an element of `G̃`). -/
theorem exists_strictMono_bdAngle_smul (A : Causal.Flat.lorentz 2) :
    ∃ F : ℝ → ℝ, StrictMono F ∧ ∀ x, A • bdAngle x = bdAngle (F x) := by
  obtain ⟨f, hf⟩ := GTilde.toPSL_surjective (pslEquivLorentz.symm A)
  refine ⟨f, GTilde.strictMono f, fun x => Subtype.ext ?_⟩
  rw [coe_smul_piece, bdAngle, smul_rp1ToBdPlus, ← hf, ← GTilde.proj_apply]
  rfl

/-- **The future `ε`-leaf turns its `ε`-label in the direction `ε`**: along the future-parametrised
`ε`-leaf through `σ ∈ dS²`, `ι_ε = bdAngle ∘ G` with `s ↦ ε G(s)` strictly increasing. -/
theorem exists_bdAngle_isoCurve {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    ∃ G : ℝ → ℝ, StrictMono (fun s => ε * G s) ∧
      ∀ s, dsLabel ε hε (isoCurvePt hε σ s) = bdAngle (G s) := by
  obtain ⟨w₀, hw₀⟩ := rp1ToBdPlus.surjective (dsLabel (-ε) (neg_sq_eq_one hε) σ)
  obtain ⟨x₀, hx₀⟩ := RP1.proj_surjective w₀
  have ha : dsLabel (-ε) (neg_sq_eq_one hε) σ = bdAngle x₀ := by rw [bdAngle, hx₀, hw₀]
  refine ⟨fun s => x₀ + ε * isoCurveAngle ε (σ : HS 2) s / (2 * Real.pi), ?_, fun s => ?_⟩
  · intro a b hab
    have hm := strictMono_isoCurveAngle hε σ hab
    have hε2 : ε * ε = 1 := by rw [← sq]; exact hε
    have hpi : 0 < 2 * Real.pi := by positivity
    show ε * (x₀ + ε * isoCurveAngle ε (σ : HS 2) a / (2 * Real.pi)) <
      ε * (x₀ + ε * isoCurveAngle ε (σ : HS 2) b / (2 * Real.pi))
    rw [mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, hε2,
      one_mul, one_mul]
    have := div_lt_div_of_pos_right hm hpi
    linarith
  · obtain ⟨h0, h1⟩ := dsLabel_isoCurve_eq_rot hε σ s
    obtain ⟨wb, hwb⟩ := rp1ToBdPlus.surjective (dsLabel ε hε (isoCurvePt hε σ s))
    rw [ha] at h0 h1
    rw [← hwb] at h0 h1 ⊢
    apply Subtype.ext; apply Subtype.ext
    rw [coe_bdAngle]
    rw [coe_bdAngle] at h0 h1
    rw [coe_rp1ToBdPlus] at h0 h1 ⊢
    simp only [mink3_snd_zero, mink3_snd_one] at h0 h1
    set θ := ε * isoCurveAngle ε (σ : HS 2) s
    have e : 2 * Real.pi * (x₀ + θ / (2 * Real.pi)) = 2 * Real.pi * x₀ + θ := by
      field_simp
    show mink3 1 (wb : ℂ).re (wb : ℂ).im =
      mink3 1 (Real.cos (2 * Real.pi * (x₀ + θ / (2 * Real.pi))))
        (Real.sin (2 * Real.pi * (x₀ + θ / (2 * Real.pi))))
    rw [e, Real.cos_add, Real.sin_add, h0, h1]
    congr 1 <;> ring

end Angle

/-! ## 3. The label read over a period -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **The point read over the period `[s₀, s₀ + 1)`**: `[cos τ p + sin τ w(s₀ + {s − s₀})]`,
`τ = apexClamp δ t`. -/
def periodPt (s₀ δ s t : ℝ) : HS 2 :=
  arcPt C.pt (Δ.vlift (s₀ + Int.fract (s - s₀))) (apexClamp δ t)

theorem periodPt_add_int (s₀ δ s t : ℝ) (n : ℤ) :
    Δ.periodPt s₀ δ (s + n) t = Δ.periodPt s₀ δ s t := by
  unfold periodPt
  rw [show s + n - s₀ = (s - s₀) + n by ring, Int.fract_add_intCast]

theorem periodPt_zero (s₀ δ s : ℝ) : Δ.periodPt s₀ δ s 0 = C.pt := by
  rw [periodPt, apexClamp_zero, arcPt_zero]

theorem periodPt_pi (s₀ δ s : ℝ) : Δ.periodPt s₀ δ s Real.pi = C.pt := by
  rw [periodPt, apexClamp_pi, arcPt_zero]

/-- **The `η`-label read over the period `[s₀, s₀ + 1)`**, on `ℝ × ℝ`. -/
def periodLabelFn (η : ℝ) (hη : η ^ 2 = 1) (s₀ δ s t : ℝ) : HS.piece 2 .bdPlus :=
  isoLabelExt η hη (Δ.periodPt s₀ δ s t)

/-- **The `η`-label read over the period `[s₀, s₀ + 1)`**, on `𝔢(L)`:
`[E s, t] ↦ ι_η [cos t p + sin t w(s₀ + {s − s₀})]` for `t ≤ δ`. -/
def periodLabel (η : ℝ) (hη : η ^ 2 = 1) (s₀ δ : ℝ) : BiSusp L → HS.piece 2 .bdPlus :=
  BiSusp.lift (fun σ t => Δ.periodLabelFn η hη s₀ δ (Classical.choose (Δ.periodic.surjective σ)) t)
    (fun σ σ' => by simp only [periodLabelFn, periodPt_zero])
    (fun σ σ' => by simp only [periodLabelFn, periodPt_pi])

theorem periodLabel_mk {η : ℝ} (hη : η ^ 2 = 1) (s₀ δ s : ℝ) (t : Icc (0 : ℝ) Real.pi) :
    Δ.periodLabel η hη s₀ δ (BiSusp.mk (Δ.E s) t) = Δ.periodLabelFn η hη s₀ δ s t := by
  rw [periodLabel, BiSusp.lift_mk]
  set c := Classical.choose (Δ.periodic.surjective (Δ.E s)) with hc
  have h : Δ.E c = Δ.E s := Classical.choose_spec (Δ.periodic.surjective (Δ.E s))
  obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h
  simp only [periodLabelFn]
  rw [show s = c + n from hn, periodPt_add_int]


/-- **A good radius** for the `η`-label over `[s₀, s₀ + 1)`: the segments of height `≤ δ` over the
period lie in `dS²`, and the seam `s₀` carries the label of `p`. -/
structure IsApexRadius (η : ℝ) (hη : η ^ 2 = 1) (s₀ δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ Real.pi / 2
  mem : ∀ s ∈ Icc s₀ (s₀ + 1), ∀ t ∈ Icc 0 δ, arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter
  seam : ∀ t ∈ Icc 0 δ, isoLabelExt η hη (arcPt C.pt (Δ.vlift s₀) t) = isoLabelExt η hη C.pt

/-- `(s, t) ↦ [E s, t]` is a quotient map `ℝ × [0, π] → 𝔢(L)`. -/
theorem isQuotientMap_mkPeriod :
    Topology.IsQuotientMap fun z : ℝ × Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E z.1) z.2 := by
  have hE : IsOpenQuotientMap Δ.E := ⟨Δ.periodic.surjective,
    Δ.periodic.isCoveringMap.continuous, Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have h2 := hE.prodMap (IsOpenQuotientMap.id (X := Icc (0 : ℝ) Real.pi))
  exact isQuotientMap_quotient_mk'.comp h2.isQuotientMap

variable {Δ}

/-- **Continuity of the label over the period**, on all of `𝔢(L)`, the apices included: across the
seam the label is `ρ`-fixed. -/
theorem continuous_periodLabel {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) : Continuous (Δ.periodLabel η hη s₀ δ) := by
  rw [Δ.isQuotientMap_mkPeriod.continuous_iff]
  have key : (Δ.periodLabel η hη s₀ δ ∘ fun z : ℝ × Icc (0 : ℝ) Real.pi =>
      BiSusp.mk (Δ.E z.1) z.2) = fun z => Δ.periodLabelFn η hη s₀ δ z.1 z.2 :=
    funext fun z => Δ.periodLabel_mk hη s₀ δ z.1 z.2
  rw [key]
  set f : ℝ → ℝ → HS.piece 2 .bdPlus := fun t u =>
    isoLabelExt η hη (arcPt C.pt (Δ.vlift (s₀ + u)) (apexClamp δ t)) with hf
  have hon : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨t, u⟩ ⟨-, hu⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hmem := h.mem (s₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (apexClamp δ t)
      (apexClamp_mem h.pos.le t)
    have hin : ContinuousAt (fun q : ℝ × ℝ =>
        arcPt C.pt (Δ.vlift (s₀ + q.2)) (apexClamp δ q.1)) (t, u) :=
      ContinuousAt.comp (g := fun r : 𝕄 × ℝ => arcPt C.pt r.1 r.2)
        (f := fun q : ℝ × ℝ => (Δ.vlift (s₀ + q.2), apexClamp δ q.1))
        (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne _) _)
        ((Δ.continuous_vlift.comp (continuous_const.add continuous_snd)).prodMk
          ((continuous_apexClamp δ).comp continuous_fst)).continuousAt
    exact ContinuousAt.comp (g := isoLabelExt η hη) (x := (t, u))
      (f := fun q : ℝ × ℝ => arcPt C.pt (Δ.vlift (s₀ + q.2)) (apexClamp δ q.1))
      (continuousAt_isoLabelExt hη hmem) hin
  have hp : C.pt ∈ HS.piece 2 .deSitter := by
    have := h.mem s₀ ⟨le_rfl, by linarith⟩ 0 ⟨le_rfl, h.pos.le⟩
    rwa [arcPt_zero] at this
  have hper : ∀ t, f t 0 = f t 1 := fun t => by
    have hτ := apexClamp_mem h.pos.le t
    have hm := h.mem s₀ ⟨le_rfl, by linarith⟩ _ hτ
    simp only [hf, add_zero]
    rw [Δ.vlift_add_one, ← smul_arcPt C.pt Δ.hol (Δ.tpMk_vlift_ne _),
      isoLabelExt_smul hη _ (mem_closedDS_of_mem_deSitter hm), h.seam _ hτ,
      ← isoLabelExt_smul hη _ (mem_closedDS_of_mem_deSitter hp), gammaP_smul_pt]
  have hc := hon.comp_fract' hper
  have hF : Continuous fun z : ℝ × ℝ => Δ.periodLabelFn η hη s₀ δ z.1 z.2 := by
    have h2 := hc.comp ((continuous_snd.prodMk (continuous_fst.sub continuous_const)) :
      Continuous fun z : ℝ × ℝ => (z.2, z.1 - s₀))
    simp only [Function.comp_def, hf] at h2
    simp only [periodLabelFn, periodPt]
    exact h2
  have hin : Continuous fun z : ℝ × Icc (0 : ℝ) Real.pi => ((z.1, (z.2 : ℝ)) : ℝ × ℝ) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (hF.comp hin).congr fun z => rfl

/-! ## 4. Reading the label in the developed segments and in the charts -/

variable (Δ)

/-- `w(s₀ + {s − s₀}) = ρ^{−⌊s − s₀⌋} w(s)`. -/
theorem vlift_period (s₀ s : ℝ) : Δ.vlift (s₀ + Int.fract (s - s₀)) =
    (((Δ.hol ^ (-⌊s - s₀⌋) : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s) := by
  rw [← Δ.vlift_add_int, Int.fract]
  congr 1
  push_cast
  ring

variable {Δ}

theorem IsApexRadius.mono {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ δ' : ℝ} (h : Δ.IsApexRadius η hη s₀ δ)
    (h0 : 0 < δ') (hle : δ' ≤ δ) : Δ.IsApexRadius η hη s₀ δ' :=
  ⟨h0, hle.trans h.le, fun s hs t ht => h.mem s hs t ⟨ht.1, ht.2.trans hle⟩,
    fun t ht => h.seam t ⟨ht.1, ht.2.trans hle⟩⟩

theorem IsApexRadius.pt_mem {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) : C.pt ∈ HS.piece 2 .deSitter := by
  have := h.mem s₀ ⟨le_rfl, by linarith⟩ 0 ⟨le_rfl, h.pos.le⟩
  rwa [arcPt_zero] at this

/-- **Every segment of height `≤ δ`** (not only over the period) lies in `dS²`. -/
theorem IsApexRadius.arcPt_mem {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter := by
  have hm := h.mem (s₀ + Int.fract (s - s₀))
    ⟨by linarith [Int.fract_nonneg (s - s₀)], by linarith [Int.fract_lt_one (s - s₀)]⟩ t ht
  rw [Δ.vlift_period, ← smul_arcPt C.pt _ (Δ.tpMk_vlift_ne _)] at hm
  exact (HS.smul_mem_piece_iff _).1 hm

/-- **The label read in the segment of `s`**: `ρ^{−⌊s − s₀⌋} ι_η [cos t p + sin t w(s)]`. -/
theorem IsApexRadius.periodLabelFn_eq {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    Δ.periodLabelFn η hη s₀ δ s t = ((Δ.hol ^ (-⌊s - s₀⌋) : GammaP C.pt) :
      Causal.Flat.lorentz 2) • isoLabelExt η hη (arcPt C.pt (Δ.vlift s) t) := by
  rw [periodLabelFn, periodPt, apexClamp_of_le h.le ht.1 ht.2, Δ.vlift_period,
    ← smul_arcPt C.pt _ (Δ.tpMk_vlift_ne _),
    isoLabelExt_smul hη _ (mem_closedDS_of_mem_deSitter (h.arcPt_mem s ht))]

/-- **The value at the apex `p̄`** is the label of `p`. -/
theorem periodLabel_apexNorth {η : ℝ} (hη : η ^ 2 = 1) (s₀ δ : ℝ) :
    Δ.periodLabel η hη s₀ δ C.apexNorth = isoLabelExt η hη C.pt := by
  obtain ⟨σ⟩ := C.nonempty
  obtain ⟨s, -⟩ := Δ.periodic.surjective σ
  rw [← mk_zero_eq_apexNorth C (Δ.E s), Δ.periodLabel_mk hη s₀ δ s, periodLabelFn,
    periodPt_zero]

/-- **In any chart**: at a regular point `x` of height `≤ δ`, the label is `A · ι_η (e x)` for one
`A ∈ Γ_p`. -/
theorem IsApexRadius.exists_periodLabel_eq_smul {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {x : BiSusp L} (hx : x ∈ e.source)
    (hreg : x ∉ BiSusp.poles L) (hδ : BiSusp.ht x ≤ δ) :
    ∃ A : GammaP C.pt, Δ.periodLabel η hη s₀ δ x =
      (A : Causal.Flat.lorentz 2) • isoLabelExt η hη (e x) := by
  obtain ⟨s, t, ht, rfl⟩ := Δ.exists_eq_mk x
  rw [BiSusp.notMem_poles_iff, ← ht] at hreg
  rw [← ht] at hδ
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he hreg.1 hreg.2 hx
  have htm : (t : ℝ) ∈ Icc 0 δ := ⟨t.2.1, hδ⟩
  refine ⟨Δ.hol ^ (-⌊s - s₀⌋) * g⁻¹, ?_⟩
  rw [Δ.periodLabel_mk, h.periodLabelFn_eq s htm, hg, isoLabelExt_smul hη _
    (mem_closedDS_of_mem_deSitter (h.arcPt_mem s htm)), Subgroup.coe_mul, mul_smul,
    Subgroup.coe_inv, inv_smul_smul]

/-- **A seam**: a parameter whose developed direction is `(−η)`-isotropic, i.e. along the
`(−η)`-leaf of `p`, on which `ι_η` is constant. -/
def IsSeam (Δ : C.DevData) (η s₀ : ℝ) : Prop := Δ.d s₀ ∈ isoLinkDirs (-η) C.pt

/-- **Good radii exist** at every seam, below any bound. -/
theorem exists_isApexRadius {η : ℝ} (hη : η ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter)
    {s₀ : ℝ} (hs₀ : Δ.IsSeam η s₀) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ δ, δ ≤ δ' ∧ Δ.IsApexRadius η hη s₀ δ := by
  have hη' : (-η) ^ 2 = 1 := neg_sq_eq_one hη
  have hT : Tendsto (fun z : ℝ × ℝ => arcPt C.pt (Δ.vlift z.2) z.1)
      (𝓝 (0 : ℝ) ×ˢ 𝓟 (Icc s₀ (s₀ + 1))) (𝓝 C.pt) :=
    tendsto_arcPt_of_bounded (S := Prod.snd) (T := Prod.fst) Δ.continuous_vlift
      Δ.tpMk_vlift_ne ((eventually_principal.2 fun _ h => h).prod_inr _) tendsto_fst
  have h1 := eventually_prod_principal_iff.1 (hT (HS.isOpen_deSitter.mem_nhds hp))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hw : ∃ b a : ℝ, b ≠ 0 ∧ Δ.vlift s₀ = b • isoDir (-η) (C.pt : 𝕄) + a • (C.pt : 𝕄) := by
    have hd := Δ.dirOf_vlift s₀
    rcases hs₀ with h | h
    · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq hη' hp (Δ.tpMk_vlift_ne s₀)
        (hd.trans h)
      exact ⟨b, a, hb.ne', hba⟩
    · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hη' hp (Δ.tpMk_vlift_ne s₀)
        (hd.trans (mem_singleton_iff.1 h))
      exact ⟨b, a, hb.ne, hba⟩
  obtain ⟨b, a, hb, hwba⟩ := hw
  set a₀ := Real.pi / 2 + Real.arctan a
  have ha₀ : 0 < a₀ := by have := Real.neg_pi_div_two_lt_arctan a; simp only [a₀]; linarith
  set δ := min (min (ε₁ / 2) (Real.pi / 2)) (min (a₀ / 2) δ') with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith [Real.pi_pos]))
    (lt_min (by linarith) hδ')
  have hδ1 : δ ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ a₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ s ∈ Icc s₀ (s₀ + 1), ∀ t ∈ Icc 0 δ,
      arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter := fun s hs t ht => by
    refine hball ?_ s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨δ, hδ4, hδ0, hδ2, hmem, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, arcPt_zero]
  have htπ : t < Real.pi := by linarith [ht.2, Real.pi_pos]
  have hleaf : arcPt C.pt (Δ.vlift s₀) t ∈ isoLeaf (-η) C.pt :=
    (arcPt_mem_isoLeaf_iff_pos hη' hp hwba hb).2
      ((cos_add_mul_sin_pos_iff a h0 htπ).2 (by show t < a₀; linarith [ht.2]))
  have hy := hmem s₀ ⟨le_rfl, by linarith⟩ t ht
  have key := (mem_isoLeaf_iff_dsLabel hη' ⟨C.pt, hp⟩ ⟨_, hy⟩).1 hleaf
  rw [dsLabel_congr (neg_neg η) _ hη, dsLabel_congr (neg_neg η) _ hη] at key
  rw [isoLabelExt_of_deSitter hη ⟨_, hy⟩, isoLabelExt_of_deSitter hη ⟨_, hp⟩]
  exact key

variable (Δ) in
/-- An eventual property of `[E s', t']` near `(s, t)`, `0 < t < π`, holds near `[E s, t]`. -/
theorem eventually_mk_of_eventually {s : ℝ} {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ))
    (htπ : (t : ℝ) < Real.pi) {P : BiSusp L → Prop}
    (h : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), P (BiSusp.mk (Δ.E z.1) z.2)) :
    ∀ᶠ x in 𝓝 (BiSusp.mk (Δ.E s) t), P x := by
  obtain ⟨U, hU, hUo, hsU⟩ := eventually_nhds_iff.1 h
  set V : Set (ℝ × Icc (0 : ℝ) Real.pi) := U ∩ {z | 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < Real.pi}
  have hVo : IsOpen V := hUo.inter ((isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hEo : IsOpenMap (Prod.map Δ.E (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi)) :=
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  have hW : IsOpen (Prod.map Δ.E id '' V) := hEo V hVo
  have hWr : Prod.map Δ.E id '' V ⊆ BiSusp.regSet (univ : Set L) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨trivial, hz.2.1, hz.2.2⟩
  have hO := BiSusp.isOpen_image_mk' hW hWr
  refine Filter.mem_of_superset (hO.mem_nhds ⟨(Δ.E s, t), ⟨(s, t), ⟨hsU, ht0, htπ⟩, rfl⟩, rfl⟩) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact hU z hz.1

/-- **The local form at a regular point** of height `< δ`: near `x`, in a chart `e`, the label is
`A · ι_η ∘ e` or `ρ A · ι_η ∘ e` (the two sides of a seam), for one `A ∈ Γ_p`. -/
theorem IsApexRadius.eventually_periodLabel {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {x : BiSusp L} (hx : x ∈ e.source)
    (hreg : x ∉ BiSusp.poles L) (hδ : BiSusp.ht x < δ) :
    ∃ A : GammaP C.pt, ∀ᶠ x' in 𝓝 x, x' ∈ e.source ∧
      (Δ.periodLabel η hη s₀ δ x' = (A : Causal.Flat.lorentz 2) • isoLabelExt η hη (e x') ∨
        Δ.periodLabel η hη s₀ δ x' =
          ((Δ.hol * A : GammaP C.pt) : Causal.Flat.lorentz 2) • isoLabelExt η hη (e x')) := by
  obtain ⟨s, t, ht, rfl⟩ := Δ.exists_eq_mk x
  rw [BiSusp.notMem_poles_iff, ← ht] at hreg
  rw [← ht] at hδ
  obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) (X := ℝ × Icc (0 : ℝ) Real.pi) he
    (ŝ := Prod.fst) continuous_fst (τ := Prod.snd) (x₀ := (s, t)) hreg.1 hreg.2 hx
  set m := ⌊s - s₀⌋
  refine ⟨Δ.hol ^ (-m) * g⁻¹, Δ.eventually_mk_of_eventually hreg.1 hreg.2 ?_⟩
  have hsrc : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t),
      BiSusp.mk (Δ.E z.1) z.2 ∈ e.source :=
    (Δ.isQuotientMap_mkPeriod.continuous.continuousAt (x := (s, t))).preimage_mem_nhds
      (e.open_source.mem_nhds hx)
  have hlt : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), (z.2 : ℝ) < δ :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hδ
  have hfl1 : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), s₀ + m - 1 < z.1 :=
    continuous_fst.continuousAt.eventually_const_lt (by
      have := Int.floor_le (s - s₀); simp only [m]; linarith)
  have hfl2 : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), z.1 < s₀ + m + 1 :=
    continuous_fst.continuousAt.eventually_lt_const (by
      have := Int.lt_floor_add_one (s - s₀); simp only [m]; linarith)
  filter_upwards [hg, hsrc, hlt, hfl1, hfl2] with z hz1 hz2 hz3 hz4 hz5
  refine ⟨hz2, ?_⟩
  have htm : (z.2 : ℝ) ∈ Icc 0 δ := ⟨z.2.2.1, hz3.le⟩
  have hy := h.arcPt_mem z.1 htm
  have hey : e (BiSusp.mk (Δ.E z.1) z.2) ∈ HS.closedDS := by
    rw [hz1]
    exact (HS.smul_mem_closedDS_iff _).2 (mem_closedDS_of_mem_deSitter hy)
  have harc : arcPt C.pt (Δ.vlift z.1) z.2 =
      ((g⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) • e (BiSusp.mk (Δ.E z.1) z.2) := by
    rw [hz1, Subgroup.coe_inv, inv_smul_smul]
  rw [Δ.periodLabel_mk, h.periodLabelFn_eq z.1 htm, harc, isoLabelExt_smul hη _ hey, ← mul_smul,
    ← Subgroup.coe_mul]
  have hk : ⌊z.1 - s₀⌋ = m ∨ ⌊z.1 - s₀⌋ = m - 1 := by
    have h1 : m - 1 ≤ ⌊z.1 - s₀⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    have h2 : ⌊z.1 - s₀⌋ < m + 1 := by
      rw [Int.floor_lt]; push_cast; linarith
    omega
  rcases hk with hk | hk
  · left; rw [hk]
  · right
    rw [hk, show -(m - 1) = 1 + -m by ring, zpow_add, zpow_one, mul_assoc]

/-- **The label is constant along an arc of a chart on which `ι_η ∘ e` is constant**, as long as
the arc stays regular and below the height `δ`: the two sides of a seam differ by `ρ`, so the label
takes, near each point, one of two values. -/
theorem IsApexRadius.periodLabel_eq_of_arc {η : ℝ} {hη : η ^ 2 = 1} {s₀ δ : ℝ}
    (h : Δ.IsApexRadius η hη s₀ δ) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {S : Set ℝ} (hS : IsPreconnected S) {c : ℝ → BiSusp L}
    (hc : ContinuousOn c S) (hsrc : ∀ t ∈ S, c t ∈ e.source) (hreg : ∀ t ∈ S, c t ∉ BiSusp.poles L)
    (hδ : ∀ t ∈ S, BiSusp.ht (c t) < δ) {v : HS.piece 2 .bdPlus}
    (hlab : ∀ t ∈ S, isoLabelExt η hη (e (c t)) = v) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    Δ.periodLabel η hη s₀ δ (c b) = Δ.periodLabel η hη s₀ δ (c a) := by
  haveI := isPreconnected_iff_preconnectedSpace.1 hS
  set f : S → HS.piece 2 .bdPlus := fun t => Δ.periodLabel η hη s₀ δ (c t)
  have hfc : Continuous f := (continuous_periodLabel h).comp hc.restrict
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨A, hA⟩ := h.eventually_periodLabel he (hsrc t t.2) (hreg t t.2) (hδ t t.2)
    have hA' : ∀ᶠ t' in 𝓝 t, f t' = (A : Causal.Flat.lorentz 2) • v ∨
        f t' = ((Δ.hol * A : GammaP C.pt) : Causal.Flat.lorentz 2) • v := by
      filter_upwards [hc.restrict.continuousAt.eventually hA] with t' ht'
      have hv := hlab t' t'.2
      simp only [restrict_apply] at ht'
      rw [hv] at ht'
      exact ht'.2
    have ht := hA'.self_of_nhds
    set u₁ := (A : Causal.Flat.lorentz 2) • v
    set u₂ := ((Δ.hol * A : GammaP C.pt) : Causal.Flat.lorentz 2) • v
    have key : ∀ o : HS.piece 2 .bdPlus, (f t = u₁ ∨ f t = u₂) → (o = u₁ ∨ o = u₂) →
        ∀ᶠ t' in 𝓝 t, f t' ≠ o ∨ o = f t := fun o _ _ => by
      by_cases ho : o = f t
      · exact Eventually.of_forall fun _ => Or.inr ho
      · exact (hfc.continuousAt.eventually (isOpen_ne.mem_nhds (Ne.symm ho))).mono
          fun _ h => Or.inl h
    filter_upwards [hA', key u₁ ht (Or.inl rfl), key u₂ ht (Or.inr rfl)] with t' h1 h2 h3
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h1 h2
      · rw [h1, h2]
    · rcases h3 with h3 | h3
      · exact absurd h1 h3
      · rw [h1, h3]
  exact hloc.apply_eq_of_preconnectedSpace ⟨b, hb⟩ ⟨a, ha⟩

/-! ## 5. The pair, its value at `p̄`, and the twisted form of record -/

variable (Δ) in
/-- **The label pair at the apex** (T-bbs-ds-isotropic-apex-chart): the `ε`-label read over the
period starting at a seam `s₀` of `ε` (a `(−ε)`-isotropic point), the `(−ε)`-label read over the
period starting at a seam `s₁` of `−ε` (an `ε`-isotropic point). -/
def apexLabelPair (ε : ℝ) (hε : ε ^ 2 = 1) (s₀ s₁ δ : ℝ) (x : BiSusp L) :
    HS.piece 2 .bdPlus × HS.piece 2 .bdPlus :=
  (Δ.periodLabel ε hε s₀ δ x, Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ x)

/-- **Continuity on all of `𝔢(L)`**, at `p̄` included. -/
theorem continuous_apexLabelPair {ε : ℝ} {hε : ε ^ 2 = 1} {s₀ s₁ δ : ℝ}
    (h₀ : Δ.IsApexRadius ε hε s₀ δ) (h₁ : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ) :
    Continuous (Δ.apexLabelPair ε hε s₀ s₁ δ) :=
  (continuous_periodLabel h₀).prodMk (continuous_periodLabel h₁)

/-- **`p̄ ↦ (ι_ε p, ι_{−ε} p)`.** -/
theorem apexLabelPair_apexNorth {ε : ℝ} (hε : ε ^ 2 = 1) (s₀ s₁ δ : ℝ) :
    Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth =
      (isoLabelExt ε hε C.pt, isoLabelExt (-ε) (neg_sq_eq_one hε) C.pt) :=
  Prod.ext (periodLabel_apexNorth hε s₀ δ) (periodLabel_apexNorth _ s₁ δ)

/-- **The twisted form of record, untwisted part**: over `[s₁, s₀ + 1)` the pair is the label pair
`(ι_ε y, ι_{−ε} y)` of the developed point `y = [cos t p + sin t w(s)]`. -/
theorem apexLabelPair_mk_of_le {ε : ℝ} {hε : ε ^ 2 = 1} {s₀ s₁ δ : ℝ}
    (h₀ : Δ.IsApexRadius ε hε s₀ δ) (h₁ : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ)
    (h01 : s₀ ≤ s₁) {s : ℝ} (hs : s ∈ Ico s₁ (s₀ + 1)) (t : Icc (0 : ℝ) Real.pi)
    (ht : (t : ℝ) ≤ δ) :
    Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t) =
      (isoLabelExt ε hε (arcPt C.pt (Δ.vlift s) t),
        isoLabelExt (-ε) (neg_sq_eq_one hε) (arcPt C.pt (Δ.vlift s) t)) := by
  have htm : (t : ℝ) ∈ Icc 0 δ := ⟨t.2.1, ht⟩
  have f0 : ⌊s - s₀⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have f1 : ⌊s - s₁⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine Prod.ext ?_ ?_
  · simp only [apexLabelPair]
    rw [Δ.periodLabel_mk, h₀.periodLabelFn_eq s htm, f0, neg_zero, zpow_zero, Subgroup.coe_one,
      one_smul]
  · simp only [apexLabelPair]
    rw [Δ.periodLabel_mk, h₁.periodLabelFn_eq s htm, f1, neg_zero, zpow_zero, Subgroup.coe_one,
      one_smul]

/-- **The twisted form of record, twisted part**: over the quadrant `[s₀, s₁)` following the seam
`s₀`, the `(−ε)`-label is replaced by `ρ · ι_{−ε}` (`ρ` the holonomy). -/
theorem apexLabelPair_mk_of_lt {ε : ℝ} {hε : ε ^ 2 = 1} {s₀ s₁ δ : ℝ}
    (h₀ : Δ.IsApexRadius ε hε s₀ δ) (h₁ : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ)
    (h01 : s₁ < s₀ + 1) {s : ℝ} (hs : s ∈ Ico s₀ s₁) (t : Icc (0 : ℝ) Real.pi)
    (ht : (t : ℝ) ≤ δ) :
    Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t) =
      (isoLabelExt ε hε (arcPt C.pt (Δ.vlift s) t),
        (Δ.hol : Causal.Flat.lorentz 2) •
          isoLabelExt (-ε) (neg_sq_eq_one hε) (arcPt C.pt (Δ.vlift s) t)) := by
  have htm : (t : ℝ) ∈ Icc 0 δ := ⟨t.2.1, ht⟩
  have f0 : ⌊s - s₀⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have f1 : ⌊s - s₁⌋ = -1 := by
    rw [Int.floor_eq_iff]; push_cast
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine Prod.ext ?_ ?_
  · simp only [apexLabelPair]
    rw [Δ.periodLabel_mk, h₀.periodLabelFn_eq s htm, f0, neg_zero, zpow_zero, Subgroup.coe_one,
      one_smul]
  · simp only [apexLabelPair]
    rw [Δ.periodLabel_mk, h₁.periodLabelFn_eq s htm, f1, neg_neg, zpow_one]

/-! ## 6. The `ε`-leaves go to fibres -/

theorem notMem_poles_of_mem_source {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {x : BiSusp L} (hx : x ∈ e.source) :
    x ∉ BiSusp.poles L := by
  have : x ∈ support Δ.suspStructure.atlas := mem_support.2 ⟨e, he, hx⟩
  rw [Δ.suspStructure.support_eq] at this
  exact this

variable (Δ) in
/-- **The `ε`-arc steps inside the tube `{ht < δ}`**: an `IsoArc` whose arc stays below `δ`. -/
def IsoArcBelow (ε δ : ℝ) (x y : BiSusp L) : Prop :=
  ∃ e ∈ Δ.suspStructure.atlas, e x ∈ HS.piece 2 .deSitter ∧ ∃ (c : ℝ → BiSusp L) (a b : ℝ),
    ContinuousOn c (uIcc a b) ∧ c a = x ∧ c b = y ∧
      ∀ t ∈ uIcc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e x) ∧ BiSusp.ht (c t) < δ

theorem IsoArcBelow.isoArc {ε δ : ℝ} {x y : BiSusp L} (h : Δ.IsoArcBelow ε δ x y) :
    Δ.suspStructure.IsoArc ε x y := by
  obtain ⟨e, he, hd, c, a, b, hc, hca, hcb, hall⟩ := h
  exact ⟨e, he, hd, c, a, b, hc, hca, hcb, fun t ht => ⟨(hall t ht).1, (hall t ht).2.1⟩⟩

/-- **Instance of `IsoArcBelow`**: from every regular de Sitter point of the tube a non-trivial
`ε`-arc below `δ` leaves. -/
theorem exists_isoArcBelow_ne {ε δ : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L}
    (hx : x ∈ Δ.suspStructure.regDeSitter) (hδx : BiSusp.ht x < δ) :
    ∃ y, y ≠ x ∧ Δ.IsoArcBelow ε δ x y := by
  obtain ⟨e, he, hxe, hd⟩ := hx
  set c : ℝ → BiSusp L := fun s => e.symm (isoCurve ε (e x) s)
  have hcur := continuous_isoCurve hε hd
  have hT0 : isoCurve ε (e x) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hxe
  have hc0 : c 0 = x := by simp only [c, isoCurve_zero, e.left_inv hxe]
  have hcc : ContinuousAt c 0 :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm hT0) hcur.continuousAt
  have ev1 : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e x) s ∈ e.target :=
    hcur.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hT0)
  have ev2 : ∀ᶠ s in 𝓝 (0 : ℝ), BiSusp.ht (c s) < δ := by
    have := (BiSusp.continuous_ht.continuousAt.comp hcc)
    refine this.eventually (Iio_mem_nhds ?_)
    show BiSusp.ht (c 0) < δ
    rw [hc0]; exact hδx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  have hmem : ∀ s ∈ Icc (0 : ℝ) (r / 2), isoCurve ε (e x) s ∈ e.target ∧ BiSusp.ht (c s) < δ :=
    fun s hs => hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
  have hr2 : (0 : ℝ) ≤ r / 2 := by linarith
  refine ⟨c (r / 2), fun he' => ?_, e, he, hd, c, 0, r / 2, ?_, hc0, rfl, fun t ht => ?_⟩
  · have h1 : e (c (r / 2)) = isoCurve ε (e x) (r / 2) := e.right_inv (hmem _ ⟨hr2, le_rfl⟩).1
    rw [he'] at h1
    have h2 : isoCurve ε (e x) (r / 2) = isoCurve ε (e x) 0 := by rw [← h1, isoCurve_zero]
    have := isoCurve_injective hε hd h2
    linarith
  · rw [Set.uIcc_of_le hr2]
    exact (e.continuousOn_symm.comp hcur.continuousOn fun s hs => (hmem s hs).1)
  · rw [Set.uIcc_of_le hr2] at ht
    refine ⟨e.map_target (hmem t ht).1, ?_, (hmem t ht).2⟩
    rw [e.right_inv (hmem t ht).1]
    exact isoCurve_mem_isoLeaf ε (e x) t

/-- **An `ε`-arc below `δ` keeps the `(−ε)`-label**: its image lies in a fibre `· × {v}`. -/
theorem IsApexRadius.periodLabel_eq_of_isoArcBelow {ε : ℝ} (hε : ε ^ 2 = 1) {s₁ δ : ℝ}
    (h : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ) {x y : BiSusp L}
    (hxy : Δ.IsoArcBelow ε δ x y) :
    Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ y = Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ x := by
  obtain ⟨e, he, hd, c, a, b, hc, rfl, rfl, hall⟩ := hxy
  have hlab : ∀ t ∈ uIcc a b, isoLabelExt (-ε) (neg_sq_eq_one hε) (e (c t)) =
      isoLabelExt (-ε) (neg_sq_eq_one hε) (e (c a)) := fun t ht => by
    have hl := (hall t ht).2.1
    have hd' := isoLeaf_subset_deSitter hε hd hl
    have key := (mem_isoLeaf_iff_dsLabel hε ⟨_, hd⟩ ⟨_, hd'⟩).1 hl
    rw [isoLabelExt_of_deSitter _ ⟨_, hd'⟩, isoLabelExt_of_deSitter _ ⟨_, hd⟩]
    exact key
  exact h.periodLabel_eq_of_arc he isPreconnected_uIcc hc (fun t ht => (hall t ht).1)
    (fun t ht => Δ.notMem_poles_of_mem_source he (hall t ht).1) (fun t ht => (hall t ht).2.2)
    hlab left_mem_uIcc right_mem_uIcc

/-- **The leaves of the `ε`-foliation of the tube go to fibres**: the transitive closure of the
`ε`-arcs below `δ` keeps the `(−ε)`-component. -/
theorem IsApexRadius.periodLabel_eq_of_transGen {ε : ℝ} (hε : ε ^ 2 = 1) {s₁ δ : ℝ}
    (h : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ) {x y : BiSusp L}
    (hxy : Relation.TransGen (Δ.IsoArcBelow ε δ) x y) :
    Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ y = Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ x := by
  induction hxy with
  | single h1 => exact h.periodLabel_eq_of_isoArcBelow hε h1
  | tail _ h2 ih => exact (h.periodLabel_eq_of_isoArcBelow hε h2).trans ih

/-- **The class of `p̄`** (`T-bbs-ds-isotropic-apex-leaf`: `{p̄} ∪ apexSeg ε`) **goes to the fibre
of `ι_{−ε} p`** below `δ`. -/
theorem IsApexRadius.periodLabel_of_mem_apexSeg {ε : ℝ} (hε : ε ^ 2 = 1) {s₁ δ : ℝ}
    (h : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ) {x : BiSusp L} (hx : x ∈ Δ.apexSeg ε)
    (hδ : BiSusp.ht x ≤ δ) :
    Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ x = isoLabelExt (-ε) (neg_sq_eq_one hε) C.pt := by
  have hp := h.pt_mem
  obtain ⟨-, e, he, hxe, hl⟩ := hx
  obtain ⟨A, hA⟩ := h.exists_periodLabel_eq_smul he hxe (Δ.notMem_poles_of_mem_source he hxe) hδ
  have hd' := isoLeaf_subset_deSitter hε hp hl
  have key := (mem_isoLeaf_iff_dsLabel hε ⟨_, hp⟩ ⟨_, hd'⟩).1 hl
  rw [hA, isoLabelExt_of_deSitter _ ⟨_, hd'⟩]
  rw [key, ← isoLabelExt_of_deSitter _ ⟨_, hp⟩, ← isoLabelExt_smul _ _
    (mem_closedDS_of_mem_deSitter hp), gammaP_smul_pt]

/-! ## 7. Degree `2`: a period starting at a `Γ_p`-fixed direction develops once onto `ℓ(p)` -/

/-- A lift `g ∈ G̃` with a fixed point moves no point by a nonzero even integer. -/
theorem gtilde_two_mul_eq_zero {g : GTilde} (hg : ∃ x, g x = x) {y : ℝ} {m : ℤ}
    (h : g y = y + 2 * m) : m = 0 := by
  obtain ⟨x₀, hx₀⟩ := hg
  set j := ⌊y - x₀⌋
  have hj1 : x₀ + j ≤ y := by have := Int.floor_le (y - x₀); linarith
  have hj2 : y < x₀ + j + 1 := by have := Int.lt_floor_add_one (y - x₀); linarith
  have g1 : g (x₀ + j) = x₀ + j := by rw [GTilde.map_add_int, hx₀]
  have g2 : g (x₀ + ((j + 1 : ℤ) : ℝ)) = x₀ + ((j + 1 : ℤ) : ℝ) := by rw [GTilde.map_add_int, hx₀]
  push_cast at g2
  have m1 := (GTilde.strictMono g).monotone hj1
  have m2 := (GTilde.strictMono g).monotone hj2.le
  rw [g1, h] at m1
  rw [show x₀ + (j : ℝ) + 1 = x₀ + ((j : ℝ) + 1) by ring, g2, h] at m2
  have a1 : (-1 : ℝ) < 2 * m := by linarith
  have a2 : (2 : ℝ) * m ≤ 1 := by linarith
  have b1 : -1 < 2 * m := by exact_mod_cast a1
  have b2 : 2 * m ≤ 1 := by exact_mod_cast a2
  omega

variable (Δ) in
/-- **Degree `2` read on the lift of `Δ.d`**: an injective, surjective continuous lift `D` of the
developing map through `linkCover`, increasing by `2` over a period starting at a `Γ_p`-fixed
direction (or decreasing by `2`, for the reversed orientation). -/
theorem exists_lift_of_degree_two (hdeg : C.linkType.degree = 2) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D : ℝ → ℝ), Continuous D ∧ Function.Surjective D ∧
      (∀ s, linkCover C.pt θ (D s) = Δ.d s) ∧
      ((StrictMono D ∧ ∀ s₀, (∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀) → D (s₀ + 1) = D s₀ + 2) ∨
        (StrictAnti D ∧
          ∀ s₀, (∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀) → D (s₀ + 1) = D s₀ - 2)) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent (p := C.pt)
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have hk : (1 : ℤ) ≤ C.linkType.degree := by rw [hdeg]; norm_num
  have hcover : ∀ s₀, (∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀) →
      ∃ n : ℤ, f (D s₀) = D s₀ + 2 * n := fun s₀ hfix => by
    have e : linkCover C.pt θ (D s₀) = linkCover C.pt θ (f (D s₀)) := by
      rw [← hf, hD, hD, Δ.d_add_one, hfix]
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 e
    exact ⟨n, hn⟩
  refine ⟨θ, D, hDc, ?_, hD, ?_⟩
  · rcases Δ.isLiftedDev_or hDc hD hf with hA | hB
    · obtain ⟨g, hg, hfg, -, -⟩ := hA.exists_of_one_le_degree hθ hk
      exact Set.range_eq_univ.1 (hA.range_eq_univ (by rw [hdeg]; norm_num) hg hfg)
    · obtain ⟨g, hg, hfg, -, -⟩ := hB.exists_of_one_le_degree hθ hk
      have := Set.range_eq_univ.1 (hB.range_eq_univ (by rw [hdeg]; norm_num) hg hfg)
      intro y
      obtain ⟨s, hs⟩ := this y
      exact ⟨-s, hs⟩
  · rcases Δ.isLiftedDev_or hDc hD hf with hA | hB
    · obtain ⟨g, hg, hfg, -, -⟩ := hA.exists_of_one_le_degree hθ hk
      rw [hdeg] at hfg
      refine Or.inl ⟨hA.2.2.1, fun s₀ hfix => ?_⟩
      obtain ⟨n, hn⟩ := hcover s₀ hfix
      have hgy : g (D s₀) = D s₀ + 2 * ((n - 1 : ℤ) : ℝ) := by
        have := hn
        rw [hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply] at this
        push_cast at this ⊢
        linarith
      have h0 := gtilde_two_mul_eq_zero hg hgy
      rw [hf, hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
      have : g (D s₀) = D s₀ := by rw [hgy, h0]; simp
      rw [this]; push_cast; ring
    · obtain ⟨g, hg, hfg, -, -⟩ := hB.exists_of_one_le_degree hθ hk
      rw [hdeg] at hfg
      have hanti : StrictAnti D := fun a b hab => by
        have := hB.2.2.1 (neg_lt_neg hab)
        simpa only [Function.comp_apply, neg_neg] using this
      refine Or.inr ⟨hanti, fun s₀ hfix => ?_⟩
      obtain ⟨n, hn⟩ := hcover s₀ hfix
      have hfi : f = (GTilde.delta ^ (2 : ℤ) * g)⁻¹ := by rw [← hfg, inv_inv]
      have hginv : ∃ x, (g⁻¹ : GTilde) x = x := by
        obtain ⟨x, hx⟩ := hg
        refine ⟨x, ?_⟩
        have := GTilde.inv_apply_apply g x
        rwa [hx] at this
      -- f y = g⁻¹ (y − 2)
      have hfy : ∀ y, f y = (g⁻¹ : GTilde) y - 2 := fun y => by
        rw [hfi, mul_inv_rev, GTilde.coe_mul_apply, ← zpow_neg, GTilde.delta_zpow_apply]
        have := GTilde.map_add_int (g⁻¹ : GTilde) y (-2)
        push_cast at this ⊢
        linarith [this]
      have hgy : (g⁻¹ : GTilde) (D s₀) = D s₀ + 2 * ((n + 1 : ℤ) : ℝ) := by
        rw [hfy] at hn
        rw [Int.cast_add, Int.cast_one]
        linarith
      have h0 := gtilde_two_mul_eq_zero hginv hgy
      rw [hf, hfy, hgy, show n + 1 = 0 from h0]
      push_cast; ring

/-- **Degree `2`: a period starting at a `Γ_p`-fixed direction develops injectively.** -/
theorem injOn_d_of_degree_two (hdeg : C.linkType.degree = 2) {s₀ : ℝ}
    (hfix : ∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀) : InjOn Δ.d (Ico s₀ (s₀ + 1)) := by
  obtain ⟨θ, D, -, -, hD, hmono⟩ := Δ.exists_lift_of_degree_two hdeg
  intro a ha b hb hab
  have e : linkCover C.pt θ (D a) = linkCover C.pt θ (D b) := by rw [hD, hD, hab]
  obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 e
  rcases hmono with ⟨hm, h2⟩ | ⟨hm, h2⟩
  · have e2 := h2 s₀ hfix
    have a1 := hm.monotone ha.1
    have a2 := hm ha.2
    have b1 := hm.monotone hb.1
    have b2 := hm hb.2
    have hn0 : n = 0 := by
      have c1 : (-1 : ℝ) < n := by linarith
      have c2 : (n : ℝ) < 1 := by linarith
      have : -1 < n := by exact_mod_cast c1
      have : n < 1 := by exact_mod_cast c2
      omega
    rw [hn0] at hn
    exact hm.injective (by rw [hn]; simp)
  · have e2 := h2 s₀ hfix
    have a1 := hm.antitone ha.1
    have a2 := hm ha.2
    have b1 := hm.antitone hb.1
    have b2 := hm hb.2
    have hn0 : n = 0 := by
      have c1 : (-1 : ℝ) < n := by linarith
      have c2 : (n : ℝ) < 1 := by linarith
      have : -1 < n := by exact_mod_cast c1
      have : n < 1 := by exact_mod_cast c2
      omega
    rw [hn0] at hn
    exact hm.injective (by rw [hn]; simp)

/-- **Degree `2`: every direction is developed.** -/
theorem surjective_d_of_degree_two (hdeg : C.linkType.degree = 2) : Function.Surjective Δ.d := by
  obtain ⟨θ, D, -, hDs, hD, -⟩ := Δ.exists_lift_of_degree_two hdeg
  intro σ
  obtain ⟨y, hy⟩ := linkCover_surjective C.pt θ σ
  obtain ⟨s, hs⟩ := hDs y
  exact ⟨s, by rw [← hD, hs, hy]⟩

/-! ## 8. The chart data, and the side pattern of a point -/

variable (Δ) in
/-- **The data of the apex chart** at a space-like `p`: the two seams (a `(−ε)`-isotropic point `s₀`
for the `ε`-label, the first `ε`-isotropic point `s₁` after it for the `(−ε)`-label), a common good
radius `δ`, and the side property below `δ` (`GX.eventually_minkB_isoDir_side`). -/
structure ApexChartData (ε : ℝ) (hε : ε ^ 2 = 1) (s₀ s₁ δ : ℝ) : Prop where
  r₀ : Δ.IsApexRadius ε hε s₀ δ
  r₁ : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ
  seam₀ : Δ.IsSeam ε s₀
  seam₁ : Δ.IsSeam (-ε) s₁
  lt₀ : s₀ < s₁
  lt₁ : s₁ < s₀ + 1
  first : ∀ s ∈ Ico s₀ s₁, Δ.d s ∉ isoLinkDirs ε C.pt
  side : ∀ s ∈ Icc s₀ (s₀ + 1), ∀ t ∈ Ioc 0 δ,
    (∃ c : ℝ, 0 < c ∧ Causal.Flat.minkB (isoDir ε ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄))
        (C.pt : 𝕄) = -c * Causal.Flat.minkB ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄)
          (isoDir ε (C.pt : 𝕄))) ∧
    (∃ c : ℝ, 0 < c ∧ Causal.Flat.minkB (isoDir (-ε) ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄))
        (C.pt : 𝕄) = -c * Causal.Flat.minkB ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄)
          (isoDir (-ε) (C.pt : 𝕄)))

variable {ε : ℝ} {hε : ε ^ 2 = 1} {s₀ s₁ δ : ℝ}

/-- **The side pattern of a regular point**: `sign B(Φ₁, p) = −sign B(w(s), n₋)` and
`sign B(Φ₂, p) = −sign B(w(s), n₊)`, for `s` in the period `[s₀, s₀ + 1)`. -/
theorem ApexChartData.sign_pattern (h : Δ.ApexChartData ε hε s₀ s₁ δ) {s : ℝ}
    (hs : s ∈ Ico s₀ (s₀ + 1)) (t : Icc (0 : ℝ) Real.pi) (ht0 : 0 < (t : ℝ)) (htδ : (t : ℝ) ≤ δ) :
    SignType.sign (Causal.Flat.minkB
        ((((Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t)).1 : HS 2)) : 𝕄) (C.pt : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir (-ε) (C.pt : 𝕄))) ∧
    SignType.sign (Causal.Flat.minkB
        ((((Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t)).2 : HS 2)) : 𝕄) (C.pt : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) := by
  have hp := h.r₀.pt_mem
  have hq := minkQ_pos_of_mem_deSitter hp
  have htπ : (t : ℝ) < Real.pi := by linarith [h.r₀.le, Real.pi_pos]
  have htm : (t : ℝ) ∈ Icc 0 δ := ⟨t.2.1, htδ⟩
  set y := arcPt C.pt (Δ.vlift s) t
  have hy := h.r₀.arcPt_mem s htm
  have hyc := mem_closedDS_of_mem_deSitter hy
  obtain ⟨⟨c₁, hc₁, e₁⟩, ⟨c₂, hc₂, e₂⟩⟩ := h.side s ⟨hs.1, hs.2.le⟩ t ⟨ht0, htδ⟩
  obtain ⟨a₁, ha₁, f₁⟩ := minkB_arcPt (p := C.pt) (Δ.tpMk_vlift_ne s) ht0 htπ
    (isIsoNull_isoDir hε hq).2.2.2
  obtain ⟨a₂, ha₂, f₂⟩ := minkB_arcPt (p := C.pt) (Δ.tpMk_vlift_ne s) ht0 htπ
    (isIsoNull_isoDir (neg_sq_eq_one hε) hq).2.2.2
  -- the `ε`-label: vector `isoDir (−ε) y`
  have L1 : SignType.sign (Causal.Flat.minkB ((isoLabelExt ε hε y : HS 2) : 𝕄) (C.pt : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir (-ε) (C.pt : 𝕄))) := by
    rw [coe_isoLabelExt hε hyc]
    refine sign_eq_neg_of_eq_neg_mul (mul_pos hc₂ ha₂) ?_
    rw [e₂, f₂]; ring
  -- the `(−ε)`-label: vector `isoDir ε y`
  have L2 : SignType.sign (Causal.Flat.minkB ((isoLabelExt (-ε) (neg_sq_eq_one hε) y : HS 2) : 𝕄)
      (C.pt : 𝕄)) = -SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) := by
    rw [coe_isoLabelExt (neg_sq_eq_one hε) hyc, neg_neg]
    refine sign_eq_neg_of_eq_neg_mul (mul_pos hc₁ ha₁) ?_
    rw [e₁, f₁]; ring
  rcases lt_or_ge s s₁ with hs1 | hs1
  · rw [apexLabelPair_mk_of_lt h.r₀ h.r₁ h.lt₁ ⟨hs.1, hs1⟩ t htδ]
    refine ⟨L1, ?_⟩
    obtain ⟨c, hc, hcB⟩ := minkB_gammaP_smul Δ.hol
      ((isoLabelExt (-ε) (neg_sq_eq_one hε) y : HS.piece 2 .bdPlus) : HS 2)
    simp only [coe_smul_piece]
    rw [hcB, sign_mul, sign_pos hc, one_mul, L2]
  · rw [apexLabelPair_mk_of_le h.r₀ h.r₁ h.lt₀.le ⟨hs1, hs.2⟩ t htδ]
    exact ⟨L1, L2⟩

theorem div_pos_of_sign_eq {a b : ℝ} (h : SignType.sign a = SignType.sign b) (hb : b ≠ 0) :
    0 < a / b := by
  rcases lt_or_gt_of_ne hb with hb | hb
  · rw [sign_neg hb, sign_eq_neg_one_iff] at h
    exact div_pos_of_neg_of_neg h hb
  · rw [sign_pos hb, sign_eq_one_iff] at h
    exact div_pos h hb

/-- **The core of the injectivity**: a point of the twisted quadrant `[s₀, s₁)` and a point of
`[s₁, s₀ + 1)` never have the same side pattern. -/
theorem ApexChartData.sign_ne (hdeg : C.linkType.degree = 2) (h : Δ.ApexChartData ε hε s₀ s₁ δ)
    {s s' : ℝ} (hs : s ∈ Ico s₀ s₁) (hs' : s' ∈ Ico s₁ (s₀ + 1)) :
    SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) ≠
        SignType.sign (Causal.Flat.minkB (Δ.vlift s') (isoDir ε (C.pt : 𝕄))) ∨
      SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir (-ε) (C.pt : 𝕄))) ≠
        SignType.sign (Causal.Flat.minkB (Δ.vlift s') (isoDir (-ε) (C.pt : 𝕄))) := by
  have hp := h.r₀.pt_mem
  set n₁ := isoDir ε (C.pt : 𝕄)
  set n₂ := isoDir (-ε) (C.pt : 𝕄)
  set σ₁ : ℝ → ℝ := fun r => Causal.Flat.minkB (Δ.vlift r) n₁ with hσ₁
  set σ₂ : ℝ → ℝ := fun r => Causal.Flat.minkB (Δ.vlift r) n₂ with hσ₂
  have hc₁ : Continuous σ₁ := (continuous_minkB_left n₁).comp Δ.continuous_vlift
  have hc₂ : Continuous σ₂ := (continuous_minkB_left n₂).comp Δ.continuous_vlift
  have hfix₀ : ∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀ := fun A =>
    smul_eq_of_mem_isoLinkDirs (neg_sq_eq_one hε) hp h.seam₀ A
  have hinj := Δ.injOn_d_of_degree_two hdeg hfix₀
  have iff₂ : ∀ r, σ₂ r = 0 ↔ Δ.d r ∈ isoLinkDirs (-ε) C.pt := fun r => by
    rw [← Δ.dirOf_vlift r]; exact minkB_isoDir_neg_eq_zero_iff hε hp (Δ.tpMk_vlift_ne r)
  have iff₁ : ∀ r, σ₁ r = 0 ↔ Δ.d r ∈ isoLinkDirs ε C.pt := fun r => by
    have := minkB_isoDir_neg_eq_zero_iff (neg_sq_eq_one hε) hp (Δ.tpMk_vlift_ne r)
    rw [neg_neg] at this; rw [← Δ.dirOf_vlift r]; exact this
  have F1 : ∀ r ∈ Ico s₀ s₁, σ₁ r ≠ 0 := fun r hr h0 => h.first r hr ((iff₁ r).1 h0)
  have F2 : σ₂ s₀ = 0 := (iff₂ s₀).2 h.seam₀
  have hs₁ε : Δ.d s₁ ∈ isoLinkDirs ε C.pt := by
    have := h.seam₁; unfold IsSeam at this; rwa [neg_neg] at this
  have G1 : σ₁ s₁ = 0 := (iff₁ s₁).2 hs₁ε
  have G2 : σ₂ s₁ ≠ 0 := fun h0 =>
    Set.disjoint_left.1 (disjoint_isoLinkDirs hε hp) hs₁ε ((iff₂ s₁).1 h0)
  have hN := minkB_isoDir_neg_ne_zero hε hp
  -- the two `(−ε)`-isotropic points of the period have opposite `σ₁`-signs
  have opp : ∀ r ∈ Ico s₀ (s₀ + 1), σ₂ r = 0 → r ≠ s₀ →
      SignType.sign (σ₁ r) = -SignType.sign (σ₁ s₀) := fun r hr h0 hne => by
    have hdr := (iff₂ r).1 h0
    have hd0 := h.seam₀
    unfold IsSeam at hd0
    have hne' : Δ.d r ≠ Δ.d s₀ := fun he => hne (hinj hr ⟨le_rfl, by linarith⟩ he)
    have m₀ := minkB_of_mem_isoLinkDirs_neg hε hp (Δ.tpMk_vlift_ne s₀)
    have m₁ := minkB_of_mem_isoLinkDirs_neg hε hp (Δ.tpMk_vlift_ne r)
    rw [Δ.dirOf_vlift] at m₀ m₁
    rcases hdr with hr' | hr' <;> rcases hd0 with h0' | h0'
    · exact absurd (hr'.trans h0'.symm) hne'
    · obtain ⟨b, hb, eb⟩ := m₁.1 hr'
      obtain ⟨b', hb', eb'⟩ := m₀.2 (mem_singleton_iff.1 h0')
      show SignType.sign (Causal.Flat.minkB _ _) = -SignType.sign (Causal.Flat.minkB _ _)
      rw [eb, eb', sign_mul, sign_mul, sign_pos hb, sign_neg hb']
      simp
    · obtain ⟨b, hb, eb⟩ := m₁.2 (mem_singleton_iff.1 hr')
      obtain ⟨b', hb', eb'⟩ := m₀.1 h0'
      show SignType.sign (Causal.Flat.minkB _ _) = -SignType.sign (Causal.Flat.minkB _ _)
      rw [eb, eb', sign_mul, sign_mul, sign_neg hb, sign_pos hb']
      simp
    · exact absurd ((mem_singleton_iff.1 hr').trans (mem_singleton_iff.1 h0').symm) hne'
  have self_neg : ∀ a : SignType, a = -a → a = 0 := by decide
  have hs₀1 : s₀ ∈ Ico s₀ s₁ := ⟨le_rfl, h.lt₀⟩
  have F5 : ∀ r ∈ Ioc s₀ s₁, σ₂ r ≠ 0 := fun r hr h0 => by
    rcases eq_or_lt_of_le hr.2 with hr1 | hr1
    · exact G2 (hr1 ▸ h0)
    · have e := opp r ⟨hr.1.le, by linarith [h.lt₁]⟩ h0 hr.1.ne'
      have e' := sign_eq_of_ne_zero_on isPreconnected_Ico hc₁.continuousOn F1 ⟨hr.1.le, hr1⟩ hs₀1
      rw [e'] at e
      exact F1 s₀ hs₀1 (sign_eq_zero_iff.1 (self_neg _ e))
  by_contra hcon
  push Not at hcon
  obtain ⟨e1, e2⟩ := hcon
  change SignType.sign (σ₁ s) = SignType.sign (σ₁ s') at e1
  change SignType.sign (σ₂ s) = SignType.sign (σ₂ s') at e2
  have hs'0 : s' ≠ s₀ := by linarith [hs'.1, h.lt₀]
  have hs'P : s' ∈ Ico s₀ (s₀ + 1) := ⟨by linarith [hs'.1, h.lt₀], hs'.2⟩
  rcases eq_or_lt_of_le hs.1 with hss | hss
  · subst hss
    rw [F2, sign_zero, eq_comm, sign_eq_zero_iff] at e2
    have e := opp s' hs'P e2 hs'0
    rw [← e1] at e
    exact F1 _ hs₀1 (sign_eq_zero_iff.1 (self_neg _ e))
  · have sgn1 : SignType.sign (σ₁ s₀) = SignType.sign (σ₁ s) :=
      sign_eq_of_ne_zero_on isPreconnected_Ico hc₁.continuousOn F1 hs₀1 hs
    have sgn2 : SignType.sign (σ₂ s₁) = SignType.sign (σ₂ s) :=
      sign_eq_of_ne_zero_on isPreconnected_Ioc hc₂.continuousOn F5 ⟨h.lt₀, le_rfl⟩ ⟨hss, hs.2.le⟩
    have hA : σ₁ s' ≠ 0 := fun h0 => by
      rw [h0, sign_zero, sign_eq_zero_iff] at e1; exact F1 s hs e1
    have hB : σ₂ s' ≠ 0 := fun h0 => by
      rw [h0, sign_zero, sign_eq_zero_iff] at e2; exact F5 s ⟨hss, hs.2.le⟩ e2
    set φ : ℝ → ℝ := fun r => σ₂ r * σ₁ s' - σ₂ s' * σ₁ r with hφ
    have hφc : Continuous φ := (hc₂.mul continuous_const).sub (continuous_const.mul hc₁)
    have φ0 : φ s₀ = -(σ₂ s' * σ₁ s₀) := by simp only [hφ, F2]; ring
    have φ1 : φ s₁ = σ₂ s₁ * σ₁ s' := by simp only [hφ, G1]; ring
    have hneg : φ s₀ * φ s₁ < 0 := by
      have hsg : SignType.sign (φ s₀ * φ s₁) = -1 := by
        rw [φ0, φ1, sign_mul, Left.sign_neg, sign_mul, sign_mul, sgn1, sgn2, e1, e2]
        have ha := sign_ne_zero.2 hA
        have hb := sign_ne_zero.2 hB
        revert ha hb
        generalize SignType.sign (σ₁ s') = A
        generalize SignType.sign (σ₂ s') = B
        decide +revert
      exact sign_eq_neg_one_iff.1 hsg
    have h0mem : (0 : ℝ) ∈ uIcc (φ s₀) (φ s₁) := by
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
      · exact Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
    obtain ⟨r, hr, hφr⟩ := intermediate_value_uIcc hφc.continuousOn h0mem
    rw [Set.uIcc_of_le h.lt₀.le] at hr
    have hr0 : r ≠ s₀ := fun he => by
      rw [he] at hφr; exact (mul_neg_iff.1 hneg).elim (fun h => h.1.ne' hφr) (fun h => h.1.ne hφr)
    have hr1 : r ≠ s₁ := fun he => by
      rw [he] at hφr; exact (mul_neg_iff.1 hneg).elim (fun h => h.2.ne hφr) (fun h => h.2.ne' hφr)
    have hrI : r ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), lt_of_le_of_ne hr.2 hr1⟩
    have sr1 : SignType.sign (σ₁ s') = SignType.sign (σ₁ r) := by
      rw [← e1, ← sgn1]
      exact sign_eq_of_ne_zero_on isPreconnected_Ico hc₁.continuousOn F1 hs₀1 ⟨hrI.1.le, hrI.2⟩
    have sr2 : SignType.sign (σ₂ s') = SignType.sign (σ₂ r) := by
      rw [← e2]
      exact sign_eq_of_ne_zero_on isPreconnected_Ioc hc₂.continuousOn F5 ⟨hss, hs.2.le⟩
        ⟨hrI.1, hrI.2.le⟩
    have hr1' : σ₁ r ≠ 0 := F1 r ⟨hrI.1.le, hrI.2⟩
    set c := σ₁ s' / σ₁ r
    have hc : 0 < c := div_pos_of_sign_eq sr1 hr1'
    have h₁ : σ₁ s' = c * σ₁ r := by simp only [c]; field_simp
    have h₂ : σ₂ s' = c * σ₂ r := by
      simp only [c]
      have : σ₂ r * σ₁ s' - σ₂ s' * σ₁ r = 0 := hφr
      field_simp
      linear_combination -this
    have hdir := dirOf_eq_of_minkB_isoDir hε hp (Δ.tpMk_vlift_ne r) hc h₁ h₂
    rw [Δ.dirOf_vlift, Δ.dirOf_vlift] at hdir
    have := hinj hs'P ⟨hrI.1.le, by linarith [hrI.2, h.lt₁]⟩ hdir
    linarith [hs'.1, hrI.2]

/-! ## 9. Injectivity -/

/-- Two points of `dS²` with the same two labels are equal. -/
theorem eq_of_isoLabelExt_eq (hε : ε ^ 2 = 1) {y y' : HS 2} (hy : y ∈ HS.piece 2 .deSitter)
    (hy' : y' ∈ HS.piece 2 .deSitter) (h1 : isoLabelExt ε hε y = isoLabelExt ε hε y')
    (h2 : isoLabelExt (-ε) (neg_sq_eq_one hε) y = isoLabelExt (-ε) (neg_sq_eq_one hε) y') :
    y = y' := by
  rw [isoLabelExt_of_deSitter hε ⟨y, hy⟩, isoLabelExt_of_deSitter hε ⟨y', hy'⟩] at h1
  rw [isoLabelExt_of_deSitter _ ⟨y, hy⟩, isoLabelExt_of_deSitter _ ⟨y', hy'⟩] at h2
  have e := dsOfPair_dsLabel hε ⟨y, hy⟩
  have e' := dsOfPair_dsLabel hε ⟨y', hy'⟩
  have harg : (⟨(dsLabel ε hε ⟨y, hy⟩, dsLabel (-ε) (neg_sq_eq_one hε) ⟨y, hy⟩),
      dsLabel_ne hε ⟨y, hy⟩⟩ : {q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // q.1 ≠ q.2}) =
      ⟨(dsLabel ε hε ⟨y', hy'⟩, dsLabel (-ε) (neg_sq_eq_one hε) ⟨y', hy'⟩),
        dsLabel_ne hε ⟨y', hy'⟩⟩ := Subtype.ext (Prod.ext h1 h2)
  have := congrArg Subtype.val (e.symm.trans ((congrArg (dsOfPair ε hε) harg).trans e'))
  exact this

/-- Every point of height `≤ δ < π` is `p̄` or `[E s, t]` with `s` in the period `[s₀, s₀ + 1)`
and `0 < t ≤ δ`. -/
theorem exists_rep_of_ht_le (s₀ : ℝ) {x : BiSusp L} (hx : BiSusp.ht x ≤ δ) :
    x = C.apexNorth ∨ ∃ s ∈ Ico s₀ (s₀ + 1), ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧
      (t : ℝ) ≤ δ ∧ x = BiSusp.mk (Δ.E s) t := by
  obtain ⟨s, t, ht, rfl⟩ := Δ.exists_eq_mk x
  rw [← ht] at hx
  set s' := s₀ + Int.fract (s - s₀)
  have hEs : Δ.E s' = Δ.E s := by
    have : s' = s + ((-⌊s - s₀⌋ : ℤ) : ℝ) := by simp only [s', Int.fract]; push_cast; ring
    rw [this, Δ.periodic.add_int]
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · left
    have : t = ⟨0, le_rfl, Real.pi_pos.le⟩ := Subtype.ext h0.symm
    rw [this, mk_zero_eq_apexNorth]
  · right
    exact ⟨s', ⟨by linarith [Int.fract_nonneg (s - s₀)], by linarith [Int.fract_lt_one (s - s₀)]⟩,
      t, h0, hx, by rw [hEs]⟩

/-- **The apex chart is injective** on `{ht ≤ δ}` (degree `2`). -/
theorem ApexChartData.injOn (hdeg : C.linkType.degree = 2) (h : Δ.ApexChartData ε hε s₀ s₁ δ) :
    InjOn (Δ.apexLabelPair ε hε s₀ s₁ δ) {x | BiSusp.ht x ≤ δ} := by
  have hp := h.r₀.pt_mem
  have hq := minkQ_pos_of_mem_deSitter hp
  have hfix₀ : ∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀ := fun A =>
    smul_eq_of_mem_isoLinkDirs (neg_sq_eq_one hε) hp h.seam₀ A
  have hinj := Δ.injOn_d_of_degree_two hdeg hfix₀
  have hpc := mem_closedDS_of_mem_deSitter hp
  -- the pattern of `p̄` is `(0, 0)`
  have apex1 : Causal.Flat.minkB ((((Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth).1 : HS 2)) : 𝕄)
      (C.pt : 𝕄) = 0 := by
    rw [apexLabelPair_apexNorth, coe_isoLabelExt hε hpc, Causal.Flat.minkB_comm]
    exact (isIsoNull_isoDir (neg_sq_eq_one hε) hq).2.2.2
  have apex2 : Causal.Flat.minkB ((((Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth).2 : HS 2)) : 𝕄)
      (C.pt : 𝕄) = 0 := by
    rw [apexLabelPair_apexNorth, coe_isoLabelExt _ hpc, neg_neg, Causal.Flat.minkB_comm]
    exact (isIsoNull_isoDir hε hq).2.2.2
  -- a regular point has a nonzero pattern
  have regnz : ∀ s, Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄)) ≠ 0 ∨
      Causal.Flat.minkB (Δ.vlift s) (isoDir (-ε) (C.pt : 𝕄)) ≠ 0 := fun s => by
    by_contra hc
    push Not at hc
    have h1 := (minkB_isoDir_neg_eq_zero_iff (neg_sq_eq_one hε) hp (Δ.tpMk_vlift_ne s)).1
      (by rw [neg_neg]; exact hc.1)
    have h2 := (minkB_isoDir_neg_eq_zero_iff hε hp (Δ.tpMk_vlift_ne s)).1 hc.2
    rw [neg_neg] at h1
    exact Set.disjoint_left.1 (disjoint_isoLinkDirs hε hp) h1 h2
  have hpat_apex : ∀ s ∈ Ico s₀ (s₀ + 1), ∀ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) ≤ δ →
      Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t) ≠
        Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth := fun s hs t ht0 htδ he => by
    obtain ⟨P1, P2⟩ := h.sign_pattern hs t ht0 htδ
    have nz : ∀ a : SignType, 0 = -a → a = 0 := by decide
    rw [he, apex1, sign_zero] at P1
    rw [he, apex2, sign_zero] at P2
    replace P1 := sign_eq_zero_iff.1 (nz _ P1)
    replace P2 := sign_eq_zero_iff.1 (nz _ P2)
    rcases regnz s with h1 | h1
    · exact h1 P2
    · exact h1 P1
  intro x hx x' hx' hΦ
  rcases Δ.exists_rep_of_ht_le s₀ hx with rfl | ⟨s, hs, t, ht0, htδ, rfl⟩ <;>
    rcases Δ.exists_rep_of_ht_le s₀ hx' with rfl | ⟨s', hs', t', ht0', htδ', rfl⟩
  · rfl
  · exact absurd hΦ.symm (hpat_apex s' hs' t' ht0' htδ')
  · exact absurd hΦ (hpat_apex s hs t ht0 htδ)
  -- both regular
  have htπ : (t : ℝ) < Real.pi := by linarith [h.r₀.le, Real.pi_pos]
  have htπ' : (t' : ℝ) < Real.pi := by linarith [h.r₀.le, Real.pi_pos]
  set y := arcPt C.pt (Δ.vlift s) t
  set y' := arcPt C.pt (Δ.vlift s') t'
  have hy := h.r₀.arcPt_mem s ⟨t.2.1, htδ⟩
  have hy' := h.r₀.arcPt_mem s' ⟨t'.2.1, htδ'⟩
  -- the labels of `y` and `y'` agree
  have hlab : isoLabelExt ε hε y = isoLabelExt ε hε y' ∧
      isoLabelExt (-ε) (neg_sq_eq_one hε) y = isoLabelExt (-ε) (neg_sq_eq_one hε) y' := by
    have P := h.sign_pattern hs t ht0 htδ
    have P' := h.sign_pattern hs' t' ht0' htδ'
    rw [hΦ] at P
    have e1 := neg_inj.1 (P.1.symm.trans P'.1)
    have e2 := neg_inj.1 (P.2.symm.trans P'.2)
    rcases lt_or_ge s s₁ with hl | hl <;> rcases lt_or_ge s' s₁ with hl' | hl'
    · rw [apexLabelPair_mk_of_lt h.r₀ h.r₁ h.lt₁ ⟨hs.1, hl⟩ t htδ,
        apexLabelPair_mk_of_lt h.r₀ h.r₁ h.lt₁ ⟨hs'.1, hl'⟩ t' htδ'] at hΦ
      exact ⟨congrArg Prod.fst hΦ, smul_left_cancel _ (congrArg Prod.snd hΦ)⟩
    · rcases h.sign_ne hdeg ⟨hs.1, hl⟩ ⟨hl', hs'.2⟩ with hc | hc
      · exact absurd e2 hc
      · exact absurd e1 hc
    · rcases h.sign_ne hdeg ⟨hs'.1, hl'⟩ ⟨hl, hs.2⟩ with hc | hc
      · exact absurd e2.symm hc
      · exact absurd e1.symm hc
    · rw [apexLabelPair_mk_of_le h.r₀ h.r₁ h.lt₀.le ⟨hl, hs.2⟩ t htδ,
        apexLabelPair_mk_of_le h.r₀ h.r₁ h.lt₀.le ⟨hl', hs'.2⟩ t' htδ'] at hΦ
      exact ⟨congrArg Prod.fst hΦ, congrArg Prod.snd hΦ⟩
  have hyy : y = y' := eq_of_isoLabelExt_eq hε hy hy' hlab.1 hlab.2
  have hd : Δ.d s = Δ.d s' := by
    rw [← Δ.dirOf_vlift, ← Δ.dirOf_vlift, ← dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s) ht0 htπ,
      ← dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s') ht0' htπ']
    exact congrArg (fun z : HS 2 => dirOf C.pt (z : 𝕄)) hyy
  have hss : s = s' := hinj hs hs' hd
  subst hss
  have htt : (t : ℝ) = t' := by
    rw [← arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s) ht0 htπ,
      ← arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s) ht0' htπ']
    exact congrArg (fun z : HS 2 => arcAngle C.pt (z : 𝕄) (Δ.vlift s)) hyy
  rw [Subtype.ext htt]

/-! ## 10. Existence of the chart data (degree `2`) -/

theorem continuous_d : Continuous Δ.d := Δ.dev.continuous Δ.periodic.isCoveringMap.continuous

variable (Δ) in
/-- **The chart data exist** at a space-like apex of degree `2`, with a radius below any bound. -/
theorem exists_apexChartData (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ s₀ s₁ δ, δ ≤ δ' ∧ Δ.ApexChartData ε hε s₀ s₁ δ := by
  have hε' := neg_sq_eq_one hε
  have hq := minkQ_pos_of_mem_deSitter hp
  have hsurj := Δ.surjective_d_of_degree_two hdeg
  -- the seam `s₀`
  obtain ⟨s₀, hs₀⟩ := hsurj (dirOf C.pt (isoDir (-ε) (C.pt : 𝕄)))
  have seam₀ : Δ.IsSeam ε s₀ := by unfold IsSeam; rw [hs₀]; exact Or.inl rfl
  have hfix₀ : ∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀ := fun A =>
    smul_eq_of_mem_isoLinkDirs hε' hp seam₀ A
  -- the first `ε`-isotropic point after `s₀`
  set Z := {s ∈ Icc s₀ (s₀ + 1) | Δ.d s ∈ isoLinkDirs ε C.pt} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter
    (((Set.finite_singleton _).insert _ : (isoLinkDirs ε C.pt).Finite).isClosed.preimage
      Δ.continuous_d)
  have hZne : Z.Nonempty := by
    obtain ⟨s, hs⟩ := hsurj (dirOf C.pt (isoDir ε (C.pt : 𝕄)))
    refine ⟨s + ((-⌊s - s₀⌋ : ℤ) : ℝ), ⟨?_, ?_⟩, ?_⟩
    · have := Int.floor_le (s - s₀); push_cast; linarith
    · have := Int.lt_floor_add_one (s - s₀); push_cast; linarith
    · rw [Δ.d_add_int, hs, smul_eq_of_mem_isoLinkDirs hε hp (Or.inl rfl)]
      exact Or.inl rfl
  have hZb : BddBelow Z := ⟨s₀, fun s hs => hs.1.1⟩
  set s₁ := sInf Z
  have hs₁Z : s₁ ∈ Z := hZc.csInf_mem hZne hZb
  have hdis := disjoint_isoLinkDirs hε hp
  have hs₁0 : s₁ ≠ s₀ := fun he => by
    have h1 := hs₁Z.2
    rw [he] at h1
    exact Set.disjoint_left.1 hdis h1 seam₀
  have hs₁1 : s₁ ≠ s₀ + 1 := fun he => by
    have h1 := hs₁Z.2
    rw [he, Δ.d_add_one, hfix₀] at h1
    exact Set.disjoint_left.1 hdis h1 seam₀
  have lt₀ : s₀ < s₁ := lt_of_le_of_ne hs₁Z.1.1 (Ne.symm hs₁0)
  have lt₁ : s₁ < s₀ + 1 := lt_of_le_of_ne hs₁Z.1.2 hs₁1
  have first : ∀ s ∈ Ico s₀ s₁, Δ.d s ∉ isoLinkDirs ε C.pt := fun s hs hd => by
    have : s₁ ≤ s := csInf_le hZb ⟨⟨hs.1, by linarith [hs.2]⟩, hd⟩
    linarith [hs.2]
  have seam₁ : Δ.IsSeam (-ε) s₁ := by unfold IsSeam; rw [neg_neg]; exact hs₁Z.2
  -- the radii
  obtain ⟨δ₀, hδ₀', r₀⟩ := exists_isApexRadius hε hp seam₀ hδ'
  obtain ⟨δ₁, hδ₁', r₁⟩ := exists_isApexRadius hε' hp seam₁ hδ'
  -- the side radius
  have hside := (eventually_minkB_isoDir_side hε hp).and (eventually_minkB_isoDir_side hε' hp)
  have hT : Tendsto (fun z : ℝ × ℝ => arcPt C.pt (Δ.vlift z.2) z.1)
      (𝓝 (0 : ℝ) ×ˢ 𝓟 (Icc s₀ (s₀ + 1))) (𝓝 C.pt) :=
    tendsto_arcPt_of_bounded (S := Prod.snd) (T := Prod.fst) Δ.continuous_vlift
      Δ.tpMk_vlift_ne ((eventually_principal.2 fun _ h => h).prod_inr _) tendsto_fst
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_prod_principal_iff.1 (hT hside))
  set δ := min (min δ₀ δ₁) (ε₁ / 2)
  have hδ0 : 0 < δ := lt_min (lt_min r₀.pos r₁.pos) (by linarith)
  have hδa : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ ε₁ / 2 := min_le_right _ _
  have r₀' := r₀.mono hδ0 hδa
  have r₁' := r₁.mono hδ0 hδb
  refine ⟨s₀, s₁, δ, hδa.trans hδ₀', r₀', r₁', seam₀, seam₁, lt₀, lt₁, first, fun s hs t ht => ?_⟩
  have hb := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]) s hs
  have hy := r₀'.arcPt_mem s ⟨ht.1.le, ht.2⟩
  exact ⟨hb.1 hy, hb.2 hy⟩

/-! ## 11. Openness at `p̄`, and the homeomorphism onto an open set -/

/-- **The side pattern of the labels of a developed point** of height `≤ δ`. -/
theorem ApexChartData.sign_labels_arcPt (h : Δ.ApexChartData ε hε s₀ s₁ δ) {s : ℝ}
    (hs : s ∈ Icc s₀ (s₀ + 1)) {t : ℝ} (ht0 : 0 < t) (htδ : t ≤ δ) :
    SignType.sign (Causal.Flat.minkB ((isoLabelExt ε hε (arcPt C.pt (Δ.vlift s) t) : HS 2) : 𝕄)
        (C.pt : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir (-ε) (C.pt : 𝕄))) ∧
    SignType.sign (Causal.Flat.minkB
        ((isoLabelExt (-ε) (neg_sq_eq_one hε) (arcPt C.pt (Δ.vlift s) t) : HS 2) : 𝕄)
        (C.pt : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) := by
  have hp := h.r₀.pt_mem
  have hq := minkQ_pos_of_mem_deSitter hp
  have htπ : t < Real.pi := by linarith [h.r₀.le, Real.pi_pos]
  have hy := h.r₀.arcPt_mem s ⟨ht0.le, htδ⟩
  have hyc := mem_closedDS_of_mem_deSitter hy
  obtain ⟨⟨c₁, hc₁, e₁⟩, ⟨c₂, hc₂, e₂⟩⟩ := h.side s hs t ⟨ht0, htδ⟩
  obtain ⟨a₁, ha₁, f₁⟩ := minkB_arcPt (p := C.pt) (Δ.tpMk_vlift_ne s) ht0 htπ
    (isIsoNull_isoDir hε hq).2.2.2
  obtain ⟨a₂, ha₂, f₂⟩ := minkB_arcPt (p := C.pt) (Δ.tpMk_vlift_ne s) ht0 htπ
    (isIsoNull_isoDir (neg_sq_eq_one hε) hq).2.2.2
  constructor
  · rw [coe_isoLabelExt hε hyc]
    refine sign_eq_neg_of_eq_neg_mul (mul_pos hc₂ ha₂) ?_
    rw [e₂, f₂]; ring
  · rw [coe_isoLabelExt (neg_sq_eq_one hε) hyc, neg_neg]
    refine sign_eq_neg_of_eq_neg_mul (mul_pos hc₁ ha₁) ?_
    rw [e₁, f₁]; ring

/-- **Degree `2`: the period `[s₀, s₀ + 1)` develops onto every direction.** -/
theorem exists_mem_Ico_d_eq (hdeg : C.linkType.degree = 2) {s₀ : ℝ}
    (hfix : ∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀) (σ : Link C.pt) :
    ∃ s ∈ Ico s₀ (s₀ + 1), Δ.d s = σ := by
  obtain ⟨θ, D, hDc, -, hD, hmono⟩ := Δ.exists_lift_of_degree_two hdeg
  obtain ⟨z, hz⟩ := linkCover_surjective C.pt θ σ
  have hc : ContinuousOn D (Icc s₀ (s₀ + 1)) := hDc.continuousOn
  have hle : s₀ ≤ s₀ + 1 := by linarith
  rcases hmono with ⟨-, h2⟩ | ⟨-, h2⟩
  · set n := ⌈(D s₀ - z) / 2⌉
    have h1 : D s₀ ≤ z + 2 * n := by
      have := Int.le_ceil ((D s₀ - z) / 2); linarith
    have h1' : z + 2 * n < D s₀ + 2 := by
      have := Int.ceil_lt_add_one ((D s₀ - z) / 2); linarith
    obtain ⟨s, hs, hDs⟩ := intermediate_value_Ico hle hc ⟨h1, by rw [h2 s₀ hfix]; exact h1'⟩
    exact ⟨s, hs, by rw [← hD, hDs, linkCover_add_two_mul, hz]⟩
  · set n := ⌊(D s₀ - z) / 2⌋
    have h1 : z + 2 * n ≤ D s₀ := by
      have := Int.floor_le ((D s₀ - z) / 2); linarith
    have h1' : D s₀ - 2 < z + 2 * n := by
      have := Int.lt_floor_add_one ((D s₀ - z) / 2); linarith
    obtain ⟨s, hs, hDs⟩ := intermediate_value_Ico' hle hc ⟨by rw [h2 s₀ hfix]; exact h1', h1⟩
    exact ⟨s, hs, by rw [← hD, hDs, linkCover_add_two_mul, hz]⟩

/-- **The image of the tube `{ht < δ}` is a neighbourhood of `Φ(p̄)`** (degree `2`): a pair near
`(ι_ε p, ι_{−ε} p)` is the label pair of a point `y₀` of `dS²` near `p`, and `(u, ρ⁻¹ v)` that of
a point `y₁`; `y₀` read over `[s₁, s₀ + 1)` or `y₁` read over `[s₀, s₁)` is a preimage, since the
two cannot fail together (`ApexChartData.sign_ne`). -/
theorem ApexChartData.eventually_mem_image (hdeg : C.linkType.degree = 2)
    (h : Δ.ApexChartData ε hε s₀ s₁ δ) :
    ∀ᶠ q in 𝓝 (Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth),
      q ∈ Δ.apexLabelPair ε hε s₀ s₁ δ '' {x | BiSusp.ht x < δ} := by
  have hp := h.r₀.pt_mem
  have hq := minkQ_pos_of_mem_deSitter hp
  have hε' := neg_sq_eq_one hε
  have hfix₀ : ∀ A : GammaP C.pt, A • Δ.d s₀ = Δ.d s₀ := fun A =>
    smul_eq_of_mem_isoLinkDirs hε' hp h.seam₀ A
  set u₀ := isoLabelExt ε hε C.pt
  set v₀ := isoLabelExt (-ε) hε' C.pt
  have hΦ0 : Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth = (u₀, v₀) := apexLabelPair_apexNorth hε s₀ s₁ δ
  rw [hΦ0]
  have hu₀ : u₀ = dsLabel ε hε ⟨C.pt, hp⟩ := isoLabelExt_of_deSitter hε ⟨C.pt, hp⟩
  have hv₀ : v₀ = dsLabel (-ε) hε' ⟨C.pt, hp⟩ := isoLabelExt_of_deSitter hε' ⟨C.pt, hp⟩
  have hne : u₀ ≠ v₀ := by rw [hu₀, hv₀]; exact dsLabel_ne hε ⟨C.pt, hp⟩
  set ρ : Causal.Flat.lorentz 2 := ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2)
  set A : Causal.Flat.lorentz 2 := ((Δ.hol⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2)
  have hρA : ∀ v : HS.piece 2 .bdPlus, ρ • (A • v) = v := fun v => by
    rw [smul_smul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, one_smul]
  have hAv₀ : A • v₀ = v₀ := by
    rw [← isoLabelExt_smul hε' A (mem_closedDS_of_mem_deSitter hp), gammaP_smul_pt]
  -- the inverse of the label pair, as a total map
  set G : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus → HS 2 := fun q =>
    rayNormalize (HS.pole 2) (ε • labelPairVec ((q.1 : HS 2) : 𝕄) ((q.2 : HS 2) : 𝕄)) with hG
  set fA : HS.piece 2 .bdPlus → HS.piece 2 .bdPlus := fun v => A • v
  have hfA : Continuous fA :=
    ((continuous_const_smul A).comp continuous_subtype_val).subtype_mk _
  set G₁ : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus → HS 2 := fun q => G (q.1, fA q.2)
  have hGc : ContinuousAt G (u₀, v₀) := by
    have hv : Continuous fun q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus =>
        ε • labelPairVec ((q.1 : HS 2) : 𝕄) ((q.2 : HS 2) : 𝕄) :=
      (continuous_labelPairVec.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_snd)))).const_smul ε
    exact ContinuousAt.comp (g := rayNormalize (HS.pole 2))
      (continuousAt_rayNormalize _ (smul_labelPairVec_ne_zero hε hne)) hv.continuousAt
  have hG₁c : ContinuousAt G₁ (u₀, v₀) := by
    have hm : Continuous fun q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus => (q.1, fA q.2) :=
      continuous_fst.prodMk (hfA.comp continuous_snd)
    have e : (fun q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus => (q.1, fA q.2)) (u₀, v₀) =
        (u₀, v₀) := by
      show (u₀, A • v₀) = (u₀, v₀)
      rw [hAv₀]
    exact ContinuousAt.comp_of_eq hGc hm.continuousAt e
  have hGp : G (u₀, v₀) = C.pt := by
    have key : ∀ (a b : HS.piece 2 .bdPlus) (hab : a ≠ b), a = dsLabel ε hε ⟨C.pt, hp⟩ →
        b = dsLabel (-ε) hε' ⟨C.pt, hp⟩ → dsOfPair ε hε ⟨(a, b), hab⟩ = ⟨C.pt, hp⟩ := by
      rintro a b hab rfl rfl
      exact dsOfPair_dsLabel hε _
    exact congrArg Subtype.val (key u₀ v₀ hne hu₀ hv₀)
  have hG₁p : G₁ (u₀, v₀) = C.pt := by
    show G (u₀, A • v₀) = C.pt
    rw [hAv₀, hGp]
  -- the compact set of the developed segments of height `≥ δ`
  set S : Set (HS 2) := (fun z : ℝ × ℝ => arcPt C.pt (Δ.vlift z.1) z.2) ''
    (Icc s₀ (s₀ + 1) ×ˢ Icc δ Real.pi)
  have hSc : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun z _ => ?_
    exact (ContinuousAt.comp (g := fun r : 𝕄 × ℝ => arcPt C.pt r.1 r.2)
      (f := fun z : ℝ × ℝ => (Δ.vlift z.1, z.2)) (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne _) _)
      ((Δ.continuous_vlift.comp continuous_fst).prodMk continuous_snd).continuousAt).continuousWithinAt
  have hpS : C.pt ∉ S := by
    rintro ⟨z, hz, hzp⟩
    have hz0 : 0 < z.2 := lt_of_lt_of_le h.r₀.pos hz.2.1
    rcases eq_or_lt_of_le hz.2.2 with hzπ | hzπ
    · simp only at hzp
      rw [hzπ, arcPt_pi] at hzp
      exact neg_ne_self_hs C.pt hzp
    · exact (tpMk_ne_zero_iff C.pt).1 (tpMk_arcPt_ne_zero C.pt (Δ.tpMk_vlift_ne z.1) hz0 hzπ)
        |>.1 hzp
  have hnegS : -C.pt ∈ S :=
    ⟨(s₀, Real.pi), ⟨⟨le_rfl, by linarith⟩, ⟨by linarith [h.r₀.le, Real.pi_pos], le_rfl⟩⟩,
      arcPt_pi _ _⟩
  set W : Set (HS 2) := Sᶜ ∩ HS.piece 2 .deSitter
  have hWo : IsOpen W := hSc.isClosed.isOpen_compl.inter HS.isOpen_deSitter
  have hpW : C.pt ∈ W := ⟨hpS, hp⟩
  -- the representation of a point of `W ∖ {p}`
  have rep : ∀ y ∈ W, y ≠ C.pt → ∃ s ∈ Ico s₀ (s₀ + 1), ∃ t : ℝ, 0 < t ∧ t < δ ∧
      arcPt C.pt (Δ.vlift s) t = y := fun y hy hyp => by
    have hyn : y ≠ -C.pt := fun he => hy.1 (he ▸ hnegS)
    have hT := (tpMk_ne_zero_iff C.pt).2 ⟨hyp, hyn⟩
    obtain ⟨s, hs, hds⟩ := Δ.exists_mem_Ico_d_eq hdeg hfix₀ (dirOf C.pt (y : 𝕄))
    have hd : dirOf C.pt (y : 𝕄) = dirOf C.pt (Δ.vlift s) := by rw [Δ.dirOf_vlift, hds]
    have ha := arcAngle_mem C.pt hT (Δ.tpMk_vlift_ne s)
    have harc := arcPt_arcAngle C.pt hT (Δ.tpMk_vlift_ne s) hd
    refine ⟨s, hs, _, ha.1, ?_, harc⟩
    by_contra hδ
    exact hy.1 ⟨(s, arcAngle C.pt (y : 𝕄) (Δ.vlift s)), ⟨⟨hs.1, hs.2.le⟩,
      ⟨not_lt.1 hδ, ha.2.le⟩⟩, harc⟩
  -- the eventual conditions
  have E1 : ∀ᶠ q in 𝓝 (u₀, v₀), q.1 ≠ q.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
  have E2 : ∀ᶠ q in 𝓝 (u₀, v₀), q.1 ≠ fA q.2 :=
    (isOpen_ne_fun continuous_fst (hfA.comp continuous_snd)).mem_nhds (by
      show u₀ ≠ A • v₀; rw [hAv₀]; exact hne)
  have E3 : ∀ᶠ q in 𝓝 (u₀, v₀), G q ∈ W := hGc.preimage_mem_nhds (hWo.mem_nhds (hGp ▸ hpW))
  have E4 : ∀ᶠ q in 𝓝 (u₀, v₀), G₁ q ∈ W := hG₁c.preimage_mem_nhds (hWo.mem_nhds (hG₁p ▸ hpW))
  filter_upwards [E1, E2, E3, E4] with q hq1 hq2 hq3 hq4
  obtain ⟨u, v⟩ := q
  simp only at hq1 hq2
  -- the two candidate points of `dS²`
  set y₀ := dsOfPair ε hε ⟨(u, v), hq1⟩
  set y₁ := dsOfPair ε hε ⟨(u, fA v), hq2⟩
  have hy₀ : (y₀ : HS 2) = G (u, v) := rfl
  have hy₁ : (y₁ : HS 2) = G₁ (u, v) := rfl
  have l₀ : isoLabelExt ε hε (y₀ : HS 2) = u := by
    rw [isoLabelExt_of_deSitter hε y₀, dsLabel_dsOfPair]
  have l₀' : isoLabelExt (-ε) hε' (y₀ : HS 2) = v := by
    rw [isoLabelExt_of_deSitter hε' y₀, dsLabel_neg_dsOfPair]
  have l₁ : isoLabelExt ε hε (y₁ : HS 2) = u := by
    rw [isoLabelExt_of_deSitter hε y₁, dsLabel_dsOfPair]
  have l₁' : isoLabelExt (-ε) hε' (y₁ : HS 2) = A • v := by
    rw [isoLabelExt_of_deSitter hε' y₁, dsLabel_neg_dsOfPair]
  have hapex : (u, v) ∈ Δ.apexLabelPair ε hε s₀ s₁ δ '' {x | BiSusp.ht x < δ} → (u, v) ∈ Δ.apexLabelPair ε hε s₀ s₁ δ '' {x | BiSusp.ht x < δ} := id
  apply hapex
  by_cases hy0p : (y₀ : HS 2) = C.pt
  · refine ⟨C.apexNorth, ?_, ?_⟩
    · show BiSusp.ht C.apexNorth < δ
      rw [GammaLinkCircle.apexNorth, BiSusp.ht_mk]
      exact h.r₀.pos
    · rw [hΦ0, ← l₀, ← l₀', hy0p]
  have hy1p : (y₁ : HS 2) ≠ C.pt := fun he => by
    have e1 : u = u₀ := by rw [← l₁, he]
    have e2 : A • v = v₀ := by rw [← l₁', he]
    have e3 : v = v₀ := by
      rw [← hρA v, e2]
      nth_rewrite 1 [← hAv₀]
      exact hρA v₀
    exact hy0p (by rw [hy₀, e1, e3, hGp])
  obtain ⟨s, hs, t, ht0, htδ, hyt⟩ := rep _ (hy₀ ▸ hq3) hy0p
  obtain ⟨s', hs', t', ht0', htδ', hyt'⟩ := rep _ (hy₁ ▸ hq4) hy1p
  have htπ : t ≤ Real.pi := by linarith [h.r₀.le, Real.pi_pos]
  have htπ' : t' ≤ Real.pi := by linarith [h.r₀.le, Real.pi_pos]
  rcases le_or_gt s₁ s with hle | hlt
  · refine ⟨BiSusp.mk (Δ.E s) ⟨t, ht0.le, htπ⟩, by rw [mem_setOf_eq, BiSusp.ht_mk]; exact htδ, ?_⟩
    rw [apexLabelPair_mk_of_le h.r₀ h.r₁ h.lt₀.le ⟨hle, hs.2⟩ _ htδ.le]
    simp only
    rw [hyt, l₀, l₀']
  rcases lt_or_ge s' s₁ with hlt' | hle'
  · refine ⟨BiSusp.mk (Δ.E s') ⟨t', ht0'.le, htπ'⟩,
      by rw [mem_setOf_eq, BiSusp.ht_mk]; exact htδ', ?_⟩
    rw [apexLabelPair_mk_of_lt h.r₀ h.r₁ h.lt₁ ⟨hs'.1, hlt'⟩ _ htδ'.le]
    simp only
    rw [hyt', l₁, l₁', hρA]
  exfalso
  obtain ⟨a1, a2⟩ := h.sign_labels_arcPt ⟨hs.1, hs.2.le⟩ ht0 htδ.le
  obtain ⟨b1, b2⟩ := h.sign_labels_arcPt ⟨hs'.1, hs'.2.le⟩ ht0' htδ'.le
  rw [hyt, l₀] at a1
  rw [hyt, l₀'] at a2
  rw [hyt', l₁] at b1
  rw [hyt', l₁'] at b2
  obtain ⟨c, hc, hcB⟩ := minkB_gammaP_smul (Δ.hol⁻¹) ((v : HS.piece 2 .bdPlus) : HS 2)
  have hAv : ((A • v : HS.piece 2 .bdPlus) : HS 2) = A • (v : HS 2) := coe_smul_piece A v
  rw [hAv, hcB, sign_mul, sign_pos hc, one_mul] at b2
  rcases h.sign_ne hdeg ⟨hs.1, hlt⟩ ⟨hle', hs'.2⟩ with hc' | hc'
  · exact hc' (neg_inj.1 (a2.symm.trans b2))
  · exact hc' (neg_inj.1 (a1.symm.trans b1))

/-- **The apex chart** (degree `2`): on an open neighbourhood `U` of `p̄` inside the tube
`{ht < δ}`, the label pair is a homeomorphism onto an open subset of `∂ℍ²₊ × ∂ℍ²₊`. -/
theorem ApexChartData.exists_isOpenEmbedding (hdeg : C.linkType.degree = 2)
    (h : Δ.ApexChartData ε hε s₀ s₁ δ) :
    ∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧ U ⊆ {x | BiSusp.ht x < δ} ∧
      Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ)) := by
  set Φ := Δ.apexLabelPair ε hε s₀ s₁ δ with hΦ
  have hΦc : Continuous Φ := continuous_apexLabelPair h.r₀ h.r₁
  obtain ⟨V, hVsub, hVo, hV0⟩ := mem_nhds_iff.1 (h.eventually_mem_image hdeg)
  set U := {x | BiSusp.ht x < δ} ∩ Φ ⁻¹' V
  have hUo : IsOpen U :=
    (isOpen_lt BiSusp.continuous_ht continuous_const).inter (hVo.preimage hΦc)
  have h0 : C.apexNorth ∈ U := by
    refine ⟨?_, hV0⟩
    show BiSusp.ht C.apexNorth < δ
    rw [GammaLinkCircle.apexNorth, BiSusp.ht_mk]
    exact h.r₀.pos
  refine ⟨U, hUo, h0, inter_subset_left, ?_⟩
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  set K := {x : BiSusp L | BiSusp.ht x ≤ δ}
  have hKc : IsCompact K := (isClosed_le BiSusp.continuous_ht continuous_const).isCompact
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hKemb : Topology.IsClosedEmbedding (K.restrict Φ) :=
    (hΦc.comp continuous_subtype_val).isClosedEmbedding (Set.injOn_iff_injective.1 (h.injOn hdeg))
  have hUK : U ⊆ K := fun x hx => show BiSusp.ht x ≤ δ from le_of_lt hx.1
  have hcomp : U.restrict Φ = K.restrict Φ ∘ Set.inclusion hUK := rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact hKemb.isEmbedding.comp (Topology.IsEmbedding.inclusion hUK)
  · rw [Set.range_restrict]
    have : Φ '' U = V := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.2
      · intro hq
        obtain ⟨x, hx, rfl⟩ := hVsub hq
        exact ⟨x, ⟨hx, hq⟩, rfl⟩
    rw [this]
    exact hVo

/-! ## 12. The time orientation (DEC-280 (b)) -/

/-- **The `ε`-component turns in the direction `ε` along the future `ε`-leaves** (DEC-280 (b): the
leaf's time orientation is `DSLe` read in charts, i.e. the parameter of `isoCurve`): near every
regular point `x` of the tube, along the future `ε`-leaf through `x` read in a chart `e`, the
`ε`-label is `bdAngle (F (G s))` with `F` strictly increasing and `ε G` strictly increasing, for one
of two `F` (the two sides of the seam of the `ε`-label, where they agree). -/
theorem IsApexRadius.eventually_periodLabel_isoCurve {s₀ δ : ℝ} (h : Δ.IsApexRadius ε hε s₀ δ)
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspStructure.atlas)
    {x : BiSusp L} (hx : x ∈ e.source) (hδ : BiSusp.ht x < δ) (hd : e x ∈ HS.piece 2 .deSitter) :
    ∃ (F₁ F₂ G : ℝ → ℝ), StrictMono F₁ ∧ StrictMono F₂ ∧ StrictMono (fun s => ε * G s) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ),
        Δ.periodLabel ε hε s₀ δ (e.symm (isoCurve ε (e x) s)) = bdAngle (F₁ (G s)) ∨
        Δ.periodLabel ε hε s₀ δ (e.symm (isoCurve ε (e x) s)) = bdAngle (F₂ (G s)) := by
  obtain ⟨A, hA⟩ := h.eventually_periodLabel he hx (Δ.notMem_poles_of_mem_source he hx) hδ
  obtain ⟨F₁, hF₁, eF₁⟩ := exists_strictMono_bdAngle_smul (A : Causal.Flat.lorentz 2)
  obtain ⟨F₂, hF₂, eF₂⟩ :=
    exists_strictMono_bdAngle_smul ((Δ.hol * A : GammaP C.pt) : Causal.Flat.lorentz 2)
  obtain ⟨G, hG, eG⟩ := exists_bdAngle_isoCurve hε ⟨e x, hd⟩
  refine ⟨F₁, F₂, G, hF₁, hF₂, hG, ?_⟩
  have hc : ContinuousAt (fun s => isoCurve ε (e x) s) 0 := (continuous_isoCurve hε hd).continuousAt
  have hT : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e x) s ∈ e.target :=
    hc.preimage_mem_nhds (by rw [isoCurve_zero]; exact e.open_target.mem_nhds (e.map_source hx))
  have hc' : ContinuousAt (fun s => e.symm (isoCurve ε (e x) s)) 0 := by
    refine ContinuousAt.comp (g := e.symm) ?_ hc
    rw [isoCurve_zero]
    exact e.continuousAt_symm (e.map_source hx)
  have hA' : ∀ᶠ s in 𝓝 (0 : ℝ), e.symm (isoCurve ε (e x) s) ∈ e.source ∧
      (Δ.periodLabel ε hε s₀ δ (e.symm (isoCurve ε (e x) s)) = (A : Causal.Flat.lorentz 2) •
          isoLabelExt ε hε (e (e.symm (isoCurve ε (e x) s))) ∨
        Δ.periodLabel ε hε s₀ δ (e.symm (isoCurve ε (e x) s)) =
          ((Δ.hol * A : GammaP C.pt) : Causal.Flat.lorentz 2) •
            isoLabelExt ε hε (e (e.symm (isoCurve ε (e x) s)))) := by
    have h0 : e.symm (isoCurve ε (e x) 0) = x := by rw [isoCurve_zero, e.left_inv hx]
    have hA2 := hA
    rw [← h0] at hA2
    exact hc'.eventually hA2
  filter_upwards [hT, hA'] with s hs1 hs2
  have hlab : isoLabelExt ε hε (e (e.symm (isoCurve ε (e x) s))) = bdAngle (G s) := by
    rw [e.right_inv hs1, ← eG s]
    exact isoLabelExt_of_deSitter hε (isoCurvePt hε ⟨e x, hd⟩ s)
  rcases hs2.2 with h2 | h2
  · left; rw [h2, hlab, eF₁]
  · right; rw [h2, hlab, eF₂]

/-! ## 13. The theorem -/

variable (Δ) in
/-- **The foliation chart at a degree-`2` space-like apex** (T-bbs-ds-isotropic-apex-chart; BBS
l.2027–2028, item (iii) of T-bbs-ds-isotropic-spacelike): at the apex `p̄` of `𝔢(L)`, `p ∈ dS²`,
`L` of degree `2`, for every developing datum `Δ` and both `ε`, the label pair read over the periods
starting at the seams (`ε`-label from the `(−ε)`-isotropic point `s₀`, `(−ε)`-label from the first
`ε`-isotropic point `s₁` after it; equivalently, over `[s₀, s₀ + 1)` with the `(−ε)`-label replaced
by `ρ · ι_{−ε}` on the quadrant `[s₀, s₁)` following the seam, `ρ` the holonomy) is
* continuous on `𝔢(L)`, `p̄ ↦ (ι_ε p, ι_{−ε} p)`;
* a homeomorphism of an open neighbourhood `U` of `p̄` onto an open subset of `∂ℍ²₊ × ∂ℍ²₊`;
* constant in its second factor along the `ε`-leaves below `δ`, and on the class of `p̄`
  (`{p̄} ∪ apexSeg ε`, T-bbs-ds-isotropic-apex-leaf);
* not a conjunct here: the time orientation is proved separately and only pointwise, near each
  point of a future `ε`-leaf the first factor agrees with one of two branches increasing in the
  direction `ε` (`IsApexRadius.eventually_periodLabel_isoCurve`); that one branch serves a whole
  neighbourhood off the seam, and the gluing across it, are not formalized (SCOPE (c)). -/
theorem apexChart (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) :
    ∃ s₀ s₁ δ : ℝ, Δ.ApexChartData ε hε s₀ s₁ δ ∧
      Continuous (Δ.apexLabelPair ε hε s₀ s₁ δ) ∧
      Δ.apexLabelPair ε hε s₀ s₁ δ C.apexNorth =
        (isoLabelExt ε hε C.pt, isoLabelExt (-ε) (neg_sq_eq_one hε) C.pt) ∧
      (∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧ U ⊆ {x | BiSusp.ht x < δ} ∧
        Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ))) ∧
      InjOn (Δ.apexLabelPair ε hε s₀ s₁ δ) {x | BiSusp.ht x ≤ δ} ∧
      (∀ x y, Relation.TransGen (Δ.IsoArcBelow ε δ) x y →
        (Δ.apexLabelPair ε hε s₀ s₁ δ y).2 = (Δ.apexLabelPair ε hε s₀ s₁ δ x).2) ∧
      (∀ x ∈ Δ.apexSeg ε, BiSusp.ht x ≤ δ →
        (Δ.apexLabelPair ε hε s₀ s₁ δ x).2 = isoLabelExt (-ε) (neg_sq_eq_one hε) C.pt) ∧
      (∀ s ∈ Ico s₀ s₁, ∀ t : Icc (0 : ℝ) Real.pi, (t : ℝ) ≤ δ →
        Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t) =
          (isoLabelExt ε hε (arcPt C.pt (Δ.vlift s) t),
            (Δ.hol : Causal.Flat.lorentz 2) •
              isoLabelExt (-ε) (neg_sq_eq_one hε) (arcPt C.pt (Δ.vlift s) t))) ∧
      (∀ s ∈ Ico s₁ (s₀ + 1), ∀ t : Icc (0 : ℝ) Real.pi, (t : ℝ) ≤ δ →
        Δ.apexLabelPair ε hε s₀ s₁ δ (BiSusp.mk (Δ.E s) t) =
          (isoLabelExt ε hε (arcPt C.pt (Δ.vlift s) t),
            isoLabelExt (-ε) (neg_sq_eq_one hε) (arcPt C.pt (Δ.vlift s) t))) := by
  obtain ⟨s₀, s₁, δ, -, h⟩ := Δ.exists_apexChartData hε hp hdeg one_pos
  exact ⟨s₀, s₁, δ, h, continuous_apexLabelPair h.r₀ h.r₁, apexLabelPair_apexNorth hε s₀ s₁ δ,
    h.exists_isOpenEmbedding hdeg, h.injOn hdeg,
    fun x y hxy => h.r₁.periodLabel_eq_of_transGen hε hxy,
    fun x hx hδ => h.r₁.periodLabel_of_mem_apexSeg hε hx hδ,
    fun s hs t ht => apexLabelPair_mk_of_lt h.r₀ h.r₁ h.lt₁ hs t ht,
    fun s hs t ht => apexLabelPair_mk_of_le h.r₀ h.r₁ h.lt₀.le hs t ht⟩

end GammaLinkCircle.DevData

/-! ## 14. Instances -/

section Instances

/-- **The instance**: at every `p ∈ dS²`, a positive and a negative space-like `(Γ_p, ℓ(p))`-circle
of degree `2` (`exists_spacelike_degree_two_mul` at `k = 1`); for every developing datum and both
`ε`, the apex chart exists. -/
theorem exists_apexChart_degree_two {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.IsSpacelikePositive ∧ C.linkType.degree = 2 ∧
      ∀ (Δ : C.DevData) (ε : ℝ) (hε : ε ^ 2 = 1), ∃ s₀ s₁ δ : ℝ,
        Δ.ApexChartData ε hε s₀ s₁ δ ∧ ∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧
          Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ))) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.IsSpacelikeNegative ∧ C.linkType.degree = 2 ∧
      ∀ (Δ : C.DevData) (ε : ℝ) (hε : ε ^ 2 = 1), ∃ s₀ s₁ δ : ℝ,
        Δ.ApexChartData ε hε s₀ s₁ δ ∧ ∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧
          Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ))) := by
  obtain ⟨⟨L, tL, C, θ, E, D, g, hpt, hθ, hC, hfix, -, hpos⟩,
    ⟨L', tL', C', θ', E', D', g', hpt', hθ', hC', hfix', -, hneg⟩⟩ :=
    exists_spacelike_degree_two_mul hp (k := 1) le_rfl
  have hreg : ∀ q : HS 2, q ∈ HS.piece 2 .deSitter →
      HS.region q ≠ .hypPlus ∧ HS.region q ≠ .hypMinus := fun q hq => by
    rw [HS.region_eq_of_mem hq]; exact ⟨by decide, by decide⟩
  have hd : C.linkType.degree = 2 :=
    hC.linkType_degree hθ (k := 2) (by norm_num) hfix (by norm_num) (hreg _ (hpt ▸ hp))
  have hd' : C'.linkType.degree = 2 :=
    hC'.linkType_degree hθ' (k := 2) (by norm_num) hfix' (by norm_num) (hreg _ (hpt' ▸ hp))
  refine ⟨⟨L, tL, C, hpt, hpos, hd, fun Δ ε hε => ?_⟩, ⟨L', tL', C', hpt', hneg, hd', fun Δ ε hε => ?_⟩⟩
  · obtain ⟨s₀, s₁, δ, -, h⟩ := Δ.exists_apexChartData hε (hpt ▸ hp) hd one_pos
    obtain ⟨U, hU, h0, -, hemb⟩ := h.exists_isOpenEmbedding hd
    exact ⟨s₀, s₁, δ, h, U, hU, h0, hemb⟩
  · obtain ⟨s₀, s₁, δ, -, h⟩ := Δ.exists_apexChartData hε (hpt' ▸ hp) hd' one_pos
    obtain ⟨U, hU, h0, -, hemb⟩ := h.exists_isOpenEmbedding hd'
    exact ⟨s₀, s₁, δ, h, U, hU, h0, hemb⟩

/-- **At `isoBasePt = [(0, 1, 0)]`.** -/
theorem apexChart_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikePositive ∧ C.linkType.degree = 2 ∧
      ∀ (Δ : C.DevData) (ε : ℝ) (hε : ε ^ 2 = 1), ∃ s₀ s₁ δ : ℝ,
        Δ.ApexChartData ε hε s₀ s₁ δ ∧ ∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧
          Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ))) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikeNegative ∧ C.linkType.degree = 2 ∧
      ∀ (Δ : C.DevData) (ε : ℝ) (hε : ε ^ 2 = 1), ∃ s₀ s₁ δ : ℝ,
        Δ.ApexChartData ε hε s₀ s₁ δ ∧ ∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧
          Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ))) :=
  exists_apexChart_degree_two SingularHSStructure.isoBasePt_mem

end Instances

end GX
