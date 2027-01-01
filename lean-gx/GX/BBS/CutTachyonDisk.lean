import GX.BBS.HolonomyBridge
import GX.BBS.SuspIndependence
import GX.BBS.PositiveDeflection
import GX.BBS.PositiveEvery
import GX.BBS.HSApexDegreeZero

/-!
# BBS § 3.7, `bbsrem:cuttachyon2`: the disc cut along a light-like ray and glued back by `γ`

Target `T-bbs-cuttachyon2-disk` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx). `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`,
standard axioms only.

* **`bbsrem:cuttachyon2`** — `colI_v1.tex:1299` — marked under DEC-388, with « past » corrected to « future » at l.1310
  (SCOPE (d)): the surgered space `S` itself, `GX.CutDatum.Glued`, its HS-structure, and what l.1301–1307 say of it,
  `GX.bbsrem_cuttachyon2_disk`, `GX.CutDatum.apex_link`, `GX.CutDatum.positive_iff`. `GX.BBS.HSLinkRemarks` and `GX.BBS.HolonomyBridge`
  read the remark on the link of the surgery; here that link is the link of the point `x` of `S`
  (`GX.GammaLinkCircle.IsCutGlueLink.isApexLink`), which was argued there.

> As a corollary we get the following description space-like HS-singularities of degree $2$: consider a small disk $U$ in $\dS^2$ and a
> point $x$ in $U$. Let $r$ be one light-like geodesic ray contained in $U$ issued from $x$, cut along it and glue back by a hyperbolic
> $\dS^2$-isometry $\gamma$ like described in figure~\ref{fig.tachyon} (be careful that in this figure, the isometry, glueing the future
> copy of $r$ in the boundary of $U \setminus r$ into the past copy of $r$; hence $\gamma$ is the inverse of the holonomy). Observe that
> one cannot match one side on the other, but the resulting space is still homeomorphic to the disk. The resulting HS-singularity is
> space-like, of degree $2$. (l.1301–1307)

## The construction

`x ∈ dS²`, `w` a light-like tangent vector at `x`, `r` the part in `U` of `{[x + s w] : s > 0}` (`GX.openRay`), `γ ∈ Γ_x`. The line of `w`
cuts `U` in two closed sides, `GX.lineSide w true` (future) and `GX.lineSide w false` (past). Take the two sides apart: the points
`(σ, b)`, `σ ∈ U` on the side `b`. Glue them again: along `x` and the ray opposite to `r` by the identity; along `r` by `γ`, from the copy
of `r` on the side `src` to the copy on the other side (`src = true` is the printed rule: future copy into past copy). A point `y` of the
copy `src` with `γ y ∉ U`, and a point `y` of the other copy with `γ⁻¹ y ∉ U`, has nothing to be glued to: it is left out (`GX.CutPts`,
`GX.CutDatum.ray_mem_cutPts_iff`). `S` is the quotient, with the quotient topology (`GX.CutRel`, `GX.CutDatum.Glued`).

## Main declarations

* **Star-shaped sets** (§ 1). `GX.StarOpen.nonempty_homeomorph`: an open star-shaped set of a finite-dimensional normed space is homeomorphic to
  the space, by `z ↦ z / δ(z)`, `δ(z)` the distance from the segment `[0, z]` to the complement.
* **`S`** (§ 2, § 9). `GX.CutDatum`, `GX.CutDatum.Glued`, the point `GX.CutDatum.apex`. `GX.CutDatum.isOpenEmbedding_cutIncl`: `U ∖ ({x} ∪ r)` is
  an open subset of `S`, with complement `x` and the seam.
* **`S` in `𝔢(L)`** (§ 4, § 5). `GX.GammaLinkCircle.IsCutGlueLink.exists_strip`: one period of the covering of `L`, cut over the direction of
  `w`; `GX.LinkStrip.isOpenEmbedding_incl`: `S` is an open subset of `𝔢(L)`.
* **The HS-structure** (§ 6). `GX.CutDatum.hsStructure`: `𝒮 = {x}`, and the charts are those that read, on each of the two sides, as an element
  of `SO₀(1,2)`; no link is used in the definition. `GX.GammaLinkCircle.IsCutGlueLink.exists_isIso`: for **every** link `L` of the surgery and
  every developing data, `S` is HS-isomorphic to an open neighbourhood of the apex `p̄` of `𝔢(L)`, `x ↦ p̄`.
* **`S` is a disc** (§ 7). `GX.CutDatum.surface`: Hausdorff, `≃ₜ ℝ²`, a singular HS-surface.
* **The remark** (§ 8, § 10). `GX.bbsrem_cuttachyon2_disk`: in every neighbourhood of `x` there is a disc `U` with `γ r ≠ r`
  (`GX.image_ray_ne`) for which, with both rules, all of this holds. `GX.CutDatum.apex_link`: every link of `x` in `S` is space-like of degree
  `2`, not regular. `GX.CutDatum.positive_iff`: the sign of `x`, for `IsPositiveGlueAt` and for `IsPositiveAt`, and both rules.
* **« Description »**. `GX.GammaLinkCircle.exists_isCutGlueLink_of_degree_two`, `GX.GammaLinkCircle.exists_surgered_disc`: every circle over `dS²` of
  degree `2` with non-trivial holonomy comes from the surgery, for every `w`, both rules and every `U`.
* **Instance**. `GX.cuttachyon2_disk_instance`: `x = [(1/2, 1, 0)]`, `w = e₀ + j`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « a small disk `U` in `dS²` and a point `x` in `U` » | ✓ `GX.IsStarNhd`: `U` open, star-shaped about `x`, in the half-sphere of `x`; a disc `GX.IsStarNhd.nonempty_homeomorph`; such `U ⊆ dS²` in every neighbourhood of `x` `GX.exists_isStarNhd`. ⚠ not every disc (SCOPE (a)) |
| « `r` one light-like geodesic ray contained in `U` issued from `x` » | ✓ `r = U ∩ {[x + s w] : s > 0} = {[x + s w] : 0 < s < s₀}`, every light-like `w` |
| « a hyperbolic `dS²`-isometry `γ` » | ✓ `γ ∈ Γ_x ∖ {1}`, as in `GX.BBS.HSLinkRemarks` (they are hyperbolic) |
| « gluing the future copy into the past copy » | ✓ `src = true`; the other rule too |
| « one cannot match one side on the other » | ✓ `γ r ≠ r`; false if `U` contains the whole ray `GX.exists_isStarNhd_image_ray_eq` |
| « the resulting space is still homeomorphic to the disk » | ✓ `GX.CutDatum.surface`; ⚠ with the unmatched points left out (SCOPE (b)) |
| « the resulting HS-singularity is space-like, of degree `2` » | ✓ `GX.CutDatum.apex_link`, every link |
| « positive if and only if … » (l.1307–1310) | ✓ `GX.CutDatum.positive_iff`, first clause, with l.1310 corrected (SCOPE (d)) |

## SCOPE (disclosed)

* **(a) `U`.** `S` is built for every star-shaped `U`; for another disc the trace of the ray need not be a segment.
* **(b) The unmatched points** are left out: the reading of « one cannot match one side on the other, but the resulting space is still
  homeomorphic to the disk ». By hand: if the ray leaves `U` and `γ ≠ 1`, one of the two copies of `r` has such points, and the other has none;
  kept, they would give `S` a boundary arc, and at the first of them `S` would not even be first countable.
* **(c) The figure** (`fig.tachyon`) and the AdS sentences l.1283–1293 are not read here (`GX.BBS.AdSCutGlue`). « `γ` is the inverse of the holonomy » (l.1304–1305) is
  not asserted: if « the holonomy » is the isometry of l.1286–1293, from the past copy to the future copy, it is the definition of `γ`; if it is the
  gluing map of a positive loop, it holds for the two directions `w` on one side of `x` only (`GX.CutGlue.sourceFirst_iff`).
* **(d) The sign.** `IsPositiveGlueAt`: the holonomy is the gluing map (the convention of record); `IsPositiveAt`: the literal reading of l.733–740. They are
  opposite at `x`, and the author means the first (OQ-179, DEC-388). With the printed rule, `x` satisfies the first iff `γ y` is in the future of `y` on `r`, the
  second iff it is in the past, for both orientations of `r`: so l.1307–1309 holds as printed, and « past » at l.1310 is
  corrected to « future »; in the second it would be l.1307–1309 that fails.
* **(e) Readings carried**: singular HS-surface, HS-isomorphism, link at `p̄` (`GX.BBS.HSSuspension`, `GX.BBS.HSPositive`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal only through the imports. The proof of
`GX.GammaLinkCircle.exists_devData_eq` is that of `GX.GammaLinkCircle.nonempty_devData`.
-/

noncomputable section

open Set Filter Topology

namespace GX

set_option linter.unusedSectionVars false

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2


/-! ## 1. An open star-shaped set is the whole space -/

namespace StarOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance from the segment `[0, z]` to the complement of `V`. -/
def segDist (V : Set E) (z : E) : ℝ :=
  sInf ((fun t : ℝ => Metric.infDist (t • z) Vᶜ) '' Icc 0 1)

variable {V : Set E}

theorem continuous_segDist : Continuous (segDist V) :=
  isCompact_Icc.continuous_sInf (f := fun (z : E) (t : ℝ) => Metric.infDist (t • z) Vᶜ)
    ((Metric.continuous_infDist_pt _).comp (continuous_snd.smul continuous_fst))

theorem segDist_le (z : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segDist V z ≤ Metric.infDist (t • z) Vᶜ :=
  csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact Metric.infDist_nonneg⟩ ⟨t, ht, rfl⟩

theorem exists_segDist_eq (V : Set E) (z : E) :
    ∃ t ∈ Icc (0 : ℝ) 1, segDist V z = Metric.infDist (t • z) Vᶜ := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_sInf_image_eq (nonempty_Icc.2 zero_le_one)
    (f := fun t : ℝ => Metric.infDist (t • z) Vᶜ)
    ((Metric.continuous_infDist_pt _).comp (continuous_id.smul continuous_const)).continuousOn
  exact ⟨t, ht, h⟩

theorem segDist_nonneg (z : E) : 0 ≤ segDist V z := by
  obtain ⟨t, -, h⟩ := exists_segDist_eq V z
  rw [h]; exact Metric.infDist_nonneg

theorem segDist_mono (z : E) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    segDist V z ≤ segDist V (r • z) := by
  obtain ⟨t, ht, h⟩ := exists_segDist_eq V (r • z)
  rw [h, smul_smul]
  exact segDist_le z ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩

theorem segDist_pos (hV : IsOpen V) (hs : StarConvex ℝ 0 V) (hne : Vᶜ.Nonempty) {z : E}
    (hz : z ∈ V) : 0 < segDist V z := by
  obtain ⟨t, ht, h⟩ := exists_segDist_eq V z
  rw [h]
  exact (hV.isClosed_compl.notMem_iff_infDist_pos hne).1
    fun hc => hc (hs.smul_mem hz ht.1 ht.2)

theorem mem_of_segDist_pos {z : E} (hz : 0 < segDist V z) : z ∈ V := by
  by_contra h
  have := segDist_le (V := V) z (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_smul, Metric.infDist_zero_of_mem h] at this
  linarith

/-- **An open star-shaped set of a finite-dimensional space is homeomorphic to the space**:
`z ↦ z / δ(z)`, `δ(z)` the distance from the segment `[0, z]` to the complement. -/
theorem nonempty_homeomorph [FiniteDimensional ℝ E] (hV : IsOpen V) (hs : StarConvex ℝ 0 V)
    (h0 : (0 : E) ∈ V) : Nonempty (V ≃ₜ E) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases Vᶜ.eq_empty_or_nonempty with he | hne
  · rw [compl_empty_iff] at he
    exact ⟨(Homeomorph.setCongr he).trans (Homeomorph.Set.univ E)⟩
  have hpos : ∀ z : V, 0 < segDist V (z : E) := fun z => segDist_pos hV hs hne z.2
  set f : V → E := fun z => (segDist V (z : E))⁻¹ • (z : E) with hf
  have hfc : Continuous f :=
    ((continuous_segDist.comp continuous_subtype_val).inv₀ fun z => (hpos z).ne').smul
      continuous_subtype_val
  have hle0 : ∀ z : E, segDist V z ≤ segDist V 0 := fun z => by
    have := segDist_mono (V := V) z (r := 0) ⟨le_rfl, zero_le_one⟩
    rwa [zero_smul] at this
  have key : ∀ z z' : V, f z = f z' → segDist V (z : E) ≤ segDist V (z' : E) → z = z' := by
    intro z z' h hle
    have hz : (z : E) = (segDist V (z : E) / segDist V (z' : E)) • (z' : E) := by
      have := congrArg (segDist V (z : E) • ·) h
      simp only [hf, smul_smul, mul_inv_cancel₀ (hpos z).ne', one_smul] at this
      rw [div_eq_mul_inv]; exact this
    have hr : segDist V (z : E) / segDist V (z' : E) ≤ 1 := (div_le_one (hpos z')).2 hle
    have := segDist_mono (V := V) (z' : E) ⟨(div_pos (hpos z) (hpos z')).le, hr⟩
    rw [← hz] at this
    have he : segDist V (z : E) = segDist V (z' : E) := le_antisymm hle this
    rw [he, div_self (hpos z').ne', one_smul] at hz
    exact Subtype.ext hz
  have hinj : Function.Injective f := fun z z' h => by
    rcases le_total (segDist V (z : E)) (segDist V (z' : E)) with hle | hle
    · exact key z z' h hle
    · exact (key z' z h.symm hle).symm
  have hsurj : Function.Surjective f := by
    intro y
    have hc : ContinuousOn (fun s : ℝ => segDist V (s • y) - s) (Icc 0 (segDist V (0 : E))) :=
      ((continuous_segDist.comp (continuous_id.smul continuous_const)).sub
        continuous_id).continuousOn
    have h00 : 0 < segDist V (0 : E) := segDist_pos hV hs hne h0
    obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc' h00.le hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp only [sub_nonpos]; exact hle0 _, by
        simp only [zero_smul, sub_zero]; exact h00.le⟩)
    have hse : segDist V (s • y) = s := by simpa [sub_eq_zero] using hs2
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hs1.1 with h | h
      · rw [← h, zero_smul] at hse; linarith
      · exact h
    refine ⟨⟨s • y, mem_of_segDist_pos (by rw [hse]; exact hs0)⟩, ?_⟩
    simp only [hf, hse, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hprop : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun K hK => ?_⟩
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    set C : Set E := {z | ‖z‖ ≤ M * segDist V z}
    have hCcl : IsClosed C :=
      isClosed_le continuous_norm (continuous_const.mul continuous_segDist)
    by_cases hM0 : 0 ≤ M
    swap
    · have : K = ∅ := eq_empty_of_forall_notMem fun k hk =>
        hM0 ((norm_nonneg k).trans (hM k hk))
      rw [this, preimage_empty]; exact isCompact_empty
    have hCb : C ⊆ Metric.closedBall 0 (M * segDist V 0) := fun z hz => by
      rw [mem_closedBall_zero_iff]
      exact (show ‖z‖ ≤ _ from hz).trans (mul_le_mul_of_nonneg_left (hle0 z) hM0)
    have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset hCcl hCb
    have hCV : C ⊆ V := fun z hz => by
      by_contra h
      have h1 : segDist V z = 0 := le_antisymm (not_lt.1 fun h' => h (mem_of_segDist_pos h'))
        (segDist_nonneg z)
      have h2 : ‖z‖ ≤ M * segDist V z := hz
      rw [h1, mul_zero] at h2
      exact h (norm_le_zero_iff.1 h2 ▸ h0)
    have hsub : f ⁻¹' K ⊆ Subtype.val ⁻¹' C := fun z hz => by
      have h1 := hM _ hz
      simp only [hf, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos z)] at h1
      show ‖(z : E)‖ ≤ M * segDist V (z : E)
      rwa [inv_mul_le_iff₀ (hpos z), mul_comm] at h1
    have hC' : IsCompact (Subtype.val ⁻¹' C : Set V) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right hCV]
      exact hC
    exact hC'.of_isClosed_subset (hK.isClosed.preimage hfc) hsub
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hfc
    hprop.isClosedMap⟩

end StarOpen


/-! ## 2. The surgered disc -/

/-- **The closed side of the line of `w`** in `HS²`: `true` the future side (no `−σ + t w` is
future time-like), `false` the past side. Both contain the line itself. -/
def lineSide (w : 𝕄) : Bool → Set (HS 2)
  | true => {σ | ¬ FutureSide w (-(σ : 𝕄))}
  | false => {σ | ¬ FutureSide w (σ : 𝕄)}

/-- The open light-like ray `{[x + s w] : s > 0}`. -/
def openRay (x : HS 2) (w : 𝕄) : Set (HS 2) := {σ | ∃ s : ℝ, 0 < s ∧ rayPt x w s = σ}

/-- **A star-shaped open neighbourhood of `x`**: `U` open, `x ∈ U`, contained in the open
half-sphere of `x` (the affine chart `v ↦ [x + v]`, `v ∈ x^⊥`), and with `σ` it contains the
geodesic segment from `x` to `σ`. -/
structure IsStarNhd (x : HS 2) (U : Set (HS 2)) : Prop where
  isOpen : IsOpen U
  mem : x ∈ U
  pos : ∀ σ ∈ U, 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)
  star : ∀ σ ∈ U, ∀ a : ℝ, 0 ≤ a → rayNormalize x (a • (x : 𝕄) + (σ : 𝕄)) ∈ U

/-- The gluing map read from the copy of `r` on the side `b`: `γ` on the glued copy `src`, `γ⁻¹`
on the other. -/
def glueMap {x : HS 2} (γ : GammaP x) (src b : Bool) : GammaP x := if b = src then γ else γ⁻¹

/-- **The two sides of the cut disc, the unmatched points of `r` left out**: the points `(σ, b)`,
`σ ∈ U` on the closed side `b` of the line of `w`; a point of `r` is kept only if the gluing map
sends it into `U`. The point `(σ, b)` with `σ ∈ r` is the point `σ` of the copy of `r` that bounds
the side `b`. -/
def CutPts (x : HS 2) (w : 𝕄) (γ : GammaP x) (src : Bool) (U : Set (HS 2)) : Set (HS 2 × Bool) :=
  {p | p.1 ∈ U ∧ p.1 ∈ lineSide w p.2 ∧
    (p.1 ∈ openRay x w → (glueMap γ src p.2 : Causal.Flat.lorentz 2) • p.1 ∈ U)}

section Setoid

variable {x : HS 2} {w : 𝕄} {γ : GammaP x} {src : Bool} {U : Set (HS 2)}

theorem glueMap_not (γ : GammaP x) (src b : Bool) : glueMap γ src (!b) = (glueMap γ src b)⁻¹ := by
  cases b <;> cases src <;> simp [glueMap]

theorem glueMap_src (γ : GammaP x) (src : Bool) : glueMap γ src src = γ := if_pos rfl

/-- `Γ_x` moves the ray along itself. -/
theorem exists_ray_factor (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) (γ : GammaP x) :
    ∃ c : ℝ, 0 < c ∧ (γ ≠ 1 → c ≠ 1) ∧
      ((γ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w = c • w ∧
      ∀ s, (γ : Causal.Flat.lorentz 2) • rayPt x w s = rayPt x w (s * c) := by
  obtain ⟨ζ, rfl⟩ := GammaP.exists_eq_dsBoost hx γ
  obtain ⟨a, b, hwab, hab, ha⟩ := CutGlue.IsNullTangent.decomp hx hw
  set c := Real.cosh ζ + b / a * Real.sinh ζ
  have hb : b = a ∨ b = -a := by
    have : (b - a) * (b + a) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hc : (c = Real.exp ζ) ∨ (c = Real.exp (-ζ)) := by
    rcases hb with hb | hb
    · left; simp only [c, hb, div_self ha, one_mul, Real.cosh_add_sinh]
    · right
      simp only [c, hb, neg_div, div_self ha, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  have hc0 : 0 < c := by rcases hc with h | h <;> rw [h] <;> exact Real.exp_pos _
  have hray : ∀ s, (((GammaP.dsBoost hx ζ : GammaP x) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      ((x : 𝕄) + s • w) = (x : 𝕄) + (s * c) • w := fun s => by
    rw [hwab]; exact CutGlue.dsBoost_ray hx hab ha ζ s
  refine ⟨c, hc0, fun hγ h1 => ?_, ?_, fun s => ?_⟩
  · have hζ : ζ ≠ 0 := fun h0 => hγ (by rw [h0, GammaP.dsBoost_zero])
    rcases hc with h | h <;> rw [h, Real.exp_eq_one_iff] at h1
    · exact hζ h1
    · exact hζ (neg_eq_zero.1 h1)
  · have := hray 1
    rw [map_add, (GammaP.dsBoost hx ζ).2, one_smul, one_mul] at this
    exact add_left_cancel this
  · have h0 := CutGlue.ray_ne_zero hx hw s
    apply Subtype.ext
    rw [coe_hs_smul, CutGlue.coe_rayPt hx hw s, CutGlue.coe_rayPt hx hw, map_smul, hray,
      norm_smul, norm_inv, norm_norm, smul_smul]
    congr 1
    have h1 := norm_ne_zero_iff.2 h0
    have h2 := norm_ne_zero_iff.2 (CutGlue.ray_ne_zero hx hw (s * c))
    field_simp

theorem smul_mem_openRay (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) (γ : GammaP x)
    {σ : HS 2} (h : σ ∈ openRay x w) : (γ : Causal.Flat.lorentz 2) • σ ∈ openRay x w := by
  obtain ⟨c, hc, -, -, hr⟩ := exists_ray_factor hx hw γ
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s * c, mul_pos hs hc, (hr s).symm⟩

/-- **The gluing**: `(σ, b) ∼ (τ, b')` iff they are equal; or `σ = τ` is not on `r` (the point `x`
and the opposite ray, common to the two closed sides); or `σ ∈ r`, the sides are different, and
`τ` is the image of `σ` by the gluing map (`γ` from the copy `src` to the other copy). -/
def CutRel (x : HS 2) (w : 𝕄) (γ : GammaP x) (src : Bool) (p q : HS 2 × Bool) : Prop :=
  p = q ∨ (p.1 = q.1 ∧ p.1 ∉ openRay x w) ∨
    (p.1 ∈ openRay x w ∧ q.2 = !p.2 ∧ q.1 = (glueMap γ src p.2 : Causal.Flat.lorentz 2) • p.1)

theorem CutRel.symm (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) {p q : HS 2 × Bool}
    (h : CutRel x w γ src p q) : CutRel x w γ src q p := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h1.symm, h1 ▸ h2⟩)
  · refine Or.inr (Or.inr ⟨h3 ▸ smul_mem_openRay hx hw _ h1, by rw [h2, Bool.not_not], ?_⟩)
    rw [h2, glueMap_not, h3]
    exact (inv_smul_smul ((glueMap γ src p.2 : GammaP x) : Causal.Flat.lorentz 2) p.1).symm

theorem CutRel.trans (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w)
    {p q r : HS 2 × Bool} (h : CutRel x w γ src p q) (h' : CutRel x w γ src q r) :
    CutRel x w γ src p r := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact h'
  · rcases h' with rfl | ⟨h1', h2'⟩ | ⟨h1', -, -⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1.trans h1', h2⟩)
    · exact absurd (h1 ▸ h1') h2
  · have hq : q.1 ∈ openRay x w := h3 ▸ smul_mem_openRay hx hw _ h1
    rcases h' with rfl | ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact absurd hq h2'
    · refine Or.inl (Prod.ext ?_ (by rw [h2', h2, Bool.not_not]))
      rw [h3', h2, glueMap_not, h3]
      exact (inv_smul_smul ((glueMap γ src p.2 : GammaP x) : Causal.Flat.lorentz 2) p.1).symm

end Setoid

/-- The data of the surgery: `x ∈ dS²`, `w` a light-like tangent vector at `x`, the gluing isometry
`γ ∈ Γ_x`, the rule `src` (`true`: `γ` glues the copy of `r` on the future side into the copy on the
past side, l.1303–1304), and the star-shaped disc `U` around `x`. -/
structure CutDatum where
  /-- the centre -/
  x : HS 2
  hx : x ∈ HS.piece 2 .deSitter
  /-- the direction of the ray -/
  w : 𝕄
  hw : IsNullTangent x w
  /-- the gluing isometry -/
  γ : GammaP x
  /-- the glued side -/
  src : Bool
  /-- the disc -/
  U : Set (HS 2)
  hU : IsStarNhd x U

namespace CutDatum

variable (𝒟 : CutDatum)

/-- The points before gluing. -/
abbrev Pts : Type := CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U

/-- The gluing relation. -/
def rel : Setoid 𝒟.Pts where
  r p q := CutRel 𝒟.x 𝒟.w 𝒟.γ 𝒟.src p q
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.symm 𝒟.hx 𝒟.hw, fun h h' => h.trans 𝒟.hx 𝒟.hw h'⟩

/-- **The surgered disc `S`**: `U` cut along `r` and glued back by `γ`, with the quotient
topology. -/
def Glued : Type := Quotient 𝒟.rel

instance : TopologicalSpace 𝒟.Glued := inferInstanceAs (TopologicalSpace (Quotient 𝒟.rel))

/-- The projection of the two closed sides onto `S`. -/
def proj (p : 𝒟.Pts) : 𝒟.Glued := Quotient.mk 𝒟.rel p

variable {𝒟}

theorem continuous_proj : Continuous 𝒟.proj := continuous_quotient_mk'

theorem proj_surjective : Function.Surjective 𝒟.proj := Quotient.mk_surjective

theorem proj_eq_proj {p q : 𝒟.Pts} : 𝒟.proj p = 𝒟.proj q ↔ CutRel 𝒟.x 𝒟.w 𝒟.γ 𝒟.src p q :=
  Quotient.eq (r := 𝒟.rel)

end CutDatum

/-! ## 3. Linear algebra at `x ∈ dS²` -/

namespace CutGlue

variable {x : HS 2} {w : 𝕄}

theorem vol3_self_left (u v : 𝕄) : vol3 u v u = 0 := by rw [vol3_eq]; ring

/-- Every vector is `c x + a e₀ + b j`. -/
theorem exists_comb (hx : x ∈ HS.piece 2 .deSitter) (u : 𝕄) :
    ∃ a b : ℝ, u = (Causal.Flat.minkB (x : 𝕄) u / Causal.Flat.minkQ (x : 𝕄)) • (x : 𝕄) +
      (a • GammaP.dsE₀ x + b • jVec x) := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  obtain ⟨a, b, h⟩ := exists_frame_comb hx
    (v := u - (Causal.Flat.minkB (x : 𝕄) u / Causal.Flat.minkQ (x : 𝕄)) • (x : 𝕄)) (by
      rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right,
        ← Causal.Flat.minkQ_eq_minkB, div_mul_cancel₀ _ hQ.ne', sub_self])
  exact ⟨a, b, by rw [← h]; abel⟩

/-- **The side of the line of `w`, by one linear form**: `w₀ ⟨u, w⟩ = c · vol3 x w u`, `c ≠ 0`, and
the positive sense of `ℓ(x)` crosses the glued copy first iff (`c > 0 ↔ src`). -/
theorem exists_side_const (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ u : 𝕄, w.1 * Causal.Flat.minkB u w = c * vol3 x w u) ∧
      ∀ src, SourceFirst x w src ↔ (0 < c ↔ src = true) := by
  obtain ⟨h00, h11, h01, hx0, hx1, hpos, hj1⟩ := frame hx
  have h10 : Causal.Flat.minkB (jVec x) (GammaP.dsE₀ x) = 0 := by
    rw [Causal.Flat.minkB_comm]; exact h01
  have hV := vol3_frame_ne hx
  have hb0 := HolonomyBridge.minkB_jVec_ne hx hw
  have hsrc := fun src => sourceFirst_iff hx hw src
  set V := vol3 x (GammaP.dsE₀ x) (jVec x)
  obtain ⟨a, b, hwab, hab, ha⟩ := IsNullTangent.decomp hx hw
  have hb : Causal.Flat.minkB w (jVec x) = b := by
    rw [hwab]
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, h11, h01]
    ring
  rw [hb] at hb0 hsrc
  have hc : ∀ {P : Prop}, ((0 < b * V ↔ P) ↔ (0 < (GammaP.dsE₀ x).1 * b / V ↔ P)) := by
    intro P
    have : 0 < b * V ↔ 0 < (GammaP.dsE₀ x).1 * b / V := by
      rw [mul_div_assoc, mul_pos_iff_of_pos_left hpos]
      constructor <;> intro h
      · rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos h1 h2
        · exact div_pos_of_neg_of_neg h1 h2
      · rcases div_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_pos h1 h2
        · exact mul_pos_of_neg_of_neg h1 h2
    rw [this]
  refine ⟨(GammaP.dsE₀ x).1 * b / V, div_ne_zero (mul_ne_zero hpos.ne' hb0) hV, fun u => ?_,
    fun src => (hsrc src).trans hc⟩
  obtain ⟨a', b', hu⟩ := exists_comb hx u
  set k := Causal.Flat.minkB (x : 𝕄) u / Causal.Flat.minkQ (x : 𝕄)
  have h1 : w.1 = a * (GammaP.dsE₀ x).1 := by
    rw [hwab]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hj1, mul_zero, add_zero]
  have h2 : Causal.Flat.minkB u w = -(a' * a) + b' * b := by
    rw [hu, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, hw.perp, hwab]
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_right, h00, h11, h01, h10]
    ring
  have h3 : vol3 x w u = (a * b' - b * a') * V := by
    rw [hu, vol3_add_right, vol3_smul_right, vol3_self_left, mul_zero, zero_add, hwab, vol3_comb]
  rw [h1, h2, h3]
  field_simp
  linear_combination a' * hab

theorem tpMk_null_ne (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) : tpMk x w ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff x).1 h
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  have h1 := hw.perp
  rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at h1
  rcases mul_eq_zero.1 h1 with h0 | h0
  · exact hw.ne (by rw [hc, h0, zero_smul])
  · exact hQ.ne' h0

theorem mem_lineSide_iff (hw : IsNullTangent x w) (b : Bool) (σ : HS 2) :
    σ ∈ lineSide w b ↔ (if b then w.1 * Causal.Flat.minkB (σ : 𝕄) w ≤ 0
      else 0 ≤ w.1 * Causal.Flat.minkB (σ : 𝕄) w) := by
  cases b
  · simp only [lineSide, mem_setOf_eq, futureSide_iff hw.null hw.ne, not_lt, Bool.false_eq_true,
      if_false]
  · simp only [lineSide, mem_setOf_eq, futureSide_iff hw.null hw.ne, not_lt, if_true,
      Causal.Flat.minkB_neg_left, mul_neg, Left.nonneg_neg_iff]

theorem tpMk_ray (s : ℝ) : tpMk x ((x : 𝕄) + s • w) = s • tpMk x w := by
  show Submodule.Quotient.mk _ = _
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  rw [show (Submodule.Quotient.mk (x : 𝕄) : TpHS x) = 0 from tpMk_self x, zero_add]

/-- In the half-sphere of `x`, the ray `r` is the set of points in the direction of `w`. -/
theorem mem_openRay_iff (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) {σ : HS 2}
    (hσ : 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)) :
    σ ∈ openRay x w ↔ tpMk x (σ : 𝕄) ≠ 0 ∧ dirOf x (σ : 𝕄) = dirOf x w := by
  have hw0 := tpMk_null_ne hx hw
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hk : 0 < ‖(x : 𝕄) + s • w‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (ray_ne_zero hx hw s))
    have h1 : tpMk x ((rayPt x w s : HS 2) : 𝕄) = tpMk x ((‖(x : 𝕄) + s • w‖⁻¹ * s) • w) := by
      rw [coe_rayPt hx hw]
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      change _ • tpMk x _ = _
      rw [tpMk_ray, smul_smul]
    refine ⟨?_, by rw [dirOf_congr x h1, dirOf_smul_of_pos x hw0 (mul_pos hk hs)]⟩
    rw [h1]
    show Submodule.Quotient.mk _ ≠ _
    rw [Submodule.Quotient.mk_smul]
    exact smul_ne_zero (mul_pos hk hs).ne' hw0
  · rintro ⟨h0, hd⟩
    have h1 : ‖tpMk x (σ : 𝕄)‖⁻¹ • tpMk x (σ : 𝕄) = ‖tpMk x w‖⁻¹ • tpMk x w := by
      have := congrArg (fun τ : Link x => (τ : TpHS x)) hd
      simpa only [coe_dirOf x h0, coe_dirOf x hw0] using this
    set β := ‖tpMk x (σ : 𝕄)‖ * ‖tpMk x w‖⁻¹
    have hβ : 0 < β := mul_pos (norm_pos_iff.2 h0) (inv_pos.2 (norm_pos_iff.2 hw0))
    have h2 : tpMk x (σ : 𝕄) = tpMk x (β • w) := by
      have := congrArg (‖tpMk x (σ : 𝕄)‖ • ·) h1
      simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul] at this
      rw [this]; exact (Submodule.Quotient.mk_smul _ _ _).symm
    obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff x).1 h2
    have hc0 : 0 < c := by
      rw [hc, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hw.perp, mul_zero,
        zero_add, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at hσ
      exact pos_of_mul_pos_left hσ hQ.le
    refine ⟨β / c, div_pos hβ hc0, ?_⟩
    have h3 : (σ : 𝕄) = c • ((x : 𝕄) + (β / c) • w) := by
      rw [hc, smul_add, smul_smul, mul_div_cancel₀ _ hc0.ne', add_comm]
    rw [rayPt, ← rayNormalize_smul_of_pos x (ray_ne_zero hx hw _) hc0, ← h3,
      rayNormalize_raySphere]

theorem rayPt_injective (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) :
    Function.Injective (rayPt x w) := by
  intro s s' h
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  have h1 := congrArg (fun σ : HS 2 => (σ : 𝕄)) h
  simp only [coe_rayPt hx hw] at h1
  have h2 := congrArg (Causal.Flat.minkB (x : 𝕄)) h1
  simp only [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_add_right, hw.perp, mul_zero, add_zero,
    ← Causal.Flat.minkQ_eq_minkB] at h2
  have hk := mul_right_cancel₀ hQ.ne' h2
  rw [hk] at h1
  have h3 := smul_right_injective 𝕄
    (inv_ne_zero (norm_ne_zero_iff.2 (ray_ne_zero hx hw s'))) h1
  have h4 := add_left_cancel h3
  have h5 : (s - s') • w = 0 := by rw [sub_smul, h4, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right hw.ne)

/-- An element of `SO₀(1,2)` fixing two points of a light-like line of `dS²` is `1`. -/
theorem eq_one_of_fix_two (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w)
    {A : Causal.Flat.lorentz 2} {s s' : ℝ} (hs : s ≠ s') (h : A • rayPt x w s = rayPt x w s)
    (h' : A • rayPt x w s' = rayPt x w s') : A = 1 := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  have key : ∀ t, A • rayPt x w t = rayPt x w t →
      (A : 𝕄 ≃ₗ[ℝ] 𝕄) ((x : 𝕄) + t • w) = (x : 𝕄) + t • w := by
    intro t ht
    have h1 := congrArg (fun σ : HS 2 => (σ : 𝕄)) ht
    simp only [coe_hs_smul, coe_rayPt hx hw, map_smul, smul_smul] at h1
    set v := (x : 𝕄) + t • w
    have hv : v ≠ 0 := ray_ne_zero hx hw t
    have hAv : (A : 𝕄 ≃ₗ[ℝ] 𝕄) v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hv
    have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    set k := ‖‖v‖⁻¹ • (A : 𝕄 ≃ₗ[ℝ] 𝕄) v‖⁻¹
    have hk : 0 < k := inv_pos.2 (norm_pos_iff.2 (smul_ne_zero hn.ne' hAv))
    have h2 : k • (A : 𝕄 ≃ₗ[ℝ] 𝕄) v = v := by
      have := congrArg (‖v‖ • ·) h1
      simp only [smul_smul] at this
      rwa [mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul, mul_comm k, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_mul] at this
    have h3 := congrArg Causal.Flat.minkQ h2
    rw [Causal.Flat.minkQ_smul, A.2.1] at h3
    have hQv : 0 < Causal.Flat.minkQ v := by
      show 0 < Causal.Flat.minkQ ((x : 𝕄) + t • w); rw [minkQ_add_ray hw]; exact hQ
    have hk1 : k = 1 := by
      have : (k - 1) * (k + 1) = 0 := by
        have : (k ^ 2 - 1) * Causal.Flat.minkQ v = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_right hQv.ne'
        linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    rwa [hk1, one_smul] at h2
  have e1 := key s h
  have e2 := key s' h'
  simp only [map_add, map_smul] at e1 e2
  have hAw : (A : 𝕄 ≃ₗ[ℝ] 𝕄) w = w := by
    have : (s - s') • ((A : 𝕄 ≃ₗ[ℝ] 𝕄) w - w) = 0 := by
      have := congrArg₂ (· - ·) e1 e2
      simp only [add_sub_add_left_eq_sub, ← sub_smul] at this
      rw [smul_sub, this, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs))
  rw [hAw] at e1
  have hAx : (A : 𝕄 ≃ₗ[ℝ] 𝕄) (x : 𝕄) = x := add_right_cancel e1
  set B : GammaP x := ⟨A, hAx⟩
  obtain ⟨c, -, hc1, hc, -⟩ := exists_ray_factor hx hw B
  have hc' : c = 1 := by
    have h1 : c • w = (1 : ℝ) • w := by rw [← hc, one_smul]; exact hAw
    exact smul_left_injective ℝ hw.ne h1
  have hB : B = 1 := by by_contra hB; exact hc1 hB hc'
  exact congrArg Subtype.val hB

end CutGlue


/-! ## 4. Developing data along a given developing map, and the strip -/

/-- **Developing data along a given developing map** `d` with holonomy `ρ` (the equivariant lift is
the tent average of `GX.GammaLinkCircle.nonempty_devData`, whose proof this is). -/
theorem GammaLinkCircle.exists_devData_eq {L : Type*} [TopologicalSpace L] (C : GammaLinkCircle L)
    {E : ℝ → L} (hE : IsPeriodicCover E) {d : ℝ → Link C.pt} (hd : C.IsDevAlong E d)
    {ρ : GammaP C.pt} (hρ : ∀ s, d (s + 1) = ρ • d s) :
    ∃ Δ : C.DevData, Δ.E = E ∧ Δ.d = d ∧ Δ.hol = ρ := by
  letI := C.atlas
  have hdc : Continuous d := hd.continuous hE.isCoveringMap.continuous
  obtain ⟨ℓ, hℓ⟩ :=
    (ℝ ∙ (C.pt : 𝕄)).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  obtain ⟨w₀, hw₀c, hw₀⟩ : ∃ w₀ : ℝ → 𝕄, Continuous w₀ ∧ ∀ s, tpMk C.pt (w₀ s) = d s :=
    ⟨fun s => ℓ (d s), (LinearMap.continuous_of_finiteDimensional ℓ).comp
      (continuous_subtype_val.comp hdc),
      fun s => LinearMap.congr_fun hℓ (d s : TpHS C.pt)⟩
  set R : 𝕄 ≃ₗ[ℝ] 𝕄 := ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) with hR_def
  let hom : GammaP C.pt →* (𝕄 ≃ₗ[ℝ] 𝕄) :=
    (Causal.Flat.lorentz 2).subtype.comp (GammaP C.pt).subtype
  have hR : ∀ n : ℤ, R ^ n = (((ρ ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) :=
    fun n => (map_zpow hom ρ n).symm
  have hρ' : ∀ s, d (s - 1) = ρ⁻¹ • d s := fun s => by
    have := hρ (s - 1)
    rw [sub_add_cancel] at this
    rw [this, inv_smul_smul]
  have hdn : ∀ (n : ℤ) (s : ℝ), d (s + n) = ρ ^ n • d s := by
    intro n
    refine Int.induction_on n ?_ ?_ ?_
    · intro s
      simp
    · intro k ih s
      rw [show s + (((k : ℤ) + 1 : ℤ) : ℝ) = (s + ((k : ℤ) : ℝ)) + 1 by push_cast; ring, hρ, ih,
        ← mul_smul, ← zpow_one_add, add_comm (1 : ℤ)]
    · intro k ih s
      rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) = (s + ((-(k : ℤ) : ℤ) : ℝ)) - 1 by push_cast; ring,
        hρ', ih, ← mul_smul, ← zpow_neg_one, ← zpow_add, show (-1 + -(k : ℤ)) = -(k : ℤ) - 1 by ring]
  have hdir : ∀ s, ∃ κ : ℝ, 0 < κ ∧ tpMk C.pt (tentAvg R w₀ s) = κ • (d s : TpHS C.pt) := by
    intro s
    have hterm : ∀ n : ℤ, tpMk C.pt (tent (s - n) • (R ^ n) (w₀ (s - n))) =
        (tent (s - n) * ‖GammaP.tangent (ρ ^ n) (d (s - n))‖) • (d s : TpHS C.pt) := by
      intro n
      have hds : d s = ρ ^ n • d (s - n) := by
        have := hdn n (s - n)
        rwa [sub_add_cancel] at this
      have hT : GammaP.tangent (ρ ^ n) (d (s - n)) =
          ‖GammaP.tangent (ρ ^ n) (d (s - n))‖ • (d s : TpHS C.pt) := by
        rw [hds, gammaP_smul_def, coe_linRaySmul, smul_smul, mul_inv_cancel₀
          (norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _))), one_smul]
      show Submodule.Quotient.mk _ = _
      rw [Submodule.Quotient.mk_smul, hR n]
      change tent (s - n) • tpMk C.pt ((((ρ ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) :
        𝕄 ≃ₗ[ℝ] 𝕄) (w₀ (s - n))) = _
      rw [tpMk_gammaP, hw₀ (s - n), mul_smul, ← hT]
    set g : ℤ → ℝ := fun n => tent (s - n) * ‖GammaP.tangent (ρ ^ n) (d (s - n))‖ with hg_def
    have hgfin : Function.HasFiniteSupport g := by
      refine (finite_int_near s 1).subset fun n hn => ?_
      have h0 : tent (s - n) ≠ 0 := left_ne_zero_of_mul hn
      have := abs_lt_of_tent_ne_zero h0
      rwa [abs_sub_comm] at this
    have hgnn : ∀ n, 0 ≤ g n := fun n => mul_nonneg (tent_nonneg _) (norm_nonneg _)
    have hgpos : 0 < g ⌊s⌋ := by
      refine mul_pos (tent_pos_of_abs_lt ?_)
        (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _)))
      rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg s)]
      exact Int.fract_lt_one s
    refine ⟨∑ᶠ n, g n, lt_of_lt_of_le hgpos (single_le_finsum _ hgfin hgnn), ?_⟩
    show (ℝ ∙ (C.pt : 𝕄)).mkQ (tentAvg R w₀ s) = _
    rw [tentAvg, map_finsum _ (hasFiniteSupport_tentAvg R w₀ s), finsum_smul' hgfin]
    exact finsum_congr hterm
  refine ⟨{
    E := E
    periodic := hE
    d := d
    dev := hd
    hol := ρ
    d_add_one := hρ
    vlift := tentAvg R w₀
    continuous_vlift := continuous_tentAvg R hw₀c
    tpMk_vlift_ne := ?_
    dirOf_vlift := ?_
    vlift_add_one := fun s => tentAvg_add_one R w₀ s }, rfl, rfl, rfl⟩
  · intro s
    obtain ⟨κ, hκ, h⟩ := hdir s
    rw [h]
    exact smul_ne_zero hκ.ne' (raySphere_ne_zero _)
  · intro s
    obtain ⟨κ, hκ, h⟩ := hdir s
    have hne : tpMk C.pt (tentAvg R w₀ s) ≠ 0 := by
      rw [h]
      exact smul_ne_zero hκ.ne' (raySphere_ne_zero _)
    apply Subtype.ext
    rw [coe_dirOf _ hne, h, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs, abs_of_pos hκ,
      smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]

namespace CutGlue

variable {x : HS 2} {w : 𝕄}

theorem vol3_of_tpMk_smul {u : 𝕄} {k : ℝ} (h : tpMk x u = k • tpMk x w) : vol3 x w u = 0 := by
  obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff x).1 (h.trans (Submodule.Quotient.mk_smul _ k w).symm)
  rw [hc, vol3_add_right, vol3_smul_right, vol3_smul_right, vol3_self, vol3_self_left]
  ring

/-- **The sign of `vol3 x w` along `ℓ(x)`**, `linkCover t₀` the direction of `w`. -/
theorem sign_vol3 (hw0 : tpMk x w ≠ 0) {θ : TpHS x ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent x θ) {t₀ : ℝ}
    (ht₀ : linkCover x θ t₀ = dirOf x w) {u : 𝕄} (hu : tpMk x u ≠ 0) {t : ℝ}
    (ht : linkCover x θ t = dirOf x u) :
    (t ∈ Ioo t₀ (t₀ + 1) → 0 < vol3 x w u) ∧ (t ∈ Ioo (t₀ + 1) (t₀ + 2) → vol3 x w u < 0) ∧
      (t = t₀ ∨ t = t₀ + 1 ∨ t = t₀ + 2 → vol3 x w u = 0) := by
  have hkw : 0 < ‖tpMk x w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw0)
  have hku : 0 < ‖tpMk x u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu)
  have ew : tpMk x (‖tpMk x w‖⁻¹ • w) = (dirOf x w : TpHS x) := by
    rw [coe_dirOf x hw0]; exact Submodule.Quotient.mk_smul _ _ _
  have eu : tpMk x (‖tpMk x u‖⁻¹ • u) = (dirOf x u : TpHS x) := by
    rw [coe_dirOf x hu]; exact Submodule.Quotient.mk_smul _ _ _
  have ht₀2 : linkCover x θ (t₀ + 2) = dirOf x w := by
    have := linkCover_add_two_mul x θ t₀ 1
    rwa [Int.cast_one, mul_one, ht₀] at this
  have hv : ∀ a b : ℝ, vol3 x (a • w) (b • u) = a * b * vol3 x w u := fun a b => by
    rw [vol3_smul_right, vol3_smul_mid]; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := vol3_linkCover_pos hθ h.1 h.2 (ew.trans (by rw [ht₀])) (eu.trans (by rw [ht]))
    rw [hv] at this
    exact pos_of_mul_pos_right this (mul_pos hkw hku).le
  · have := vol3_linkCover_pos hθ h.2 (by linarith [h.1]) (eu.trans (by rw [ht]))
      (ew.trans (by rw [ht₀2]))
    rw [vol3_swap, hv] at this
    have h1 := mul_pos hkw hku
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg h1.le hc]
  · have : ∃ k : ℝ, (dirOf x u : TpHS x) = k • (dirOf x w : TpHS x) := by
      rcases h with rfl | rfl | rfl
      · exact ⟨1, by rw [one_smul, ← ht, ht₀]⟩
      · refine ⟨-1, ?_⟩
        rw [← ht, linkCover_add_one, ht₀, coe_neg_sphere, neg_one_smul]
      · exact ⟨1, by rw [one_smul, ← ht, ht₀2]⟩
    obtain ⟨k, hk⟩ := this
    rw [coe_dirOf x hu, coe_dirOf x hw0] at hk
    refine vol3_of_tpMk_smul (k := ‖tpMk x u‖ * (k * ‖tpMk x w‖⁻¹)) ?_
    have := congrArg (‖tpMk x u‖ • ·) hk
    simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul] at this
    exact this

end CutGlue

/-- **The strip of a surgery link**: one period `[s₀, s₀ + 1]` of the universal covering of `L`, cut
at the direction of `w`, with `s₁` over the opposite direction; `v` is the equivariant lift of the
developing map. `[s₀, s₁]` develops onto one closed side of the line of `w`, `[s₁, s₀ + 1]` onto the
other (`sB`), and `v (s₀ + 1)` is the image of `v s₀` by the gluing map. -/
structure LinkStrip (𝒟 : CutDatum) (L : Type) [TopologicalSpace L] where
  /-- the covering -/
  E : ℝ → L
  periodic : IsPeriodicCover E
  /-- the lift of the developing map -/
  v : ℝ → 𝕄
  continuous_v : Continuous v
  v_ne : ∀ s, tpMk 𝒟.x (v s) ≠ 0
  /-- the first end, over the direction of `w` -/
  s₀ : ℝ
  /-- the middle, over the opposite direction -/
  s₁ : ℝ
  lt₀ : s₀ < s₁
  lt₁ : s₁ < s₀ + 1
  /-- the side developed by `[s₁, s₀ + 1]` -/
  sB : Bool
  hol : v (s₀ + 1) =
    ((glueMap 𝒟.γ 𝒟.src (!sB) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (v s₀)

namespace LinkStrip

variable {𝒟 : CutDatum} {L : Type} [TopologicalSpace L]

/-- The part of `[s₀, s₀ + 1]` developed on the side `b`. -/
def I (P : LinkStrip 𝒟 L) (b : Bool) : Set ℝ := if b = P.sB then Icc P.s₁ (P.s₀ + 1) else Icc P.s₀ P.s₁

/-- Its end over the direction of `w`. -/
def e (P : LinkStrip 𝒟 L) (b : Bool) : ℝ := if b = P.sB then P.s₀ + 1 else P.s₀

/-- The four facts of the strip. -/
structure IsAdapted (P : LinkStrip 𝒟 L) : Prop where
  dir_iff : ∀ b, ∀ s ∈ P.I b, (dirOf 𝒟.x (P.v s) = dirOf 𝒟.x 𝒟.w ↔ s = P.e b)
  inj : ∀ b, InjOn (fun s => dirOf 𝒟.x (P.v s)) (P.I b)
  side : ∀ b, ∀ s ∈ P.I b, ∀ h ∈ Icc (0 : ℝ) Real.pi, arcPt 𝒟.x (P.v s) h ∈ lineSide 𝒟.w b
  surj : ∀ b, ∀ σ ∈ lineSide 𝒟.w b, tpMk 𝒟.x (σ : 𝕄) ≠ 0 →
    ∃ s ∈ P.I b, dirOf 𝒟.x (σ : 𝕄) = dirOf 𝒟.x (P.v s)
  both : ∀ σ : HS 2, σ ∈ lineSide 𝒟.w true → σ ∈ lineSide 𝒟.w false → tpMk 𝒟.x (σ : 𝕄) ≠ 0 →
    dirOf 𝒟.x (σ : 𝕄) = dirOf 𝒟.x 𝒟.w ∨ dirOf 𝒟.x (σ : 𝕄) = dirOf 𝒟.x (P.v P.s₁)

end LinkStrip

/-- **The strip of a surgery link exists**, for the developing data `Δ` along `E`. -/
theorem GammaLinkCircle.IsCutGlueLink.exists_strip {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {w : 𝕄} {γ : GammaP C.pt} {src : Bool} (h : C.IsCutGlueLink w γ src)
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) {U : Set (HS 2)}
    (hU : IsStarNhd C.pt U) :
    ∃ (Δ : C.DevData) (P : LinkStrip ⟨C.pt, hx, w, hw, γ, src, U, hU⟩ L),
      P.E = Δ.E ∧ P.v = Δ.vlift ∧ P.IsAdapted := by
  obtain ⟨θ, hθ, E, D, g, ⟨hE, hDc, hDm, hd, hDf⟩, hg, hfix⟩ := h
  set ρ := cutGlueHol C.pt w γ src with hρdef
  have hw0 := CutGlue.tpMk_null_ne hx hw
  have hfix' := fun t => CutGlue.GTilde.sub_lt_one_of_fixed hfix t
  have hD1 : ∀ s, D (s + 1) = g (D s) + 2 := fun s => by
    rw [hDf, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; norm_num
  have hdρ : ∀ s, (linkCover C.pt θ ∘ D) (s + 1) = ρ • (linkCover C.pt θ ∘ D) s := fun s => by
    simp only [Function.comp_apply]
    rw [hD1, ← hg]
    have := linkCover_add_two_mul C.pt θ (g (D s)) 1
    rwa [Int.cast_one, mul_one] at this
  obtain ⟨Δ, hΔE, hΔd, hΔh⟩ := C.exists_devData_eq hE hd hdρ
  have hdir : ∀ s, linkCover C.pt θ (D s) = dirOf C.pt (Δ.vlift s) := fun s => by
    rw [Δ.dirOf_vlift, hΔd]; rfl
  -- the direction of `w`
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ (dirOf C.pt w)
  have hgt₀ : g t₀ = t₀ := by
    have h1 : linkCover C.pt θ (g t₀) = linkCover C.pt θ t₀ := by
      obtain ⟨c, hc, -, hcw, -⟩ := GX.exists_ray_factor hx hw ρ
      rw [hg, ht₀, ← dirOf_gammaP C.pt ρ hw0, hcw, dirOf_smul_of_pos C.pt hw0 hc]
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 h1.symm
    obtain ⟨h2, h3⟩ := hfix' t₀
    rw [hn] at h2 h3 ⊢
    have h4 : (-1 : ℝ) < n := by linarith
    have h5 : (n : ℝ) < 1 := by linarith
    have h6 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast h4
      have : n < 1 := by exact_mod_cast h5
      omega
    rw [h6]; simp
  have hup : ∀ n : ℕ, D 0 + n ≤ D n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => push_cast; rw [hD1]; linarith [(hfix' (D k)).1]
  have hdn : ∀ n : ℕ, D (-(n : ℝ)) ≤ D 0 - n := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := hD1 (-((k + 1 : ℕ) : ℝ))
      rw [show -((k + 1 : ℕ) : ℝ) + 1 = -(k : ℝ) by push_cast; ring] at h1
      have h2 := (hfix' (D (-((k + 1 : ℕ) : ℝ)))).1
      push_cast at h1 h2 ⊢; linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, D s = t₀ := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t₀ - D 0)
    obtain ⟨m, hm⟩ := exists_nat_ge (D 0 - t₀)
    exact mem_range_of_exists_le_of_exists_ge hDc ⟨_, by have := hdn m; linarith⟩
      ⟨_, by have := hup n; linarith⟩
  have hs₂ : D (s₀ + 1) = t₀ + 2 := by rw [hD1, hs₀, hgt₀]
  have hIVT : ∀ t ∈ Icc t₀ (t₀ + 2), ∃ s ∈ Icc s₀ (s₀ + 1), D s = t := fun t ht => by
    have := intermediate_value_Icc (show s₀ ≤ s₀ + 1 by linarith) hDc.continuousOn
    rw [hs₀, hs₂] at this
    exact this ht
  obtain ⟨s₁, -, hs₁⟩ := hIVT (t₀ + 1) ⟨by linarith, by linarith⟩
  have h01 : s₀ < s₁ := hDm.lt_iff_lt.1 (by rw [hs₀, hs₁]; linarith)
  have h12 : s₁ < s₀ + 1 := hDm.lt_iff_lt.1 (by rw [hs₂, hs₁]; linarith)
  obtain ⟨c, hc0, hc, hsrc⟩ := CutGlue.exists_side_const hx hw
  set sB : Bool := decide (0 < c)
  have hside : ∀ (b : Bool) (σ : HS 2), σ ∈ lineSide w b ↔
      (if b = sB then vol3 C.pt w (σ : 𝕄) ≤ 0 else 0 ≤ vol3 C.pt w (σ : 𝕄)) := fun b σ => by
    rw [CutGlue.mem_lineSide_iff hw, hc]
    rcases lt_or_gt_of_ne hc0 with h | h
    · have : sB = false := decide_eq_false (not_lt.2 h.le)
      rw [this]
      cases b
      · simp only [Bool.false_eq_true, if_false, if_true]
        constructor <;> intro h' <;> nlinarith
      · simp only [if_true, Bool.true_eq_false, if_false]
        constructor <;> intro h' <;> nlinarith
    · have : sB = true := decide_eq_true h
      rw [this]
      cases b
      · simp only [Bool.false_eq_true, if_false]
        constructor <;> intro h' <;> nlinarith
      · simp only [if_true]
        constructor <;> intro h' <;> nlinarith
  have hsgn : ∀ {u : 𝕄} (hu : tpMk C.pt u ≠ 0) {t : ℝ} (ht : linkCover C.pt θ t = dirOf C.pt u),
      _ := fun hu _ ht => CutGlue.sign_vol3 hw0 hθ ht₀ hu ht
  have hhol : Δ.vlift (s₀ + 1) =
      ((glueMap γ src (!sB) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s₀) := by
    rw [Δ.vlift_add_one, hΔh]
    have : ρ = glueMap γ src (!sB) := by
      have h1 : SourceFirst C.pt w src ↔ sB = src := by
        rw [hsrc]
        rcases lt_or_gt_of_ne hc0 with h | h
        · have : sB = false := decide_eq_false (not_lt.2 h.le)
          rw [this]; cases src <;> simp [h.le]
        · have : sB = true := decide_eq_true h
          rw [this]; cases src <;> simp [h]
      rw [hρdef, cutGlueHol, glueMap]
      by_cases h2 : sB = src
      · rw [if_pos (h1.2 h2), if_neg (by rw [h2]; cases src <;> simp)]
      · rw [if_neg (fun h' => h2 (h1.1 h')), if_pos (by
          revert h2; cases sB <;> cases src <;> simp)]
    rw [this]
  refine ⟨Δ, ⟨Δ.E, Δ.periodic, Δ.vlift, Δ.continuous_vlift, Δ.tpMk_vlift_ne, s₀, s₁, h01, h12, sB,
    hhol⟩, rfl, rfl, ?_⟩
  have hI : ∀ b s, s ∈ LinkStrip.I (𝒟 := ⟨C.pt, hx, w, hw, γ, src, U, hU⟩) ⟨Δ.E, Δ.periodic, Δ.vlift,
      Δ.continuous_vlift, Δ.tpMk_vlift_ne, s₀, s₁, h01, h12, sB, hhol⟩ b ↔
      (if b = sB then D s ∈ Icc (t₀ + 1) (t₀ + 2) else D s ∈ Icc t₀ (t₀ + 1)) := fun b s => by
    simp only [LinkStrip.I]
    split_ifs
    · simp only [mem_Icc, ← hs₁, ← hs₂, hDm.le_iff_le]
    · rw [← hs₁]; simp only [mem_Icc]
      nth_rewrite 1 [← hs₀]; simp only [hDm.le_iff_le]
  have hlc : ∀ {t t' : ℝ}, |t' - t| < 2 → linkCover C.pt θ t = linkCover C.pt θ t' → t = t' := by
    intro t t' hlt h
    obtain ⟨n, rfl⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 h
    rw [add_sub_cancel_left, abs_mul, abs_two] at hlt
    have : |(n : ℝ)| < 1 := by linarith
    have : |n| < 1 := by exact_mod_cast this
    rw [Int.abs_lt_one_iff.1 this]; simp
  have hico : ∀ τ : Link C.pt, ∃ t ∈ Ico t₀ (t₀ + 2), linkCover C.pt θ t = τ := fun τ => by
    obtain ⟨t, rfl⟩ := linkCover_surjective C.pt θ τ
    obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ t₀ t
    exact ⟨_, ⟨h1, h2⟩, h3.symm⟩
  have ht₀2 : linkCover C.pt θ (t₀ + 2) = dirOf C.pt w := by
    have := linkCover_add_two_mul C.pt θ t₀ 1
    rwa [Int.cast_one, mul_one, ht₀] at this
  refine ⟨fun b s hs => ?_, fun b s hs s' hs' h => ?_, fun b s hs h hh => ?_, fun b σ hσ h0 => ?_,
    fun σ h1 h2 h0 => ?_⟩
  · rw [hI] at hs
    show dirOf C.pt (Δ.vlift s) = dirOf C.pt w ↔ s = if b = sB then s₀ + 1 else s₀
    rw [← hdir]
    split_ifs at hs ⊢ with hb
    · constructor
      · intro h
        exact hDm.injective (by
          rw [hs₂]; exact hlc (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
            (h.trans ht₀2.symm))
      · rintro rfl; rw [hs₂, ht₀2]
    · constructor
      · intro h
        exact hDm.injective (by
          rw [hs₀]; exact hlc (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
            (h.trans ht₀.symm))
      · rintro rfl; rw [hs₀, ht₀]
  · rw [hI] at hs hs'
    have h' : linkCover C.pt θ (D s) = linkCover C.pt θ (D s') := by rw [hdir, hdir]; exact h
    refine hDm.injective (hlc ?_ h')
    split_ifs at hs hs' <;> rw [abs_lt] <;>
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  · rw [hI] at hs
    refine (hside b _).2 ?_
    have hne := Δ.tpMk_vlift_ne s
    have hk : 0 < ‖arcVec C.pt (Δ.vlift s) h‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (arcVec_ne_zero C.pt hne h))
    have hv : vol3 C.pt w ((arcPt C.pt (Δ.vlift s) h : HS 2) : 𝕄) =
        ‖arcVec C.pt (Δ.vlift s) h‖⁻¹ * Real.sin h * vol3 C.pt w (Δ.vlift s) := by
      rw [arcPt, coe_rayNormalize _ (arcVec_ne_zero C.pt hne h), CutGlue.vol3_smul_right, arcVec,
        CutGlue.vol3_add_right, CutGlue.vol3_smul_right, CutGlue.vol3_smul_right,
        CutGlue.vol3_self_left]
      ring
    have hk' : 0 ≤ ‖arcVec C.pt (Δ.vlift s) h‖⁻¹ * Real.sin h :=
      mul_nonneg hk.le (Real.sin_nonneg_of_nonneg_of_le_pi hh.1 hh.2)
    obtain ⟨g1, g2, g3⟩ := hsgn hne (hdir s)
    show if b = sB then vol3 C.pt w ((arcPt C.pt (Δ.vlift s) h : HS 2) : 𝕄) ≤ 0
      else 0 ≤ vol3 C.pt w ((arcPt C.pt (Δ.vlift s) h : HS 2) : 𝕄)
    rw [hv]
    split_ifs at hs ⊢ with hb
    · refine mul_nonpos_of_nonneg_of_nonpos hk' ?_
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · exact (g3 (Or.inr (Or.inl h1.symm))).le
      rcases eq_or_lt_of_le hs.2 with h2 | h2
      · exact (g3 (Or.inr (Or.inr h2))).le
      exact (g2 ⟨h1, h2⟩).le
    · refine mul_nonneg hk' ?_
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · exact (g3 (Or.inl h1.symm)).ge
      rcases eq_or_lt_of_le hs.2 with h2 | h2
      · exact (g3 (Or.inr (Or.inl h2))).ge
      exact (g1 ⟨h1, h2⟩).le
  · obtain ⟨t, ht, htσ⟩ := hico (dirOf C.pt (σ : 𝕄))
    obtain ⟨g1, g2, g3⟩ := hsgn h0 htσ
    have hσ' := (hside b σ).1 hσ
    have fin : ∀ t', t' ∈ (if b = sB then Icc (t₀ + 1) (t₀ + 2) else Icc t₀ (t₀ + 1)) →
        linkCover C.pt θ t' = dirOf C.pt (σ : 𝕄) → ∃ s ∈ LinkStrip.I
        (𝒟 := ⟨C.pt, hx, w, hw, γ, src, U, hU⟩) ⟨Δ.E, Δ.periodic, Δ.vlift, Δ.continuous_vlift,
          Δ.tpMk_vlift_ne, s₀, s₁, h01, h12, sB, hhol⟩ b,
          dirOf C.pt (σ : 𝕄) = dirOf C.pt (Δ.vlift s) := fun t' ht' h => by
      obtain ⟨s, -, hs⟩ := hIVT t' (by
        split_ifs at ht' <;> exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
      refine ⟨s, (hI b s).2 ?_, by rw [← hdir, hs, h]⟩
      rw [hs]; split_ifs at ht' ⊢ <;> exact ht'
    split_ifs at hσ' fin with hb
    · rcases eq_or_lt_of_le ht.1 with h1 | h1
      · exact fin (t₀ + 2) ⟨by linarith, le_rfl⟩ (by rw [ht₀2, ← ht₀, h1, htσ])
      · by_cases h2 : t < t₀ + 1
        · exact absurd hσ' (not_le.2 (g1 ⟨h1, h2⟩))
        · exact fin t ⟨not_lt.1 h2, ht.2.le⟩ htσ
    · by_cases h2 : t ≤ t₀ + 1
      · exact fin t ⟨ht.1, h2⟩ htσ
      · exact absurd hσ' (not_le.2 (g2 ⟨not_le.1 h2, ht.2⟩))
  · have h1' := (hside true σ).1 h1
    have h2' := (hside false σ).1 h2
    have hv : vol3 C.pt w (σ : 𝕄) = 0 := by
      revert h1' h2'
      cases sB <;> simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false] <;>
        intro a b <;> linarith
    obtain ⟨t, ht, htσ⟩ := hico (dirOf C.pt (σ : 𝕄))
    obtain ⟨g1, g2, -⟩ := hsgn h0 htσ
    show dirOf C.pt (σ : 𝕄) = dirOf C.pt w ∨ dirOf C.pt (σ : 𝕄) = dirOf C.pt (Δ.vlift s₁)
    rw [← hdir, hs₁, ← htσ, ← ht₀]
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl (by rw [h])
    rcases lt_trichotomy t (t₀ + 1) with h' | h' | h'
    · exact absurd hv (g1 ⟨h, h'⟩).ne'
    · exact Or.inr (by rw [h'])
    · exact absurd hv (g2 ⟨h', ht.2⟩).ne


/-! ## 5. The surgered disc inside `𝔢(L)` -/

namespace LinkStrip

variable {𝒟 : CutDatum} {L : Type} [TopologicalSpace L] (P : LinkStrip 𝒟 L)

/-- The parameters of the suspension. -/
abbrev Par : Type := ℝ × Icc (0 : ℝ) Real.pi

/-- The developed point `[cos h x + sin h v(s)]`. -/
def dev (z : Par) : HS 2 := arcPt 𝒟.x (P.v z.1) z.2

/-- The point `[E s, h]` of `𝔢(L)`. -/
def pt (z : Par) : BiSusp L := BiSusp.mk (P.E z.1) z.2

/-- The part of the strip developed on the side `b`. -/
def piece (b : Bool) : Set Par := {z | z.1 ∈ P.I b}

variable {P}

theorem continuous_dev : Continuous P.dev := continuous_iff_continuousAt.2 fun z =>
  (continuousAt_arcPt 𝒟.x (P.v_ne z.1) z.2).comp (f := fun z : Par => (P.v z.1, (z.2 : ℝ)))
    ((P.continuous_v.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousAt

theorem continuous_pt : Continuous P.pt :=
  BiSusp.continuous_mk'.comp ((P.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk
    continuous_snd)

theorem isCompact_piece (b : Bool) : IsCompact (P.piece b) := by
  have h : P.piece b = P.I b ×ˢ univ := by ext z; simp [piece]
  rw [h]
  refine IsCompact.prod ?_ isCompact_univ
  unfold I; split_ifs <;> exact isCompact_Icc

theorem dev_zero {z : Par} (h : (z.2 : ℝ) = 0) : P.dev z = 𝒟.x := by
  rw [dev, h, arcPt_zero]

theorem dev_pi {z : Par} (h : (z.2 : ℝ) = Real.pi) : P.dev z = -𝒟.x := by
  rw [dev, h, arcPt_pi]

theorem dirOf_dev {z : Par} (h0 : 0 < (z.2 : ℝ)) (hπ : (z.2 : ℝ) < Real.pi) :
    tpMk 𝒟.x (P.dev z : 𝕄) ≠ 0 ∧ dirOf 𝒟.x (P.dev z : 𝕄) = dirOf 𝒟.x (P.v z.1) :=
  ⟨tpMk_arcPt_ne_zero _ (P.v_ne _) h0 hπ, dirOf_arcPt _ (P.v_ne _) h0 hπ⟩

/-- The trichotomy of the height. -/
theorem ht_cases (z : Par) : (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = Real.pi ∨
    (0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < Real.pi) := by
  rcases eq_or_lt_of_le z.2.2.1 with h | h
  · exact Or.inl h.symm
  rcases eq_or_lt_of_le z.2.2.2 with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem pt_eq_of_dev_eq (hP : P.IsAdapted) {b : Bool} {z z' : Par} (hz : z ∈ P.piece b)
    (hz' : z' ∈ P.piece b) (h : P.dev z = P.dev z') : P.pt z = P.pt z' ∧
      (0 < (z.2 : ℝ) → (z.2 : ℝ) < Real.pi → z = z') := by
  have hxx := neg_ne_self_hs 𝒟.x
  have hreg : ∀ {z : Par}, 0 < (z.2 : ℝ) → (z.2 : ℝ) < Real.pi → P.dev z ≠ 𝒟.x ∧ P.dev z ≠ -𝒟.x :=
    fun h0 hπ => (tpMk_ne_zero_iff 𝒟.x).1 (dirOf_dev h0 hπ).1
  rcases ht_cases z with h0 | h0 | h0 <;> rcases ht_cases z' with h1 | h1 | h1
  · exact ⟨BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h0, h1⟩)), fun h' => absurd h0 h'.ne'⟩
  · rw [dev_zero h0, dev_pi h1] at h; exact absurd h.symm hxx
  · rw [dev_zero h0] at h; exact absurd h.symm (hreg h1.1 h1.2).1
  · rw [dev_pi h0, dev_zero h1] at h; exact absurd h hxx
  · exact ⟨BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨h0, h1⟩)), fun _ h' => absurd h0 h'.ne⟩
  · rw [dev_pi h0] at h; exact absurd h.symm (hreg h1.1 h1.2).2
  · rw [dev_zero h1] at h; exact absurd h (hreg h0.1 h0.2).1
  · rw [dev_pi h1] at h; exact absurd h (hreg h0.1 h0.2).2
  · have hs : z.1 = z'.1 := hP.inj b hz hz' (by
      show dirOf 𝒟.x (P.v z.1) = dirOf 𝒟.x (P.v z'.1)
      rw [← (dirOf_dev h0.1 h0.2).2, ← (dirOf_dev h1.1 h1.2).2, h])
    have hh : (z.2 : ℝ) = z'.2 := by
      have e1 := arcAngle_arcPt 𝒟.x (P.v_ne z.1) h0.1 h0.2
      have e2 := arcAngle_arcPt 𝒟.x (P.v_ne z'.1) h1.1 h1.2
      rw [← e1, ← e2]
      have : arcPt 𝒟.x (P.v z.1) z.2 = arcPt 𝒟.x (P.v z'.1) z'.2 := h
      rw [this, hs]
    have : z = z' := Prod.ext hs (Subtype.ext hh)
    exact ⟨by rw [this], fun _ _ => this⟩

theorem e_mem (b : Bool) : P.e b ∈ P.I b := by
  unfold e I
  split_ifs
  · exact ⟨P.lt₁.le, le_rfl⟩
  · exact ⟨le_rfl, P.lt₀.le⟩

theorem s₁_mem (b : Bool) : P.s₁ ∈ P.I b := by
  unfold I
  split_ifs
  · exact ⟨le_rfl, P.lt₁.le⟩
  · exact ⟨P.lt₀.le, le_rfl⟩

theorem s₁_ne (b : Bool) : P.s₁ ≠ P.e b := by
  unfold e
  split_ifs
  · exact P.lt₁.ne
  · exact P.lt₀.ne'

theorem exists_dev_eq (hP : P.IsAdapted) {b : Bool} {σ : HS 2} (hσ : σ ∈ lineSide 𝒟.w b) :
    ∃ z ∈ P.piece b, P.dev z = σ := by
  by_cases h1 : σ = 𝒟.x
  · exact ⟨(P.e b, ⟨0, le_rfl, Real.pi_pos.le⟩), P.e_mem b, by rw [dev_zero rfl, h1]⟩
  by_cases h2 : σ = -𝒟.x
  · exact ⟨(P.e b, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩), P.e_mem b, by rw [dev_pi rfl, h2]⟩
  have h0 := (tpMk_ne_zero_iff 𝒟.x).2 ⟨h1, h2⟩
  obtain ⟨s, hs, hd⟩ := hP.surj b σ hσ h0
  obtain ⟨g1, g2⟩ := arcAngle_mem 𝒟.x h0 (P.v_ne s)
  exact ⟨(s, ⟨_, g1.le, g2.le⟩), hs, arcPt_arcAngle 𝒟.x h0 (P.v_ne s) hd⟩

theorem lt_pi_of_mem {z : Par} (h : P.dev z ∈ 𝒟.U) : (z.2 : ℝ) < Real.pi := by
  refine lt_of_le_of_ne z.2.2.2 fun h' => ?_
  rw [dev_pi h'] at h
  have := 𝒟.hU.pos _ h
  have hQ : 0 < Causal.Flat.minkQ (𝒟.x : 𝕄) := 𝒟.hx
  rw [coe_neg_sphere, Causal.Flat.minkB_neg_right, ← Causal.Flat.minkQ_eq_minkB] at this
  linarith

theorem x_notMem_ray : 𝒟.x ∉ openRay 𝒟.x 𝒟.w := fun h =>
  ((CutGlue.mem_openRay_iff 𝒟.hx 𝒟.hw (𝒟.hU.pos _ 𝒟.hU.mem)).1 h).1 (tpMk_self 𝒟.x)

theorem dev_mem_ray_iff (hP : P.IsAdapted) {b : Bool} {z : Par} (hz : z ∈ P.piece b)
    (h : P.dev z ∈ 𝒟.U) : P.dev z ∈ openRay 𝒟.x 𝒟.w ↔ 0 < (z.2 : ℝ) ∧ z.1 = P.e b := by
  have hπ := lt_pi_of_mem h
  rcases eq_or_lt_of_le z.2.2.1 with h0 | h0
  · rw [dev_zero h0.symm]
    exact ⟨fun h' => absurd h' x_notMem_ray, fun h' => absurd h0 h'.1.ne⟩
  · rw [CutGlue.mem_openRay_iff 𝒟.hx 𝒟.hw (𝒟.hU.pos _ h), (dirOf_dev h0 hπ).2, hP.dir_iff b _ hz]
    exact ⟨fun h' => ⟨h0, h'.2⟩, fun h' => ⟨(dirOf_dev h0 hπ).1, h'.2⟩⟩

/-- The gluing map carries one end of the strip to the other. -/
theorem glue_dev (b : Bool) (h : Icc (0 : ℝ) Real.pi) :
    (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • P.dev (P.e b, h) = P.dev (P.e (!b), h) := by
  have h0 : (glueMap 𝒟.γ 𝒟.src (!P.sB) : Causal.Flat.lorentz 2) • P.dev (P.s₀, h) =
      P.dev (P.s₀ + 1, h) := by
    show _ • arcPt 𝒟.x (P.v P.s₀) h = arcPt 𝒟.x (P.v (P.s₀ + 1)) h
    rw [smul_arcPt _ _ (P.v_ne _), P.hol]
  by_cases hb : b = P.sB
  · have e1 : P.e b = P.s₀ + 1 := if_pos hb
    have e2 : P.e (!b) = P.s₀ := if_neg (by rw [hb]; cases P.sB <;> simp)
    rw [e1, e2, ← h0, hb, glueMap_not]
    exact smul_inv_smul ((glueMap 𝒟.γ 𝒟.src P.sB : GammaP 𝒟.x) : Causal.Flat.lorentz 2) _
  · have e1 : P.e b = P.s₀ := if_neg hb
    have hb' : b = !P.sB := by revert hb; cases b <;> cases P.sB <;> simp
    have e2 : P.e (!b) = P.s₀ + 1 := if_pos (by rw [hb', Bool.not_not])
    rw [e1, e2, ← h0, hb']

theorem pt_e (b : Bool) (h : Icc (0 : ℝ) Real.pi) : P.pt (P.e b, h) = P.pt (P.e (!b), h) := by
  have : P.E (P.s₀ + 1) = P.E P.s₀ := P.periodic.add_one _
  unfold pt e
  split_ifs <;> simp [this]

theorem mem_I_bounds {b : Bool} {s : ℝ} (hs : s ∈ P.I b) : s ∈ Icc P.s₀ (P.s₀ + 1) := by
  have h0 := P.lt₀; have h1 := P.lt₁
  unfold I at hs
  split_ifs at hs <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Two parameters over one point of `𝔢(L)`**: if one gives a kept point of `U`, so does the
other, and the two are glued. -/
theorem core (hP : P.IsAdapted) {b b' : Bool} {z z' : Par} (hz : z ∈ P.piece b)
    (hz' : z' ∈ P.piece b') (hU : (P.dev z', b') ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U)
    (h : P.pt z = P.pt z') : (P.dev z, b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U ∧
      CutRel 𝒟.x 𝒟.w 𝒟.γ 𝒟.src (P.dev z', b') (P.dev z, b) := by
  obtain ⟨hU1, hU2, hU3⟩ := hU
  have hπ := lt_pi_of_mem hU1
  have hside : P.dev z ∈ lineSide 𝒟.w b := hP.side b _ hz _ z.2.2
  -- the points of the axis
  by_cases h0' : (z'.2 : ℝ) = 0
  · have h0 : (z.2 : ℝ) = 0 := by
      have := congrArg BiSusp.ht h
      simp only [pt, BiSusp.ht_mk] at this
      rw [this, h0']
    have e : P.dev z = P.dev z' := by rw [dev_zero h0, dev_zero h0']
    have hr : P.dev z' ∉ openRay 𝒟.x 𝒟.w := by rw [dev_zero h0']; exact x_notMem_ray
    exact ⟨⟨e ▸ hU1, hside, fun h' => absurd (e ▸ h') hr⟩, Or.inr (Or.inl ⟨e.symm, hr⟩)⟩
  have h0 : 0 < (z'.2 : ℝ) := lt_of_le_of_ne z'.2.2.1 (Ne.symm h0')
  obtain ⟨hE, hh⟩ : P.E z.1 = P.E z'.1 ∧ z.2 = z'.2 := by
    rcases BiSusp.mk_eq_mk.1 h with h' | h' | h'
    · exact h'
    · exact absurd h'.2 h0'
    · exact absurd h'.2 hπ.ne
  obtain ⟨n, hn⟩ := P.periodic.fiber _ _ hE
  have b1 := mem_I_bounds hz
  have b2 := mem_I_bounds hz'
  have hn1 : (-1 : ℝ) ≤ n := by linarith [b1.2, b2.1]
  have hn2 : (n : ℝ) ≤ 1 := by linarith [b1.1, b2.2]
  have hn1' : (-1 : ℤ) ≤ n := by exact_mod_cast hn1
  have hn2' : n ≤ 1 := by exact_mod_cast hn2
  have hmem := dev_mem_ray_iff hP hz' hU1
  rcases (by omega : n = 0 ∨ n = -1 ∨ n = 1) with rfl | hn'
  · have hs : z.1 = z'.1 := by rw [hn]; simp
    have ez : z = z' := Prod.ext hs hh
    by_cases hb : b = b'
    · subst hb; rw [ez]; exact ⟨⟨hU1, hU2, hU3⟩, Or.inl rfl⟩
    · have hs₁ : z'.1 = P.s₁ := by
        have h1 : z'.1 ∈ P.I b := hs ▸ hz
        have h2 : z'.1 ∈ P.I b' := hz'
        unfold I at h1 h2
        by_cases c1 : b = P.sB
        · have c2 : ¬ b' = P.sB := fun c => hb (c1.trans c.symm)
          rw [if_pos c1] at h1; rw [if_neg c2] at h2
          exact le_antisymm h2.2 h1.1
        · have c2 : b' = P.sB := by
            revert hb c1; cases b <;> cases b' <;> cases P.sB <;> simp
          rw [if_neg c1] at h1; rw [if_pos c2] at h2
          exact le_antisymm h1.2 h2.1
      have hr : P.dev z' ∉ openRay 𝒟.x 𝒟.w := fun h' => P.s₁_ne b' (hs₁ ▸ (hmem.1 h').2)
      rw [ez] at hside ⊢
      exact ⟨⟨hU1, hside, fun h' => absurd h' hr⟩, Or.inr (Or.inl ⟨rfl, hr⟩)⟩
  · -- the two ends of the strip
    have key : b' = !b ∧ z'.1 = P.e b' ∧ z.1 = P.e b := by
      have h0 := P.lt₀; have h1 := P.lt₁
      have hzI : z.1 ∈ P.I b := hz
      have hzI' : z'.1 ∈ P.I b' := hz'
      unfold I at hzI hzI'
      unfold e
      rcases hn' with rfl | rfl
      · have g1 : z.1 = P.s₀ + 1 := by push_cast at hn; linarith [b1.2, b2.1]
        have g2 : z'.1 = P.s₀ := by push_cast at hn; linarith [b1.2, b2.1]
        have c1 : b = P.sB := by
          by_contra c; rw [if_neg c, g1] at hzI; linarith [hzI.2]
        have c2 : ¬ b' = P.sB := fun c => by rw [if_pos c, g2] at hzI'; linarith [hzI'.1]
        rw [if_pos c1, if_neg c2]
        exact ⟨by revert c1 c2; cases b <;> cases b' <;> cases P.sB <;> simp, g2, g1⟩
      · have g1 : z.1 = P.s₀ := by push_cast at hn; linarith [b1.1, b2.2]
        have g2 : z'.1 = P.s₀ + 1 := by push_cast at hn; linarith [b1.1, b2.2]
        have c1 : b' = P.sB := by
          by_contra c; rw [if_neg c, g2] at hzI'; linarith [hzI'.2]
        have c2 : ¬ b = P.sB := fun c => by rw [if_pos c, g1] at hzI; linarith [hzI.1]
        rw [if_pos c1, if_neg c2]
        exact ⟨by revert c1 c2; cases b <;> cases b' <;> cases P.sB <;> simp, g2, g1⟩
    obtain ⟨rfl, k1, k2⟩ := key
    have hr : P.dev z' ∈ openRay 𝒟.x 𝒟.w := hmem.2 ⟨h0, k1⟩
    have ez : z = (P.e b, z.2) := Prod.ext k2 rfl
    have ez' : z' = (P.e (!b), z.2) := Prod.ext k1 hh.symm
    have g1 : (glueMap 𝒟.γ 𝒟.src (!b) : Causal.Flat.lorentz 2) • P.dev z' = P.dev z := by
      rw [ez', glue_dev, Bool.not_not, ← ez]
    have g2 : (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • P.dev z = P.dev z' := by
      rw [ez, glue_dev, ← ez']
    refine ⟨⟨g1 ▸ hU3 hr, hside, fun _ => ?_⟩, Or.inr (Or.inr ⟨hr, (Bool.not_not b).symm, g1.symm⟩)⟩
    show (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • P.dev z ∈ 𝒟.U
    rw [g2]; exact hU1

/-- The parameter of a point of the cut disc. -/
def param (hP : P.IsAdapted) (p : 𝒟.Pts) : Par := (exists_dev_eq hP p.2.2.1).choose

theorem param_mem (hP : P.IsAdapted) (p : 𝒟.Pts) : param hP p ∈ P.piece p.1.2 :=
  (exists_dev_eq hP p.2.2.1).choose_spec.1

theorem dev_param (hP : P.IsAdapted) (p : 𝒟.Pts) : P.dev (param hP p) = p.1.1 :=
  (exists_dev_eq hP p.2.2.1).choose_spec.2

/-- The map of the cut disc to `𝔢(L)`. -/
def toSusp (hP : P.IsAdapted) (p : 𝒟.Pts) : BiSusp L := P.pt (param hP p)

theorem toSusp_eq (hP : P.IsAdapted) {p : 𝒟.Pts} {z : Par} (hz : z ∈ P.piece p.1.2)
    (h : P.dev z = p.1.1) : toSusp hP p = P.pt z :=
  (pt_eq_of_dev_eq hP (param_mem hP p) hz ((dev_param hP p).trans h.symm)).1

theorem toSusp_eq_iff (hP : P.IsAdapted) {p q : 𝒟.Pts} :
    toSusp hP p = toSusp hP q ↔ CutRel 𝒟.x 𝒟.w 𝒟.γ 𝒟.src p q := by
  have hdp := dev_param hP p
  have hdq := dev_param hP q
  constructor
  · intro h
    have := (core hP (param_mem hP q) (param_mem hP p) (b' := p.1.2) (by
      rw [hdp]; exact p.2) h.symm).2
    rwa [hdp, hdq] at this
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · rw [Subtype.ext h]
    · by_cases hb : p.1.2 = q.1.2
      · rw [Subtype.ext (Prod.ext h1 hb)]
      · have hbs : ∀ b, p.1.1 ∈ lineSide 𝒟.w b := by
          have a1 := p.2.2.1
          have a2 : p.1.1 ∈ lineSide 𝒟.w q.1.2 := h1 ▸ q.2.2.1
          intro b
          by_cases hb' : b = p.1.2
          · rw [hb']; exact a1
          · have : b = q.1.2 := by
              revert hb hb'; cases b <;> cases p.1.2 <;> cases q.1.2 <;> simp
            rw [this]; exact a2
        have hU : p.1.1 ∈ 𝒟.U := p.2.1
        by_cases hx : p.1.1 = 𝒟.x
        · have hm : ∀ b, ((P.e b, ⟨0, le_rfl, Real.pi_pos.le⟩) : Par) ∈ P.piece b := fun b =>
            P.e_mem b
          rw [toSusp_eq hP (hm p.1.2) (by rw [dev_zero rfl, hx]),
            toSusp_eq hP (hm q.1.2) (by rw [dev_zero rfl, ← h1, hx])]
          exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · have hπ : p.1.1 ≠ -𝒟.x := fun h => by
            have := lt_pi_of_mem (P := P) (z := (P.s₁, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩))
              (by rw [dev_pi rfl, ← h]; exact hU)
            exact lt_irrefl _ this
          have h0 := (tpMk_ne_zero_iff 𝒟.x).2 ⟨hx, hπ⟩
          rcases hP.both _ (hbs true) (hbs false) h0 with hd | hd
          · exact absurd ((CutGlue.mem_openRay_iff 𝒟.hx 𝒟.hw (𝒟.hU.pos _ hU)).2 ⟨h0, hd⟩) h2
          · obtain ⟨g1, g2⟩ := arcAngle_mem 𝒟.x h0 (P.v_ne P.s₁)
            have e : P.dev (P.s₁, ⟨_, g1.le, g2.le⟩) = p.1.1 :=
              arcPt_arcAngle 𝒟.x h0 (P.v_ne P.s₁) hd
            rw [toSusp_eq hP (P.s₁_mem p.1.2) e, toSusp_eq hP (P.s₁_mem q.1.2) (e.trans h1)]
    · have hz := param_mem hP p
      have hr := (dev_mem_ray_iff hP hz (by rw [hdp]; exact p.2.1)).1 (by rw [hdp]; exact h1)
      have ez : param hP p = (P.e p.1.2, (param hP p).2) := Prod.ext hr.2 rfl
      have e : P.dev (P.e (!p.1.2), (param hP p).2) = q.1.1 := by
        rw [← glue_dev, ← ez, hdp, h3]
      have hm : ((P.e (!p.1.2), (param hP p).2) : Par) ∈ P.piece q.1.2 := by
        rw [h2]; exact P.e_mem _
      rw [toSusp_eq hP hm e, ← pt_e, ← ez]
      rfl

/-- **The surgered disc in `𝔢(L)`.** -/
def incl (hP : P.IsAdapted) : 𝒟.Glued → BiSusp L :=
  Quotient.lift (toSusp hP) fun _ _ h => (toSusp_eq_iff hP).2 h

theorem incl_proj (hP : P.IsAdapted) (p : 𝒟.Pts) : incl hP (𝒟.proj p) = toSusp hP p := rfl

theorem incl_injective (hP : P.IsAdapted) : Function.Injective (incl hP) := by
  intro z z' h
  obtain ⟨p, rfl⟩ := CutDatum.proj_surjective z
  obtain ⟨q, rfl⟩ := CutDatum.proj_surjective z'
  exact CutDatum.proj_eq_proj.2 ((toSusp_eq_iff hP).1 h)

/-- **From the parameters to the cut disc**: a property holding near every parameter of `p` holds,
at some parameter, near `p`. -/
theorem eventually_of_param (hP : P.IsAdapted) (p : 𝒟.Pts) {R : Par → Prop}
    (h : ∀ z ∈ P.piece p.1.2, P.dev z = p.1.1 → ∀ᶠ z' in 𝓝[P.piece p.1.2] z, R z') :
    ∀ᶠ q in 𝓝 p, q.1.2 = p.1.2 ∧ ∃ z ∈ P.piece q.1.2, P.dev z = q.1.1 ∧ R z := by
  haveI : CompactSpace (P.piece p.1.2) := isCompact_iff_compactSpace.1 (isCompact_piece _)
  have hcl : IsClosedMap fun z : P.piece p.1.2 => P.dev z :=
    (continuous_dev.comp continuous_subtype_val).isClosedMap
  have h1 := hcl.eventually_nhds_fiber (p := fun z => R z) p.1.1 (fun z hz => by
    have := h z z.2 hz
    rw [nhds_subtype_eq_comap]
    exact (eventually_comap.2 ((eventually_nhdsWithin_iff.1 this).mono
      fun a ha b hb => by rw [hb]; exact ha (hb ▸ b.2))))
  have h2 : ∀ᶠ q : 𝒟.Pts in 𝓝 p, q.1.2 = p.1.2 := by
    have : Continuous fun q : 𝒟.Pts => q.1.2 := continuous_snd.comp continuous_subtype_val
    exact this.continuousAt.eventually (IsOpen.mem_nhds (isOpen_discrete {p.1.2}) rfl)
  have h3 : ∀ᶠ q : 𝒟.Pts in 𝓝 p, ∀ z : P.piece p.1.2, P.dev z = q.1.1 → R z := by
    have : Continuous fun q : 𝒟.Pts => q.1.1 := continuous_fst.comp continuous_subtype_val
    exact this.continuousAt.eventually h1
  filter_upwards [h2, h3] with q g2 g3
  refine ⟨g2, param hP q, param_mem hP q, dev_param hP q, ?_⟩
  exact g3 ⟨param hP q, g2 ▸ param_mem hP q⟩ (dev_param hP q)

theorem continuous_incl (hP : P.IsAdapted) : Continuous (incl hP) := by
  refine continuous_quot_lift _ (continuous_iff_continuousAt.2 fun p => ?_)
  intro O hO
  have := eventually_of_param hP p (R := fun z => P.pt z ∈ O) fun z hz hdz => by
    refine continuous_pt.continuousAt.continuousWithinAt.eventually ?_
    rw [← toSusp_eq hP hz hdz]; exact hO
  refine mem_map.2 ?_
  filter_upwards [this] with q hq
  obtain ⟨-, z, hz, hdz, hR⟩ := hq
  show toSusp hP q ∈ O
  rw [toSusp_eq hP hz hdz]; exact hR

/-- Kept points are stable on each part of the strip. -/
theorem eventually_mem_cutPts (hP : P.IsAdapted) {b : Bool} {z : Par} (hz : z ∈ P.piece b)
    (h : (P.dev z, b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U) :
    ∀ᶠ z' in 𝓝[P.piece b] z, (P.dev z', b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : ∀ᶠ z' in 𝓝[P.piece b] z, P.dev z' ∈ 𝒟.U :=
    continuous_dev.continuousAt.continuousWithinAt.eventually (𝒟.hU.isOpen.mem_nhds h1)
  by_cases he : z.1 = P.e b
  · have h4 : (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • P.dev z ∈ 𝒟.U := by
      rcases eq_or_lt_of_le z.2.2.1 with h0 | h0
      · have hfix : (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • 𝒟.x = 𝒟.x := by
          have := smul_arcPt 𝒟.x (glueMap 𝒟.γ 𝒟.src b) (P.v_ne 0) 0
          rwa [arcPt_zero, arcPt_zero] at this
        rw [dev_zero h0.symm, hfix]; exact 𝒟.hU.mem
      · exact h3 ((dev_mem_ray_iff hP hz h1).2 ⟨h0, he⟩)
    have e2 : ∀ᶠ z' in 𝓝[P.piece b] z,
        (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • P.dev z' ∈ 𝒟.U :=
      ((continuous_const_smul _).comp continuous_dev).continuousAt.continuousWithinAt.eventually
        (𝒟.hU.isOpen.mem_nhds h4)
    filter_upwards [e1, e2, self_mem_nhdsWithin] with z' g1 g2 g3
    exact ⟨g1, hP.side b _ g3 _ z'.2.2, fun _ => g2⟩
  · have e2 : ∀ᶠ z' : Par in 𝓝[P.piece b] z, z'.1 ≠ P.e b :=
      continuous_fst.continuousAt.continuousWithinAt.eventually (isOpen_ne.mem_nhds he)
    filter_upwards [e1, e2, self_mem_nhdsWithin] with z' g1 g2 g3
    exact ⟨g1, hP.side b _ g3 _ z'.2.2, fun h' => absurd ((dev_mem_ray_iff hP g3 g1).1 h').2 g2⟩

/-- **From the cut disc to `𝔢(L)`**: a property holding near every representative of a point of `S`
holds, on `S`, near its image. -/
theorem eventually_incl [T2Space (BiSusp L)] (hP : P.IsAdapted) (z₀ : 𝒟.Glued)
    {R : 𝒟.Glued → Prop} (h : ∀ p, 𝒟.proj p = z₀ → ∀ᶠ q in 𝓝 p, R (𝒟.proj q)) :
    ∀ᶠ y in 𝓝 (incl hP z₀), ∃ z, incl hP z = y ∧ R z := by
  set K : Set Par := P.piece true ∪ P.piece false
  haveI : CompactSpace K :=
    isCompact_iff_compactSpace.1 ((isCompact_piece _).union (isCompact_piece _))
  have hcl : IsClosedMap fun z : K => P.pt z :=
    (continuous_pt.comp continuous_subtype_val).isClosedMap
  have hloc : ∀ b, ∀ ζ : Par, P.pt ζ = incl hP z₀ →
      ∀ᶠ ζ' in 𝓝[P.piece b] ζ, ∃ z, incl hP z = P.pt ζ' ∧ R z := by
    intro b ζ hζ
    by_cases hb : ζ ∈ P.piece b
    swap
    · have : 𝓝[P.piece b] ζ = ⊥ := by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot, (isCompact_piece b).isClosed.closure_eq]
        exact hb
      rw [this]; exact eventually_bot
    obtain ⟨p, hp⟩ := CutDatum.proj_surjective z₀
    obtain ⟨c1, c2⟩ := core hP hb (param_mem hP p) (by rw [dev_param hP p]; exact p.2) (by
      rw [hζ, ← hp]; rfl)
    rw [dev_param hP p] at c2
    have hq : 𝒟.proj ⟨(P.dev ζ, b), c1⟩ = z₀ := by
      rw [← hp]; exact (CutDatum.proj_eq_proj.2 c2).symm
    obtain ⟨N, hN, hNR⟩ := (mem_nhds_subtype _ _ _).1 (h _ hq)
    have hc : ContinuousAt (fun ζ' => (P.dev ζ', b)) ζ :=
      (continuous_dev.prodMk continuous_const).continuousAt
    filter_upwards [eventually_mem_cutPts hP hb c1, hc.continuousWithinAt.eventually hN,
      self_mem_nhdsWithin] with ζ' g1 g2 g3
    exact ⟨𝒟.proj ⟨_, g1⟩, toSusp_eq hP (p := ⟨_, g1⟩) g3 rfl, hNR (a := ⟨_, g1⟩) g2⟩
  have h1 := hcl.eventually_nhds_fiber (p := fun ζ => ∃ z, incl hP z = P.pt ζ ∧ R z) (incl hP z₀)
    (fun ζ hζ => by
      have : ∀ᶠ ζ' in 𝓝[K] (ζ : Par), ∃ z, incl hP z = P.pt ζ' ∧ R z := by
        change ∀ᶠ ζ' in 𝓝[P.piece true ∪ P.piece false] (ζ : Par), _
        rw [nhdsWithin_union]
        exact eventually_sup.2 ⟨hloc true ζ hζ, hloc false ζ hζ⟩
      rw [nhds_subtype_eq_comap]
      exact (eventually_comap.2 ((eventually_nhdsWithin_iff.1 this).mono
        fun a ha b hb => by rw [hb]; exact ha (hb ▸ b.2))))
  filter_upwards [h1] with y hy
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  obtain ⟨s, rfl⟩ := P.periodic.surjective σ
  set n := ⌊s - P.s₀⌋
  have hn1 : P.s₀ + n ≤ s := by have := Int.floor_le (s - P.s₀); linarith
  have hn2 : s < P.s₀ + n + 1 := by have := Int.lt_floor_add_one (s - P.s₀); linarith
  have hE : P.E (s + ((-n : ℤ) : ℝ)) = P.E s := P.periodic.add_int _ _
  have hmem : ((s + ((-n : ℤ) : ℝ), t) : Par) ∈ K := by
    have g1 : P.s₀ ≤ s + ((-n : ℤ) : ℝ) := by push_cast; linarith
    have g2 : s + ((-n : ℤ) : ℝ) ≤ P.s₀ + 1 := by push_cast; linarith
    have : ∃ b, s + ((-n : ℤ) : ℝ) ∈ P.I b := by
      rcases le_total (s + ((-n : ℤ) : ℝ)) P.s₁ with g | g
      · exact ⟨!P.sB, by unfold I; rw [if_neg (by cases P.sB <;> simp)]; exact ⟨g1, g⟩⟩
      · exact ⟨P.sB, by unfold I; rw [if_pos rfl]; exact ⟨g, g2⟩⟩
    obtain ⟨b, hb⟩ := this
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  have := hy ⟨_, hmem⟩ (by show BiSusp.mk (P.E _) t = _; rw [hE])
  have e : P.pt (s + ((-n : ℤ) : ℝ), t) = BiSusp.mk (P.E s) t := by
    show BiSusp.mk (P.E _) t = _; rw [hE]
  rwa [← e]

/-- **`S` is an open subset of `𝔢(L)`.** -/
theorem isOpenEmbedding_incl [T2Space (BiSusp L)] (hP : P.IsAdapted) :
    IsOpenEmbedding (incl hP) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_incl hP)
    (incl_injective hP) (isOpenMap_iff_nhds_le.2 fun z₀ O hO => ?_)
  have := eventually_incl hP z₀ (R := fun z => incl hP z ∈ O) fun p hp =>
    (CutDatum.continuous_proj.continuousAt (x := p)).eventually (by rw [hp]; exact hO)
  filter_upwards [this] with y hy
  obtain ⟨z, rfl, hz⟩ := hy
  exact hz

/-- A property holding near every representative of a point of `S` holds near the point. -/
theorem eventually_glued [T2Space (BiSusp L)] (hP : P.IsAdapted) (z₀ : 𝒟.Glued)
    {R : 𝒟.Glued → Prop} (h : ∀ p, 𝒟.proj p = z₀ → ∀ᶠ q in 𝓝 p, R (𝒟.proj q)) :
    ∀ᶠ z in 𝓝 z₀, R z := by
  filter_upwards [(continuous_incl hP).continuousAt.eventually (eventually_incl hP z₀ h)] with z hz
  obtain ⟨z', h1, h2⟩ := hz
  exact incl_injective hP h1 ▸ h2

end LinkStrip


/-! ## 6. The HS-structure of the surgered disc -/

namespace CutGlue

variable {x : HS 2} {w : 𝕄}

theorem rayPt_zero (x : HS 2) (w : 𝕄) : rayPt x w 0 = x := by
  rw [rayPt, zero_smul, add_zero, rayNormalize_raySphere]

theorem continuous_rayPt (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) :
    Continuous (rayPt x w) := continuous_iff_continuousAt.2 fun s =>
  (continuousAt_rayNormalize x (ray_ne_zero hx hw s)).comp (f := fun s : ℝ => (x : 𝕄) + s • w)
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt

theorem rayPt_mem_lineSide (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) (s : ℝ)
    (b : Bool) : rayPt x w s ∈ lineSide w b := by
  have : Causal.Flat.minkB ((rayPt x w s : HS 2) : 𝕄) w = 0 := by
    rw [coe_rayPt hx hw, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left, hw.perp,
      Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hw.null]
    ring
  rw [mem_lineSide_iff hw, this]
  cases b <;> simp

/-- The points of the half-sphere of `x` on both closed sides are the points `[x + t w]`. -/
theorem exists_rayPt_of_both (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) {σ : HS 2}
    (hσ : 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)) (h1 : σ ∈ lineSide w true)
    (h2 : σ ∈ lineSide w false) : ∃ t, rayPt x w t = σ := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  rw [mem_lineSide_iff hw] at h1 h2
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  have hw1 : w.1 ≠ 0 := fun h => hw.ne (Causal.Flat.eq_zero_of_fst_eq_zero h hw.null.le)
  have hB : Causal.Flat.minkB (σ : 𝕄) w = 0 :=
    (mul_eq_zero.1 (le_antisymm h1 h2)).resolve_left hw1
  obtain ⟨h00, h11, h01, hx0, hx1, -, -⟩ := frame hx
  obtain ⟨a, b, hwab, hab, ha⟩ := IsNullTangent.decomp hx hw
  obtain ⟨a', b', hσ'⟩ := exists_comb hx (σ : 𝕄)
  set k := Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) / Causal.Flat.minkQ (x : 𝕄)
  have hk : 0 < k := div_pos hσ hQ
  have h3 : -(a' * a) + b' * b = 0 := by
    rw [← hB, hσ', Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, hw.perp, hwab]
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_right, h00, h11, h01, Causal.Flat.minkB_comm (jVec x) (GammaP.dsE₀ x)]
    ring
  have h4 : b' = a' / a * b := by
    have hb : b ≠ 0 := fun h => ha (by rw [h] at hab; nlinarith)
    refine mul_right_cancel₀ hb ?_
    rw [mul_assoc, ← sq, hab]
    field_simp
    linarith
  refine ⟨a' / a / k, ?_⟩
  have h5 : (σ : 𝕄) = k • ((x : 𝕄) + (a' / a / k) • w) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hk.ne', hwab, smul_add, smul_smul, smul_smul,
      div_mul_cancel₀ _ ha, ← h4]
    exact hσ'
  rw [rayPt, ← rayNormalize_smul_of_pos x (ray_ne_zero hx hw _) hk, ← h5, rayNormalize_raySphere]

theorem rayPt_mem_openRay_iff (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) (s : ℝ) :
    rayPt x w s ∈ openRay x w ↔ 0 < s :=
  ⟨fun ⟨_, h, h'⟩ => rayPt_injective hx hw h' ▸ h, fun h => ⟨s, h, rfl⟩⟩

end CutGlue

namespace CutDatum

variable (𝒟 : CutDatum)

theorem x_mem_lineSide (b : Bool) : 𝒟.x ∈ lineSide 𝒟.w b := by
  have := CutGlue.rayPt_mem_lineSide 𝒟.hx 𝒟.hw 0 b
  rwa [CutGlue.rayPt_zero] at this

theorem x_notMem_ray : 𝒟.x ∉ openRay 𝒟.x 𝒟.w := fun h =>
  ((CutGlue.mem_openRay_iff 𝒟.hx 𝒟.hw (𝒟.hU.pos _ 𝒟.hU.mem)).1 h).1 (tpMk_self 𝒟.x)

/-- `x`, on the future side. -/
def apexPt : 𝒟.Pts :=
  ⟨(𝒟.x, true), 𝒟.hU.mem, 𝒟.x_mem_lineSide true, fun h => absurd h 𝒟.x_notMem_ray⟩

/-- **The point `x` of the surgered disc.** -/
def apex : 𝒟.Glued := 𝒟.proj 𝒟.apexPt

variable {𝒟}

theorem proj_eq_apex_iff {p : 𝒟.Pts} : 𝒟.proj p = 𝒟.apex ↔ p.1.1 = 𝒟.x := by
  rw [apex, proj_eq_proj]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h1, -, h3⟩)
    · rw [h]; rfl
    · exact h
    · have h4 : 𝒟.x ∈ openRay 𝒟.x 𝒟.w := by
        have := smul_mem_openRay 𝒟.hx 𝒟.hw (glueMap 𝒟.γ 𝒟.src p.1.2) h1
        rwa [← h3] at this
      exact absurd h4 𝒟.x_notMem_ray
  · intro h
    exact Or.inr (Or.inl ⟨h, by rw [h]; exact 𝒟.x_notMem_ray⟩)

variable (𝒟) in
/-- **The charts of `S`**: the open partial homeomorphisms of `S ∖ {x}` to `HS²` which read, on each
of the two closed sides, near every point, as the inclusion of that side in `HS²` followed by an
element of `SO₀(1,2)`. -/
def hsAtlas : Set (OpenPartialHomeomorph 𝒟.Glued (HS 2)) :=
  {e | 𝒟.apex ∉ e.source ∧ ∀ p : 𝒟.Pts, 𝒟.proj p ∈ e.source →
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, e (𝒟.proj q) = g • q.1.1}

/-- **Along the seam**: near two glued points off `x`, there are glued pairs over two different
points of the light-like line. -/
theorem exists_seam {p p' : 𝒟.Pts} (h : 𝒟.proj p = 𝒟.proj p') (hne : p ≠ p')
    (hp : 𝒟.proj p ≠ 𝒟.apex) {N N' : Set 𝒟.Pts} (hN : N ∈ 𝓝 p) (hN' : N' ∈ 𝓝 p') :
    ∃ s s' : ℝ, s ≠ s' ∧ ∀ r ∈ ({s, s'} : Set ℝ), ∃ q ∈ N, ∃ q' ∈ N', 𝒟.proj q = 𝒟.proj q' ∧
      q.1.1 = rayPt 𝒟.x 𝒟.w r := by
  have hx := 𝒟.hx
  have hw := 𝒟.hw
  obtain ⟨M, hM, hMN⟩ := (mem_nhds_subtype _ _ _).1 hN
  obtain ⟨M', hM', hMN'⟩ := (mem_nhds_subtype _ _ _).1 hN'
  have hpx : p.1.1 ≠ 𝒟.x := fun h' => hp (proj_eq_apex_iff.2 h')
  have hcr := CutGlue.continuous_rayPt hx hw
  have hopen := 𝒟.hU.isOpen
  -- it is enough to find the pairs over all parameters near one
  suffices H : ∃ t : ℝ, ∀ᶠ r in 𝓝 t, ∃ q ∈ N, ∃ q' ∈ N', 𝒟.proj q = 𝒟.proj q' ∧
      q.1.1 = rayPt 𝒟.x 𝒟.w r by
    obtain ⟨t, ht⟩ := H
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ht
    refine ⟨t, t + ε / 2, by linarith, ?_⟩
    rintro r (rfl | rfl)
    · exact hball (by rw [dist_self]; exact hε)
    · refine hball ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε
  rcases proj_eq_proj.1 h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact absurd (Subtype.ext h1) hne
  · -- on the opposite ray
    have hb : p.1.2 ≠ p'.1.2 := fun h' => hne (Subtype.ext (Prod.ext h1 h'))
    have hs : ∀ b, p.1.1 ∈ lineSide 𝒟.w b := by
      have a1 := p.2.2.1
      have a2 : p.1.1 ∈ lineSide 𝒟.w p'.1.2 := h1 ▸ p'.2.2.1
      intro b
      by_cases hb' : b = p.1.2
      · rw [hb']; exact a1
      · have : b = p'.1.2 := by
          revert hb hb'; cases b <;> cases p.1.2 <;> cases p'.1.2 <;> simp
        rw [this]; exact a2
    obtain ⟨t, ht⟩ := CutGlue.exists_rayPt_of_both hx hw (𝒟.hU.pos _ p.2.1) (hs true) (hs false)
    have ht0 : t < 0 := by
      rcases lt_trichotomy t 0 with h' | h' | h'
      · exact h'
      · exact absurd (by rw [← ht, h', CutGlue.rayPt_zero]) hpx
      · exact absurd ⟨t, h', ht⟩ h2
    refine ⟨t, ?_⟩
    have e1 : ∀ᶠ r in 𝓝 t, rayPt 𝒟.x 𝒟.w r ∈ 𝒟.U :=
      hcr.continuousAt.eventually (hopen.mem_nhds (by rw [ht]; exact p.2.1))
    have e2 : ∀ᶠ r in 𝓝 t, (rayPt 𝒟.x 𝒟.w r, p.1.2) ∈ M :=
      (hcr.prodMk continuous_const).continuousAt.eventually
        (show M ∈ 𝓝 (rayPt 𝒟.x 𝒟.w t, p.1.2) by rw [ht]; exact hM)
    have e3 : ∀ᶠ r in 𝓝 t, (rayPt 𝒟.x 𝒟.w r, p'.1.2) ∈ M' :=
      (hcr.prodMk continuous_const).continuousAt.eventually
        (show M' ∈ 𝓝 (rayPt 𝒟.x 𝒟.w t, p'.1.2) by rw [ht, h1]; exact hM')
    filter_upwards [e1, e2, e3, eventually_lt_nhds ht0] with r g1 g2 g3 g4
    have hr : rayPt 𝒟.x 𝒟.w r ∉ openRay 𝒟.x 𝒟.w := fun h' =>
      absurd ((CutGlue.rayPt_mem_openRay_iff hx hw r).1 h') (not_lt.2 g4.le)
    have m : ∀ b, (rayPt 𝒟.x 𝒟.w r, b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U := fun b =>
      ⟨g1, CutGlue.rayPt_mem_lineSide hx hw r b, fun h' => absurd h' hr⟩
    exact ⟨⟨_, m p.1.2⟩, hMN g2, ⟨_, m p'.1.2⟩, hMN' g3,
      proj_eq_proj.2 (Or.inr (Or.inl ⟨rfl, hr⟩)), rfl⟩
  · -- on the ray
    set A : Causal.Flat.lorentz 2 := (glueMap 𝒟.γ 𝒟.src p.1.2 : Causal.Flat.lorentz 2)
    have hAinv : ∀ σ : HS 2, (glueMap 𝒟.γ 𝒟.src (!p.1.2) : Causal.Flat.lorentz 2) • A • σ = σ :=
      fun σ => by rw [glueMap_not]; exact inv_smul_smul A σ
    obtain ⟨t, ht0, ht⟩ := h1
    refine ⟨t, ?_⟩
    have hp' : A • p.1.1 = p'.1.1 := h3.symm
    have hcA : Continuous fun r => A • rayPt 𝒟.x 𝒟.w r := (continuous_const_smul A).comp hcr
    have e1 : ∀ᶠ r in 𝓝 t, rayPt 𝒟.x 𝒟.w r ∈ 𝒟.U :=
      hcr.continuousAt.eventually (hopen.mem_nhds (by rw [ht]; exact p.2.1))
    have e1' : ∀ᶠ r in 𝓝 t, A • rayPt 𝒟.x 𝒟.w r ∈ 𝒟.U :=
      hcA.continuousAt.eventually (hopen.mem_nhds (show A • rayPt 𝒟.x 𝒟.w t ∈ 𝒟.U by rw [ht, hp']; exact p'.2.1))
    have e2 : ∀ᶠ r in 𝓝 t, (rayPt 𝒟.x 𝒟.w r, p.1.2) ∈ M :=
      (hcr.prodMk continuous_const).continuousAt.eventually
        (show M ∈ 𝓝 (rayPt 𝒟.x 𝒟.w t, p.1.2) by rw [ht]; exact hM)
    have e3 : ∀ᶠ r in 𝓝 t, (A • rayPt 𝒟.x 𝒟.w r, !p.1.2) ∈ M' :=
      (hcA.prodMk continuous_const).continuousAt.eventually
        (show M' ∈ 𝓝 (A • rayPt 𝒟.x 𝒟.w t, !p.1.2) by rw [ht, hp', ← h2]; exact hM')
    filter_upwards [e1, e1', e2, e3, eventually_gt_nhds ht0] with r g1 g1' g2 g3 g4
    have hr : rayPt 𝒟.x 𝒟.w r ∈ openRay 𝒟.x 𝒟.w := ⟨r, g4, rfl⟩
    obtain ⟨c, -, -, -, hc⟩ := exists_ray_factor hx hw (glueMap 𝒟.γ 𝒟.src p.1.2)
    have m : (rayPt 𝒟.x 𝒟.w r, p.1.2) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U :=
      ⟨g1, CutGlue.rayPt_mem_lineSide hx hw r _, fun _ => g1'⟩
    have m' : (A • rayPt 𝒟.x 𝒟.w r, !p.1.2) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U :=
      ⟨g1', by
        show A • rayPt 𝒟.x 𝒟.w r ∈ _
        rw [hc r]; exact CutGlue.rayPt_mem_lineSide hx hw _ _, fun _ => by
        show (glueMap 𝒟.γ 𝒟.src (!p.1.2) : Causal.Flat.lorentz 2) • A • rayPt 𝒟.x 𝒟.w r ∈ _
        rw [hAinv]; exact g1⟩
    exact ⟨⟨_, m⟩, hMN g2, ⟨_, m'⟩, hMN' g3, proj_eq_proj.2 (Or.inr (Or.inr ⟨hr, rfl, rfl⟩)), rfl⟩

/-- **A chart of `𝔢(L)` read on the cut disc.** -/
theorem _root_.GX.LinkStrip.eventually_chart {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {w : 𝕄} {γ : GammaP C.pt} {src : Bool} {hx : C.pt ∈ HS.piece 2 .deSitter}
    {hw : IsNullTangent C.pt w} {U : Set (HS 2)} {hU : IsStarNhd C.pt U} {Δ : C.DevData}
    {P : LinkStrip ⟨C.pt, hx, w, hw, γ, src, U, hU⟩ L} (hE : P.E = Δ.E) (hv : P.v = Δ.vlift)
    (hP : P.IsAdapted) {χ : OpenPartialHomeomorph (BiSusp L) (HS 2)} (hχ : χ ∈ Δ.suspAtlas)
    (p : (⟨C.pt, hx, w, hw, γ, src, U, hU⟩ : CutDatum).Pts) (hp : LinkStrip.toSusp hP p ∈ χ.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, χ (LinkStrip.toSusp hP q) = g • q.1.1 := by
  set z := LinkStrip.param hP p
  have hz := LinkStrip.param_mem hP p
  have hdz := LinkStrip.dev_param hP p
  have hreg : 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < Real.pi := by
    have : LinkStrip.toSusp hP p ∈ support Δ.suspAtlas := mem_support.2 ⟨χ, hχ, hp⟩
    rw [Δ.support_suspAtlas] at this
    exact BiSusp.notMem_poles_iff.1 this
  have hpt : ∀ z' : LinkStrip.Par, P.pt z' = BiSusp.mk (Δ.E z'.1) z'.2 := fun z' => by rw [← hE]; rfl
  obtain ⟨g, hg⟩ := GammaLinkCircle.DevData.eventually_chart_lift' (Δ := Δ) hχ
    (ŝ := fun z' : LinkStrip.Par => z'.1) continuous_fst (τ := fun z' => z'.2) (x₀ := z) hreg.1 hreg.2
    (by rw [← hpt]; exact hp)
  refine ⟨g, ?_⟩
  have := LinkStrip.eventually_of_param hP p
    (R := fun z' => χ (P.pt z') = (g : Causal.Flat.lorentz 2) • P.dev z') fun z' hz' hd => by
      have ez : z = z' := (LinkStrip.pt_eq_of_dev_eq hP hz hz' (hdz.trans hd.symm)).2 hreg.1 hreg.2
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      rw [← ez]
      filter_upwards [hg] with a ha
      rw [hpt, ha, ← hv]; rfl
  filter_upwards [this] with q hq
  obtain ⟨-, z', hz', hd, hR⟩ := hq
  rw [LinkStrip.toSusp_eq hP hz' hd, hR, hd]

/-- The surgery link and its strip exist (for the link of `GX.exists_isCutGlueLink`). -/
theorem exists_strip_link (𝒟 : CutDatum) : ∃ (L : Type) (_ : TopologicalSpace L)
    (P : LinkStrip 𝒟 L), T2Space (BiSusp L) ∧ P.IsAdapted := by
  obtain ⟨L, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink 𝒟.hx 𝒟.w 𝒟.γ 𝒟.src
  obtain ⟨-, P, -, -, hP⟩ := h.exists_strip 𝒟.hx 𝒟.hw 𝒟.hU
  exact ⟨L, inferInstance, P, (GammaLinkCircle.mk 𝒟.x cs hcs hL).t2Space_susp, hP⟩

/-- **A property holding near every representative of a point of `S` holds near the point.** -/
theorem eventually_of_reps (z₀ : 𝒟.Glued) {R : 𝒟.Glued → Prop}
    (h : ∀ p, 𝒟.proj p = z₀ → ∀ᶠ q in 𝓝 p, R (𝒟.proj q)) : ∀ᶠ z in 𝓝 z₀, R z := by
  obtain ⟨L, _, P, hT, hP⟩ := exists_strip_link 𝒟
  exact LinkStrip.eventually_glued hP z₀ h

/-- **The chart changes of `S` are elements of `SO₀(1,2)`**, along the seam too. -/
theorem hsAtlas_eventually {e e' : OpenPartialHomeomorph 𝒟.Glued (HS 2)} (he : e ∈ 𝒟.hsAtlas)
    (he' : e' ∈ 𝒟.hsAtlas) {z : 𝒟.Glued} (hz : z ∈ e.source) (hz' : z ∈ e'.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 z, e' y = g • e y := by
  have hza : z ≠ 𝒟.apex := fun h => he.1 (h ▸ hz)
  have loc : ∀ p, 𝒟.proj p = z → ∃ g g₁ : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p,
      e' (𝒟.proj q) = g • e (𝒟.proj q) ∧ e (𝒟.proj q) = g₁ • q.1.1 := by
    intro p hp
    obtain ⟨g₁, h₁⟩ := he.2 p (hp ▸ hz)
    obtain ⟨g₂, h₂⟩ := he'.2 p (hp ▸ hz')
    refine ⟨g₂ * g₁⁻¹, g₁, ?_⟩
    filter_upwards [h₁, h₂] with q a1 a2
    exact ⟨by rw [a1, a2, mul_smul, inv_smul_smul], a1⟩
  obtain ⟨p₀, hp₀⟩ := proj_surjective z
  obtain ⟨g, g₁, hg⟩ := loc p₀ hp₀
  refine ⟨g, eventually_of_reps z fun p hp => ?_⟩
  by_cases hpp : p₀ = p
  · subst hpp; exact hg.mono fun q hq => hq.1
  obtain ⟨g', g₁', hg'⟩ := loc p hp
  have hgg : g' = g := by
    · obtain ⟨s, s', hss, hs⟩ := exists_seam (hp₀.trans hp.symm) hpp (hp₀ ▸ hza) hg hg'
      have key : ∀ r ∈ ({s, s'} : Set ℝ),
          ((g' * g₁)⁻¹ * (g * g₁)) • rayPt 𝒟.x 𝒟.w r = rayPt 𝒟.x 𝒟.w r := by
        intro r hr
        obtain ⟨q, hq, q', hq', hqq, hqr⟩ := hs r hr
        have a1 : g • e (𝒟.proj q) = g' • e (𝒟.proj q) := by
          rw [← hq.1, hqq]; exact hq'.1
        rw [hq.2, hqr, ← mul_smul, ← mul_smul] at a1
        rw [mul_smul, a1, inv_smul_smul]
      have h1 := CutGlue.eq_one_of_fix_two 𝒟.hx 𝒟.hw hss (key s (by simp)) (key s' (by simp))
      have h2 : g * g₁ = g' * g₁ := by
        have := congrArg (g' * g₁ * ·) h1
        simpa [mul_assoc] using this
      exact (mul_right_cancel h2).symm
  filter_upwards [hg'] with q hq
  rw [hq.1, hgg]

end CutDatum


namespace CutDatum

variable {𝒟 : CutDatum}

instance : Nonempty 𝒟.Glued := ⟨𝒟.apex⟩

end CutDatum

namespace LinkStrip

variable {𝒟 : CutDatum} {L : Type} [TopologicalSpace L] {P : LinkStrip 𝒟 L}

/-- `S` as an open subset of `𝔢(L)`, an open partial homeomorphism with source `S`. -/
def inclHomeo [T2Space (BiSusp L)] (hP : P.IsAdapted) :
    OpenPartialHomeomorph 𝒟.Glued (BiSusp L) :=
  (isOpenEmbedding_incl hP).toOpenPartialHomeomorph (incl hP)

theorem ht_incl_apex (hP : P.IsAdapted) : BiSusp.ht (incl hP 𝒟.apex) = 0 := by
  have h := toSusp_eq hP (p := 𝒟.apexPt) (z := (P.e true, ⟨0, le_rfl, Real.pi_pos.le⟩))
    (P.e_mem true) (dev_zero rfl)
  show BiSusp.ht (toSusp hP 𝒟.apexPt) = 0
  rw [h]; rfl

/-- `S` meets the two apices of `𝔢(L)` at `x ↦ p̄` only. -/
theorem incl_mem_poles_iff (hP : P.IsAdapted) (z : 𝒟.Glued) :
    incl hP z ∈ BiSusp.poles L ↔ z = 𝒟.apex := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := CutDatum.proj_surjective z
    have hπ := lt_pi_of_mem (P := P) (z := param hP p) (by rw [dev_param]; exact p.2.1)
    have h' : ((param hP p).2 : ℝ) = 0 ∨ ((param hP p).2 : ℝ) = Real.pi := h
    rcases h' with h' | h'
    · refine CutDatum.proj_eq_apex_iff.2 ?_
      rw [← dev_param hP p, dev_zero h']
    · exact absurd h' hπ.ne
  · rintro rfl
    exact Or.inl (ht_incl_apex hP)

end LinkStrip

section Chart

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {w : 𝕄} {γ : GammaP C.pt} {src : Bool} {hx : C.pt ∈ HS.piece 2 .deSitter}
    {hw : IsNullTangent C.pt w} {U : Set (HS 2)} {hU : IsStarNhd C.pt U} {Δ : C.DevData}
    {P : LinkStrip ⟨C.pt, hx, w, hw, γ, src, U, hU⟩ L}

/-- The cone charts of `𝔢(L)` are charts of `S`. -/
theorem LinkStrip.trans_mem_hsAtlas [T2Space (BiSusp L)] (hE : P.E = Δ.E) (hv : P.v = Δ.vlift)
    (hP : P.IsAdapted) {χ : OpenPartialHomeomorph (BiSusp L) (HS 2)} (hχ : χ ∈ Δ.suspAtlas) :
    (LinkStrip.inclHomeo hP).trans χ ∈
      CutDatum.hsAtlas ⟨C.pt, hx, w, hw, γ, src, U, hU⟩ := by
  refine ⟨fun h => ?_, fun p hp => ?_⟩
  · have h1 : LinkStrip.incl hP (CutDatum.apex _) ∈ support Δ.suspAtlas :=
      mem_support.2 ⟨χ, hχ, h.2⟩
    rw [Δ.support_suspAtlas] at h1
    exact h1 ((LinkStrip.incl_mem_poles_iff hP _).2 rfl)
  · exact LinkStrip.eventually_chart hE hv hP hχ p hp.2

end Chart

namespace CutDatum

variable (𝒟 : CutDatum)

theorem support_hsAtlas : support 𝒟.hsAtlas = {𝒟.apex}ᶜ := by
  ext z
  rw [mem_support, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hz⟩ rfl
    exact he.1 hz
  · intro hz
    obtain ⟨L, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink 𝒟.hx 𝒟.w 𝒟.γ 𝒟.src
    obtain ⟨Δ, P, hE, hv, hP⟩ := h.exists_strip 𝒟.hx 𝒟.hw 𝒟.hU
    haveI := (GammaLinkCircle.mk 𝒟.x cs hcs hL).t2Space_susp
    have h1 : LinkStrip.incl hP z ∈ support Δ.suspAtlas := by
      rw [Δ.support_suspAtlas]
      exact fun h' => hz ((LinkStrip.incl_mem_poles_iff hP z).1 h')
    obtain ⟨χ, hχ, hzχ⟩ := mem_support.1 h1
    exact ⟨_, LinkStrip.trans_mem_hsAtlas hE hv hP hχ, ⟨trivial, hzχ⟩⟩

/-- **The surgered disc `S` as a singular HS-surface**: `𝒮 = {x}`, and the charts of `S ∖ {x}` are
those for which the two sides of the cut disc are developed in `HS²` by the inclusion. -/
def hsStructure : SingularHSStructure 𝒟.Glued where
  sing := {𝒟.apex}
  atlas := 𝒟.hsAtlas
  compatible _ he _ he' :=
    symm_trans_mem_gxGroupoid fun _ hz => hsAtlas_eventually he he' hz.1 hz.2
  support_eq := 𝒟.support_hsAtlas

end CutDatum

/-- **The surgered disc is an open neighbourhood of the apex `p̄` of `𝔢(L)`**, `L` any link of the
surgery and any developing data: a homeomorphism of `S` onto an open set of `𝔢(L)`, sending `x` to
`p̄`, which is an HS-isomorphism off `x`. -/
theorem GammaLinkCircle.IsCutGlueLink.exists_isIso {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {w : 𝕄} {γ : GammaP C.pt} {src : Bool} (h : C.IsCutGlueLink w γ src)
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) {U : Set (HS 2)}
    (hU : IsStarNhd C.pt U) (Δ : C.DevData) :
    haveI : Nonempty L := C.nonempty
    ∃ φ : OpenPartialHomeomorph (CutDatum.Glued ⟨C.pt, hx, w, hw, γ, src, U, hU⟩) (BiSusp L),
      φ.source = univ ∧ φ (CutDatum.apex _) = BiSusp.north L ∧
        (CutDatum.hsStructure ⟨C.pt, hx, w, hw, γ, src, U, hU⟩).IsIso Δ.suspStructure φ := by
  haveI : Nonempty L := C.nonempty
  haveI := C.t2Space_susp
  obtain ⟨Δ₀, P, hE, hv, hP⟩ := h.exists_strip hx hw hU
  have hiso : (CutDatum.hsStructure ⟨C.pt, hx, w, hw, γ, src, U, hU⟩).IsIso Δ₀.suspStructure
      (LinkStrip.inclHomeo hP) := by
    refine ⟨fun z _ => LinkStrip.incl_mem_poles_iff hP z, fun z _ _ e he hz χ hχ hzχ => ?_⟩
    exact CutDatum.hsAtlas_eventually he (LinkStrip.trans_mem_hsAtlas hE hv hP hχ) hz ⟨trivial, hzχ⟩
  obtain ⟨φ, h1, h2, -, h4⟩ := GammaLinkCircle.DevData.exists_isIso_trans Δ₀ Δ hiso
  refine ⟨φ, h1.trans rfl, ?_, h4⟩
  have h5 : BiSusp.ht (φ (CutDatum.apex _)) = 0 := (h2 _ trivial).2 (LinkStrip.ht_incl_apex hP)
  generalize φ (CutDatum.apex _) = y at h5
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h5, rfl⟩))

/-! ## 7. The surgered disc is a disc -/

namespace SuspDisc

section

variable {S : Type*} [TopologicalSpace S]

/-- The radial function `sin h / (1 + cos h) = tan (h / 2)`. -/
def polRad (h : ℝ) : ℝ := Real.sin h / (1 + Real.cos h)

theorem one_add_cos_pos {h : ℝ} (h0 : 0 ≤ h) (hπ : h < Real.pi) : 0 < 1 + Real.cos h := by
  have := Real.strictAntiOn_cos ⟨h0, hπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hπ
  rw [Real.cos_pi] at this
  linarith

theorem sph2_norm (y : Sph2) : (y : Euc3).fst ^ 2 + ‖(y : Euc3).snd‖ ^ 2 = 1 := by
  have h := WithLp.prod_norm_eq_of_L2 (y : Euc3)
  rw [norm_raySphere] at h
  have h' := Real.sqrt_eq_one.1 h.symm
  rwa [Real.norm_eq_abs, sq_abs] at h'

/-- The point of the sphere of stereographic coordinate `z`. -/
def stereoInv (z : ℂ) : Sph2 :=
  ⟨WithLp.toLp 2 ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2), ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z), by
    rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_eq_one.2 ?_
    show ‖(1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)‖ ^ 2 + ‖((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z‖ ^ 2 = 1
    have h1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring⟩

theorem continuous_stereoInv : Continuous stereoInv := by
  refine Continuous.subtype_mk ?_ _
  refine (WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (Continuous.prodMk ?_ ?_)
  · exact ((continuous_const.sub (continuous_norm.pow 2)).div
      (continuous_const.add (continuous_norm.pow 2)) fun z => by positivity)
  · exact (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.add (continuous_norm.pow 2))
      fun z => (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity).ne')).mul continuous_id

/-- **The stereographic chart of `𝕊²`** from `(−1, 0)`. -/
def stereo : OpenPartialHomeomorph Sph2 ℂ where
  toFun y := (((1 + (y : Euc3).fst)⁻¹ : ℝ) : ℂ) * (y : Euc3).snd
  invFun := stereoInv
  source := {y | (y : Euc3).fst ≠ -1}
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := by
    show (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ≠ -1
    have h1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    intro h
    rw [div_eq_iff h1.ne'] at h
    linarith
  left_inv' y hy := by
    have hn := sph2_norm y
    set a := (y : Euc3).fst with ha
    set ζ := (y : Euc3).snd with hζ
    have h1 : 0 < 1 + a := by
      have h2 : -1 ≤ a := by nlinarith [sq_nonneg ‖ζ‖]
      have h3 : a ≠ -1 := hy
      have := lt_of_le_of_ne h2 (Ne.symm h3)
      linarith
    have hz : ‖(((1 + a)⁻¹ : ℝ) : ℂ) * ζ‖ ^ 2 = (1 - a) / (1 + a) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [show ‖ζ‖ ^ 2 = (1 - a) * (1 + a) by linarith]
      field_simp
    have h2 : 1 + (1 - a) / (1 + a) = 2 / (1 + a) := by field_simp; ring
    refine Subtype.ext ?_
    show WithLp.toLp 2 ((1 - ‖(((1 + a)⁻¹ : ℝ) : ℂ) * ζ‖ ^ 2) /
      (1 + ‖(((1 + a)⁻¹ : ℝ) : ℂ) * ζ‖ ^ 2), ((2 / (1 + ‖(((1 + a)⁻¹ : ℝ) : ℂ) * ζ‖ ^ 2) : ℝ) : ℂ) *
        ((((1 + a)⁻¹ : ℝ) : ℂ) * ζ)) = (y : Euc3)
    rw [hz, h2]
    have h3 : (1 - (1 - a) / (1 + a)) / (2 / (1 + a)) = a := by field_simp; ring
    have h4 : (2 / (2 / (1 + a))) = 1 + a := by field_simp
    rw [h3, h4, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h1.ne', Complex.ofReal_one,
      one_mul]
    rfl
  right_inv' z _ := by
    show (((1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) *
      (((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z) = z
    have h1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : (1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2))⁻¹ * (2 / (1 + ‖z‖ ^ 2)) = 1 := by
      have : 1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by field_simp; ring
      rw [this]; exact inv_mul_cancel₀ (by positivity)
    rw [← mul_assoc, ← Complex.ofReal_mul, h2, Complex.ofReal_one, one_mul]
  open_source := isOpen_ne_fun
    ((WithLp.prod_continuous_ofLp 2 ℝ ℂ).fst.comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have c1 : Continuous fun y : Sph2 => (y : Euc3).fst :=
      (WithLp.prod_continuous_ofLp 2 ℝ ℂ).fst.comp continuous_subtype_val
    have c2 : Continuous fun y : Sph2 => (y : Euc3).snd :=
      (WithLp.prod_continuous_ofLp 2 ℝ ℂ).snd.comp continuous_subtype_val
    refine (Complex.continuous_ofReal.comp_continuousOn ((continuous_const.add c1).continuousOn.inv₀
      fun y (hy : (y : Euc3).fst ≠ -1) h => hy (by
        have h' : 1 + (y : Euc3).fst = 0 := h
        linarith))).mul c2.continuousOn
  continuousOn_invFun := continuous_stereoInv.continuousOn

/-- **Polar coordinates of the suspension** off its second apex: `[σ, h] ↦ tan (h / 2) φ(σ)`. -/
def polar (φ : S ≃ₜ Circle) : OpenPartialHomeomorph (BiSusp S) ℂ :=
  (BiSusp.homeomorphSph2 φ).toOpenPartialHomeomorph.trans stereo

theorem polar_mk (φ : S ≃ₜ Circle) (σ : S) (h : Icc (0 : ℝ) Real.pi) :
    polar φ (BiSusp.mk σ h) = ((polRad h : ℝ) : ℂ) * (φ σ : ℂ) := by
  show (((1 + Real.cos h)⁻¹ : ℝ) : ℂ) * ((Real.sin h : ℂ) * (φ σ : ℂ)) = _
  rw [polRad, div_eq_inv_mul, Complex.ofReal_mul, mul_assoc]

theorem mem_polar_source (φ : S ≃ₜ Circle) (σ : S) (h : Icc (0 : ℝ) Real.pi)
    (hπ : (h : ℝ) < Real.pi) : BiSusp.mk σ h ∈ (polar φ).source := by
  refine ⟨trivial, ?_⟩
  show Real.cos h ≠ -1
  have := one_add_cos_pos h.2.1 hπ
  intro h'; linarith

/-- An open set of the suspension which avoids the second apex, contains the first, and contains
with `[σ, h]` every `[σ, h']`, `h' ≤ h`, is a disc. -/
theorem nonempty_homeomorph_of_starShaped (φ : S ≃ₜ Circle) {V : Set (BiSusp S)} (hV : IsOpen V)
    (h0 : ∃ σ, BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ ∈ V)
    (hπ : ∀ σ h, BiSusp.mk σ h ∈ V → (h : ℝ) < Real.pi)
    (hs : ∀ σ (h h' : Icc (0 : ℝ) Real.pi), BiSusp.mk σ h ∈ V → (h' : ℝ) ≤ h →
      BiSusp.mk σ h' ∈ V) : Nonempty (V ≃ₜ ℂ) := by
  have hsrc : V ⊆ (polar φ).source := fun y hy => by
    obtain ⟨σ, h, rfl⟩ := BiSusp.mk_surjective y
    exact mem_polar_source φ σ h (hπ σ h hy)
  have hVV : V ≃ₜ polar φ '' V :=
    (polar φ).homeomorphOfImageSubsetSource hsrc rfl
  have hW : IsOpen (polar φ '' V) := (polar φ).isOpen_image_of_subset_source hV hsrc
  have hW0 : (0 : ℂ) ∈ polar φ '' V := by
    obtain ⟨σ, hσ⟩ := h0
    exact ⟨_, hσ, by rw [polar_mk]; simp [polRad]⟩
  have hWs : StarConvex ℝ 0 (polar φ '' V) := by
    rw [starConvex_zero_iff]
    rintro _ ⟨y, hy, rfl⟩ t ht0 ht1
    obtain ⟨σ, h, rfl⟩ := BiSusp.mk_surjective y
    have hh := hπ σ h hy
    have hc : ContinuousOn polRad (Icc 0 (h : ℝ)) :=
      Real.continuous_sin.continuousOn.div (continuous_const.add Real.continuous_cos).continuousOn
        fun r hr => (one_add_cos_pos hr.1 (hr.2.trans_lt hh)).ne'
    have hr0 : 0 ≤ polRad h := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.2.1 h.2.2)
      (one_add_cos_pos h.2.1 hh).le
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc h.2.1 hc
      (show t * polRad h ∈ Icc _ _ from ⟨by simp only [polRad, Real.sin_zero, zero_div]; positivity,
        mul_le_of_le_one_left hr0 ht1⟩)
    refine ⟨_, hs σ h ⟨r, hr.1, hr.2.trans h.2.2⟩ hy hr.2, ?_⟩
    rw [polar_mk, polar_mk, hr', Complex.ofReal_mul, mul_assoc, Complex.real_smul]
  obtain ⟨ψ⟩ := StarOpen.nonempty_homeomorph hW hWs hW0
  exact ⟨hVV.trans ψ⟩

end

end SuspDisc

/-- A star-shaped neighbourhood contains the shorter segments. -/
theorem IsStarNhd.arcPt_mem {x : HS 2} {U : Set (HS 2)} (hU : IsStarNhd x U) {v : 𝕄}
    (hv : tpMk x v ≠ 0) {h h' : ℝ} (hπ : h < Real.pi) (h0 : 0 ≤ h') (hh : h' ≤ h)
    (hm : arcPt x v h ∈ U) : arcPt x v h' ∈ U := by
  rcases eq_or_lt_of_le h0 with rfl | h0
  · rw [arcPt_zero]; exact hU.mem
  have s1 := Real.sin_pos_of_pos_of_lt_pi (h0.trans_le hh) hπ
  have s2 := Real.sin_pos_of_pos_of_lt_pi h0 (hh.trans_lt hπ)
  have s3 : 0 ≤ Real.sin (h - h') :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hv1 := arcVec_ne_zero x hv h
  have hv2 := arcVec_ne_zero x hv h'
  set N := ‖arcVec x v h‖
  have hN : 0 < N := norm_pos_iff.2 hv1
  have hk : 0 < N * (Real.sin h' / Real.sin h) := mul_pos hN (div_pos s2 s1)
  have key : arcVec x v h' = (N * (Real.sin h' / Real.sin h)) •
      ((Real.sin (h - h') / (Real.sin h' * N)) • (x : 𝕄) + ((arcPt x v h : HS 2) : 𝕄)) := by
    rw [arcPt, coe_rayNormalize _ hv1, smul_add, smul_smul, smul_smul]
    have e1 : N * (Real.sin h' / Real.sin h) * (Real.sin (h - h') / (Real.sin h' * N)) =
        Real.sin (h - h') / Real.sin h := by field_simp
    have e2 : N * (Real.sin h' / Real.sin h) * N⁻¹ = Real.sin h' / Real.sin h := by field_simp
    rw [e1, e2, arcVec, arcVec, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      div_mul_cancel₀ _ s1.ne']
    congr 2
    rw [Real.sin_sub]
    field_simp
    ring
  have hne : (Real.sin (h - h') / (Real.sin h' * N)) • (x : 𝕄) + ((arcPt x v h : HS 2) : 𝕄) ≠ 0 :=
    fun h0' => hv2 (by rw [key, h0', smul_zero])
  have := hU.star _ hm _ (div_nonneg s3 (mul_pos s2 hN).le)
  rwa [← rayNormalize_smul_of_pos x hne hk, ← key] at this

/-- **`S` is a disc.** -/
theorem CutDatum.nonempty_homeomorph_complex (𝒟 : CutDatum) : Nonempty (𝒟.Glued ≃ₜ ℂ) := by
  obtain ⟨L, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink 𝒟.hx 𝒟.w 𝒟.γ 𝒟.src
  obtain ⟨-, P, -, -, hP⟩ := h.exists_strip 𝒟.hx 𝒟.hw 𝒟.hU
  haveI := (GammaLinkCircle.mk 𝒟.x cs hcs hL).t2Space_susp
  obtain ⟨φ⟩ := hL
  have hemb := LinkStrip.isOpenEmbedding_incl hP
  -- the points of `S` in the coordinates of the suspension
  have hrep : ∀ σ h, BiSusp.mk σ h ∈ range (LinkStrip.incl hP) → ∃ b, ∃ s ∈ P.I b, P.E s = σ ∧
      (P.dev (s, h), b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U := by
    rintro σ h ⟨z, hz⟩
    obtain ⟨p, rfl⟩ := CutDatum.proj_surjective z
    have hm := LinkStrip.param_mem hP p
    have hd := LinkStrip.dev_param hP p
    have hz' : BiSusp.mk (P.E (LinkStrip.param hP p).1) (LinkStrip.param hP p).2 = BiSusp.mk σ h := hz
    have hπ := LinkStrip.lt_pi_of_mem (P := P) (z := LinkStrip.param hP p) (by rw [hd]; exact p.2.1)
    rcases BiSusp.mk_eq_mk.1 hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
    · refine ⟨p.1.2, _, hm, h1, ?_⟩
      rw [← h2]
      show (P.dev (LinkStrip.param hP p), p.1.2) ∈ _
      rw [hd]; exact p.2
    · -- the axis: any lift of `σ`
      obtain ⟨s, rfl⟩ := P.periodic.surjective σ
      set n := ⌊s - P.s₀⌋
      have hn1 : P.s₀ + n ≤ s := by have := Int.floor_le (s - P.s₀); linarith
      have hn2 : s < P.s₀ + n + 1 := by have := Int.lt_floor_add_one (s - P.s₀); linarith
      have g1 : P.s₀ ≤ s + ((-n : ℤ) : ℝ) := by push_cast; linarith
      have g2 : s + ((-n : ℤ) : ℝ) ≤ P.s₀ + 1 := by push_cast; linarith
      obtain ⟨b, hb⟩ : ∃ b, s + ((-n : ℤ) : ℝ) ∈ P.I b := by
        rcases le_total (s + ((-n : ℤ) : ℝ)) P.s₁ with g | g
        · exact ⟨!P.sB, by unfold LinkStrip.I; rw [if_neg (by cases P.sB <;> simp)]; exact ⟨g1, g⟩⟩
        · exact ⟨P.sB, by unfold LinkStrip.I; rw [if_pos rfl]; exact ⟨g, g2⟩⟩
      refine ⟨b, _, hb, P.periodic.add_int _ _, ?_⟩
      rw [LinkStrip.dev_zero h2]
      exact ⟨𝒟.hU.mem, 𝒟.x_mem_lineSide b, fun h' => absurd h' 𝒟.x_notMem_ray⟩
    · exact absurd h1 hπ.ne
  have hback : ∀ b s h, s ∈ P.I b → (P.dev (s, h), b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U →
      BiSusp.mk (P.E s) h ∈ range (LinkStrip.incl hP) := fun b s h hs hm =>
    ⟨𝒟.proj ⟨_, hm⟩, LinkStrip.toSusp_eq hP (p := ⟨_, hm⟩) (z := (s, h)) hs rfl⟩
  obtain ⟨ψ⟩ := SuspDisc.nonempty_homeomorph_of_starShaped φ hemb.isOpen_range
    ⟨P.E (P.e true), hback true _ _ (P.e_mem true) (by
      rw [LinkStrip.dev_zero rfl]
      exact ⟨𝒟.hU.mem, 𝒟.x_mem_lineSide true, fun h' => absurd h' 𝒟.x_notMem_ray⟩)⟩
    (fun σ h hm => by
      obtain ⟨b, s, -, -, hc⟩ := hrep σ h hm
      exact LinkStrip.lt_pi_of_mem (P := P) (z := (s, h)) hc.1)
    (fun σ h h' hm hh => by
      obtain ⟨b, s, hs, rfl, hc1, hc2, hc3⟩ := hrep σ h hm
      have hπ := LinkStrip.lt_pi_of_mem (P := P) (z := (s, h)) hc1
      refine hback b s h' hs ⟨𝒟.hU.arcPt_mem (P.v_ne s) hπ h'.2.1 hh hc1,
        hP.side b s hs _ h'.2, fun hr => ?_⟩
      have hU' : P.dev (s, h') ∈ 𝒟.U := 𝒟.hU.arcPt_mem (P.v_ne s) hπ h'.2.1 hh hc1
      have h1 := (LinkStrip.dev_mem_ray_iff hP (z := (s, h')) hs hU').1 hr
      have h2 := hc3 ((LinkStrip.dev_mem_ray_iff hP (z := (s, h)) hs hc1).2 ⟨h1.1.trans_le hh, h1.2⟩)
      show (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • arcPt 𝒟.x (P.v s) h' ∈ 𝒟.U
      have h2' : (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • arcPt 𝒟.x (P.v s) h ∈ 𝒟.U := h2
      rw [smul_arcPt _ _ (P.v_ne s)] at h2' ⊢
      exact 𝒟.hU.arcPt_mem (tpMk_gammaP_ne_zero _ (P.v_ne s)) hπ h'.2.1 hh h2')
  exact ⟨hemb.toIsEmbedding.toHomeomorph.trans ψ⟩


/-! ## 8. The discs `U`, and the ray that is not carried onto itself -/

namespace CutGlue

variable {x : HS 2}

/-- The affine chart of the half-sphere of `x`: `(a, b) ↦ [x + a e₀ + b j]`. -/
def affPt (x : HS 2) (u : ℝ × ℝ) : HS 2 :=
  rayNormalize x ((x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x))

theorem minkB_affVec (hx : x ∈ HS.piece 2 .deSitter) (u : ℝ × ℝ) :
    Causal.Flat.minkB (x : 𝕄) ((x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)) =
        Causal.Flat.minkQ (x : 𝕄) ∧
      Causal.Flat.minkB (GammaP.dsE₀ x) ((x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)) = -u.1 ∧
      Causal.Flat.minkB (jVec x) ((x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)) = u.2 := by
  obtain ⟨h00, h11, h01, hx0, hx1, -, -⟩ := frame hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hx0, hx1,
      ← Causal.Flat.minkQ_eq_minkB]
    ring
  · rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_comm _ (x : 𝕄)]
    simp only [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hx0, h00, h01]
    ring
  · rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_comm _ (x : 𝕄)]
    simp only [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hx1, h11,
      Causal.Flat.minkB_comm (jVec x) (GammaP.dsE₀ x), h01]
    ring

theorem affVec_ne (hx : x ∈ HS.piece 2 .deSitter) (u : ℝ × ℝ) :
    (x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x) ≠ 0 := fun h => by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  have := (minkB_affVec hx u).1
  rw [h, Causal.Flat.minkB_zero_right] at this
  exact hQ.ne this

/-- The coordinates of a point of the half-sphere. -/
def affCoord (x : HS 2) (σ : HS 2) : ℝ × ℝ :=
  (-(Causal.Flat.minkB (GammaP.dsE₀ x) (σ : 𝕄) * Causal.Flat.minkQ (x : 𝕄) /
      Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)),
    Causal.Flat.minkB (jVec x) (σ : 𝕄) * Causal.Flat.minkQ (x : 𝕄) /
      Causal.Flat.minkB (x : 𝕄) (σ : 𝕄))

theorem affPt_spec (hx : x ∈ HS.piece 2 .deSitter) (u : ℝ × ℝ) :
    0 < Causal.Flat.minkB (x : 𝕄) (affPt x u : 𝕄) ∧ affCoord x (affPt x u) = u := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  have hne := affVec_ne hx u
  obtain ⟨h1, h2, h3⟩ := minkB_affVec hx u
  have hk : 0 < ‖(x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 hne)
  have e : ((affPt x u : HS 2) : 𝕄) = ‖(x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)‖⁻¹ •
      ((x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)) := coe_rayNormalize _ hne
  set k := ‖(x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)‖⁻¹
  refine ⟨by rw [e, Causal.Flat.minkB_smul_right, h1]; exact mul_pos hk hQ, ?_⟩
  unfold affCoord
  rw [e, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right,
    h1, h2, h3]
  refine Prod.ext ?_ ?_
  · show -(k * -u.1 * _ / (k * _)) = u.1
    field_simp
  · show k * u.2 * _ / (k * _) = u.2
    field_simp

theorem affPt_affCoord (hx : x ∈ HS.piece 2 .deSitter) {σ : HS 2}
    (hσ : 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)) : affPt x (affCoord x σ) = σ := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  obtain ⟨a, b, h⟩ := exists_comb hx (σ : 𝕄)
  set k := Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) / Causal.Flat.minkQ (x : 𝕄)
  have hk : 0 < k := div_pos hσ hQ
  have h' : (σ : 𝕄) = k • ((x : 𝕄) + ((a / k) • GammaP.dsE₀ x + (b / k) • jVec x)) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hk.ne',
      mul_div_cancel₀ _ hk.ne']
    exact h
  have e : σ = affPt x (a / k, b / k) := by
    rw [affPt, ← rayNormalize_smul_of_pos x (affVec_ne hx (a / k, b / k)) hk]
    show σ = rayNormalize x (k • ((x : 𝕄) + ((a / k) • GammaP.dsE₀ x + (b / k) • jVec x)))
    rw [← h', rayNormalize_raySphere]
  rw [e, (affPt_spec hx _).2]

theorem continuous_affPt (hx : x ∈ HS.piece 2 .deSitter) : Continuous (affPt x) :=
  continuous_iff_continuousAt.2 fun u =>
    (continuousAt_rayNormalize x (affVec_ne hx u)).comp
      (f := fun u : ℝ × ℝ => (x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x))
      (continuous_const.add ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))).continuousAt

theorem affPt_zero (x : HS 2) : affPt x 0 = x := by
  simp only [affPt, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, rayNormalize_raySphere]

theorem continuous_minkB_coe (v : 𝕄) : Continuous fun σ : HS 2 => Causal.Flat.minkB v (σ : 𝕄) :=
  by
  have h : Continuous fun u : 𝕄 => Causal.Flat.minkB v u := by
    unfold Causal.Flat.minkB; fun_prop
  exact h.comp continuous_subtype_val

end CutGlue

/-- **A star-shaped neighbourhood is a disc.** -/
theorem IsStarNhd.nonempty_homeomorph {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {U : Set (HS 2)}
    (hU : IsStarNhd x U) : Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  set W : Set (ℝ × ℝ) := CutGlue.affPt x ⁻¹' U with hWdef
  have hc := CutGlue.continuous_affPt hx
  have hW : IsOpen W := hU.isOpen.preimage hc
  have h0 : (0 : ℝ × ℝ) ∈ W := by
    show CutGlue.affPt x 0 ∈ U; rw [CutGlue.affPt_zero]; exact hU.mem
  have hs : StarConvex ℝ 0 W := by
    rw [starConvex_zero_iff]
    intro u hu t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht0
    · rw [zero_smul]; exact h0
    show CutGlue.affPt x (t • u) ∈ U
    have hne := CutGlue.affVec_ne hx u
    set v := (x : 𝕄) + (u.1 • GammaP.dsE₀ x + u.2 • jVec x)
    have hN : 0 < ‖v‖ := norm_pos_iff.2 hne
    have hk : 0 < t * ‖v‖ := mul_pos ht0 hN
    have key : (x : 𝕄) + ((t • u).1 • GammaP.dsE₀ x + (t • u).2 • jVec x) =
        (t * ‖v‖) • (((1 - t) / (t * ‖v‖)) • (x : 𝕄) + ((CutGlue.affPt x u : HS 2) : 𝕄)) := by
      rw [CutGlue.affPt, coe_rayNormalize _ hne, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hk.ne', mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, v]
      module
    have hne' : ((1 - t) / (t * ‖v‖)) • (x : 𝕄) + ((CutGlue.affPt x u : HS 2) : 𝕄) ≠ 0 :=
      fun h => CutGlue.affVec_ne hx (t • u) (by rw [key, h, smul_zero])
    rw [CutGlue.affPt, key, rayNormalize_smul_of_pos x hne' hk]
    exact hU.star _ hu _ (div_nonneg (by linarith) hk.le)
  have hUW : U ≃ₜ W :=
    { toFun := fun σ => ⟨CutGlue.affCoord x σ, by
        show CutGlue.affPt x _ ∈ U
        rw [CutGlue.affPt_affCoord hx (hU.pos _ σ.2)]; exact σ.2⟩
      invFun := fun u => ⟨CutGlue.affPt x u, u.2⟩
      left_inv := fun σ => Subtype.ext (CutGlue.affPt_affCoord hx (hU.pos _ σ.2))
      right_inv := fun u => Subtype.ext (CutGlue.affPt_spec hx u).2
      continuous_toFun := by
        have c := fun v => (CutGlue.continuous_minkB_coe v).comp
          (continuous_subtype_val (p := (· ∈ U)))
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (((c _).mul continuous_const).div (c _) fun σ => (hU.pos _ σ.2).ne').neg
        · exact ((c _).mul continuous_const).div (c _) fun σ => (hU.pos _ σ.2).ne'
      continuous_invFun := (hc.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨ψ⟩ := StarOpen.nonempty_homeomorph hW hs h0
  exact ⟨(hUW.trans ψ).trans (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (by simp [Module.finrank_prod])).toHomeomorph⟩

/-- **Small discs**: in every neighbourhood of `x ∈ dS²` there is a star-shaped open `U ⊆ dS²` that
the ray of `w` leaves: `U ∩ {[x + s w] : s > 0} = {[x + s w] : 0 < s < s₀}`. -/
theorem exists_isStarNhd {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : IsNullTangent x w) {N : Set (HS 2)} (hN : N ∈ 𝓝 x) :
    ∃ U, IsStarNhd x U ∧ U ⊆ N ∧ U ⊆ HS.piece 2 .deSitter ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → (rayPt x w s ∈ U ↔ s < s₀) := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  obtain ⟨h00, h11, h01, hx0, hx1, -, -⟩ := CutGlue.frame hx
  have hds : HS.piece 2 .deSitter ∈ 𝓝 x := by
    have : IsOpen {σ : HS 2 | 0 < Causal.Flat.minkQ (σ : 𝕄)} :=
      isOpen_lt continuous_const (Causal.Flat.continuous_minkQ.comp continuous_subtype_val)
    exact this.mem_nhds hx
  have hpre : CutGlue.affPt x ⁻¹' (N ∩ HS.piece 2 .deSitter) ∈ 𝓝 (0 : ℝ × ℝ) :=
    (CutGlue.continuous_affPt hx).continuousAt.preimage_mem_nhds (by
      rw [CutGlue.affPt_zero]; exact inter_mem hN hds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set U : Set (HS 2) := {σ | |Causal.Flat.minkB (GammaP.dsE₀ x) (σ : 𝕄)| *
      Causal.Flat.minkQ (x : 𝕄) < ε * Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) ∧
    |Causal.Flat.minkB (jVec x) (σ : 𝕄)| * Causal.Flat.minkQ (x : 𝕄) <
      ε * Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)} with hUdef
  have hpos : ∀ σ ∈ U, 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) := fun σ hσ =>
    pos_of_mul_pos_right ((mul_nonneg (abs_nonneg _) hQ.le).trans_lt hσ.1) hε.le
  have hx0' : Causal.Flat.minkB (GammaP.dsE₀ x) (x : 𝕄) = 0 := by
    rw [Causal.Flat.minkB_comm]; exact hx0
  have hx1' : Causal.Flat.minkB (jVec x) (x : 𝕄) = 0 := by
    rw [Causal.Flat.minkB_comm]; exact hx1
  have hsub : U ⊆ N ∩ HS.piece 2 .deSitter := fun σ hσ => by
    have hp := hpos σ hσ
    rw [← CutGlue.affPt_affCoord hx hp]
    refine hball ?_
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    have hab : ∀ a : ℝ, |a| * Causal.Flat.minkQ (x : 𝕄) <
        ε * Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) →
        |a * Causal.Flat.minkQ (x : 𝕄) / Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)| < ε := fun a h => by
      rw [abs_div, abs_mul, abs_of_pos hQ, abs_of_pos hp, div_lt_iff₀ hp]; exact h
    exact ⟨by rw [CutGlue.affCoord, Real.norm_eq_abs, abs_neg]; exact hab _ hσ.1,
      by rw [CutGlue.affCoord, Real.norm_eq_abs]; exact hab _ hσ.2⟩
  have hcone : ∀ (v : 𝕄) (hv : v ≠ 0), rayNormalize x v ∈ U ↔
      (|Causal.Flat.minkB (GammaP.dsE₀ x) v| * Causal.Flat.minkQ (x : 𝕄) <
        ε * Causal.Flat.minkB (x : 𝕄) v ∧
      |Causal.Flat.minkB (jVec x) v| * Causal.Flat.minkQ (x : 𝕄) <
        ε * Causal.Flat.minkB (x : 𝕄) v) := fun v hv => by
    have hk : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    simp only [hUdef, mem_setOf_eq, coe_rayNormalize _ hv, Causal.Flat.minkB_smul_right, abs_mul,
      abs_of_pos hk]
    rw [mul_assoc, mul_left_comm ε, mul_lt_mul_iff_right₀ hk, mul_assoc, mul_lt_mul_iff_right₀ hk]
  refine ⟨U, ⟨?_, ?_, hpos, fun σ hσ a ha => ?_⟩, fun σ hσ => (hsub hσ).1, fun σ hσ => (hsub hσ).2,
    ?_⟩
  · exact (isOpen_lt ((CutGlue.continuous_minkB_coe _).abs.mul continuous_const)
      (continuous_const.mul (CutGlue.continuous_minkB_coe _))).inter
      (isOpen_lt ((CutGlue.continuous_minkB_coe _).abs.mul continuous_const)
        (continuous_const.mul (CutGlue.continuous_minkB_coe _)))
  · show |_| * _ < _ ∧ |_| * _ < _
    rw [hx0', hx1', abs_zero, zero_mul, ← Causal.Flat.minkQ_eq_minkB]
    exact ⟨mul_pos hε hQ, mul_pos hε hQ⟩
  · have h1 := hpos σ hσ
    have e0 : Causal.Flat.minkB (x : 𝕄) (a • (x : 𝕄) + (σ : 𝕄)) =
        a * Causal.Flat.minkQ (x : 𝕄) + Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) := by
      rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
        ← Causal.Flat.minkQ_eq_minkB]
    have haQ : 0 ≤ ε * (a * Causal.Flat.minkQ (x : 𝕄)) := by positivity
    have hne : a • (x : 𝕄) + (σ : 𝕄) ≠ 0 := fun h => by
      rw [h, Causal.Flat.minkB_zero_right] at e0
      nlinarith [mul_nonneg ha hQ.le]
    rw [hcone _ hne, e0, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hx0', mul_zero,
      zero_add, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hx1', mul_zero, zero_add,
      mul_add]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  · obtain ⟨a, b, hwab, hab, ha⟩ := CutGlue.IsNullTangent.decomp hx hw
    have habs : |b| = |a| := (sq_eq_sq_iff_abs_eq_abs b a).1 hab
    have ha0 : 0 < |a| := abs_pos.2 ha
    refine ⟨ε / |a|, div_pos hε ha0, fun s hs => ?_⟩
    have e0 : (x : 𝕄) + s • w = (x : 𝕄) + ((s * a) • GammaP.dsE₀ x + (s * b) • jVec x) := by
      rw [hwab, smul_add, smul_smul, smul_smul]
    obtain ⟨g1, g2, g3⟩ := CutGlue.minkB_affVec hx (s * a, s * b)
    rw [rayPt, hcone _ (CutGlue.ray_ne_zero hx hw s), e0, g1, g2, g3, mul_lt_mul_iff_left₀ hQ,
      mul_lt_mul_iff_left₀ hQ, abs_neg, abs_mul, abs_mul, habs, abs_of_pos hs, and_self,
      lt_div_iff₀ ha0]

/-- **« One cannot match one side on the other »** (l.1306): if the disc `U` is left by the ray, `γ ≠ 1`
does not carry `r = U ∩ {[x + s w] : s > 0}` onto itself. -/
theorem image_ray_ne {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄} (hw : IsNullTangent x w)
    {γ : GammaP x} (hγ : γ ≠ 1) {U : Set (HS 2)} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hU : ∀ s, 0 < s → (rayPt x w s ∈ U ↔ s < s₀)) :
    (fun σ => (γ : Causal.Flat.lorentz 2) • σ) '' (U ∩ openRay x w) ≠ U ∩ openRay x w := by
  obtain ⟨c, hc, hc1, -, hr⟩ := exists_ray_factor hx hw γ
  have hinj := CutGlue.rayPt_injective hx hw
  intro h
  have hiff : ∀ s, 0 < s → (s * c < s₀ ↔ s < s₀) := by
    intro s hs
    constructor
    · intro h1
      have h2 : rayPt x w (s * c) ∈ U ∩ openRay x w :=
        ⟨(hU _ (mul_pos hs hc)).2 h1, _, mul_pos hs hc, rfl⟩
      rw [← h] at h2
      obtain ⟨_, ⟨h3, s', hs', rfl⟩, h4⟩ := h2
      have h5 : s' * c = s * c := hinj ((hr s').symm.trans h4)
      rw [← mul_right_cancel₀ hc.ne' h5]
      exact (hU s' hs').1 h3
    · intro h1
      have h2 : rayPt x w (s * c) ∈ U ∩ openRay x w := by
        rw [← h]; exact ⟨_, ⟨(hU s hs).2 h1, s, hs, rfl⟩, hr s⟩
      exact (hU _ (mul_pos hs hc)).1 h2.1
  rcases lt_or_gt_of_ne (hc1 hγ) with h1 | h1
  · exact lt_irrefl s₀ ((hiff s₀ hs₀).1 (by nlinarith))
  · have h2 := (hiff (s₀ / c) (div_pos hs₀ hc)).2 (div_lt_self hs₀ h1)
    rw [div_mul_cancel₀ _ hc.ne'] at h2
    exact lt_irrefl _ h2

/-- **« Small » is needed in l.1306**: some star-shaped open `U ⊆ dS²` around `x` contains the whole
ray, and every `γ ∈ Γ_x` carries `U ∩ {[x + s w] : s > 0}` onto itself. -/
theorem exists_isStarNhd_image_ray_eq {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : IsNullTangent x w) (γ : GammaP x) :
    ∃ U, IsStarNhd x U ∧ U ⊆ HS.piece 2 .deSitter ∧
      (fun σ => (γ : Causal.Flat.lorentz 2) • σ) '' (U ∩ openRay x w) = U ∩ openRay x w := by
  have hQ : 0 < Causal.Flat.minkQ (x : 𝕄) := hx
  set U : Set (HS 2) := {σ | 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄)} ∩ HS.piece 2 .deSitter
  have hray : openRay x w ⊆ U := by
    rintro _ ⟨s, -, rfl⟩
    refine ⟨?_, CutGlue.rayPt_mem hx hw s⟩
    show 0 < Causal.Flat.minkB (x : 𝕄) ((rayPt x w s : HS 2) : 𝕄)
    rw [CutGlue.coe_rayPt hx hw, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_smul_right, hw.perp, mul_zero, add_zero, ← Causal.Flat.minkQ_eq_minkB]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (CutGlue.ray_ne_zero hx hw s))) hQ
  refine ⟨U, ⟨?_, ⟨?_, hx⟩, fun σ hσ => hσ.1, fun σ hσ a ha => ?_⟩, fun σ hσ => hσ.2, ?_⟩
  · exact (isOpen_lt continuous_const (CutGlue.continuous_minkB_coe _)).inter
      (isOpen_lt continuous_const (Causal.Flat.continuous_minkQ.comp continuous_subtype_val))
  · show 0 < Causal.Flat.minkB (x : 𝕄) (x : 𝕄)
    rw [← Causal.Flat.minkQ_eq_minkB]; exact hQ
  · have h1 : 0 < Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) := hσ.1
    have h2 : 0 < Causal.Flat.minkQ (σ : 𝕄) := hσ.2
    have e : Causal.Flat.minkB (x : 𝕄) (a • (x : 𝕄) + (σ : 𝕄)) =
        a * Causal.Flat.minkQ (x : 𝕄) + Causal.Flat.minkB (x : 𝕄) (σ : 𝕄) := by
      rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
        ← Causal.Flat.minkQ_eq_minkB]
    have h3 : 0 < Causal.Flat.minkB (x : 𝕄) (a • (x : 𝕄) + (σ : 𝕄)) := by rw [e]; positivity
    have hne : a • (x : 𝕄) + (σ : 𝕄) ≠ 0 := fun h => by
      rw [h, Causal.Flat.minkB_zero_right] at h3; exact lt_irrefl _ h3
    have hk : 0 < ‖a • (x : 𝕄) + (σ : 𝕄)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
    refine ⟨?_, ?_⟩
    · show 0 < Causal.Flat.minkB (x : 𝕄) _
      rw [coe_rayNormalize _ hne, Causal.Flat.minkB_smul_right]
      exact mul_pos hk h3
    · show 0 < Causal.Flat.minkQ _
      rw [coe_rayNormalize _ hne, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_add,
        Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_left]
      positivity
  · rw [inter_eq_self_of_subset_right hray]
    apply Subset.antisymm
    · rintro _ ⟨σ, hσ, rfl⟩
      exact smul_mem_openRay hx hw γ hσ
    · intro σ hσ
      exact ⟨((γ⁻¹ : GammaP x) : Causal.Flat.lorentz 2) • σ, smul_mem_openRay hx hw γ⁻¹ hσ,
        smul_inv_smul (γ : Causal.Flat.lorentz 2) σ⟩


/-! ## 9. The surgered disc is `U` cut along `r`, glued along the matched points of `r` -/

namespace CutDatum

variable (𝒟 : CutDatum)

/-- **The unmatched points**: a point `y` of `r` is kept on the glued side `src` iff `γ y ∈ U`, and on
the other side iff `γ⁻¹ y ∈ U`. -/
theorem ray_mem_cutPts_iff {y : HS 2} (hy : y ∈ 𝒟.U ∩ openRay 𝒟.x 𝒟.w) :
    ((y, 𝒟.src) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U ↔ (𝒟.γ : Causal.Flat.lorentz 2) • y ∈ 𝒟.U) ∧
      ((y, !𝒟.src) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U ↔
        ((𝒟.γ⁻¹ : GammaP 𝒟.x) : Causal.Flat.lorentz 2) • y ∈ 𝒟.U) := by
  obtain ⟨hU, s, hs, rfl⟩ := hy
  have key : ∀ b, (rayPt 𝒟.x 𝒟.w s, b) ∈ CutPts 𝒟.x 𝒟.w 𝒟.γ 𝒟.src 𝒟.U ↔
      (glueMap 𝒟.γ 𝒟.src b : Causal.Flat.lorentz 2) • rayPt 𝒟.x 𝒟.w s ∈ 𝒟.U := fun b =>
    ⟨fun h => h.2.2 ⟨s, hs, rfl⟩,
      fun h => ⟨hU, CutGlue.rayPt_mem_lineSide 𝒟.hx 𝒟.hw s b, fun _ => h⟩⟩
  refine ⟨by rw [key, glueMap_src], by rw [key, glueMap_not, glueMap_src]⟩

/-- A point is on one of the two closed sides. -/
theorem exists_mem_lineSide (σ : HS 2) : ∃ b, σ ∈ lineSide 𝒟.w b := by
  rcases le_total (𝒟.w.1 * Causal.Flat.minkB (σ : 𝕄) 𝒟.w) 0 with h | h
  · exact ⟨true, (CutGlue.mem_lineSide_iff 𝒟.hw _ _).2 (by simpa using h)⟩
  · exact ⟨false, (CutGlue.mem_lineSide_iff 𝒟.hw _ _).2 (by simpa using h)⟩

theorem isClosed_lineSide (b : Bool) : IsClosed (lineSide 𝒟.w b) := by
  have hc : Continuous fun σ : HS 2 => 𝒟.w.1 * Causal.Flat.minkB (σ : 𝕄) 𝒟.w := by
    simp only [Causal.Flat.minkB_comm _ 𝒟.w]
    exact continuous_const.mul (CutGlue.continuous_minkB_coe _)
  have : lineSide 𝒟.w b = {σ : HS 2 | if b then 𝒟.w.1 * Causal.Flat.minkB (σ : 𝕄) 𝒟.w ≤ 0
      else 0 ≤ 𝒟.w.1 * Causal.Flat.minkB (σ : 𝕄) 𝒟.w} :=
    Set.ext fun σ => CutGlue.mem_lineSide_iff 𝒟.hw b σ
  rw [this]
  cases b
  · simpa using isClosed_le continuous_const hc
  · simpa using isClosed_le hc continuous_const

/-- `U` cut along `r`, without `x`. -/
def cutDisc : Set (HS 2) := {σ | σ ∈ 𝒟.U ∧ σ ≠ 𝒟.x ∧ σ ∉ openRay 𝒟.x 𝒟.w}

/-- The inclusion of `U ∖ ({x} ∪ r)` in `S`. -/
def cutIncl (σ : 𝒟.cutDisc) : 𝒟.Glued :=
  𝒟.proj ⟨(σ, (𝒟.exists_mem_lineSide σ).choose), σ.2.1, (𝒟.exists_mem_lineSide σ).choose_spec,
    fun h => absurd h σ.2.2.2⟩

theorem cutIncl_eq {σ : 𝒟.cutDisc} {p : 𝒟.Pts} (h : p.1.1 = σ) : 𝒟.cutIncl σ = 𝒟.proj p :=
  proj_eq_proj.2 (Or.inr (Or.inl ⟨h.symm, σ.2.2.2⟩))

theorem isOpen_cutDisc : IsOpen 𝒟.cutDisc := by
  have hx := 𝒟.hx
  have hw := 𝒟.hw
  have hd : ContinuousOn (fun σ : HS 2 => dirOf 𝒟.x (σ : 𝕄)) {σ | tpMk 𝒟.x (σ : 𝕄) ≠ 0} :=
    (continuousOn_dirOf 𝒟.x).comp continuous_subtype_val.continuousOn fun y hy => hy
  have hO : IsOpen {σ : HS 2 | tpMk 𝒟.x (σ : 𝕄) ≠ 0} :=
    isOpen_ne_fun ((continuous_tpMk 𝒟.x).comp continuous_subtype_val) continuous_const
  have h1 := hd.isOpen_inter_preimage hO (isOpen_compl_singleton (x := dirOf 𝒟.x 𝒟.w))
  have e : 𝒟.cutDisc = 𝒟.U ∩ ({σ : HS 2 | tpMk 𝒟.x (σ : 𝕄) ≠ 0} ∩
      (fun σ : HS 2 => dirOf 𝒟.x (σ : 𝕄)) ⁻¹' {dirOf 𝒟.x 𝒟.w}ᶜ) := by
    ext σ
    constructor
    · rintro ⟨a, b, c⟩
      have hm : σ ≠ -𝒟.x := fun h => by
        have := 𝒟.hU.pos σ a
        have hQ : 0 < Causal.Flat.minkQ (𝒟.x : 𝕄) := hx
        rw [h, coe_neg_sphere, Causal.Flat.minkB_neg_right, ← Causal.Flat.minkQ_eq_minkB] at this
        linarith
      have h0 := (tpMk_ne_zero_iff 𝒟.x).2 ⟨b, hm⟩
      exact ⟨a, h0, fun h => c ((CutGlue.mem_openRay_iff hx hw (𝒟.hU.pos σ a)).2 ⟨h0, h⟩)⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, ((tpMk_ne_zero_iff 𝒟.x).1 b).1,
        fun h => c ((CutGlue.mem_openRay_iff hx hw (𝒟.hU.pos σ a)).1 h).2⟩
  rw [e]
  exact 𝒟.hU.isOpen.inter h1

/-- **`U` cut along `r` is an open subset of `S`** (off `x`): the inclusion of `U ∖ ({x} ∪ r)` is an
open embedding, and its complement is `x` and the seam. -/
theorem isOpenEmbedding_cutIncl : IsOpenEmbedding 𝒟.cutIncl ∧
    ∀ p : 𝒟.Pts, 𝒟.proj p ∉ range 𝒟.cutIncl ↔ p.1.1 = 𝒟.x ∨ p.1.1 ∈ openRay 𝒟.x 𝒟.w := by
  have hrep : ∀ (σ : 𝒟.cutDisc) (p : 𝒟.Pts), 𝒟.proj p = 𝒟.cutIncl σ → p.1.1 = σ := by
    intro σ p h
    rcases proj_eq_proj.1 h.symm with h1 | ⟨h1, -⟩ | ⟨h1, -, -⟩
    · exact (congrArg Prod.fst h1).symm
    · exact h1.symm
    · exact absurd h1 σ.2.2.2
  have hsur : ∀ p : 𝒟.Pts, ∀ h : p.1.1 ∈ 𝒟.cutDisc, 𝒟.cutIncl ⟨p.1.1, h⟩ = 𝒟.proj p := fun p h =>
    𝒟.cutIncl_eq rfl
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, fun p => ?_⟩
  · refine continuous_iff_continuousAt.2 fun σ O hO => ?_
    have h1 : ∀ b, ∀ᶠ τ : 𝒟.cutDisc in 𝓝 σ, (τ : HS 2) ∈ lineSide 𝒟.w b → 𝒟.cutIncl τ ∈ O := by
      intro b
      by_cases hb : (σ : HS 2) ∈ lineSide 𝒟.w b
      · set p : 𝒟.Pts := ⟨(σ, b), σ.2.1, hb, fun h => absurd h σ.2.2.2⟩
        have hp : 𝒟.proj ⁻¹' O ∈ 𝓝 p := continuous_proj.continuousAt.preimage_mem_nhds
          (by rw [← 𝒟.cutIncl_eq (σ := σ) (p := p) rfl]; exact hO)
        obtain ⟨M, hM, hMO⟩ := (mem_nhds_subtype _ _ _).1 hp
        have hc : Continuous fun τ : 𝒟.cutDisc => ((τ : HS 2), b) :=
          continuous_subtype_val.prodMk continuous_const
        filter_upwards [hc.continuousAt.preimage_mem_nhds hM] with τ hτ hτb
        have := hMO (a := ⟨(τ, b), τ.2.1, hτb, fun h => absurd h τ.2.2.2⟩) hτ
        rwa [𝒟.cutIncl_eq (σ := τ) (p := ⟨(τ, b), τ.2.1, hτb, fun h => absurd h τ.2.2.2⟩) rfl]
      · have := ((𝒟.isClosed_lineSide b).isOpen_compl.preimage
          (continuous_subtype_val (p := (· ∈ 𝒟.cutDisc)))).mem_nhds hb
        filter_upwards [this] with τ hτ h
        exact absurd h hτ
    refine mem_map.2 ?_
    filter_upwards [h1 true, h1 false] with τ a1 a2
    obtain ⟨b, hb⟩ := 𝒟.exists_mem_lineSide τ
    cases b
    · exact a2 hb
    · exact a1 hb
  · intro σ τ h
    exact Subtype.ext (hrep τ _ h)
  · refine isOpenMap_iff_nhds_le.2 fun σ O hO => ?_
    obtain ⟨M, hM, hMO⟩ := (mem_nhds_subtype _ _ _).1 (mem_map.1 hO)
    refine mem_of_superset (eventually_of_reps (𝒟.cutIncl σ)
      (R := fun z => ∃ τ : 𝒟.cutDisc, (τ : HS 2) ∈ M ∧ 𝒟.cutIncl τ = z) fun p hp => ?_) ?_
    · have hc : Continuous fun q : 𝒟.Pts => q.1.1 := continuous_fst.comp continuous_subtype_val
      have e := hrep σ p hp
      filter_upwards [hc.continuousAt.preimage_mem_nhds (by rw [e]; exact hM),
        hc.continuousAt.preimage_mem_nhds (𝒟.isOpen_cutDisc.mem_nhds (by rw [e]; exact σ.2))]
        with q h1 h2
      exact ⟨⟨q.1.1, h2⟩, h1, hsur q h2⟩
    · rintro z ⟨τ, h1, rfl⟩
      exact hMO h1
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      exact h ⟨⟨p.1.1, p.2.1, hc.1, hc.2⟩, hsur p _⟩
    · rintro h ⟨σ, hσ⟩
      have e := hrep σ p hσ.symm
      rcases h with h | h
      · exact σ.2.2.1 (e ▸ h)
      · exact σ.2.2.2 (e ▸ h)

end CutDatum

/-! ## 10. The remark -/

section Remark

variable {x : HS 2} {w : 𝕄} {γ : GammaP x} {src : Bool} {U : Set (HS 2)}

/-- The push of `γ` along the ray, over the points of `U ∩ r` or over an initial segment. -/
theorem forall_push_iff (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w) (hγ : γ ≠ 1)
    (hU : IsStarNhd x U) :
    ((∀ y ∈ U ∩ openRay x w, CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • y) y) ↔
      ∀ s ∈ Ioo (0 : ℝ) 1,
        CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt x w s) (rayPt x w s)) ∧
    ((∀ y ∈ U ∩ openRay x w, CutGlue.IsCausalPast ((γ : Causal.Flat.lorentz 2) • y) y) ↔
      ∀ s ∈ Ioo (0 : ℝ) 1,
        CutGlue.IsCausalPast ((γ : Causal.Flat.lorentz 2) • rayPt x w s) (rayPt x w s)) := by
  obtain ⟨ζ, rfl⟩ := GammaP.exists_eq_dsBoost hx γ
  have hζ : ζ ≠ 0 := fun h0 => hγ (by rw [h0, GammaP.dsBoost_zero])
  obtain ⟨s, hs, hsU⟩ : ∃ s, 0 < s ∧ rayPt x w s ∈ U := by
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), rayPt x w s ∈ U :=
      (CutGlue.continuous_rayPt hx hw).continuousAt.eventually
        (hU.isOpen.mem_nhds (by rw [CutGlue.rayPt_zero]; exact hU.mem))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ε / 2, half_pos hε, hb (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)⟩
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨half, by norm_num⟩
  constructor
  · constructor
    · intro h t ht
      exact (CutGlue.push_iff hx hw hζ ht.1).2.2
        ((CutGlue.push_iff hx hw hζ hs).2.1 (h _ ⟨hsU, s, hs, rfl⟩))
    · rintro h _ ⟨-, t, ht, rfl⟩
      exact (CutGlue.push_iff hx hw hζ ht).2.2 ((CutGlue.push_iff hx hw hζ half).2.1 (h _ hhalf))
  · constructor
    · intro h t ht
      exact (CutGlue.push_iff hx hw hζ ht.1).1.2
        ((CutGlue.push_iff hx hw hζ hs).1.1 (h _ ⟨hsU, s, hs, rfl⟩))
    · rintro h _ ⟨-, t, ht, rfl⟩
      exact (CutGlue.push_iff hx hw hζ ht).1.2 ((CutGlue.push_iff hx hw hζ half).1.1 (h _ hhalf))

/-- The link of the surgery is a link at `p̄` of the point `x` of `S`. -/
theorem GammaLinkCircle.IsCutGlueLink.isApexLink {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {w : 𝕄} {γ : GammaP C.pt} (h : C.IsCutGlueLink w γ src)
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) (hU : IsStarNhd C.pt U) :
    (CutDatum.hsStructure ⟨C.pt, hx, w, hw, γ, src, U, hU⟩).IsApexLink (CutDatum.apex _) C := by
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨φ, h1, h2, h3⟩ := h.exists_isIso hx hw hU Δ
  exact ⟨Δ, φ, by rw [h1]; trivial, h3, by rw [h2]; rfl⟩

/-- **`S` is Hausdorff, a disc, and a singular HS-surface with `𝒮 = {x}`.** -/
theorem CutDatum.surface (𝒟 : CutDatum) :
    T2Space 𝒟.Glued ∧ Nonempty (𝒟.Glued ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      IsSingularHSSurface 𝒟.Glued 𝒟.hsStructure ∧ 𝒟.hsStructure.sing = {𝒟.apex} := by
  obtain ⟨ψ⟩ := 𝒟.nonempty_homeomorph_complex
  have ψ' : 𝒟.Glued ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ψ.trans (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph
  haveI : T2Space 𝒟.Glued := ψ'.symm.t2Space
  refine ⟨this, ⟨ψ'⟩, ⟨⟨this, fun z => ⟨ψ'.toOpenPartialHomeomorph, trivial⟩⟩, ?_, ?_⟩, rfl⟩
  · show DiscreteTopology ({𝒟.apex} : Set 𝒟.Glued)
    infer_instance
  · rintro z rfl
    obtain ⟨L, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink 𝒟.hx 𝒟.w 𝒟.γ 𝒟.src
    obtain ⟨Δ, φ, h1, h2, -⟩ := h.isApexLink 𝒟.hx 𝒟.hw 𝒟.hU
    exact ⟨L, inferInstance, _, Δ, φ, h1, h2⟩

/-- **« The resulting HS-singularity is space-like, of degree 2 »**, said of the point `x` of `S`:
every link of `x` at `p̄` is over a point of `dS²`, not regular, of a space-like type of degree `2`. -/
theorem CutDatum.apex_link (𝒟 : CutDatum) (hγ : 𝒟.γ ≠ 1) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hC : 𝒟.hsStructure.IsApexLink 𝒟.apex C) :
    C.pt ∈ HS.piece 2 .deSitter ∧ ¬ C.IsRegular ∧
      (C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2)) := by
  obtain ⟨L₀, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink 𝒟.hx 𝒟.w 𝒟.γ 𝒟.src
  have h0 := h.isApexLink 𝒟.hx 𝒟.hw 𝒟.hU
  obtain ⟨h1, h2⟩ := h.hasType 𝒟.hx 𝒟.hw hγ
  have ht := h0.linkType_eq hC
  have h3 : C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2) := by
    rcases h2 with h2 | h2
    · left; have := C.hasType_linkType
      rwa [ht, (GammaLinkCircle.mk 𝒟.x cs hcs hL).hasType_linkType.unique h2] at this
    · right; have := C.hasType_linkType
      rwa [ht, (GammaLinkCircle.mk 𝒟.x cs hcs hL).hasType_linkType.unique h2] at this
  refine ⟨(h0.mem_deSitter_iff hC).1 𝒟.hx, fun hr => ?_, h3⟩
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, hl⟩ := C.exists_isLiftedDev θ
  have hk : 1 ≤ C.linkType.degree := by
    rcases h3 with h3 | h3 <;> rw [GammaLinkCircle.hasType_iff.1 h3] <;>
      exact (by norm_num : (1 : ℤ) ≤ 2)
  obtain ⟨-, -, -, hr1, hr2⟩ := hl.exists_of_one_le_degree hθ hk
  have h4 : C.HasType (.trivialHolonomy 2) := ⟨θ, hθ, E, D, f, hl, hr1, hr2, hr.eq_delta_sq hθ hl⟩
  rcases h3 with h3 | h3 <;> exact absurd (h3.unique h4) (by simp)

/-- **Positivity of the point `x` of `S`, for the two conventions on the sign of the
holonomy** (`IsPositiveGlueAt`, the holonomy is the gluing map; `IsPositiveAt`, its inverse), and
for both gluing rules, whatever the orientation of `r`. -/
theorem CutDatum.positive_iff (𝒟 : CutDatum) (hγ : 𝒟.γ ≠ 1) :
    (𝒟.src = true →
      (𝒟.hsStructure.IsPositiveGlueAt 𝒟.apex ↔ ∀ y ∈ 𝒟.U ∩ openRay 𝒟.x 𝒟.w,
        CutGlue.IsCausalFuture ((𝒟.γ : Causal.Flat.lorentz 2) • y) y) ∧
      (𝒟.hsStructure.IsPositiveAt 𝒟.apex ↔ ∀ y ∈ 𝒟.U ∩ openRay 𝒟.x 𝒟.w,
        CutGlue.IsCausalPast ((𝒟.γ : Causal.Flat.lorentz 2) • y) y)) ∧
    (𝒟.src = false →
      (𝒟.hsStructure.IsPositiveGlueAt 𝒟.apex ↔ ∀ y ∈ 𝒟.U ∩ openRay 𝒟.x 𝒟.w,
        CutGlue.IsCausalPast ((𝒟.γ : Causal.Flat.lorentz 2) • y) y) ∧
      (𝒟.hsStructure.IsPositiveAt 𝒟.apex ↔ ∀ y ∈ 𝒟.U ∩ openRay 𝒟.x 𝒟.w,
        CutGlue.IsCausalFuture ((𝒟.γ : Causal.Flat.lorentz 2) • y) y)) := by
  obtain ⟨x, hx, w, hw, γ, src, U, hU⟩ := 𝒟
  obtain ⟨L, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink hx w γ src
  have h0 := h.isApexLink hx hw hU
  set C := GammaLinkCircle.mk x cs hcs hL
  have e1 : (CutDatum.hsStructure ⟨x, hx, w, hw, γ, src, U, hU⟩).IsPositiveGlueAt
      (CutDatum.apex _) ↔ C.IsPositiveGlue :=
    ⟨fun ⟨_, _, _, a, b⟩ => a.isPositiveGlue h0 b, fun b => ⟨_, _, _, h0, b⟩⟩
  have e2 : (CutDatum.hsStructure ⟨x, hx, w, hw, γ, src, U, hU⟩).IsPositiveAt
      (CutDatum.apex _) ↔ C.IsPositive :=
    ⟨fun ⟨_, _, _, a, b⟩ => a.isPositive h0 b, fun b => ⟨_, _, _, h0, b⟩⟩
  obtain ⟨p1, p2⟩ := forall_push_iff hx hw hγ hU
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain rfl : src = true := hs
    exact ⟨e1.trans ((h.isPositiveGlue_iff_future hx hw hγ one_pos).trans p1.symm),
      e2.trans ((h.isPositive_iff_past hx hw hγ one_pos).1.trans p2.symm)⟩
  · obtain rfl : src = false := hs
    exact ⟨e1.trans ((h.isPositiveGlue_iff_past hx hw hγ one_pos).trans p2.symm),
      e2.trans ((h.isPositive_iff_future hx hw hγ one_pos).1.trans p1.symm)⟩

/-- **The surgered disc** (l.1301–1307). `x ∈ dS²`, `w` a light-like tangent
vector at `x`, `γ ∈ Γ_x ∖ {1}`, `N` a neighbourhood of `x`. There is a disc `U ∋ x`, open, in `N ∩ dS²`,
whose trace on the ray is `r = {[x + s w] : 0 < s < s₀}`, such that `γ r ≠ r`, and, for both gluing
rules `src`, the space `S` got from `U` by cutting along `r` and gluing back by `γ` is Hausdorff, is
homeomorphic to the plane, is a singular HS-surface singular at `x` only, and is an open neighbourhood
of the apex `p̄` of `𝔢(L)` for every link `L` of the surgery. -/
theorem bbsrem_cuttachyon2_disk (hx : x ∈ HS.piece 2 .deSitter) (hw : IsNullTangent x w)
    (hγ : γ ≠ 1) {N : Set (HS 2)} (hN : N ∈ 𝓝 x) :
    ∃ (U : Set (HS 2)) (hU : IsStarNhd x U), U ⊆ N ∧ U ⊆ HS.piece 2 .deSitter ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      (∃ s₀ : ℝ, 0 < s₀ ∧ U ∩ openRay x w = rayPt x w '' Ioo 0 s₀) ∧
      (fun σ => (γ : Causal.Flat.lorentz 2) • σ) '' (U ∩ openRay x w) ≠ U ∩ openRay x w ∧
      ∀ src : Bool,
        T2Space (CutDatum.Glued ⟨x, hx, w, hw, γ, src, U, hU⟩) ∧
        Nonempty (CutDatum.Glued ⟨x, hx, w, hw, γ, src, U, hU⟩ ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
        IsSingularHSSurface (CutDatum.Glued ⟨x, hx, w, hw, γ, src, U, hU⟩)
          (CutDatum.hsStructure _) ∧
        (CutDatum.hsStructure ⟨x, hx, w, hw, γ, src, U, hU⟩).sing = {CutDatum.apex _} ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link x) L)
          (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L),
          (GammaLinkCircle.mk x cs hcs hL).IsCutGlueLink w γ src →
          ∀ Δ : (GammaLinkCircle.mk x cs hcs hL).DevData,
            ∃ φ : OpenPartialHomeomorph (CutDatum.Glued ⟨x, hx, w, hw, γ, src, U, hU⟩) (BiSusp L),
              φ.source = univ ∧ BiSusp.ht (φ (CutDatum.apex _)) = 0 ∧
                (CutDatum.hsStructure _).IsIso Δ.suspStructure φ := by
  obtain ⟨U, hU, h1, h2, s₀, hs₀, h3⟩ := exists_isStarNhd hx hw hN
  refine ⟨U, hU, h1, h2, hU.nonempty_homeomorph hx, ⟨s₀, hs₀, ?_⟩, image_ray_ne hx hw hγ hs₀ h3,
    fun src => ?_⟩
  · ext σ
    constructor
    · rintro ⟨a, s, hs, rfl⟩; exact ⟨s, ⟨hs, (h3 s hs).1 a⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨(h3 s hs.1).2 hs.2, s, hs.1, rfl⟩
  · obtain ⟨a, b, c, d⟩ := CutDatum.surface ⟨x, hx, w, hw, γ, src, U, hU⟩
    refine ⟨a, b, c, d, fun L _ cs hcs hL h Δ => ?_⟩
    obtain ⟨φ, g1, g2, g3⟩ := h.exists_isIso hx hw hU Δ
    exact ⟨φ, g1, by rw [g2]; rfl, g3⟩

end Remark

/-- **« We get the following description »**: every circle over a point of `dS²` of degree `2` with
non-trivial holonomy is a link of the surgery, for every `w` and both rules, for some `γ ≠ 1`. -/
theorem GammaLinkCircle.exists_isCutGlueLink_of_degree_two {L : Type*} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : C.linkType.degree = 2)
    (ht : C.linkType ≠ .trivialHolonomy 2) (w : 𝕄) (src : Bool) :
    ∃ γ : GammaP C.pt, γ ≠ 1 ∧ C.IsCutGlueLink w γ src := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  obtain ⟨g, hg, hf, hr1, hr2⟩ := h.exists_of_one_le_degree hθ (by rw [hk]; norm_num)
  rw [hk] at hf
  subst hf
  have hg1 : g ≠ 1 := fun h1 => ht (C.hasType_linkType.unique
    ⟨θ, hθ, E, D, _, h, hr1, hr2, by rw [h1, mul_one]⟩)
  obtain ⟨ρ, hρ⟩ := GammaLinkCircle.IsLiftedDev.factor_lifts h
    (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from hp).le hg rfl
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact (GammaLinkCircle.IsLiftedDev.isHyperbolic_factor h hp hg rfl hg1).toPSL_ne_one
      (by rw [toPSL_eq_of_linkCover hρ, map_one]; rfl)
  by_cases hs : SourceFirst C.pt w src
  · exact ⟨ρ⁻¹, inv_ne_one.2 hρ1, θ, hθ, E, D, g, h,
      fun t => by rw [cutGlueHol, if_pos hs, inv_inv]; exact hρ t, hg⟩
  · exact ⟨ρ, hρ1, θ, hθ, E, D, g, h,
      fun t => by rw [cutGlueHol, if_neg hs]; exact hρ t, hg⟩

/-- **Every space-like singularity of degree `2` is a surgered disc**: for every such circle, every
light-like `w`, both rules and every star-shaped `U`, some `γ ≠ 1` gives a surgered disc which is a
neighbourhood of the apex `p̄` of `𝔢(L)`. -/
theorem GammaLinkCircle.exists_surgered_disc {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : C.linkType.degree = 2)
    (ht : C.linkType ≠ .trivialHolonomy 2) {w : 𝕄} (hw : IsNullTangent C.pt w) (src : Bool)
    {U : Set (HS 2)} (hU : IsStarNhd C.pt U) :
    haveI : Nonempty L := C.nonempty
    ∃ γ : GammaP C.pt, γ ≠ 1 ∧ ∀ Δ : C.DevData,
      ∃ φ : OpenPartialHomeomorph (CutDatum.Glued ⟨C.pt, hp, w, hw, γ, src, U, hU⟩) (BiSusp L),
        φ.source = univ ∧ φ (CutDatum.apex _) = BiSusp.north L ∧
          (CutDatum.hsStructure ⟨C.pt, hp, w, hw, γ, src, U, hU⟩).IsIso Δ.suspStructure φ := by
  obtain ⟨γ, h1, h2⟩ := C.exists_isCutGlueLink_of_degree_two hp hk ht w src
  exact ⟨γ, h1, fun Δ => h2.exists_isIso hp hw hU Δ⟩

open Cheminsing in
/-- **Instance**: at `x = [(1/2, 1, 0)] ∈ dS²`, `w = e₀ + j`, future-oriented, some `γ ∈ Γ_x ∖ {1}`,
the printed rule and every neighbourhood `N` of `x`: all the hypotheses hold at once; the surgered disc
is a disc, singular at `x` only, and `x` satisfies `IsPositiveGlueAt` and not `IsPositiveAt`. -/
theorem cuttachyon2_disk_instance {N : Set (HS 2)} (hN : N ∈ 𝓝 (defPath (qPt 0) (1 / 2))) :
    ∃ 𝒟 : CutDatum, 𝒟.x = defPath (qPt 0) (1 / 2) ∧
      𝒟.w = GammaP.dsE₀ (defPath (qPt 0) (1 / 2)) + jVec (defPath (qPt 0) (1 / 2)) ∧
      Causal.Flat.IsFutureCausal 𝒟.w ∧ 𝒟.γ ≠ 1 ∧ 𝒟.src = true ∧ 𝒟.U ⊆ N ∧
      𝒟.U ⊆ HS.piece 2 .deSitter ∧ Nonempty (𝒟.Glued ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      (fun σ => (𝒟.γ : Causal.Flat.lorentz 2) • σ) '' (𝒟.U ∩ openRay 𝒟.x 𝒟.w) ≠
        𝒟.U ∩ openRay 𝒟.x 𝒟.w ∧
      𝒟.hsStructure.IsPositiveGlueAt 𝒟.apex ∧ ¬ 𝒟.hsStructure.IsPositiveAt 𝒟.apex := by
  obtain ⟨hx, hw, hwf, γ, hγ, hfut, -⟩ := cuttachyon2_instance
  obtain ⟨U, hU, h1, h2, -, -, h3, h4⟩ := bbsrem_cuttachyon2_disk hx hw hγ hN
  have hp := (CutDatum.positive_iff ⟨_, hx, _, hw, γ, true, U, hU⟩ hγ).1 rfl
  obtain ⟨p1, p2⟩ := forall_push_iff hx hw hγ hU
  refine ⟨⟨_, hx, _, hw, γ, true, U, hU⟩, rfl, rfl, hwf, hγ, rfl, h1, h2, (h4 true).2.1, h3,
    hp.1.2 (p1.2 fun s hs => hfut s hs.1), fun h => ?_⟩
  have h5 := p2.1 (hp.2.1 h) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h6 := hfut (1 / 2) (by norm_num)
  obtain ⟨ζ, rfl⟩ := GammaP.exists_eq_dsBoost hx γ
  have hζ : ζ ≠ 0 := fun h0 => hγ (by rw [h0, GammaP.dsBoost_zero])
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have h7 := (CutGlue.push_iff hx hw hζ half).1.1 h5
  have h8 := (CutGlue.push_iff hx hw hζ half).2.1 h6
  linarith

end GX
