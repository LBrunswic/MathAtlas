import GX.BBS.HSQuotient
import GX.BBS.HSThierryCases
import GX.BBS.HSCausal

/-!
# The regular HS-torus of `bbsrem:pospos`: two hyperbolic annuli and two de Sitter regions `W/⟨γ₀⟩`

Research target `T-bbs-pospos-torus` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N53 § 5),
the surface of the first sentence of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex`
l.2162–2164) and the model `T′ = W/⟨γ₀⟩` of `bbsprop:hyphyp`'s proof (l.2104–2127). No label is
marked: `bbsrem:pospos` claims the surgery that follows (T-bbs-pospos-surgery), not this surface;
`` `bbsrem:pospos` `` is only the source of the construction. 0 `sorry`, standard axioms only. The
quotient of record is DEC-281's (`SingularHSStructure.quotient`), as for `GX.dsMisnerQuotient`.

> consider a regular HS-surface made of one annular past hyperbolic region connected to one
> annular future hyperbolic region by two de Sitter regions isometric to the region
> $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}.
> (l.2162–2164)
>
> Hence the foliation $\cF'_{2}$ admits two compact leaves. (l.2127)

## Main declarations

* **(1) `Ω`.** `n± = [(1, 0, ±1)] ∈ ∂ℍ²₊` (`GX.hsTorusNPlus`, `GX.hsTorusNMinus`), the fixed photons
  of `B_ζ = HS.boost 1 ζ`. Two continuous functions `P, M : HS² → [0, ∞)` (`GX.hsTorusP`,
  `GX.hsTorusM`): `|x₀ ± x₂|` where `minkQ ≤ 0`, `1 ± Y` on `dS² ∪ ∂ℍ²±` where `ι₁ σ = (1, X, Y)`; the
  two formulas agree on `∂ℍ²±` (`GX.abs_dsMisnerV_eq_of_minkQ_eq_zero`). `Ω = {P > 0, M > 0}`
  (`GX.hsTorusOmega`, open), and `GX.hsTorusOmega_eq_compl`:
  `Ω = HS² ∖ (closure (leafOver 1 n₊) ∪ closure (leafOver 1 n₋))`, through
  `GX.mem_closure_leafOver_iff` (`σ` is in the closed leaf over `u` iff `ι₁ σ = u`). `ℍ²± ⊆ Ω`;
  on `dS² ∪ ∂ℍ²±`, `σ ∈ Ω ↔ X(σ) ≠ 0`. Invariant under every `B_a`
  (`GX.boost_one_smul_mem_hsTorusOmega`), since `B_a` multiplies `P` by `c eᵃ` and `M` by `c e⁻ᵃ`
  (`GX.hsTorusPM_boost`).
* **(2) `F` and the quotient.** `F = log P − log M` (`GX.hsTorusF`): `log ((x₀ + x₂)/(x₀ − x₂))` on
  `ℍ²±` (`GX.hsTorusF_of_minkQ_neg`), `log ((1 + Y)/(1 − Y)) = F (ι₁ σ)` on `dS² ∪ ∂ℍ²±`
  (`GX.hsTorusF_of_mem_closedDS`, `GX.hsTorusF_iota`), continuous on `Ω`
  (`GX.continuousOn_hsTorusF`), `F (B_a σ) = F σ + 2a` (`GX.hsTorusF_boost`). `ℤ` acts on `Ω` by
  `B_ζⁿ` (`GX.HSTorus`, `…val_smul_eq_zpow`), freely and properly discontinuously (`…smul_free`,
  `…smul_disc`, `…isProperlyDiscontinuous`). `GX.hsTorusQuotient`: regular
  (`GX.hsTorusQuotient_sing`), Hausdorff (`GX.t2Space_hsTorusOrbits`), an HS-surface
  (`GX.isHSSurface_hsTorusQuotient`), **compact** (`GX.compactSpace_hsTorusOrbits`): the
  fundamental domain `F⁻¹[0, 2ζ] = {M ≤ P ≤ e^{2ζ} M}` (`GX.hsTorusDomain`) is closed in `HS²`
  and lies in `Ω` (`GX.hsTorusDomain_subset_omega`: `P + M > 0`, so at a removed point exactly one
  of `P`, `M` vanishes), and every orbit meets it (`GX.HSTorus.exists_smul_mem_domain`).
* **(3) The regions.** A point of the quotient is read in the piece of a representative
  (`GX.orbitMk_mem_regPiece_hsTorusQuotient_iff`). Exactly one hyperbolic region of each sign,
  the image of `ℍ²±` (`GX.hsTorusQuotient_hypRegions`, `GX.hsTorusQuotient_hypPart`). Exactly two
  de Sitter regions (`GX.hsTorusQuotient_dsRegions`): `D_I = W_I/ℤ`, `D_J = W_J/ℤ`, `W_I = {X > 0}`,
  `W_J = {X < 0}` in `dS² ∩ Ω` (`GX.hsTorusWI`, `GX.hsTorusWJ`; `I`, `J` the arcs `x₁ > 0`, `x₁ < 0`
  of `∂ℍ²₊ ∖ {n±}`), open, disjoint, connected (each the image of a rectangle under the leaf
  parametrisation `GX.hsTorusPhi`, `GX.image_hsTorusPhi_pos`, `GX.image_hsTorusPhi_neg`).
* **(4) Closed leaves.** The `1`-isotropic leaf `[(s, 1, s)]` of `e₁` (`GX.dsMisnerLeaf`) crosses the
  removed arc over `n₋` at `s = 0` (`GX.hsTorusX_dsMisnerLeaf`: `X = c s`); its halves close up in
  `D_I` and `D_J` (`GX.isClosedCausalCurve_hsTorusLoopI`, `…LoopJ`, `GX.hsTorusLoopI_mem`,
  `…LoopJ_mem`). Likewise the leaf `[(s, −1, −s)]` of `−e₁` (`GX.hsTorusLeaf'`, over `n₊`), whose
  halves give a second closed causal curve in each region (`…LoopI'`, `…LoopJ'`), disjoint from the
  first (`GX.disjoint_range_hsTorusLoopI`, `…LoopJ`): the « two compact leaves » of l.2127.
  `GX.hsTorusQuotient_hasCCC`, `GX.hsTorusQuotient_not_isCausal`. Assembly:
  `GX.hsTorusQuotient_spec`; the instance `ζ = 1` with a point of each of the four regions and the
  curve through it: `GX.hsTorusQuotient_one_instance`.

## Hypothesis checklist

| l.2162–2164 / N53 § 5 | here |
|---|---|
| « a regular HS-surface » | ✓ `sing = ∅`, `T2Space`, `IsHSSurface` of the regular part (all of it), and compact |
| « one annular past (future) hyperbolic region » | ⚠ exactly one hyperbolic region of each sign, the image of `ℍ²±`; « annular » is `GX.hsTorusQuotient_regions_annuli` (`GX.BBS.HSTorusAnnuli`) |
| « two de Sitter regions » | ✓ exactly two, `D_I ≠ D_J` |
| « isometric to the region `T′ = W/⟨γ₀⟩` » | ⚠ here `D_I = W_I/⟨B_ζ⟩`, `W_I` the domain of `dS²` with `ι₁` in an arc `I` between the two fixed points of `γ₀ = B_ζ`; that `W_I` is the `W` of l.2110–2112 and that `D_I` and `D_J` are HS-isomorphic to `W/⟨B_ζ⟩` are `GX.TorusAdjacent.mem_domW`, `GX.TorusAdjacent.isIso_tPrimeHomeo` and `GX.TorusAdjacent.isIso_tPrimeHomeoJ` (`GX.BBS.HSTorusAdjacent`) |
| « two compact leaves » of `𝓕′₂` (l.2127) | ⚠ reading: two disjoint closed causal curves in each region, along the `1`-isotropic leaves of `±e₁`, transverse to the fibres of `ι₁` (SCOPE (a)); that they are leaves of the quotient's foliation is `GX.TorusAdjacent.isoFolLeaf_loops` (`GX.BBS.HSTorusAdjacent`) |
| `ζ` | ✓ every `ζ > 0`; the instance at `ζ = 1` |

## SCOPE (disclosed)

* **(a) Readings.** `γ₀` is read as the boost `B_ζ = HS.boost 1 ζ` (hyperbolic, fixing `n±`); the
  foliation whose leaves end on `I` (`𝓕′₁`, l.2107–2108) is read as the fibres of `ι₁`
  (`GX.leafOver 1`), so the closed leaves of `𝓕′₂` are along `isoLeaf 1`, the library's other
  isotropic foliation (`X` varies along `[(s, 1, s)]`). A closed causal curve is HSCausal's
  (`1`-periodic, non-constant, future causal). `ζ < 0` is not treated (it gives the same group).
* **(b) Not here.** That the quotient is homeomorphic to the torus. In other files: the regions are
  annuli (`GX.BBS.HSTorusAnnuli`); `D_I` and `D_J` are HS-isomorphic to `T′ = W/⟨B_ζ⟩`, the closed
  curves are whole leaves of the quotient's foliation `isoFolLeaf` and the only compact ones of
  `𝓕₂`, and the photons of the quotient are four circles, each de Sitter region being adjacent to
  each hyperbolic one along one of them (`GX.BBS.HSTorusAdjacent`).
* **(c) Nothing printed is asserted or refuted.** The surgery of l.2165–2171 is T-bbs-pospos-surgery.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSQuotient`, `GX.BBS.HSThierryCases`, `GX.BBS.HSCausal` (and through them `HSRegions`,
`PhotonCircles`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Null coordinates, the two fixed photons, the functions `P`, `M` -/

section TorusModel

/-- **The second null coordinate** `w = x₀ − x₂` of `ℝ^{1,2}`, multiplied by `e^{−ζ}` by
`HS.boost 1 ζ` (the first is `GX.dsMisnerV`, `v = x₀ + x₂`). -/
def hsTorusW (w : 𝕄) : ℝ := w.1 - w.2 1

theorem continuous_hsTorusW : Continuous hsTorusW := by
  unfold hsTorusW; fun_prop

theorem hsTorusW_boost (a : ℝ) (w : 𝕄) :
    hsTorusW ((HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) w) = Real.exp (-a) * hsTorusW w := by
  rw [eq_mink3 w, boost_one_mink3]
  simp only [hsTorusW, mink3_fst, mink3_snd_one, ← Real.cosh_sub_sinh]
  ring

theorem dsMisnerV_smul (c : ℝ) (w : 𝕄) : dsMisnerV (c • w) = c * dsMisnerV w := by
  simp only [dsMisnerV, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring

theorem hsTorusW_smul (c : ℝ) (w : 𝕄) : hsTorusW (c • w) = c * hsTorusW w := by
  simp only [hsTorusW, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring

/-- The boost `HS.boost 1 a` does not move the first spatial coordinate. -/
theorem boost_one_snd_zero (a : ℝ) (w : 𝕄) :
    ((HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) w).2 0 = w.2 0 := by
  rw [eq_mink3 w, boost_one_mink3]
  simp only [mink3_snd_zero]

theorem norm_mink3_one_zero_pm {y : ℝ} (hy : y ^ 2 = 1) : ‖mink3 1 0 y‖ = 1 := by
  have h2 : ‖(mink3 1 0 y).2‖ = 1 := by
    have := norm_sq_snd_two (mink3 1 0 y)
    simp only [mink3_snd_zero, mink3_snd_one] at this
    rw [hy] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  rw [Prod.norm_def, h2, mink3_fst, norm_one, max_self]

/-- **The photon `n₊ = [(1, 0, 1)] ∈ ∂ℍ²₊`**, fixed by the boosts `HS.boost 1 a`. -/
def hsTorusNPlus : HS.piece 2 .bdPlus :=
  ⟨⟨mink3 1 0 1, mem_sphere_zero_iff_norm.2 (norm_mink3_one_zero_pm (by norm_num))⟩,
    HS.mem_bdPlus_iff.2 ⟨rfl, by
      have := norm_mink3_one_zero_pm (y := 1) (by norm_num)
      rw [Prod.norm_def, mink3_fst, norm_one] at this
      have h2 : ‖(mink3 1 0 1).2‖ ^ 2 = 1 := by
        rw [norm_sq_snd_two]; simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2⟩⟩

/-- **The photon `n₋ = [(1, 0, −1)] ∈ ∂ℍ²₊`**, fixed by the boosts `HS.boost 1 a`. -/
def hsTorusNMinus : HS.piece 2 .bdPlus :=
  ⟨⟨mink3 1 0 (-1), mem_sphere_zero_iff_norm.2 (norm_mink3_one_zero_pm (by norm_num))⟩,
    HS.mem_bdPlus_iff.2 ⟨rfl, by
      have h2 : ‖(mink3 1 0 (-1)).2‖ ^ 2 = 1 := by
        rw [norm_sq_snd_two]; simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2⟩⟩

@[simp] theorem coe_hsTorusNPlus : (((hsTorusNPlus : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = mink3 1 0 1 :=
  rfl

@[simp] theorem coe_hsTorusNMinus :
    (((hsTorusNMinus : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = mink3 1 0 (-1) := rfl

/-- **`P`**: `|x₀ + x₂|` where `minkQ ≤ 0`, `1 + Y` on `dS²` where `ι₁ σ = (1, X, Y)`. -/
def hsTorusP (σ : HS 2) : ℝ :=
  if Causal.Flat.minkQ (σ : 𝕄) ≤ 0 then |dsMisnerV (σ : 𝕄)| else dsMisnerV (nullDir 1 (σ : 𝕄))

/-- **`M`**: `|x₀ − x₂|` where `minkQ ≤ 0`, `1 − Y` on `dS²` where `ι₁ σ = (1, X, Y)`. -/
def hsTorusM (σ : HS 2) : ℝ :=
  if Causal.Flat.minkQ (σ : 𝕄) ≤ 0 then |hsTorusW (σ : 𝕄)| else hsTorusW (nullDir 1 (σ : 𝕄))

/-- On the light cone (`minkQ = 0`) the time coordinate is `±1`. -/
theorem fst_sq_of_minkQ_eq_zero {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) = 0) :
    (σ : 𝕄).1 ^ 2 = 1 := by
  have hc := HS.closedDS_coord (σ := σ) (show 0 ≤ Causal.Flat.minkQ (σ : 𝕄) from h.symm.le)
  rw [minkQ_coords] at h
  linarith [hc.1]

/-- On `∂ℍ²±` the two formulas agree: `|x₀ + x₂| = 1 + Y`. -/
theorem abs_dsMisnerV_eq_of_minkQ_eq_zero {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) = 0) :
    |dsMisnerV (σ : 𝕄)| = dsMisnerV (nullDir 1 (σ : 𝕄)) ∧
      |hsTorusW (σ : 𝕄)| = hsTorusW (nullDir 1 (σ : 𝕄)) := by
  have ht := fst_sq_of_minkQ_eq_zero h
  have hc := HS.closedDS_coord (σ := σ) (show 0 ≤ Causal.Flat.minkQ (σ : 𝕄) from h.symm.le)
  have hs : √(1 - (σ : 𝕄).1 ^ 2) = 0 := by rw [ht, sub_self, Real.sqrt_zero]
  have hy : (σ : 𝕄).2 1 ^ 2 ≤ 1 := by nlinarith [hc.1, sq_nonneg ((σ : 𝕄).2 0)]
  have hy' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hy)
  simp only [dsMisnerV, hsTorusW, nullDir, mink3_fst, mink3_snd_one, hs, zero_mul, mul_zero,
    sub_zero]
  have hm : ((σ : 𝕄).1 - 1) * ((σ : 𝕄).1 + 1) = 0 := by linear_combination ht
  rcases mul_eq_zero.1 hm with h1 | h1
  · rw [show (σ : 𝕄).1 = 1 by linarith, one_mul, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    exact ⟨rfl, rfl⟩
  · rw [show (σ : 𝕄).1 = -1 by linarith, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor <;> ring

theorem continuous_hsTorusP : Continuous hsTorusP := by
  have hq : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  refine continuous_if_le hq continuous_const ?_ ?_ fun σ h => ?_
  · exact (continuous_dsMisnerV.comp continuous_subtype_val).abs.continuousOn
  · exact (continuous_dsMisnerV.comp ((continuous_nullDir 1).comp continuous_subtype_val)).continuousOn
  · exact (abs_dsMisnerV_eq_of_minkQ_eq_zero h).1

theorem continuous_hsTorusM : Continuous hsTorusM := by
  have hq : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  refine continuous_if_le hq continuous_const ?_ ?_ fun σ h => ?_
  · exact (continuous_hsTorusW.comp continuous_subtype_val).abs.continuousOn
  · exact (continuous_hsTorusW.comp ((continuous_nullDir 1).comp continuous_subtype_val)).continuousOn
  · exact (abs_dsMisnerV_eq_of_minkQ_eq_zero h).2

/-- `X = (ι₁ σ)₁`, the first spatial coordinate of `n₁(σ)`. -/
def hsTorusX (σ : HS 2) : ℝ := (nullDir 1 (σ : 𝕄)).2 0

/-- `Y = (ι₁ σ)₂`, the second spatial coordinate of `n₁(σ)`. -/
def hsTorusY (σ : HS 2) : ℝ := (nullDir 1 (σ : 𝕄)).2 1

theorem continuous_hsTorusX : Continuous hsTorusX :=
  (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp
    ((continuous_nullDir 1).comp continuous_subtype_val))

/-- On `dS² ∪ ∂ℍ²±`, `ι₁ σ = (1, X, Y)` lies on `∂ℍ²₊`: `X² + Y² = 1`. -/
theorem hsTorusX_sq_add_Y_sq {σ : HS 2} (h : σ ∈ HS.closedDS) :
    hsTorusX σ ^ 2 + hsTorusY σ ^ 2 = 1 := by
  have hn := norm_nullDir_snd (ε := 1) (one_pow 2) (HS.closedDS_coord h).1 (HS.closedDS_coord h).2
  have := norm_sq_snd_two (nullDir 1 (σ : 𝕄))
  rw [hn, one_pow] at this
  exact this.symm

theorem hsTorusP_of_mem_closedDS {σ : HS 2} (h : σ ∈ HS.closedDS) :
    hsTorusP σ = 1 + hsTorusY σ := by
  unfold hsTorusP
  split_ifs with hq
  · rw [(abs_dsMisnerV_eq_of_minkQ_eq_zero (le_antisymm hq h)).1]; rfl
  · rfl

theorem hsTorusM_of_mem_closedDS {σ : HS 2} (h : σ ∈ HS.closedDS) :
    hsTorusM σ = 1 - hsTorusY σ := by
  unfold hsTorusM
  split_ifs with hq
  · rw [(abs_dsMisnerV_eq_of_minkQ_eq_zero (le_antisymm hq h)).2]; rfl
  · rfl

/-- Off `dS² ∪ ∂ℍ²±` (on `ℍ²±`), `(x₀ + x₂)(x₀ − x₂) > 0`. -/
theorem dsMisnerV_mul_hsTorusW_pos {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) < 0) :
    0 < dsMisnerV (σ : 𝕄) * hsTorusW (σ : 𝕄) := by
  rw [minkQ_coords] at h
  simp only [dsMisnerV, hsTorusW]
  nlinarith [sq_nonneg ((σ : 𝕄).2 0)]

theorem hsTorusP_of_minkQ_neg {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) < 0) :
    hsTorusP σ = |dsMisnerV (σ : 𝕄)| := if_pos h.le

theorem hsTorusM_of_minkQ_neg {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) < 0) :
    hsTorusM σ = |hsTorusW (σ : 𝕄)| := if_pos h.le

theorem hsTorusP_nonneg (σ : HS 2) : 0 ≤ hsTorusP σ := by
  rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · rw [hsTorusP_of_minkQ_neg h]; exact abs_nonneg _
  · rw [hsTorusP_of_mem_closedDS h]
    nlinarith [hsTorusX_sq_add_Y_sq h, sq_nonneg (hsTorusX σ), sq_nonneg (hsTorusY σ + 1)]

theorem hsTorusM_nonneg (σ : HS 2) : 0 ≤ hsTorusM σ := by
  rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · rw [hsTorusM_of_minkQ_neg h]; exact abs_nonneg _
  · rw [hsTorusM_of_mem_closedDS h]
    nlinarith [hsTorusX_sq_add_Y_sq h, sq_nonneg (hsTorusX σ), sq_nonneg (hsTorusY σ - 1)]

/-- `P` and `M` never vanish together. -/
theorem hsTorusP_add_M_pos (σ : HS 2) : 0 < hsTorusP σ + hsTorusM σ := by
  rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · rw [hsTorusP_of_minkQ_neg h]
    have := dsMisnerV_mul_hsTorusW_pos h
    have h1 : dsMisnerV (σ : 𝕄) ≠ 0 := fun h0 => by rw [h0, zero_mul] at this; exact this.false
    exact add_pos_of_pos_of_nonneg (abs_pos.2 h1) (hsTorusM_nonneg σ)
  · rw [hsTorusP_of_mem_closedDS h, hsTorusM_of_mem_closedDS h]; norm_num

/-- **On `ℍ²±`, `P` and `M` are positive.** -/
theorem hsTorusP_pos_of_minkQ_neg {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) < 0) :
    0 < hsTorusP σ ∧ 0 < hsTorusM σ := by
  rw [hsTorusP_of_minkQ_neg h, hsTorusM_of_minkQ_neg h]
  have := dsMisnerV_mul_hsTorusW_pos h
  exact ⟨abs_pos.2 fun h0 => by rw [h0, zero_mul] at this; exact this.false,
    abs_pos.2 fun h0 => by rw [h0, mul_zero] at this; exact this.false⟩

/-- **The boost multiplies `P` by `c e^a` and `M` by `c e^{−a}`**, with one `c > 0`. -/
theorem hsTorusPM_boost (a : ℝ) (σ : HS 2) : ∃ c : ℝ, 0 < c ∧
    hsTorusP (HS.boost (1 : Fin 2) a • σ) = c * Real.exp a * hsTorusP σ ∧
      hsTorusM (HS.boost (1 : Fin 2) a • σ) = c * Real.exp (-a) * hsTorusM σ := by
  set B := HS.boost (1 : Fin 2) a
  rcases le_or_gt (Causal.Flat.minkQ (σ : 𝕄)) 0 with hq | hq
  · obtain ⟨c, hc, hcB⟩ := HS.exists_coe_smul B σ
    have hq' : Causal.Flat.minkQ ((B • σ : HS 2) : 𝕄) ≤ 0 := by
      rw [hcB, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hq
    refine ⟨c, hc, ?_, ?_⟩
    · rw [hsTorusP, if_pos hq', hsTorusP, if_pos hq, hcB, dsMisnerV_smul, dsMisnerV_boost,
        abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos a), mul_assoc]
    · rw [hsTorusM, if_pos hq', hsTorusM, if_pos hq, hcB, hsTorusW_smul, hsTorusW_boost,
        abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _), mul_assoc]
  · have hσ : σ ∈ HS.closedDS := hq.le
    let σ' : HS.closedDS := ⟨σ, hσ⟩
    have hι := congrArg (fun τ : HS.piece 2 .bdPlus => ((τ : HS 2) : 𝕄))
      (iota_smul (one_pow 2) B σ')
    simp only [coe_iota, coe_smul_piece, coe_smul_closedDS] at hι
    obtain ⟨c, hc, hcB⟩ := HS.exists_coe_smul B ((iota 1 (one_pow 2) σ' : HS.piece 2 .bdPlus) : HS 2)
    rw [coe_iota] at hcB
    have hBσ : B • σ ∈ HS.closedDS := (HS.smul_mem_closedDS_iff B).2 hσ
    refine ⟨c, hc, ?_, ?_⟩
    · rw [hsTorusP_of_mem_closedDS hBσ, hsTorusP_of_mem_closedDS hσ]
      have h1 : 1 + hsTorusY (B • σ) = dsMisnerV (nullDir 1 ((B • σ : HS 2) : 𝕄)) := by
        simp [dsMisnerV, hsTorusY, nullDir_fst]
      have h2 : 1 + hsTorusY σ = dsMisnerV (nullDir 1 (σ : 𝕄)) := by
        simp [dsMisnerV, hsTorusY, nullDir_fst]
      rw [h1, h2, hι, hcB, dsMisnerV_smul, dsMisnerV_boost, mul_assoc]
    · rw [hsTorusM_of_mem_closedDS hBσ, hsTorusM_of_mem_closedDS hσ]
      have h1 : 1 - hsTorusY (B • σ) = hsTorusW (nullDir 1 ((B • σ : HS 2) : 𝕄)) := by
        simp [hsTorusW, hsTorusY, nullDir_fst]
      have h2 : 1 - hsTorusY σ = hsTorusW (nullDir 1 (σ : 𝕄)) := by
        simp [hsTorusW, hsTorusY, nullDir_fst]
      rw [h1, h2, hι, hcB, hsTorusW_smul, hsTorusW_boost, mul_assoc]

/-- **`X` keeps its sign under the boost**: `X(B_a σ) = c X(σ)`, `c > 0`, on `dS² ∪ ∂ℍ²±`. -/
theorem hsTorusX_boost (a : ℝ) {σ : HS 2} (hσ : σ ∈ HS.closedDS) : ∃ c : ℝ, 0 < c ∧
    hsTorusX (HS.boost (1 : Fin 2) a • σ) = c * hsTorusX σ := by
  set B := HS.boost (1 : Fin 2) a
  let σ' : HS.closedDS := ⟨σ, hσ⟩
  have hι := congrArg (fun τ : HS.piece 2 .bdPlus => ((τ : HS 2) : 𝕄))
    (iota_smul (one_pow 2) B σ')
  simp only [coe_iota, coe_smul_piece, coe_smul_closedDS] at hι
  obtain ⟨c, hc, hcB⟩ := HS.exists_coe_smul B ((iota 1 (one_pow 2) σ' : HS.piece 2 .bdPlus) : HS 2)
  rw [coe_iota] at hcB
  refine ⟨c, hc, ?_⟩
  simp only [hsTorusX]
  rw [hι, hcB, Prod.smul_snd, PiLp.smul_apply, boost_one_snd_zero, smul_eq_mul]

/-! ## 2. `Ω`, the complement of the two closed leaves over `n±` -/

/-- **`Ω = {P > 0, M > 0}`**, open; it is `HS² ∖ (closure (leafOver 1 n₊) ∪ closure (leafOver 1 n₋))`
(`GX.hsTorusOmega_eq_compl`). -/
def hsTorusOmega : TopologicalSpace.Opens (HS 2) :=
  ⟨{σ | 0 < hsTorusP σ ∧ 0 < hsTorusM σ},
    (isOpen_lt continuous_const continuous_hsTorusP).inter
      (isOpen_lt continuous_const continuous_hsTorusM)⟩

theorem mem_hsTorusOmega {σ : HS 2} : σ ∈ hsTorusOmega ↔ 0 < hsTorusP σ ∧ 0 < hsTorusM σ :=
  Iff.rfl

/-- `ℍ²± ⊆ Ω`. -/
theorem mem_hsTorusOmega_of_minkQ_neg {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) < 0) :
    σ ∈ hsTorusOmega :=
  hsTorusP_pos_of_minkQ_neg h

/-- **On `dS² ∪ ∂ℍ²±`, `σ ∈ Ω` iff `X(σ) ≠ 0`**, i.e. iff `ι₁ σ ≠ n±`. -/
theorem mem_hsTorusOmega_iff_of_mem_closedDS {σ : HS 2} (h : σ ∈ HS.closedDS) :
    σ ∈ hsTorusOmega ↔ hsTorusX σ ≠ 0 := by
  rw [mem_hsTorusOmega, hsTorusP_of_mem_closedDS h, hsTorusM_of_mem_closedDS h]
  have hs := hsTorusX_sq_add_Y_sq h
  constructor
  · rintro ⟨h1, h2⟩ hX
    rw [hX] at hs
    nlinarith
  · intro hX
    have : 0 < hsTorusX σ ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg (hsTorusY σ - 1), sq_nonneg (hsTorusY σ + 1)]

/-- **The closure of a leaf**: `σ` lies in the closure of the `1`-leaf over `u` iff `σ ∈ dS² ∪ ∂ℍ²±`
and `ι₁ σ = u`. -/
theorem mem_closure_leafOver_iff (u : HS.piece 2 .bdPlus) {σ : HS 2} :
    σ ∈ closure (leafOver 1 (one_pow 2) u) ↔
      ∃ h : σ ∈ HS.closedDS, iota 1 (one_pow 2) ⟨σ, h⟩ = u := by
  rw [closure_leafOver]
  constructor
  · rintro (⟨h, -, hι⟩ | rfl | rfl)
    · exact ⟨h, hι⟩
    · exact ⟨HS.mem_closedDS_iff.2 (Or.inr (Or.inl u.2)),
        Subtype.ext (iota_of_mem_bdPlus (one_pow 2) u.2)⟩
    · have hm : -(u : HS 2) ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 u.2
      exact ⟨HS.mem_closedDS_iff.2 (Or.inr (Or.inr hm)),
        Subtype.ext (by rw [iota_of_mem_bdMinus (one_pow 2) hm, neg_neg])⟩
  · rintro ⟨h, hι⟩
    rcases HS.mem_closedDS_iff.1 h with hd | hp | hm
    · exact Or.inl ⟨h, hd, hι⟩
    · refine Or.inr (Or.inl ?_)
      rw [← hι]
      exact (iota_of_mem_bdPlus (one_pow 2) (σ := ⟨σ, h⟩) hp).symm
    · refine Or.inr (Or.inr ?_)
      rw [← hι]
      have := iota_of_mem_bdMinus (one_pow 2) (σ := ⟨σ, h⟩) hm
      rw [this, neg_neg]
      rfl

theorem iota_eq_hsTorusNPlus_iff {σ : HS 2} (h : σ ∈ HS.closedDS) :
    iota 1 (one_pow 2) ⟨σ, h⟩ = hsTorusNPlus ↔ hsTorusX σ = 0 ∧ hsTorusY σ = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_iota, coe_hsTorusNPlus]
  constructor
  · intro he
    exact ⟨by simp [hsTorusX, he], by simp [hsTorusY, he]⟩
  · rintro ⟨hX, hY⟩
    exact mink3_ext rfl (by simpa [hsTorusX] using hX) (by simpa [hsTorusY] using hY)

theorem iota_eq_hsTorusNMinus_iff {σ : HS 2} (h : σ ∈ HS.closedDS) :
    iota 1 (one_pow 2) ⟨σ, h⟩ = hsTorusNMinus ↔ hsTorusX σ = 0 ∧ hsTorusY σ = -1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_iota, coe_hsTorusNMinus]
  constructor
  · intro he
    exact ⟨by simp [hsTorusX, he], by simp [hsTorusY, he]⟩
  · rintro ⟨hX, hY⟩
    exact mink3_ext rfl (by simpa [hsTorusX] using hX) (by simpa [hsTorusY] using hY)

/-- **(1) `Ω = HS² ∖ (closure (leafOver 1 n₊) ∪ closure (leafOver 1 n₋))`** (N53 § 5): the complement
of the two closed `1`-leaves over the fixed photons `n± = [(1, 0, ±1)]` of the boost. -/
theorem hsTorusOmega_eq_compl : (hsTorusOmega : Set (HS 2)) =
    (closure (leafOver 1 (one_pow 2) hsTorusNPlus) ∪
      closure (leafOver 1 (one_pow 2) hsTorusNMinus))ᶜ := by
  ext σ
  simp only [SetLike.mem_coe, mem_compl_iff, mem_union, mem_closure_leafOver_iff, not_or,
    not_exists]
  rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with hq | hq
  · refine iff_of_true (mem_hsTorusOmega_of_minkQ_neg hq) ⟨fun h => ?_, fun h => ?_⟩ <;>
      exact absurd (show 0 ≤ Causal.Flat.minkQ (σ : 𝕄) from h) (not_le.2 hq)
  · have hσ : σ ∈ HS.closedDS := hq
    rw [mem_hsTorusOmega_iff_of_mem_closedDS hσ]
    have hs := hsTorusX_sq_add_Y_sq hσ
    constructor
    · intro hX
      exact ⟨fun h he => hX ((iota_eq_hsTorusNPlus_iff h).1 he).1,
        fun h he => hX ((iota_eq_hsTorusNMinus_iff h).1 he).1⟩
    · rintro ⟨h1, h2⟩ hX
      rw [hX] at hs
      have hY : (hsTorusY σ - 1) * (hsTorusY σ + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 hY with hY | hY
      · exact h1 hσ ((iota_eq_hsTorusNPlus_iff hσ).2 ⟨hX, by linarith⟩)
      · exact h2 hσ ((iota_eq_hsTorusNMinus_iff hσ).2 ⟨hX, by linarith⟩)

/-- **`Ω` is invariant under every boost `HS.boost 1 a`.** -/
theorem boost_one_smul_mem_hsTorusOmega (a : ℝ) {σ : HS 2} (hσ : σ ∈ hsTorusOmega) :
    HS.boost (1 : Fin 2) a • σ ∈ hsTorusOmega := by
  obtain ⟨c, hc, hP, hM⟩ := hsTorusPM_boost a σ
  obtain ⟨h1, h2⟩ := hσ
  refine ⟨?_, ?_⟩
  · rw [hP]; exact mul_pos (mul_pos hc (Real.exp_pos _)) h1
  · rw [hM]; exact mul_pos (mul_pos hc (Real.exp_pos _)) h2

/-- **`F = log P − log M`**: on `ℍ²±` it is `log ((x₀ + x₂)/(x₀ − x₂))`
(`GX.hsTorusF_of_minkQ_neg`), on `Ω ∩ (dS² ∪ ∂ℍ²±)` it is `F (ι₁ σ)` (`GX.hsTorusF_iota`). -/
def hsTorusF (σ : HS 2) : ℝ := Real.log (hsTorusP σ) - Real.log (hsTorusM σ)

/-- **On `ℍ²±`, `F σ = log ((x₀ + x₂)/(x₀ − x₂))`.** -/
theorem hsTorusF_of_minkQ_neg {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) < 0) :
    hsTorusF σ = Real.log (dsMisnerV (σ : 𝕄) / hsTorusW (σ : 𝕄)) := by
  have := dsMisnerV_mul_hsTorusW_pos h
  have h1 : dsMisnerV (σ : 𝕄) ≠ 0 := fun h0 => by rw [h0, zero_mul] at this; exact this.false
  have h2 : hsTorusW (σ : 𝕄) ≠ 0 := fun h0 => by rw [h0, mul_zero] at this; exact this.false
  rw [hsTorusF, hsTorusP_of_minkQ_neg h, hsTorusM_of_minkQ_neg h, Real.log_abs, Real.log_abs,
    Real.log_div h1 h2]

/-- **On `dS² ∪ ∂ℍ²±`, `F σ = log ((1 + Y)/(1 − Y))`, `ι₁ σ = (1, X, Y)`** (where `|Y| < 1`). -/
theorem hsTorusF_of_mem_closedDS {σ : HS 2} (h : σ ∈ HS.closedDS) (hΩ : σ ∈ hsTorusOmega) :
    hsTorusF σ = Real.log ((1 + hsTorusY σ) / (1 - hsTorusY σ)) := by
  obtain ⟨h1, h2⟩ := hΩ
  rw [hsTorusP_of_mem_closedDS h] at h1
  rw [hsTorusM_of_mem_closedDS h] at h2
  rw [hsTorusF, hsTorusP_of_mem_closedDS h, hsTorusM_of_mem_closedDS h,
    Real.log_div h1.ne' h2.ne']

theorem hsTorusY_iota {σ : HS 2} (h : σ ∈ HS.closedDS) :
    hsTorusY ((iota 1 (one_pow 2) ⟨σ, h⟩ : HS.piece 2 .bdPlus) : HS 2) = hsTorusY σ := by
  have hb := (iota 1 (one_pow 2) ⟨σ, h⟩).2
  have hc : ((iota 1 (one_pow 2) ⟨σ, h⟩ : HS.piece 2 .bdPlus) : HS 2) ∈ HS.closedDS :=
    HS.mem_closedDS_iff.2 (Or.inr (Or.inl hb))
  have := congrArg (fun τ : HS 2 => (τ : 𝕄).2 1)
    (iota_of_mem_bdPlus (one_pow 2) (σ := ⟨_, hc⟩) hb)
  simp only [coe_iota] at this
  simp only [hsTorusY, coe_iota]
  exact this

/-- **On `dS² ∪ ∂ℍ²±`, `F σ = F (ι₁ σ)`**, the value of `F` at the end in `∂ℍ²₊` of the `1`-leaf
of `σ`. -/
theorem hsTorusF_iota {σ : HS 2} (h : σ ∈ HS.closedDS) :
    hsTorusF σ = hsTorusF ((iota 1 (one_pow 2) ⟨σ, h⟩ : HS.piece 2 .bdPlus) : HS 2) := by
  have hb := (iota 1 (one_pow 2) ⟨σ, h⟩).2
  have hc : ((iota 1 (one_pow 2) ⟨σ, h⟩ : HS.piece 2 .bdPlus) : HS 2) ∈ HS.closedDS :=
    HS.mem_closedDS_iff.2 (Or.inr (Or.inl hb))
  rw [hsTorusF, hsTorusF, hsTorusP_of_mem_closedDS h, hsTorusM_of_mem_closedDS h,
    hsTorusP_of_mem_closedDS hc, hsTorusM_of_mem_closedDS hc, hsTorusY_iota h]

/-- **`F` is continuous on `Ω`.** -/
theorem continuousOn_hsTorusF : ContinuousOn hsTorusF hsTorusOmega := fun _ hσ =>
  ((((Real.continuousAt_log hσ.1.ne').comp continuous_hsTorusP.continuousAt).sub
    ((Real.continuousAt_log hσ.2.ne').comp continuous_hsTorusM.continuousAt))).continuousWithinAt

/-- **Equivariance**: `F (B_a σ) = F σ + 2a` on `Ω`. -/
theorem hsTorusF_boost (a : ℝ) {σ : HS 2} (hσ : σ ∈ hsTorusOmega) :
    hsTorusF (HS.boost (1 : Fin 2) a • σ) = hsTorusF σ + 2 * a := by
  obtain ⟨c, hc, hP, hM⟩ := hsTorusPM_boost a σ
  obtain ⟨h1, h2⟩ := hσ
  rw [hsTorusF, hsTorusF, hP, hM, Real.log_mul (mul_pos hc (Real.exp_pos _)).ne' h1.ne',
    Real.log_mul (mul_pos hc (Real.exp_pos _)).ne' h2.ne', Real.log_mul hc.ne' (Real.exp_pos _).ne',
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-! ## 3. The action of `ℤ` by `B_ζⁿ` and the quotient -/

/-- **`Ω` with the action of `ℤ` by `B_ζⁿ`** (a type synonym carrying `ζ`). -/
def HSTorus (_ζ : ℝ) : Type := hsTorusOmega

namespace HSTorus

variable {ζ : ℝ}

instance : TopologicalSpace (HSTorus ζ) := inferInstanceAs (TopologicalSpace hsTorusOmega)

instance : T2Space (HSTorus ζ) := inferInstanceAs (T2Space hsTorusOmega)

instance : LocallyCompactSpace (HSTorus ζ) := hsTorusOmega.isOpen.locallyCompactSpace

/-- The point of `HS²` under a point of `Ω`. -/
def val (σ : HSTorus ζ) : HS 2 := Subtype.val (p := (· ∈ hsTorusOmega)) σ

theorem val_mem (σ : HSTorus ζ) : σ.val ∈ hsTorusOmega := Subtype.prop σ

/-- A point of `Ω` as a point of `HSTorus ζ`. -/
def mk (ζ : ℝ) (σ : HS 2) (hσ : σ ∈ hsTorusOmega) : HSTorus ζ := (⟨σ, hσ⟩ : hsTorusOmega)

@[simp] theorem val_mk (σ : HS 2) (hσ : σ ∈ hsTorusOmega) : (mk ζ σ hσ).val = σ := rfl

theorem ext {σ τ : HSTorus ζ} (h : σ.val = τ.val) : σ = τ := Subtype.ext h

theorem continuous_val : Continuous (val : HSTorus ζ → HS 2) := continuous_subtype_val

theorem isEmbedding_val : Topology.IsEmbedding (val : HSTorus ζ → HS 2) :=
  Topology.IsEmbedding.subtypeVal

/-- **`ℤ` acting on `Ω` by `n • σ = B_ζⁿ σ = B_{nζ} σ`.** -/
instance mulAction : MulAction (Multiplicative ℤ) (HSTorus ζ) where
  smul n σ := mk ζ (HS.boost (1 : Fin 2) (n.toAdd * ζ) • σ.val)
    (boost_one_smul_mem_hsTorusOmega _ σ.val_mem)
  one_smul σ := ext <| by
    change HS.boost (1 : Fin 2) ((1 : Multiplicative ℤ).toAdd * ζ) • σ.val = σ.val
    rw [toAdd_one, Int.cast_zero, zero_mul, boost_one_zero, one_smul]
  mul_smul a b σ := ext <| by
    change HS.boost (1 : Fin 2) ((a * b).toAdd * ζ) • σ.val =
      HS.boost (1 : Fin 2) (a.toAdd * ζ) • HS.boost (1 : Fin 2) (b.toAdd * ζ) • σ.val
    rw [toAdd_mul, Int.cast_add, add_mul, boost_one_add, mul_smul]

theorem val_smul (n : Multiplicative ℤ) (σ : HSTorus ζ) :
    (n • σ).val = HS.boost (1 : Fin 2) (n.toAdd * ζ) • σ.val := rfl

/-- The action is by `B_ζⁿ`. -/
theorem val_smul_eq_zpow (n : Multiplicative ℤ) (σ : HSTorus ζ) :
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

instance : ContinuousConstSMul (Multiplicative ℤ) (HSTorus ζ) :=
  ⟨fun _ => Continuous.subtype_mk ((continuous_const_smul _).comp (continuous_subtype_val)) _⟩

/-- **`F` on `Ω`**, translated by `2ζ` by the generator. -/
def logF (σ : HSTorus ζ) : ℝ := hsTorusF σ.val

theorem continuous_logF : Continuous (logF : HSTorus ζ → ℝ) :=
  continuousOn_iff_continuous_restrict.1 continuousOn_hsTorusF

/-- **Equivariance**: `F (n • σ) = F σ + 2 n ζ`. -/
theorem logF_smul (n : Multiplicative ℤ) (σ : HSTorus ζ) :
    logF (n • σ) = logF σ + n.toAdd * (2 * ζ) := by
  rw [logF, logF, val_smul, hsTorusF_boost _ σ.val_mem]
  ring

/-- **The action is free** (`ζ > 0`). -/
theorem smul_free (hζ : 0 < ζ) (n : Multiplicative ℤ) (σ : HSTorus ζ) (h : n • σ = σ) :
    n = 1 := by
  have := logF_smul n σ
  rw [h] at this
  exact DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (by rw [show (n.toAdd : ℝ) * (2 * ζ) = 0 by linarith, abs_zero]; linarith)

/-- **Proper discontinuity, first half**: `U = {|F − F(σ)| < ζ}`. -/
theorem smul_disc (hζ : 0 < ζ) (x : HSTorus ζ) : ∃ U ∈ 𝓝 x, ∀ γ : Multiplicative ℤ,
    ((γ • ·) '' U ∩ U).Nonempty → γ • x = x := by
  refine ⟨logF ⁻¹' Ioo (logF x - ζ) (logF x + ζ),
    continuous_logF.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
    fun γ hγ => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
  simp only [mem_preimage, mem_Ioo, logF_smul] at hz hγz
  rw [DSMisner.eq_one_of_abs_lt (n := γ) (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩), one_smul]

/-- **Mathlib's proper discontinuity** (on compact sets). -/
theorem properlyDiscontinuousSMul (hζ : 0 < ζ) :
    ProperlyDiscontinuousSMul (Multiplicative ℤ) (HSTorus ζ) := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨C, hC⟩ := (hK.union hL).exists_bound_of_continuousOn continuous_logF.continuousOn
  have h2ζ : (0 : ℝ) < 2 * ζ := by linarith
  set N : ℤ := ⌈2 * C / (2 * ζ)⌉
  refine ((Set.finite_Icc (-N) N).preimage Multiplicative.toAdd.injective.injOn).subset ?_
  intro γ hγ
  obtain ⟨_, ⟨k, hk, rfl⟩, hl⟩ := hγ
  have h1 := hC k (Or.inl hk)
  have h2 := hC _ (Or.inr hl)
  rw [logF_smul, Real.norm_eq_abs] at h2
  rw [Real.norm_eq_abs] at h1
  have h3 : |(γ.toAdd : ℝ) * (2 * ζ)| ≤ 2 * C := by
    have : (γ.toAdd : ℝ) * (2 * ζ) = (logF k + γ.toAdd * (2 * ζ)) - logF k := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos h2ζ] at h3
  have h4 : |(γ.toAdd : ℝ)| ≤ 2 * C / (2 * ζ) := (le_div_iff₀ h2ζ).2 h3
  have h5 : |(γ.toAdd : ℝ)| ≤ N := h4.trans (Int.le_ceil _)
  have h6 : |γ.toAdd| ≤ N := by exact_mod_cast h5
  exact ⟨by linarith [neg_abs_le γ.toAdd], (le_abs_self _).trans h6⟩

/-- **The action is properly discontinuous** in gx's sense (both halves). -/
theorem isProperlyDiscontinuous (hζ : 0 < ζ) :
    IsProperlyDiscontinuous (Multiplicative ℤ) (HSTorus ζ) :=
  haveI := properlyDiscontinuousSMul hζ
  IsProperlyDiscontinuous.of_properlyDiscontinuousSMul

end HSTorus

variable (ζ : ℝ)

/-- **The HS-structure of `HS²` restricted to `Ω`.** -/
def hsTorusStructure : SingularHSStructure (HSTorus ζ) :=
  (SingularHSStructure.ofHSSurface (HS 2)).restrictTo hsTorusOmega

@[simp] theorem hsTorusStructure_sing : (hsTorusStructure ζ).sing = ∅ := rfl

/-- The identity chart of `Ω`. -/
def hsTorusChart (σ : HSTorus ζ) : OpenPartialHomeomorph (HSTorus ζ) (HS 2) :=
  (OpenPartialHomeomorph.refl (HS 2)).subtypeRestr (s := hsTorusOmega) ⟨σ⟩

theorem hsTorusChart_mem (σ : HSTorus ζ) : hsTorusChart ζ σ ∈ (hsTorusStructure ζ).atlas :=
  ⟨_, SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl, ⟨σ⟩, rfl⟩

theorem hsTorusChart_apply (σ τ : HSTorus ζ) : hsTorusChart ζ σ τ = τ.val := rfl

theorem hsTorusChart_source (σ : HSTorus ζ) : (hsTorusChart ζ σ).source = univ := by
  rw [hsTorusChart, OpenPartialHomeomorph.subtypeRestr_source]
  rfl

/-- Every chart of `hsTorusStructure ζ` is the inclusion `Ω → HS²`. -/
theorem hsTorusStructure_atlas_apply {e : OpenPartialHomeomorph (HSTorus ζ) (HS 2)}
    (he : e ∈ (hsTorusStructure ζ).atlas) (τ : HSTorus ζ) : e τ = τ.val := by
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he₀]
  rfl

variable {ζ}

/-- **The hypotheses of the quotient hold for `Ω` and `⟨B_ζ⟩`** (`ζ > 0`). -/
theorem isQuotientAction_hsTorus (hζ : 0 < ζ) :
    (hsTorusStructure ζ).IsQuotientAction (Multiplicative ℤ) := by
  refine ⟨fun γ => ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ => ?_⟩, HSTorus.smul_disc hζ,
    fun x _ γ hγ => HSTorus.smul_free hζ γ x hγ⟩
  refine ⟨HS.boost (1 : Fin 2) (γ.toAdd * ζ), Eventually.of_forall fun y => ?_⟩
  change e' (γ • y) = _ • e y
  rw [hsTorusStructure_atlas_apply _ he', hsTorusStructure_atlas_apply _ he, HSTorus.val_smul]

/-- **The regular HS-torus** `Ω/⟨B_ζ⟩` (the quotient of record, DEC-281). -/
def hsTorusQuotient (hζ : 0 < ζ) :
    SingularHSStructure (Orbits (Multiplicative ℤ) (HSTorus ζ)) :=
  (hsTorusStructure ζ).quotient (Multiplicative ℤ) (isQuotientAction_hsTorus hζ)

/-- **It is regular**: no singular point. -/
@[simp] theorem hsTorusQuotient_sing (hζ : 0 < ζ) : (hsTorusQuotient hζ).sing = ∅ := by
  simp [hsTorusQuotient]

/-- **It is Hausdorff.** -/
theorem t2Space_hsTorusOrbits (hζ : 0 < ζ) : T2Space (Orbits (Multiplicative ℤ) (HSTorus ζ)) :=
  (HSTorus.isProperlyDiscontinuous hζ).t2Space

/-- **It is an HS-surface** (`GX.IsHSSurface`): its regular part, which is all of it. -/
theorem isHSSurface_hsTorusQuotient (hζ : 0 < ζ) :
    letI := (hsTorusQuotient hζ).regChartedSpace
    IsHSSurface (hsTorusQuotient hζ).regOpens :=
  haveI := t2Space_hsTorusOrbits hζ
  (hsTorusQuotient hζ).isHSSurface_reg

/-- **`orbitMk` is a local HS-isomorphism at every point.** -/
theorem exists_isIso_hsTorusQuotient (hζ : 0 < ζ) (x : HSTorus ζ) :
    ∃ ψ : OpenPartialHomeomorph (HSTorus ζ) (Orbits (Multiplicative ℤ) (HSTorus ζ)),
      x ∈ ψ.source ∧ (ψ : HSTorus ζ → _) = orbitMk (Multiplicative ℤ) ∧
      (hsTorusStructure ζ).IsIso (hsTorusQuotient hζ) ψ :=
  SingularHSStructure.exists_isIso_quotient_of_free _ (HSTorus.smul_free hζ) x

/-! ### Compactness: `F⁻¹[0, 2ζ]` is a compact fundamental domain -/

/-- `{M ≤ P ≤ e^{2ζ} M}`, closed in `HS²`, is `F⁻¹[0, 2ζ]` (`GX.hsTorusDomain_subset_omega`,
`GX.mem_hsTorusDomain_of_logF`). -/
def hsTorusDomain (ζ : ℝ) : Set (HS 2) :=
  {σ | hsTorusM σ ≤ hsTorusP σ ∧ hsTorusP σ ≤ Real.exp (2 * ζ) * hsTorusM σ}

theorem isCompact_hsTorusDomain (ζ : ℝ) : IsCompact (hsTorusDomain ζ) :=
  ((isClosed_le continuous_hsTorusM continuous_hsTorusP).inter
    (isClosed_le continuous_hsTorusP (continuous_const.mul continuous_hsTorusM))).isCompact

/-- **The domain lies in `Ω`**: `F → ±∞` at the removed arcs, where exactly one of `P`, `M`
vanishes. -/
theorem hsTorusDomain_subset_omega (ζ : ℝ) : hsTorusDomain ζ ⊆ hsTorusOmega := by
  rintro σ ⟨h1, h2⟩
  have hP := hsTorusP_nonneg σ
  have hM := hsTorusM_nonneg σ
  have hPM := hsTorusP_add_M_pos σ
  have hMpos : 0 < hsTorusM σ := by
    rcases hM.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h2
      linarith
  exact ⟨hMpos.trans_le h1, hMpos⟩

theorem mem_hsTorusDomain_of_logF {σ : HS 2} (hσ : σ ∈ hsTorusOmega) (h0 : 0 ≤ hsTorusF σ)
    (h1 : hsTorusF σ ≤ 2 * ζ) : σ ∈ hsTorusDomain ζ := by
  obtain ⟨hP, hM⟩ := hσ
  rw [hsTorusF] at h0 h1
  refine ⟨(Real.log_le_log_iff hM hP).1 (by linarith), ?_⟩
  have : Real.log (hsTorusP σ) ≤ Real.log (Real.exp (2 * ζ) * hsTorusM σ) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hM.ne', Real.log_exp]; linarith
  exact (Real.log_le_log_iff hP (mul_pos (Real.exp_pos _) hM)).1 this

/-- **Every orbit meets `F⁻¹[0, 2ζ]`.** -/
theorem HSTorus.exists_smul_mem_domain (hζ : 0 < ζ) (σ : HSTorus ζ) :
    ∃ n : Multiplicative ℤ, (n • σ).val ∈ hsTorusDomain ζ := by
  have h2ζ : (0 : ℝ) < 2 * ζ := by linarith
  set x := HSTorus.logF σ / (2 * ζ) with hx
  refine ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩
  have hF := HSTorus.logF_smul (Multiplicative.ofAdd (-⌊x⌋)) σ
  simp only [toAdd_ofAdd, Int.cast_neg] at hF
  have hfr : HSTorus.logF σ + -(⌊x⌋ : ℝ) * (2 * ζ) = Int.fract x * (2 * ζ) := by
    rw [Int.fract, sub_mul, hx, div_mul_cancel₀ _ h2ζ.ne']; ring
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  refine mem_hsTorusDomain_of_logF (HSTorus.val_mem _) ?_ ?_
  · change 0 ≤ HSTorus.logF _
    rw [hF, hfr]; positivity
  · change HSTorus.logF _ ≤ 2 * ζ
    rw [hF, hfr]; nlinarith

/-- **The regular HS-torus is compact.** -/
theorem compactSpace_hsTorusOrbits (hζ : 0 < ζ) :
    CompactSpace (Orbits (Multiplicative ℤ) (HSTorus ζ)) := by
  have hK : IsCompact (HSTorus.val ⁻¹' hsTorusDomain ζ : Set (HSTorus ζ)) := by
    rw [HSTorus.isEmbedding_val.isInducing.isCompact_iff, image_preimage_eq_inter_range]
    convert isCompact_hsTorusDomain ζ using 1
    refine inter_eq_left.2 fun σ hσ => ⟨⟨σ, hsTorusDomain_subset_omega ζ hσ⟩, rfl⟩
  have himg : orbitMk (Multiplicative ℤ) '' (HSTorus.val ⁻¹' hsTorusDomain ζ : Set (HSTorus ζ)) =
      univ := by
    refine eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h σ =>
      obtain ⟨n, hn⟩ := HSTorus.exists_smul_mem_domain hζ σ
      exact ⟨n • σ, hn, orbitMk_smul n σ⟩
  have hc : Continuous (orbitMk (Multiplicative ℤ) : HSTorus ζ → _) := continuous_quot_mk
  exact ⟨by rw [← himg]; exact hK.image hc⟩

/-! ## 4. The regions of the torus -/

/-- **A point of the quotient is read in the piece of a representative.** -/
theorem orbitMk_mem_regPiece_hsTorusQuotient_iff (hζ : 0 < ζ) (σ : HSTorus ζ) (P : HSPiece) :
    orbitMk (Multiplicative ℤ) σ ∈ (hsTorusQuotient hζ).regPiece P ↔ σ.val ∈ HS.piece 2 P := by
  obtain ⟨ψ, hσψ, hψ, hiso⟩ := exists_isIso_hsTorusQuotient hζ σ
  have hreg : orbitMk (Multiplicative ℤ) σ ∉ (hsTorusQuotient hζ).sing := by simp
  obtain ⟨e', he', hσe'⟩ := (hsTorusQuotient hζ).exists_chart hreg
  obtain ⟨g, hg⟩ := hiso.2 σ hσψ (by simp) (hsTorusChart ζ σ) (hsTorusChart_mem ζ σ)
    (by rw [hsTorusChart_source]; trivial) e' he' (by rw [hψ]; exact hσe')
  have h1 : e' (orbitMk (Multiplicative ℤ) σ) = g • σ.val := by
    have := hg.self_of_nhds
    rw [hψ, hsTorusChart_apply] at this
    exact this
  rw [SingularHSStructure.mem_regPiece_iff_region he' hσe', h1, HS.region_smul,
    ← HS.mem_piece_iff_region]

theorem hsTorusQuotient_regPiece (hζ : 0 < ζ) (P : HSPiece) :
    (hsTorusQuotient hζ).regPiece P =
      orbitMk (Multiplicative ℤ) '' {σ : HSTorus ζ | σ.val ∈ HS.piece 2 P} := by
  ext x
  induction x using Quotient.inductionOn with
  | h σ =>
    constructor
    · intro h
      exact ⟨σ, (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ σ P).1 h, rfl⟩
    · rintro ⟨τ, hτ, hτσ⟩
      have := (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ τ P).2 hτ
      rw [hτσ] at this
      exact this

theorem hsTorusQuotient_singPiece (hζ : 0 < ζ) (P : HSPiece) :
    (hsTorusQuotient hζ).singPiece P = ∅ :=
  eq_empty_of_subset_empty ((SingularHSStructure.singPiece_subset_sing P).trans (by simp))

/-- **`ℍ²±(T)` is the image of `ℍ²±`.** -/
theorem hsTorusQuotient_hypPart (hζ : 0 < ζ) (b : Bool) :
    (hsTorusQuotient hζ).hypPart b =
      orbitMk (Multiplicative ℤ) '' {σ : HSTorus ζ | σ.val ∈ HS.piece 2 (hypPiece b)} := by
  rw [SingularHSStructure.hypPart, hsTorusQuotient_regPiece, hsTorusQuotient_singPiece,
    union_empty]

/-- **`dS²(T)` is the image of `dS² ∩ Ω`.** -/
theorem hsTorusQuotient_dsPart (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).dsPart =
      orbitMk (Multiplicative ℤ) '' {σ : HSTorus ζ | σ.val ∈ HS.piece 2 .deSitter} := by
  rw [SingularHSStructure.dsPart, ← SingularHSStructure.regPiece_deSitter, hsTorusQuotient_regPiece,
    hsTorusQuotient_singPiece, union_empty]

theorem hsTorus_isConnected_hypPiece (b : Bool) : IsConnected (HS.piece 2 (hypPiece b)) := by
  cases b
  · exact isConnected_of_homeomorph HS.hypMinusHomeomorphPlane
  · exact isConnected_of_homeomorph HS.hypPlusHomeomorphPlane

/-- **(3) Exactly one hyperbolic region of each sign**: `ℍ²±(T)`, connected and nonempty. -/
theorem hsTorusQuotient_hypRegions (hζ : 0 < ζ) (b : Bool) :
    (hsTorusQuotient hζ).hypRegions b = {(hsTorusQuotient hζ).hypPart b} ∧
      ((hsTorusQuotient hζ).hypPart b).Nonempty := by
  have hc : IsConnected ((hsTorusQuotient hζ).hypPart b) := by
    rw [hsTorusQuotient_hypPart]
    have hS : IsConnected {σ : HSTorus ζ | σ.val ∈ HS.piece 2 (hypPiece b)} := by
      have himg : HSTorus.val '' {σ : HSTorus ζ | σ.val ∈ HS.piece 2 (hypPiece b)} =
          HS.piece 2 (hypPiece b) := by
        ext τ
        refine ⟨fun ⟨σ, hσ, h⟩ => h ▸ hσ, fun hτ => ⟨HSTorus.mk ζ τ
          (mem_hsTorusOmega_of_minkQ_neg (minkQ_lt_zero_of_mem_hypPiece hτ)), hτ, rfl⟩⟩
      have hc := hsTorus_isConnected_hypPiece b
      rw [← himg] at hc
      exact ⟨Nonempty.of_image hc.nonempty,
        (HSTorus.isEmbedding_val.isInducing.isPreconnected_image).1 hc.isPreconnected⟩
    exact hS.image _ continuous_quot_mk.continuousOn
  refine ⟨?_, hc.nonempty⟩
  ext U
  simp only [SingularHSStructure.hypRegions, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

/-! ### The two de Sitter regions -/

/-- **The parametrisation of `dS²` by the `1`-leaves**: `(θ, t) ↦ leafPt 1 (1, cos θ, sin θ) t`,
the point at height `t` (clamped to `[−1, 1]`) of the `1`-leaf ending at `(1, cos θ, sin θ)`. -/
def hsTorusPhi (p : ℝ × ℝ) : HS 2 :=
  ⟨leafPt 1 (mink3 1 (Real.cos p.1) (Real.sin p.1)) (projIcc (-1) 1 (by norm_num) p.2),
    mem_sphere_zero_iff_norm.2 (norm_leafPt (one_pow 2)
      (by simp only [mink3_snd_zero, mink3_snd_one]; exact Real.cos_sq_add_sin_sq p.1)
      (projIcc (-1) 1 (by norm_num) p.2).2)⟩

theorem continuous_hsTorusPhi : Continuous hsTorusPhi := by
  have h : Continuous fun p : ℝ × ℝ => (mink3 1 (Real.cos p.1) (Real.sin p.1),
      (projIcc (-1 : ℝ) 1 (by norm_num) p.2 : ℝ)) :=
    (continuous_mink3 (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ))
      (Real.continuous_cos.comp continuous_fst) (Real.continuous_sin.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp
        ((continuous_projIcc (a := (-1 : ℝ)) (b := 1) (h := by norm_num)).comp continuous_snd))
  exact ((continuous_leafPt 1).comp h).subtype_mk _

theorem hsTorusPhi_mem {θ t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    hsTorusPhi (θ, t) ∈ HS.piece 2 .deSitter ∧ hsTorusX (hsTorusPhi (θ, t)) = Real.cos θ := by
  have hp : (projIcc (-1) 1 (by norm_num) t : ℝ) = t := by
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  have hu : (mink3 1 (Real.cos θ) (Real.sin θ)).2 0 ^ 2 +
      (mink3 1 (Real.cos θ) (Real.sin θ)).2 1 ^ 2 = 1 := by
    simp only [mink3_snd_zero, mink3_snd_one]; exact Real.cos_sq_add_sin_sq θ
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  constructor
  · show 0 < Causal.Flat.minkQ (leafPt 1 _ (projIcc (-1) 1 _ t : ℝ))
    rw [hp, minkQ_leafPt (one_pow 2) hu ht2]
    nlinarith [ht.1, ht.2]
  · show (nullDir 1 (leafPt 1 _ (projIcc (-1) 1 _ t : ℝ))).2 0 = _
    rw [hp, nullDir_leafPt (one_pow 2) _ ht2]
    simp

theorem hsTorusPhi_eq {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {θ : ℝ}
    (hc : Real.cos θ = hsTorusX σ) (hs : Real.sin θ = hsTorusY σ) :
    hsTorusPhi (θ, (σ : 𝕄).1) = σ := by
  have ht := HS.mem_deSitter_iff.1 hσ
  have hp : (projIcc (-1) 1 (by norm_num) (σ : 𝕄).1 : ℝ) = (σ : 𝕄).1 := by
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self (abs_lt.1 ht.1))]
  refine Subtype.ext ?_
  show leafPt 1 _ (projIcc (-1) 1 _ (σ : 𝕄).1 : ℝ) = _
  rw [hp]
  have he : mink3 1 (Real.cos θ) (Real.sin θ) = nullDir 1 (σ : 𝕄) :=
    mink3_ext rfl (by rw [mink3_snd_zero, hc]; rfl) (by rw [mink3_snd_one, hs]; rfl)
  rw [he]
  exact leafPt_nullDir (one_pow 2) (HS.closedDS_coord (σ := σ) (mem_closedDS_of_mem_deSitter hσ)).2

/-- `dS² ∩ {X > 0}` is the image of `(−π/2, π/2) × (−1, 1)`. -/
theorem image_hsTorusPhi_pos : hsTorusPhi '' (Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Ioo (-1) 1) =
    {σ | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} := by
  ext σ
  constructor
  · rintro ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hsTorusPhi_mem (θ := θ) ht
    exact ⟨h1, by rw [h2]; exact Real.cos_pos_of_mem_Ioo hθ⟩
  · rintro ⟨hσ, hX⟩
    have hs := hsTorusX_sq_add_Y_sq (σ := σ) (mem_closedDS_of_mem_deSitter hσ)
    have hY1 : hsTorusY σ < 1 := by nlinarith
    have hY2 : -1 < hsTorusY σ := by nlinarith
    refine ⟨(Real.arcsin (hsTorusY σ), (σ : 𝕄).1),
      ⟨⟨Real.neg_pi_div_two_lt_arcsin.2 hY2, Real.arcsin_lt_pi_div_two.2 hY1⟩,
        abs_lt.1 (HS.mem_deSitter_iff.1 hσ).1⟩, hsTorusPhi_eq hσ ?_ ?_⟩
    · rw [Real.cos_arcsin, show 1 - hsTorusY σ ^ 2 = hsTorusX σ ^ 2 by linarith,
        Real.sqrt_sq hX.le]
    · exact Real.sin_arcsin hY2.le hY1.le

/-- `dS² ∩ {X < 0}` is the image of `(π/2, 3π/2) × (−1, 1)`. -/
theorem image_hsTorusPhi_neg :
    hsTorusPhi '' (Ioo (Real.pi / 2) (Real.pi + Real.pi / 2) ×ˢ Ioo (-1) 1) =
      {σ | σ ∈ HS.piece 2 .deSitter ∧ hsTorusX σ < 0} := by
  ext σ
  constructor
  · rintro ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hsTorusPhi_mem (θ := θ) ht
    exact ⟨h1, by rw [h2]; exact Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 hθ.2⟩
  · rintro ⟨hσ, hX⟩
    have hs := hsTorusX_sq_add_Y_sq (σ := σ) (mem_closedDS_of_mem_deSitter hσ)
    have hY1 : hsTorusY σ < 1 := by nlinarith
    have hY2 : -1 < hsTorusY σ := by nlinarith
    have ha1 := Real.neg_pi_div_two_lt_arcsin.2 hY2
    have ha2 := Real.arcsin_lt_pi_div_two.2 hY1
    refine ⟨(Real.pi - Real.arcsin (hsTorusY σ), (σ : 𝕄).1),
      ⟨⟨by linarith, by linarith⟩, abs_lt.1 (HS.mem_deSitter_iff.1 hσ).1⟩,
      hsTorusPhi_eq hσ ?_ ?_⟩
    · rw [Real.cos_pi_sub, Real.cos_arcsin,
        show 1 - hsTorusY σ ^ 2 = (-hsTorusX σ) ^ 2 by linarith, Real.sqrt_sq (by linarith), neg_neg]
    · rw [Real.sin_pi_sub]; exact Real.sin_arcsin hY2.le hY1.le

variable (ζ) in
/-- **`W_I = {σ ∈ dS² ∩ Ω : ι₁ σ ∈ I}`**, `I = {x₁ > 0}` the arc of `∂ℍ²₊ ∖ {n±}`: `X(σ) > 0`. -/
def hsTorusWI : Set (HSTorus ζ) := {σ | σ.val ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ.val}

variable (ζ) in
/-- **`W_J = {σ ∈ dS² ∩ Ω : ι₁ σ ∈ J}`**, `J = {x₁ < 0}` the arc of `∂ℍ²₊ ∖ {n±}`: `X(σ) < 0`. -/
def hsTorusWJ : Set (HSTorus ζ) := {σ | σ.val ∈ HS.piece 2 .deSitter ∧ hsTorusX σ.val < 0}

theorem smul_mem_hsTorusWI (n : Multiplicative ℤ) {σ : HSTorus ζ} (h : σ ∈ hsTorusWI ζ) :
    n • σ ∈ hsTorusWI ζ := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_boost (n.toAdd * ζ) (mem_closedDS_of_mem_deSitter h.1)
  refine ⟨(HS.smul_mem_piece_iff _).2 h.1, ?_⟩
  rw [HSTorus.val_smul, hX]
  exact mul_pos hc h.2

theorem smul_mem_hsTorusWJ (n : Multiplicative ℤ) {σ : HSTorus ζ} (h : σ ∈ hsTorusWJ ζ) :
    n • σ ∈ hsTorusWJ ζ := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_boost (n.toAdd * ζ) (mem_closedDS_of_mem_deSitter h.1)
  refine ⟨(HS.smul_mem_piece_iff _).2 h.1, ?_⟩
  rw [HSTorus.val_smul, hX]
  exact mul_neg_of_pos_of_neg hc h.2

theorem hsTorus_preimage_image {S : Set (HSTorus ζ)}
    (hS : ∀ (n : Multiplicative ℤ) (σ : HSTorus ζ), σ ∈ S → n • σ ∈ S) :
    orbitMk (Multiplicative ℤ) ⁻¹' (orbitMk (Multiplicative ℤ) '' S) = S := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, he⟩
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq he
    rw [← hγ]
    exact hS γ τ hτ
  · intro h
    exact ⟨σ, h, rfl⟩

theorem hsTorus_isOpen_image {S : Set (HSTorus ζ)} (hSo : IsOpen S)
    (hS : ∀ (n : Multiplicative ℤ) (σ : HSTorus ζ), σ ∈ S → n • σ ∈ S) :
    IsOpen (orbitMk (Multiplicative ℤ) '' S) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  change IsOpen (orbitMk (Multiplicative ℤ) ⁻¹' (orbitMk (Multiplicative ℤ) '' S))
  rw [hsTorus_preimage_image hS]
  exact hSo

theorem isOpen_hsTorusWI : IsOpen (hsTorusWI ζ) :=
  HSTorus.continuous_val.isOpen_preimage _
    (HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX))

theorem isOpen_hsTorusWJ : IsOpen (hsTorusWJ ζ) :=
  HSTorus.continuous_val.isOpen_preimage _
    (HS.isOpen_deSitter.inter (isOpen_lt continuous_hsTorusX continuous_const))

theorem mem_hsTorusOmega_of_mem_deSitter {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (hX : hsTorusX σ ≠ 0) : σ ∈ hsTorusOmega :=
  (mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter hσ)).2 hX

theorem image_val_hsTorusWI :
    HSTorus.val '' hsTorusWI ζ = {σ | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} := by
  ext τ
  refine ⟨fun ⟨σ, hσ, h⟩ => h ▸ hσ, fun hτ => ⟨HSTorus.mk ζ τ
    (mem_hsTorusOmega_of_mem_deSitter hτ.1 hτ.2.ne'), hτ, rfl⟩⟩

theorem image_val_hsTorusWJ :
    HSTorus.val '' hsTorusWJ ζ = {σ | σ ∈ HS.piece 2 .deSitter ∧ hsTorusX σ < 0} := by
  ext τ
  refine ⟨fun ⟨σ, hσ, h⟩ => h ▸ hσ, fun hτ => ⟨HSTorus.mk ζ τ
    (mem_hsTorusOmega_of_mem_deSitter hτ.1 hτ.2.ne), hτ, rfl⟩⟩

theorem isPreconnected_hsTorusWI : IsPreconnected (hsTorusWI ζ) := by
  refine (HSTorus.isEmbedding_val.isInducing.isPreconnected_image).1 ?_
  rw [image_val_hsTorusWI, ← image_hsTorusPhi_pos]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_hsTorusPhi.continuousOn

theorem isPreconnected_hsTorusWJ : IsPreconnected (hsTorusWJ ζ) := by
  refine (HSTorus.isEmbedding_val.isInducing.isPreconnected_image).1 ?_
  rw [image_val_hsTorusWJ, ← image_hsTorusPhi_neg]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_hsTorusPhi.continuousOn

/-- `dS² ∩ Ω = W_I ∪ W_J`. -/
theorem deSitter_eq_hsTorusWI_union :
    {σ : HSTorus ζ | σ.val ∈ HS.piece 2 .deSitter} = hsTorusWI ζ ∪ hsTorusWJ ζ := by
  ext σ
  constructor
  · intro h
    have hX := (mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter h)).1
      σ.val_mem
    rcases hX.lt_or_gt with hX | hX
    · exact Or.inr ⟨h, hX⟩
    · exact Or.inl ⟨h, hX⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- **The two de Sitter regions are the regions of the connected-component reading**:
`dS²(T) = D_I ∪ D_J`, `D_I = W_I/ℤ`, `D_J = W_J/ℤ`, open, disjoint, connected. -/
theorem hsTorusQuotient_dsPart_eq (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).dsPart =
      orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ∪ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ := by
  rw [hsTorusQuotient_dsPart, deSitter_eq_hsTorusWI_union, image_union]

theorem disjoint_hsTorusDI_DJ :
    Disjoint (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ)
      (orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨σ, hσ, rfl⟩ hJ
  have := (hsTorus_preimage_image (fun n _ h => smul_mem_hsTorusWJ (ζ := ζ) n h)).subset
    (show σ ∈ orbitMk (Multiplicative ℤ) ⁻¹' (orbitMk _ '' hsTorusWJ ζ) from hJ)
  exact absurd (hσ.2.trans this.2) (lt_irrefl _)

/-! ### The `1`-isotropic leaf of `e₁`, cut into two halves -/

/-- **`X([(s, 1, s)]) = c s`** with `c > 0`: the leaf of `e₁` crosses the removed arc
`leafOver 1 n₋` at `s = 0` (`e₁` itself, `ι₁ e₁ = n₋`), and its two halves lie in `W_I` (`s > 0`)
and `W_J` (`s < 0`). -/
theorem hsTorusX_dsMisnerLeaf (s : ℝ) : ∃ c : ℝ, 0 < c ∧ hsTorusX (dsMisnerLeaf s) = c * s := by
  have hv : mink3 s 1 s ≠ 0 := fun h => by
    have := congrArg (fun v : 𝕄 => v.2 0) h
    simp at this
  have hco : ((dsMisnerLeaf s : HS 2) : 𝕄) = ‖mink3 s 1 s‖⁻¹ • mink3 s 1 s := by
    rw [dsMisnerLeaf, isoCurve, SingularHSStructure.isoBasePt_add_smul, coe_rayNormalize _ hv]
  set c := ‖mink3 s 1 s‖⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (norm_pos_iff.2 hv)
  have hxy := (HS.closedDS_coord (mem_closedDS_of_mem_deSitter (dsMisnerLeaf_mem_deSitter s))).1
  rw [hco] at hxy
  simp only [Prod.smul_snd, PiLp.smul_apply, mink3_snd_zero, mink3_snd_one, smul_eq_mul] at hxy
  have hsq : √(1 - (c * s) ^ 2) = c := by
    rw [show 1 - (c * s) ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc.le]
  refine ⟨2 * c ^ 2, by positivity, ?_⟩
  simp only [hsTorusX, nullDir, hco, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, mink3_fst,
    mink3_snd_zero, mink3_snd_one, smul_eq_mul, hsq]
  ring

theorem dsMisnerLeaf_mem_hsTorusOmega {s : ℝ} (hs : s ≠ 0) : dsMisnerLeaf s ∈ hsTorusOmega := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_dsMisnerLeaf s
  exact mem_hsTorusOmega_of_mem_deSitter (dsMisnerLeaf_mem_deSitter s)
    (by rw [hX]; exact mul_ne_zero hc.ne' hs)

variable (ζ) in
/-- The point `[(s, 1, s)]` of `Ω`, `s ≠ 0`. -/
def hsTorusLeafPt {s : ℝ} (hs : s ≠ 0) : HSTorus ζ :=
  HSTorus.mk ζ (dsMisnerLeaf s) (dsMisnerLeaf_mem_hsTorusOmega hs)

@[simp] theorem hsTorusLeafPt_val {s : ℝ} (hs : s ≠ 0) :
    (hsTorusLeafPt ζ hs).val = dsMisnerLeaf s := rfl

theorem hsTorusLeafPt_mem_WI {s : ℝ} (hs : 0 < s) : hsTorusLeafPt ζ hs.ne' ∈ hsTorusWI ζ := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_dsMisnerLeaf s
  exact ⟨dsMisnerLeaf_mem_deSitter s, by rw [hsTorusLeafPt_val, hX]; exact mul_pos hc hs⟩

theorem hsTorusLeafPt_mem_WJ {s : ℝ} (hs : s < 0) : hsTorusLeafPt ζ hs.ne ∈ hsTorusWJ ζ := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_dsMisnerLeaf s
  exact ⟨dsMisnerLeaf_mem_deSitter s, by rw [hsTorusLeafPt_val, hX]; exact mul_neg_of_pos_of_neg hc hs⟩

/-- **`B_ζⁿ` slides the leaf**: `n • [(s, 1, s)] = [(e^{nζ} s, 1, e^{nζ} s)]`. -/
theorem smul_hsTorusLeafPt (n : Multiplicative ℤ) {s : ℝ} (hs : s ≠ 0) :
    n • hsTorusLeafPt ζ hs =
      hsTorusLeafPt ζ (mul_ne_zero (Real.exp_pos (n.toAdd * ζ)).ne' hs) :=
  HSTorus.ext (by
    rw [HSTorus.val_smul, hsTorusLeafPt_val, hsTorusLeafPt_val, boost_one_smul_dsMisnerLeaf])

theorem orbitMk_hsTorusLeafPt_eq_iff {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    orbitMk (Multiplicative ℤ) (hsTorusLeafPt ζ hs) = orbitMk _ (hsTorusLeafPt ζ ht) ↔
      ∃ n : ℤ, t = Real.exp (n * ζ) * s := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
    rw [smul_hsTorusLeafPt] at hγ
    have := congrArg HSTorus.val hγ
    simp only [hsTorusLeafPt_val] at this
    exact ⟨γ.toAdd,
      (isoCurve_injective (by norm_num) SingularHSStructure.isoBasePt_mem this).symm⟩
  · rintro ⟨n, rfl⟩
    have := (orbitMk_smul (Multiplicative.ofAdd n) (hsTorusLeafPt ζ hs)).symm
    rw [smul_hsTorusLeafPt] at this
    exact this

/-- **Upstairs, `r ↦ [(f r, 1, f r)]` is a future causal curve** for `f` continuous, monotone and
never `0`. -/
theorem isFutureCausalCurve_hsTorusLeafPt {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f)
    (h0 : ∀ r, f r ≠ 0) :
    (hsTorusStructure ζ).IsFutureCausalCurve fun r => hsTorusLeafPt ζ (h0 r) := by
  refine ⟨?_, fun s => ⟨hsTorusChart ζ (hsTorusLeafPt ζ (h0 s)),
    hsTorusChart_mem ζ _, 1, one_pos, fun s₁ _ => ⟨by rw [hsTorusChart_source]; trivial,
      fun s₂ _ h12 => ?_⟩⟩⟩
  · exact Continuous.subtype_mk ((continuous_isoCurve (by norm_num)
      SingularHSStructure.isoBasePt_mem).comp hf) _
  · rw [hsTorusChart_apply, hsTorusChart_apply, hsTorusLeafPt_val, hsTorusLeafPt_val, dsMisnerLeaf,
      dsMisnerLeaf, dsLe_isoCurve_iff (by norm_num) SingularHSStructure.isoBasePt_mem]
    exact hm h12

theorem hsTorus_exp_ne_zero (ζ r : ℝ) : Real.exp (ζ * r) ≠ 0 := (Real.exp_pos _).ne'

theorem hsTorus_neg_exp_ne_zero (ζ r : ℝ) : -Real.exp (-(ζ * r)) ≠ 0 :=
  neg_ne_zero.2 (Real.exp_pos _).ne'

variable (ζ) in
/-- **The loop of `D_I`**: `r ↦ [(e^{ζr}, 1, e^{ζr})]`, the half `s > 0` of the leaf of `e₁`. -/
def hsTorusLoopI (r : ℝ) : Orbits (Multiplicative ℤ) (HSTorus ζ) :=
  orbitMk _ (hsTorusLeafPt ζ (hsTorus_exp_ne_zero ζ r))

variable (ζ) in
/-- **The loop of `D_J`**: `r ↦ [(−e^{−ζr}, 1, −e^{−ζr})]`, the half `s < 0` of the leaf of `e₁`. -/
def hsTorusLoopJ (r : ℝ) : Orbits (Multiplicative ℤ) (HSTorus ζ) :=
  orbitMk _ (hsTorusLeafPt ζ (hsTorus_neg_exp_ne_zero ζ r))

/-- **(4) The loop of `D_I` is a closed causal curve of the torus.** -/
theorem isClosedCausalCurve_hsTorusLoopI (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopI ζ) := by
  refine ⟨SingularHSStructure.IsFutureCausalCurve.quotient (isQuotientAction_hsTorus hζ)
    (isFutureCausalCurve_hsTorusLeafPt (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)) (fun a b h => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hζ.le))
      (hsTorus_exp_ne_zero ζ)), fun r => ?_, 0, 1 / 2, fun h => ?_⟩
  · refine (orbitMk_hsTorusLeafPt_eq_iff _ _).2 ⟨-1, ?_⟩
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  · obtain ⟨n, hn⟩ := (orbitMk_hsTorusLeafPt_eq_iff _ _).1 h
    rw [← Real.exp_add, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) - 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) - 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n - 1 = 0 := by exact_mod_cast h3
    omega

/-- **(4) The loop of `D_J` is a closed causal curve of the torus.** -/
theorem isClosedCausalCurve_hsTorusLoopJ (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopJ ζ) := by
  refine ⟨SingularHSStructure.IsFutureCausalCurve.quotient (isQuotientAction_hsTorus hζ)
    (isFutureCausalCurve_hsTorusLeafPt ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg).neg) (fun a b h => neg_le_neg (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left h hζ.le)))) (hsTorus_neg_exp_ne_zero ζ)),
      fun r => ?_, 0, 1 / 2, fun h => ?_⟩
  · refine (orbitMk_hsTorusLeafPt_eq_iff _ _).2 ⟨1, ?_⟩
    rw [mul_neg, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · obtain ⟨n, hn⟩ := (orbitMk_hsTorusLeafPt_eq_iff _ _).1 h
    rw [mul_neg, neg_inj, ← Real.exp_add, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) + 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) + 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n + 1 = 0 := by exact_mod_cast h3
    omega

theorem hsTorusLoopI_mem (r : ℝ) :
    hsTorusLoopI ζ r ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ :=
  ⟨_, hsTorusLeafPt_mem_WI (Real.exp_pos (ζ * r)), rfl⟩

theorem hsTorusLoopJ_mem (r : ℝ) :
    hsTorusLoopJ ζ r ∈ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ :=
  ⟨_, hsTorusLeafPt_mem_WJ (neg_lt_zero.2 (Real.exp_pos (-(ζ * r)))), rfl⟩

/-- **(3) Exactly two de Sitter regions**: `D_I = W_I/ℤ` and `D_J = W_J/ℤ`, distinct. -/
theorem hsTorusQuotient_dsRegions (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).dsRegions =
        {orbitMk (Multiplicative ℤ) '' hsTorusWI ζ, orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ} ∧
      orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ≠ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ := by
  set DI := orbitMk (Multiplicative ℤ) '' hsTorusWI ζ
  set DJ := orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ
  have hoI : IsOpen DI := hsTorus_isOpen_image isOpen_hsTorusWI
    (fun n _ h => smul_mem_hsTorusWI n h)
  have hoJ : IsOpen DJ := hsTorus_isOpen_image isOpen_hsTorusWJ
    (fun n _ h => smul_mem_hsTorusWJ n h)
  have hcI : IsPreconnected DI := isPreconnected_hsTorusWI.image _ continuous_quot_mk.continuousOn
  have hcJ : IsPreconnected DJ := isPreconnected_hsTorusWJ.image _ continuous_quot_mk.continuousOn
  have hd : Disjoint DI DJ := disjoint_hsTorusDI_DJ
  have hnI : DI.Nonempty := ⟨_, hsTorusLoopI_mem (ζ := ζ) 0⟩
  have hnJ : DJ.Nonempty := ⟨_, hsTorusLoopJ_mem (ζ := ζ) 0⟩
  have hcompI : ∀ x ∈ DI, connectedComponentIn (DI ∪ DJ) x = DI := fun x hx => by
    rw [connectedComponentIn_union_open_left hoI hoJ hd hx, hcI.connectedComponentIn hx]
  have hcompJ : ∀ x ∈ DJ, connectedComponentIn (DI ∪ DJ) x = DJ := fun x hx => by
    rw [union_comm, connectedComponentIn_union_open_left hoJ hoI hd.symm hx,
      hcJ.connectedComponentIn hx]
  refine ⟨?_, fun h => ?_⟩
  · ext U
    simp only [SingularHSStructure.dsRegions, hsTorusQuotient_dsPart_eq, mem_setOf_eq,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (hcompI x hx)
      · exact Or.inr (hcompJ x hx)
    · rintro (rfl | rfl)
      · obtain ⟨x, hx⟩ := hnI
        exact ⟨x, Or.inl hx, (hcompI x hx).symm⟩
      · obtain ⟨x, hx⟩ := hnJ
        exact ⟨x, Or.inr hx, (hcompJ x hx).symm⟩
  · obtain ⟨x, hx⟩ := hnI
    exact Set.disjoint_left.1 hd hx (h ▸ hx)

/-- **The torus has a CCC**, so it is not causal (`GX.SingularHSStructure.IsCausal`). -/
theorem hsTorusQuotient_hasCCC (hζ : 0 < ζ) : (hsTorusQuotient hζ).HasCCC :=
  ⟨_, isClosedCausalCurve_hsTorusLoopI hζ⟩

theorem hsTorusQuotient_not_isCausal (hζ : 0 < ζ) : ¬ (hsTorusQuotient hζ).IsCausal :=
  fun h => h.2 (hsTorusQuotient_hasCCC hζ)

/-! ### The `1`-isotropic leaf of `−e₁`, the second closed leaf of each region -/

/-- `−e₁ = [(0, −1, 0)]`. -/
abbrev hsTorusNegE1 : HS 2 := -SingularHSStructure.isoBasePt

theorem hsTorusNegE1_mem : hsTorusNegE1 ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ ((hsTorusNegE1 : HS 2) : 𝕄)
  rw [coe_neg_sphere, Causal.Flat.minkQ_neg]
  exact SingularHSStructure.isoBasePt_mem

/-- The leaf of `−e₁` in coordinates: `−e₁ + s n = (s, −1, −s)`. -/
theorem hsTorusNegE1_add_smul (s : ℝ) :
    ((hsTorusNegE1 : HS 2) : 𝕄) + s • isoDir 1 ((hsTorusNegE1 : HS 2) : 𝕄) = mink3 s (-1) (-s) := by
  have hn : ‖((hsTorusNegE1 : HS 2) : 𝕄).2‖ = 1 := by
    rw [coe_neg_sphere]
    simp [SingularHSStructure.isoBasePt, mink3, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [isoDir_eq, hn, inv_one, one_smul]
  apply mink3_ext <;> simp [SingularHSStructure.isoBasePt, nullDir, coe_neg_sphere]

/-- **The leaf of `−e₁`**: `s ↦ [(s, −1, −s)]`. -/
abbrev hsTorusLeaf' (s : ℝ) : HS 2 := isoCurve 1 hsTorusNegE1 s

theorem coe_hsTorusLeaf' (s : ℝ) :
    ((hsTorusLeaf' s : HS 2) : 𝕄) = ‖mink3 s (-1) (-s)‖⁻¹ • mink3 s (-1) (-s) := by
  have hv : mink3 s (-1) (-s) ≠ 0 := fun h => by
    have := congrArg (fun v : 𝕄 => v.2 0) h
    simp at this
  rw [hsTorusLeaf', isoCurve, hsTorusNegE1_add_smul, coe_rayNormalize _ hv]

theorem coe_dsMisnerLeaf (s : ℝ) :
    ((dsMisnerLeaf s : HS 2) : 𝕄) = ‖mink3 s 1 s‖⁻¹ • mink3 s 1 s := by
  have hv : mink3 s 1 s ≠ 0 := fun h => by
    have := congrArg (fun v : 𝕄 => v.2 0) h
    simp at this
  rw [dsMisnerLeaf, isoCurve, SingularHSStructure.isoBasePt_add_smul, coe_rayNormalize _ hv]

theorem dsHat_hsTorusLeaf' (s : ℝ) : dsHat (hsTorusLeaf' s) = mink3 s (-1) (-s) := by
  have hQ : Causal.Flat.minkQ ((hsTorusNegE1 : HS 2) : 𝕄) = 1 := by
    rw [coe_neg_sphere, Causal.Flat.minkQ_neg, minkQ_coords]
    simp [SingularHSStructure.isoBasePt]
  rw [hsTorusLeaf', dsHat_isoCurve (by norm_num) hsTorusNegE1_mem, hsTorusNegE1_add_smul, hQ,
    Real.sqrt_one, inv_one, one_smul]

theorem hsTorusLeaf'_mem_deSitter (s : ℝ) : hsTorusLeaf' s ∈ HS.piece 2 .deSitter :=
  isoCurve_mem_deSitter (by norm_num) hsTorusNegE1_mem s

/-- **`B_a` slides the leaf of `−e₁`**, `s ↦ e^{−a} s`. -/
theorem boost_one_smul_hsTorusLeaf' (a s : ℝ) :
    HS.boost (1 : Fin 2) a • hsTorusLeaf' s = hsTorusLeaf' (Real.exp (-a) * s) := by
  refine (dsHat_eq_iff ((HS.smul_mem_piece_iff _).2 (hsTorusLeaf'_mem_deSitter s))
    (hsTorusLeaf'_mem_deSitter _)).1 ?_
  rw [dsHat_smul _ (hsTorusLeaf'_mem_deSitter s), dsHat_hsTorusLeaf', dsHat_hsTorusLeaf',
    boost_one_mink3, ← Real.cosh_sub_sinh]
  congr 1 <;> ring

/-- **`X([(s, −1, −s)]) = −c s`**, `c > 0`. -/
theorem hsTorusX_hsTorusLeaf' (s : ℝ) : ∃ c : ℝ, 0 < c ∧ hsTorusX (hsTorusLeaf' s) = -(c * s) := by
  have hv : mink3 s (-1) (-s) ≠ 0 := fun h => by
    have := congrArg (fun v : 𝕄 => v.2 0) h
    simp at this
  have hco := coe_hsTorusLeaf' s
  set c := ‖mink3 s (-1) (-s)‖⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (norm_pos_iff.2 hv)
  have hxy := (HS.closedDS_coord (mem_closedDS_of_mem_deSitter (hsTorusLeaf'_mem_deSitter s))).1
  rw [hco] at hxy
  simp only [Prod.smul_snd, PiLp.smul_apply, mink3_snd_zero, mink3_snd_one, smul_eq_mul] at hxy
  have hsq : √(1 - (c * s) ^ 2) = c := by
    rw [show 1 - (c * s) ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc.le]
  refine ⟨2 * c ^ 2, by positivity, ?_⟩
  simp only [hsTorusX, nullDir, hco, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, mink3_fst,
    mink3_snd_zero, mink3_snd_one, smul_eq_mul, hsq]
  ring

theorem hsTorusLeaf'_mem_hsTorusOmega {s : ℝ} (hs : s ≠ 0) : hsTorusLeaf' s ∈ hsTorusOmega := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_hsTorusLeaf' s
  exact mem_hsTorusOmega_of_mem_deSitter (hsTorusLeaf'_mem_deSitter s)
    (by rw [hX]; exact neg_ne_zero.2 (mul_ne_zero hc.ne' hs))

variable (ζ) in
/-- The point `[(s, −1, −s)]` of `Ω`, `s ≠ 0`. -/
def hsTorusLeafPt' {s : ℝ} (hs : s ≠ 0) : HSTorus ζ :=
  HSTorus.mk ζ (hsTorusLeaf' s) (hsTorusLeaf'_mem_hsTorusOmega hs)

@[simp] theorem hsTorusLeafPt'_val {s : ℝ} (hs : s ≠ 0) :
    (hsTorusLeafPt' ζ hs).val = hsTorusLeaf' s := rfl

theorem hsTorusLeafPt'_mem_WI {s : ℝ} (hs : s < 0) : hsTorusLeafPt' ζ hs.ne ∈ hsTorusWI ζ := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_hsTorusLeaf' s
  refine ⟨hsTorusLeaf'_mem_deSitter s, ?_⟩
  rw [hsTorusLeafPt'_val, hX]
  nlinarith

theorem hsTorusLeafPt'_mem_WJ {s : ℝ} (hs : 0 < s) : hsTorusLeafPt' ζ hs.ne' ∈ hsTorusWJ ζ := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_hsTorusLeaf' s
  refine ⟨hsTorusLeaf'_mem_deSitter s, ?_⟩
  rw [hsTorusLeafPt'_val, hX]
  nlinarith

theorem smul_hsTorusLeafPt' (n : Multiplicative ℤ) {s : ℝ} (hs : s ≠ 0) :
    n • hsTorusLeafPt' ζ hs =
      hsTorusLeafPt' ζ (mul_ne_zero (Real.exp_pos (-(n.toAdd * ζ))).ne' hs) :=
  HSTorus.ext (by
    rw [HSTorus.val_smul, hsTorusLeafPt'_val, hsTorusLeafPt'_val, boost_one_smul_hsTorusLeaf'])

theorem orbitMk_hsTorusLeafPt'_eq_iff {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    orbitMk (Multiplicative ℤ) (hsTorusLeafPt' ζ hs) = orbitMk _ (hsTorusLeafPt' ζ ht) ↔
      ∃ n : ℤ, t = Real.exp (n * ζ) * s := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
    rw [smul_hsTorusLeafPt'] at hγ
    have := congrArg HSTorus.val hγ
    simp only [hsTorusLeafPt'_val] at this
    refine ⟨-γ.toAdd, ?_⟩
    rw [(isoCurve_injective (by norm_num) hsTorusNegE1_mem this).symm]
    push_cast; ring_nf
  · rintro ⟨n, rfl⟩
    have := (orbitMk_smul (Multiplicative.ofAdd (-n)) (hsTorusLeafPt' ζ hs)).symm
    rw [smul_hsTorusLeafPt'] at this
    convert this using 4
    simp

theorem isFutureCausalCurve_hsTorusLeafPt' {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f)
    (h0 : ∀ r, f r ≠ 0) :
    (hsTorusStructure ζ).IsFutureCausalCurve fun r => hsTorusLeafPt' ζ (h0 r) := by
  refine ⟨?_, fun s => ⟨hsTorusChart ζ (hsTorusLeafPt' ζ (h0 s)),
    hsTorusChart_mem ζ _, 1, one_pos, fun s₁ _ => ⟨by rw [hsTorusChart_source]; trivial,
      fun s₂ _ h12 => ?_⟩⟩⟩
  · exact Continuous.subtype_mk ((continuous_isoCurve (by norm_num) hsTorusNegE1_mem).comp hf) _
  · rw [hsTorusChart_apply, hsTorusChart_apply, hsTorusLeafPt'_val, hsTorusLeafPt'_val,
      hsTorusLeaf', hsTorusLeaf', dsLe_isoCurve_iff (by norm_num) hsTorusNegE1_mem]
    exact hm h12

variable (ζ) in
/-- **The second loop of `D_I`**: `r ↦ [(−e^{−ζr}, −1, e^{−ζr})]`, the half `s < 0` of the leaf
of `−e₁`. -/
def hsTorusLoopI' (r : ℝ) : Orbits (Multiplicative ℤ) (HSTorus ζ) :=
  orbitMk _ (hsTorusLeafPt' ζ (hsTorus_neg_exp_ne_zero ζ r))

variable (ζ) in
/-- **The second loop of `D_J`**: `r ↦ [(e^{ζr}, −1, −e^{ζr})]`, the half `s > 0` of the leaf
of `−e₁`. -/
def hsTorusLoopJ' (r : ℝ) : Orbits (Multiplicative ℤ) (HSTorus ζ) :=
  orbitMk _ (hsTorusLeafPt' ζ (hsTorus_exp_ne_zero ζ r))

theorem isClosedCausalCurve_hsTorusLoopI' (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopI' ζ) := by
  refine ⟨SingularHSStructure.IsFutureCausalCurve.quotient (isQuotientAction_hsTorus hζ)
    (isFutureCausalCurve_hsTorusLeafPt' ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg).neg) (fun a b h => neg_le_neg (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left h hζ.le)))) (hsTorus_neg_exp_ne_zero ζ)),
      fun r => ?_, 0, 1 / 2, fun h => ?_⟩
  · refine (orbitMk_hsTorusLeafPt'_eq_iff _ _).2 ⟨1, ?_⟩
    rw [mul_neg, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · obtain ⟨n, hn⟩ := (orbitMk_hsTorusLeafPt'_eq_iff _ _).1 h
    rw [mul_neg, neg_inj, ← Real.exp_add, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) + 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) + 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n + 1 = 0 := by exact_mod_cast h3
    omega

theorem isClosedCausalCurve_hsTorusLoopJ' (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopJ' ζ) := by
  refine ⟨SingularHSStructure.IsFutureCausalCurve.quotient (isQuotientAction_hsTorus hζ)
    (isFutureCausalCurve_hsTorusLeafPt' (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)) (fun a b h => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hζ.le))
      (hsTorus_exp_ne_zero ζ)), fun r => ?_, 0, 1 / 2, fun h => ?_⟩
  · refine (orbitMk_hsTorusLeafPt'_eq_iff _ _).2 ⟨-1, ?_⟩
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  · obtain ⟨n, hn⟩ := (orbitMk_hsTorusLeafPt'_eq_iff _ _).1 h
    rw [← Real.exp_add, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) - 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) - 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n - 1 = 0 := by exact_mod_cast h3
    omega

theorem hsTorusLoopI'_mem (r : ℝ) :
    hsTorusLoopI' ζ r ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ :=
  ⟨_, hsTorusLeafPt'_mem_WI (neg_lt_zero.2 (Real.exp_pos (-(ζ * r)))), rfl⟩

theorem hsTorusLoopJ'_mem (r : ℝ) :
    hsTorusLoopJ' ζ r ∈ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ :=
  ⟨_, hsTorusLeafPt'_mem_WJ (Real.exp_pos (ζ * r)), rfl⟩

/-- The leaf of `e₁` has `x₁ > 0`, the leaf of `−e₁` has `x₁ < 0`. -/
theorem dsMisnerLeaf_snd_zero_pos (s : ℝ) : 0 < ((dsMisnerLeaf s : HS 2) : 𝕄).2 0 := by
  have hv : mink3 s 1 s ≠ 0 := fun h => by
    have := congrArg (fun v : 𝕄 => v.2 0) h
    simp at this
  rw [coe_dsMisnerLeaf]
  simp only [Prod.smul_snd, PiLp.smul_apply, mink3_snd_zero, smul_eq_mul, mul_one]
  exact inv_pos.2 (norm_pos_iff.2 hv)

theorem hsTorusLeaf'_snd_zero_neg (s : ℝ) : ((hsTorusLeaf' s : HS 2) : 𝕄).2 0 < 0 := by
  have hv : mink3 s (-1) (-s) ≠ 0 := fun h => by
    have := congrArg (fun v : 𝕄 => v.2 0) h
    simp at this
  rw [coe_hsTorusLeaf']
  simp only [Prod.smul_snd, PiLp.smul_apply, mink3_snd_zero, smul_eq_mul, mul_neg, mul_one,
    neg_lt_zero]
  exact inv_pos.2 (norm_pos_iff.2 hv)

/-- **The two closed leaves of each region are distinct**: the orbit of a point of the leaf of
`e₁` never meets the leaf of `−e₁` (the boost keeps `x₁`'s sign). -/
theorem orbitMk_hsTorusLeafPt_ne' {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    orbitMk (Multiplicative ℤ) (hsTorusLeafPt ζ hs) ≠ orbitMk _ (hsTorusLeafPt' ζ ht) := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
  rw [smul_hsTorusLeafPt] at hγ
  have := congrArg (fun σ : HSTorus ζ => ((σ.val : HS 2) : 𝕄).2 0) hγ
  simp only [hsTorusLeafPt_val, hsTorusLeafPt'_val] at this
  exact absurd (dsMisnerLeaf_snd_zero_pos _) (by rw [this]; exact (hsTorusLeaf'_snd_zero_neg t).not_gt)

theorem disjoint_range_hsTorusLoopI : Disjoint (range (hsTorusLoopI ζ)) (range (hsTorusLoopI' ζ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r, rfl⟩ ⟨r', hr'⟩
  exact orbitMk_hsTorusLeafPt_ne' _ _ hr'.symm

theorem disjoint_range_hsTorusLoopJ : Disjoint (range (hsTorusLoopJ ζ)) (range (hsTorusLoopJ' ζ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r, rfl⟩ ⟨r', hr'⟩
  exact orbitMk_hsTorusLeafPt_ne' _ _ hr'.symm

/-! ## 5. Assembly and the instance `ζ = 1` -/

/-- **The regular HS-torus of `bbsrem:pospos`** (l.2162–2164, N53 § 5), for every `ζ > 0`:
`Ω/⟨B_ζ⟩` is a compact Hausdorff regular singular HS-structure (an HS-surface,
`GX.isHSSurface_hsTorusQuotient`) with exactly one hyperbolic region of each sign (the images of
`ℍ²±`), exactly two de Sitter regions (`D_I = W_I/ℤ`, `D_J = W_J/ℤ`), each carrying two disjoint
closed causal curves (the halves of the `1`-isotropic leaves of `e₁` and `−e₁`); it is not causal. -/
theorem hsTorusQuotient_spec (hζ : 0 < ζ) :
    CompactSpace (Orbits (Multiplicative ℤ) (HSTorus ζ)) ∧
      T2Space (Orbits (Multiplicative ℤ) (HSTorus ζ)) ∧ (hsTorusQuotient hζ).sing = ∅ ∧
      (∀ b : Bool, (hsTorusQuotient hζ).hypRegions b = {(hsTorusQuotient hζ).hypPart b} ∧
        (hsTorusQuotient hζ).hypPart b =
          orbitMk (Multiplicative ℤ) '' {σ : HSTorus ζ | σ.val ∈ HS.piece 2 (hypPiece b)} ∧
        ((hsTorusQuotient hζ).hypPart b).Nonempty) ∧
      ((hsTorusQuotient hζ).dsRegions =
          {orbitMk (Multiplicative ℤ) '' hsTorusWI ζ, orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ} ∧
        orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ≠ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ) ∧
      ((hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopI ζ) ∧
        (hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopI' ζ) ∧
        range (hsTorusLoopI ζ) ⊆ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ∧
        range (hsTorusLoopI' ζ) ⊆ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ∧
        Disjoint (range (hsTorusLoopI ζ)) (range (hsTorusLoopI' ζ))) ∧
      ((hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopJ ζ) ∧
        (hsTorusQuotient hζ).IsClosedCausalCurve (hsTorusLoopJ' ζ) ∧
        range (hsTorusLoopJ ζ) ⊆ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ ∧
        range (hsTorusLoopJ' ζ) ⊆ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ ∧
        Disjoint (range (hsTorusLoopJ ζ)) (range (hsTorusLoopJ' ζ))) ∧
      (hsTorusQuotient hζ).HasCCC ∧ ¬ (hsTorusQuotient hζ).IsCausal :=
  ⟨compactSpace_hsTorusOrbits hζ, t2Space_hsTorusOrbits hζ, hsTorusQuotient_sing hζ,
    fun b => ⟨(hsTorusQuotient_hypRegions hζ b).1, hsTorusQuotient_hypPart hζ b,
      (hsTorusQuotient_hypRegions hζ b).2⟩, hsTorusQuotient_dsRegions hζ,
    ⟨isClosedCausalCurve_hsTorusLoopI hζ, isClosedCausalCurve_hsTorusLoopI' hζ,
      range_subset_iff.2 hsTorusLoopI_mem, range_subset_iff.2 hsTorusLoopI'_mem,
      disjoint_range_hsTorusLoopI⟩,
    ⟨isClosedCausalCurve_hsTorusLoopJ hζ, isClosedCausalCurve_hsTorusLoopJ' hζ,
      range_subset_iff.2 hsTorusLoopJ_mem, range_subset_iff.2 hsTorusLoopJ'_mem,
      disjoint_range_hsTorusLoopJ⟩,
    hsTorusQuotient_hasCCC hζ, hsTorusQuotient_not_isCausal hζ⟩

theorem pole_mem_hsTorusOmega : HS.pole 2 ∈ hsTorusOmega :=
  mem_hsTorusOmega_of_minkQ_neg HS.pole_mem_hypPlus.2

theorem neg_pole_mem_hsTorusOmega : -HS.pole 2 ∈ hsTorusOmega :=
  mem_hsTorusOmega_of_minkQ_neg
    (minkQ_lt_zero_of_mem_hypPiece (b := false) (HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus))

/-- **The instance `ζ = 1`**: an explicit point of each of the four regions — the pole
`[(1, 0, 0)]` in `ℍ²₊(T)`, its antipode in `ℍ²₋(T)`, `[(1, 1, 1)]` in `D_I`, `[(−1, 1, −1)]` in
`D_J` — and in each de Sitter region the closed causal curve through that point. -/
theorem hsTorusQuotient_one_instance :
    orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (HS.pole 2) pole_mem_hsTorusOmega) ∈
        (hsTorusQuotient one_pos).hypPart true ∧
      orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (-HS.pole 2) neg_pole_mem_hsTorusOmega) ∈
        (hsTorusQuotient one_pos).hypPart false ∧
      orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero) ∈
        orbitMk (Multiplicative ℤ) '' hsTorusWI 1 ∧
      orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 (neg_ne_zero.2 one_ne_zero)) ∈
        orbitMk (Multiplicative ℤ) '' hsTorusWJ 1 ∧
      (hsTorusQuotient one_pos).IsClosedCausalCurve (hsTorusLoopI 1) ∧
      hsTorusLoopI 1 0 = orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero) ∧
      (hsTorusQuotient one_pos).IsClosedCausalCurve (hsTorusLoopJ 1) ∧
      hsTorusLoopJ 1 0 = orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 (neg_ne_zero.2 one_ne_zero)) ∧
      (hsTorusQuotient one_pos).HasCCC := by
  refine ⟨?_, ?_, ⟨_, hsTorusLeafPt_mem_WI one_pos, rfl⟩,
    ⟨_, hsTorusLeafPt_mem_WJ (neg_lt_zero.2 one_pos), rfl⟩, isClosedCausalCurve_hsTorusLoopI one_pos,
    ?_, isClosedCausalCurve_hsTorusLoopJ one_pos, ?_, hsTorusQuotient_hasCCC one_pos⟩
  · rw [hsTorusQuotient_hypPart]
    exact ⟨_, HS.pole_mem_hypPlus, rfl⟩
  · rw [hsTorusQuotient_hypPart]
    exact ⟨_, HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus, rfl⟩
  · simp only [hsTorusLoopI, mul_zero, Real.exp_zero]
  · simp only [hsTorusLoopJ, mul_zero, neg_zero, Real.exp_zero]

end TorusModel

end GX
