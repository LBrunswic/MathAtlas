import GX.Lorentz.DSTriangleDouble
import GX.Lorentz.DSTriangleCircles
import GX.Lorentz.HypConeHSApex
import GX.BBS.SuspIndependence
import GX.BBS.HSFutPast
import GX.BBS.BiSuspQuotient
import GX.BBS.HSThierryCases
import GX.BBS.PositiveEvery

/-!
# BBS § 7, the vertices of the de Sitter double are apices: at each vertex of the double of a de Sitter triangle with time-like sides, a polar chart is an HS-isomorphism onto a neighbourhood of `p̄` in the suspension of the vertex link, so the double is a singular HS-surface; for the kite, a black hole, a white hole and a tachyon

Target `T-bbs-wbh-apex` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N52 § 1, step (c2) of five; DEC-213, DEC-214, DEC-232, DEC-250 (b)).
**No label is marked here.** Research toward the second sentence of
`bbsrem:easy_construct_singular_hyperbolic` (`colI_v1.tex` l.2233–2253) and
`bbsdef:singular_hs_surface_oriented_surface` (l.948–953, read as the strict
`GX.IsSingularHSSurface`); case (4) of `bbsthm:thierry` is T-bbs-wbh-realised. **0 `sorry`**,
standard axioms only.

> A singular HS-surface $\Sigma$ is an oriented surface containing a discrete subset $\mathcal{S}$
> such that $\Sigma \setminus \mathcal{S}$ is a regular HS-surface, and such that every $p$ in
> $\mathcal{S}$ admits a neighborhood HS-isomorphic to an open subset of the suspension
> $\mathfrak{e}(L)$ of a $(\Gamma_p, \ell(p))$-circle $L$. (`colI_v1.tex` l.949–952)
>
> The resulting spacetime is as required an interaction between a BTZ black hole corresponding to
> $\bar{p}$ with a white hole corresponding to $\bar{q}'$ - it contains also a tachyon of positive
> mass corresponding to $\bar{q}$. (l.2250–2251)

## Main declarations

* **(1) Developing data along a lifted pair.** `GX.DSApex.exists_devData`: developing data with a
  prescribed covering, developing map and holonomy (the tent-averaged lift of
  `GX.GammaLinkCircle.nonempty_devData`).
* **(2) The unfolded side functional.** `GX.DSApex.Fw t i w = ⟨n_{i+2}, rfold_{i+1} w⟩` and
  `GX.DSApex.Fv` on the directions at `v_i`: its zeros are exactly the two ends `[v_{i+1}]`,
  `g_i [v_{i+1}]` of the doubled wedge (`GX.DSApex.eq_of_Fv_eq_zero`, `…Fv_vtxDir`,
  `…Fv_gP_vtxDir`), it is `> 0` at `[v_{i+2}]` and `< 0` somewhere. `GX.DSApex.period_spec`: a
  period of the lifted developing map of `GX.DSTriangle.exists_vertexCircle_sameCone` /
  `…_oppCone` (with its ends) is injective, `Fv > 0` inside, and reaches every direction with
  `Fv ≥ 0`: it sweeps exactly the closed doubled wedge (the set equality left open by
  `GX.Lorentz.DSTriangleCircles` SCOPE (a)).
* **(3) The hypotheses.** `GX.DSApex.VertexPeriod t i Δ s₀`: holonomy `g_i`, `Δ.d s₀ = [v_{i+1}]`,
  injective on the period, inside and onto the doubled wedge;
  `GX.DSApex.exists_vertexPeriod` (from a lifted pair, reversing `Δ` when the holonomy is
  `g_i⁻¹`), `GX.DSTriangle.exists_vertexPeriod_at` (every vertex of every triangle).
  `GX.DSApex.GoodRadius` (the arcs of length `≤ ε` stay off the side `i`) and `GX.DSApex.GoodNbhd`
  (the angle from `v_i` is `< ε` uniformly over the lifts), with existence lemmas.
* **(4) The inverse polar map.** `GX.DSApex.polarInv`, `(s, τ) ↦` the point of the double read by
  the inverse side chart `i + 1` (`GX.DSTriangle.chartMap`) at `[cos τ v_i + sin τ Δ.vlift s]`, `s`
  reduced into `[s₀, s₀ + 1)`, continuous through the seam (`…chartMap_seam`: the side `i + 2` on
  the upper copy and its mirror on the lower copy are one point);
  `GX.DSApex.apexInv : 𝔢(L) → DSDouble`, continuous, injective on `{ht ≤ ε}`
  (`…injOn_apexInv`, through `GX.DSApex.devRay_chartMap`), onto the open neighbourhood
  `GX.DSApex.nbhdN` of the vertex (`…exists_preimage`); `GX.DSApex.apexPH`, an open partial
  homeomorphism by `GX.isOpenMap_restrict_of_isCompact`.
* **(5) The polar chart.** `GX.DSApex.apexChart = apexPH.symm`: **`…isIso_apexChart`**, an
  HS-isomorphism from a neighbourhood of the vertex onto the tube `{ht < ε}` about `p̄`, reading as
  the side chart `i + 1` off the seam and as the side chart `i + 2` at it, up to one element of
  `Γ_{v_i}`; `…apexChart_polar` (the polar coordinates: direction of `devRay (i + 1) y` from `v_i`
  read in `L`, arc angle); **`GX.DSApex.VertexPeriod.isApexLink`**.
* **(6) Every vertex, every triangle.** `GX.DSTriangle.exists_isApexLink_sameCone` (BTZ-like,
  `.btzFuture` / `.btzPast`, positive in both readings), `…exists_isApexLink_oppCone` (the tachyon,
  `.spacelike false 2`, library-negative, `IsPositiveGlue`), `…exists_isApexLink`;
  **`GX.DSTriangle.isSingularHSSurface_double`**: the double is a `GX.IsSingularHSSurface` with
  `HasApexLinks`, positive of record in both readings (`IsPositiveGlue`, `IsPositiveGlueEvery`),
  finite singular set.
* **(7) The kite.** `GX.dsKiteDouble_isApexLink_p` (`.btzFuture`, the black hole),
  `GX.dsKiteDouble_isApexLink_q'` (`.btzPast`, the white hole), `GX.dsKiteDouble_isApexLink_q`
  (the tachyon); **`GX.dsKiteDouble_isSingularHSSurface`**: a singular HS-surface `≃ₜ 𝕊²`, three
  singular points, `IsFutureBTZLikeAt` over `p`, `IsPastBTZLikeAt` over `q′`, `IsPositiveGlue`, and
  **not** `IsPositive` (the tachyon is library-negative, and positivity is the same through every
  link, `GX.SingularHSStructure.IsApexLink.isPositive`). Instance of the new hypotheses:
  `GX.dsKite_vertexPeriod`.

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « an oriented surface » (l.949) | ⚠ the strict reading `GX.IsTopologicalSurface` (OQ-104), from the charts `devK` and the polar charts |
| « a discrete subset `𝒮` » (l.949) | ✓ the three vertices (finite) |
| « `Σ ∖ 𝒮` is a regular HS-surface » (l.950) | ✓ `GX.DSTriangle.dsDoubleStructure` (T-bbs-wbh-double) |
| « a neighborhood HS-isomorphic to an open subset of `𝔢(L)` » (l.951–952) | ✓ `isIso_apexChart`, onto the tube `{ht < ε}`, the vertex to `p̄` (`IsApexLink`) |
| « a `(Γ_p, ℓ(p))`-circle `L` » (l.952) | ✓ the vertex circles of T-bbs-wbh-circles, with their period ends |
| the polar map of the target, « on the upper sheet the suspension chart reads fold, on the lower `σ (i+1) ∘ fold`, as devK » | ✓ `apexChart_polar` (`devRay (i + 1)`), `isIso_apexChart` (the side charts) |
| « IsApexLink … for some developing data » | ✓ developing data built from the lifted pair (`exists_devData`, reversed if needed) |
| « then IsSingularHSSurface, the singular set finite » | ✓ `isSingularHSSurface_double`, every triangle |
| « a BTZ black hole corresponding to `p̄` » (l.2250) | ✓ `IsFutureBTZLikeAt (vertex 0)` |
| « a white hole corresponding to `q̄′` » (l.2251) | ✓ `IsPastBTZLikeAt (vertex 2)` |
| « a tachyon of positive mass corresponding to `q̄` » (l.2251) | ✓ positive of record (`IsPositiveGlue`, DEC-250 (b)); ⚠ not `IsPositive` (library convention), as T-bbs-wbh-circles found |

## SCOPE (disclosed)

* **(a) The radial coordinate** of the polar chart is the arc angle measured against the
  equivariant lift `Δ.vlift` of the developing data (`arcPt`), not an intrinsic distance: the
  suspension `𝔢(L)` reads its height through that lift (`GX.BBS.VertexGermSuspension` SCOPE (a)).
  The chart is an HS-isomorphism for the suspension structure of this `Δ`; for every other
  developing data it transports by `GX.SingularHSStructure.isApexLink_iff_forall_devData`.
* **(b) Not formalized:** the quadrilateral of the paper and its two side pairings (the double is
  its reading, N52 § 1 [r], `GX.Lorentz.DSTriangleDouble` SCOPE (b)); « exactly one » BTZ-like link
  of each orientation (N52 § 1, OQ-176: whether `p̄` has no `.btzPast` link is a degree-`0`
  question); causality and case (4) of `bbsthm:thierry` (T-bbs-wbh-realised).
* **(c) « Oriented »** is not a field of `GX.IsSingularHSSurface` (OQ-104).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.DSTriangleDouble`,
`GX.Lorentz.DSTriangleCircles`, `GX.Lorentz.HypConeHSApex` (`isIso_of_exists_chart`,
`isTopologicalSurface_of_forall_chart`), `GX.BBS.SuspIndependence`, `GX.BBS.HSFutPast`
(`DevData.rev`), `GX.BBS.BiSuspQuotient` (`eventually_arcAngle_lt`), `GX.BBS.HSThierryCases`,
`GX.BBS.PositiveEvery` (DEC-33).
-/

noncomputable section

open Set Filter Topology Function Real

namespace GX

local notation "𝕄" => Causal.Minkowski 2

local notation "𝐁" => Causal.Flat.minkB

/-! ## 1. Developing data with a prescribed developing map -/

namespace DSApex

variable {L : Type*} [TopologicalSpace L]

/-- **Developing data with a prescribed covering, developing map and holonomy**: the equivariant
lift is the tent average of `GX.GammaLinkCircle.nonempty_devData`. -/
theorem exists_devData (C : GammaLinkCircle L) {E : ℝ → L} (hE : IsPeriodicCover E)
    {d : ℝ → Link C.pt} (hd : C.IsDevAlong E d) {ρ : GammaP C.pt}
    (hρ : ∀ s, d (s + 1) = ρ • d s) :
    ∃ Δ : C.DevData, Δ.E = E ∧ Δ.d = d ∧ Δ.hol = ρ := by
  letI := C.atlas
  have hdc : Continuous d := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    obtain ⟨A, hA⟩ := hd s
    have hch : ContinuousAt (fun s' => chartAt (Link C.pt) (E s) (E s')) s :=
      ((chartAt (Link C.pt) (E s)).continuousAt (mem_chart_source _ (E s))).comp
        (f := E) hE.isCoveringMap.continuous.continuousAt
    exact ((continuous_const_smul A).continuousAt.comp
      (f := fun s' => chartAt (Link C.pt) (E s) (E s')) hch).congr (hA.mono fun _ h => h.symm)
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
  have hne : ∀ s, tpMk C.pt (tentAvg R w₀ s) ≠ 0 := by
    intro s
    obtain ⟨κ, hκ, h⟩ := hdir s
    rw [h]
    exact smul_ne_zero hκ.ne' (raySphere_ne_zero _)
  refine ⟨{
    E := E
    periodic := hE
    d := d
    dev := hd
    hol := ρ
    d_add_one := hρ
    vlift := tentAvg R w₀
    continuous_vlift := continuous_tentAvg R hw₀c
    tpMk_vlift_ne := hne
    dirOf_vlift := ?_
    vlift_add_one := fun s => tentAvg_add_one R w₀ s }, rfl, rfl, rfl⟩
  intro s
  obtain ⟨κ, hκ, h⟩ := hdir s
  apply Subtype.ext
  rw [coe_dirOf _ (hne s), h, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs, abs_of_pos hκ,
    smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]

end DSApex

/-! ## 2. The vertex geometry: the unfolded side functional -/

namespace DSApex

open DSCircles

variable (t : DSTriangle) (i : Fin 3)

theorem minkB_n_vRay_of_ne {j : Fin 3} (h : j ≠ i) : 𝐁 (t.n j) (t.vRay i : 𝕄) = 0 := by
  rw [DSTriangle.coe_vRay, Causal.Flat.minkB_smul_right, t.n_v i j h, mul_zero]

theorem minkB_n_vRay_self : 0 < 𝐁 (t.n i) (t.vRay i : 𝕄) := by
  rw [DSTriangle.coe_vRay, Causal.Flat.minkB_smul_right]
  exact mul_pos (inv_pos.2 (t.vtx_norm_v_pos i)) (t.v_inside i)

theorem σ_vRay_of_ne {j : Fin 3} (h : j ≠ i) : t.σ j (t.vRay i : 𝕄) = t.vRay i := by
  rw [DSTriangle.coe_vRay, map_smul, t.σ_v h]

theorem rfold_smul (k : Fin 3) {c : ℝ} (hc : 0 < c) (w : 𝕄) :
    t.rfold k (c • w) = c • t.rfold k w := by
  unfold DSTriangle.rfold
  rw [Causal.Flat.minkB_smul_right]
  by_cases h : 0 ≤ 𝐁 (t.n k) w
  · rw [if_pos (mul_nonneg hc.le h), if_pos h]
  · rw [if_neg (fun h' => h (nonneg_of_mul_nonneg_right (by linarith) hc)), if_neg h, map_smul]

theorem rfold_add_smul_vRay (c : ℝ) (w : 𝕄) :
    t.rfold (i + 1) (w + c • (t.vRay i : 𝕄)) = t.rfold (i + 1) w + c • (t.vRay i : 𝕄) := by
  have h0 := minkB_n_vRay_of_ne t i (fin_ne_add_one i).symm
  have hσ := σ_vRay_of_ne t i (fin_ne_add_one i).symm
  unfold DSTriangle.rfold
  rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, h0, mul_zero, add_zero]
  split_ifs
  · rfl
  · rw [map_add, map_smul, hσ]

theorem rfold_arcVec {τ : ℝ} (hs : 0 ≤ Real.sin τ) (w : 𝕄) :
    t.rfold (i + 1) (arcVec (t.vRay i) w τ) = arcVec (t.vRay i) (t.rfold (i + 1) w) τ := by
  have h0 := minkB_n_vRay_of_ne t i (fin_ne_add_one i).symm
  have hσ := σ_vRay_of_ne t i (fin_ne_add_one i).symm
  have hB : 𝐁 (t.n (i + 1)) (arcVec (t.vRay i) w τ) = Real.sin τ * 𝐁 (t.n (i + 1)) w := by
    rw [arcVec, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, h0]; ring
  unfold DSTriangle.rfold
  rw [hB]
  by_cases hw : 0 ≤ 𝐁 (t.n (i + 1)) w
  · rw [if_pos (mul_nonneg hs hw), if_pos hw]
  · rw [if_neg hw]
    rcases hs.lt_or_eq with hs | hs
    · rw [if_neg (fun h => hw (nonneg_of_mul_nonneg_right (by linarith) hs)), arcVec, arcVec,
        map_add, map_smul, map_smul, hσ]
    · rw [← hs, zero_mul, if_pos le_rfl, arcVec, arcVec, ← hs, zero_smul, zero_smul]

/-- **The unfolded side functional** `w ↦ ⟨n_{i+2}, rfold_{i+1} w⟩`: `≥ 0` exactly on the doubled
wedge at `v_i` (the wedge `W` and its mirror `σ_{i+1} W`). -/
def Fw (w : 𝕄) : ℝ := 𝐁 (t.n (i + 2)) (t.rfold (i + 1) w)

/-- The unfolded side functional on the directions at `v_i`. -/
def Fv (u : Link (t.vRay i)) : ℝ := Fw t i (dsProj (t.vRay i) u)

theorem continuous_Fw : Continuous (Fw t i) :=
  (DSTriangle.continuous_minkB_fix _).comp (t.continuous_rfold _)

theorem continuous_Fv : Continuous (Fv t i) :=
  (continuous_Fw t i).comp (continuous_dsProj (t.vRay i))

theorem Fw_smul {c : ℝ} (hc : 0 < c) (w : 𝕄) : Fw t i (c • w) = c * Fw t i w := by
  rw [Fw, Fw, rfold_smul t _ hc, Causal.Flat.minkB_smul_right]

theorem Fw_add_smul_vRay (c : ℝ) (w : 𝕄) : Fw t i (w + c • (t.vRay i : 𝕄)) = Fw t i w := by
  rw [Fw, Fw, rfold_add_smul_vRay, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
    minkB_n_vRay_of_ne t i (fin_ne_add_two i).symm, mul_zero, add_zero]

/-- The projection of a direction `[w]` to `v_i^⊥` is `a w + b v_i`, `a > 0`. -/
theorem dsProj_dirOf_eq {w : 𝕄} (hw : tpMk (t.vRay i) w ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ dsProj (t.vRay i) (dirOf (t.vRay i) w) = a • w + b • (t.vRay i : 𝕄) := by
  have hq : 0 < Causal.Flat.minkQ (t.vRay i : 𝕄) := t.vRay_mem_deSitter i
  refine ⟨‖tpMk (t.vRay i) w‖⁻¹ * Causal.Flat.minkQ (t.vRay i : 𝕄),
    -(‖tpMk (t.vRay i) w‖⁻¹ * 𝐁 (t.vRay i : 𝕄) w), mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) hq, ?_⟩
  rw [dsProj_dirOf _ hw, perpLin_apply, smul_sub, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]

theorem Fv_dirOf {w : 𝕄} (hw : tpMk (t.vRay i) w ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ Fv t i (dirOf (t.vRay i) w) = a * Fw t i w ∧
      ∀ j, j ≠ i → 𝐁 (t.n j) (dsProj (t.vRay i) (dirOf (t.vRay i) w)) = a * 𝐁 (t.n j) w := by
  obtain ⟨a, b, ha, he⟩ := dsProj_dirOf_eq t i hw
  refine ⟨a, ha, ?_, fun j hj => ?_⟩
  · rw [Fv, he, Fw_add_smul_vRay, Fw_smul t i ha]
  · rw [he, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, minkB_n_vRay_of_ne t i hj, mul_zero, add_zero]

theorem Fv_vtxDir : Fv t i (t.vtxDir i) = 0 := by
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_one i)
  have hpos := t.minkB_n_dsProj_vtxDir i
  rw [Fv, Fw]
  change 𝐁 (t.n (i + 2)) (t.rfold (i + 1) (dsProj (t.vRay i) (t.vtxDir i))) = 0
  rw [t.rfold_of_nonneg hpos.le]
  change 𝐁 (t.n (i + 2)) (dsProj (t.vRay i) (dirOf (t.vRay i) (t.v (i + 1)))) = 0
  rw [hd, Causal.Flat.minkB_smul_right,
    t.minkB_n_vtxTan_other (fin_ne_add_two i).symm (fin_add_one_ne_add_two i).symm, mul_zero]

theorem Fv_gP_vtxDir : Fv t i (t.gP i • t.vtxDir i) = 0 := by
  have hneg := t.minkB_n_dsProj_gP_smul_vtxDir i
  rw [Fv, Fw, t.rfold_of_neg hneg]
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_one i)
  rw [dsProj_smul, map_smul, Causal.Flat.minkB_smul_right]
  change _ * 𝐁 (t.n (i + 2))
    (t.σ (i + 1) (t.σ (i + 1) (t.σ (i + 2) (dsProj (t.vRay i) (dirOf (t.vRay i) (t.v (i + 1))))))) = 0
  rw [t.σ_σ, hd, map_smul, t.σ_vtxTan, Causal.Flat.minkB_smul_right,
    t.minkB_n_vtxTan_other (fin_ne_add_two i).symm (fin_add_one_ne_add_two i).symm, mul_zero,
    mul_zero]

theorem Fv_vtxDir'_pos : 0 < Fv t i (t.vtxDir' i) := by
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_two i)
  have h0 : 𝐁 (t.n (i + 1)) (t.vtxTan i (i + 2)) = 0 :=
    t.minkB_n_vtxTan_other (fin_ne_add_one i).symm (fin_add_one_ne_add_two i)
  rw [Fv, Fw]
  change 0 < 𝐁 (t.n (i + 2)) (t.rfold (i + 1) (dsProj (t.vRay i) (dirOf (t.vRay i) (t.v (i + 2)))))
  rw [hd, t.rfold_of_nonneg (by rw [Causal.Flat.minkB_smul_right, h0, mul_zero]),
    Causal.Flat.minkB_smul_right, t.minkB_n_vtxTan_self (fin_ne_add_two i)]
  exact mul_pos hk (t.v_inside _)

theorem exists_Fv_neg : ∃ u : Link (t.vRay i), Fv t i u < 0 := by
  set w := t.vtxTan i (i + 1) - t.vtxTan i (i + 2)
  have h1 : 𝐁 (t.n (i + 1)) w = 𝐁 (t.n (i + 1)) (t.v (i + 1)) := by
    rw [Causal.Flat.minkB_sub_right, t.minkB_n_vtxTan_self (fin_ne_add_one i),
      t.minkB_n_vtxTan_other (fin_ne_add_one i).symm (fin_add_one_ne_add_two i), sub_zero]
  have h2 : 𝐁 (t.n (i + 2)) w = -𝐁 (t.n (i + 2)) (t.v (i + 2)) := by
    rw [Causal.Flat.minkB_sub_right, t.minkB_n_vtxTan_self (fin_ne_add_two i),
      t.minkB_n_vtxTan_other (fin_ne_add_two i).symm (fin_add_one_ne_add_two i).symm, zero_sub]
  have hp1 := t.v_inside (i + 1)
  have hp2 := t.v_inside (i + 2)
  have hw : tpMk (t.vRay i) w ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff (t.vRay i)).1 h
    have := congrArg (𝐁 (t.n (i + 1))) hc
    rw [Causal.Flat.minkB_smul_right, minkB_n_vRay_of_ne t i (fin_ne_add_one i).symm,
      mul_zero, h1] at this
    linarith
  obtain ⟨a, ha, hF, -⟩ := Fv_dirOf t i hw
  refine ⟨dirOf (t.vRay i) w, ?_⟩
  rw [hF, Fw, t.rfold_of_nonneg (by rw [h1]; exact hp1.le), h2]
  nlinarith

/-- **The zeros of the unfolded side functional** are the two ends of the doubled wedge, the
direction `[v_{i+1}]` of the side `i + 2` and its mirror `g_i [v_{i+1}]`. -/
theorem eq_of_Fv_eq_zero {u : Link (t.vRay i)} (hu : Fv t i u = 0) :
    u = t.vtxDir i ∨ u = t.gP i • t.vtxDir i := by
  set w := dsProj (t.vRay i) u with hw_def
  set T := t.vtxTan i (i + 1)
  have hw0 : 𝐁 (t.v i) w = 0 := t.vtx_minkB_v_dsProj i u
  have hw1 : w ≠ 0 := dsProj_ne_zero _ (t.vRay_mem_deSitter i).ne' u
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_one i)
  have hd' : dsProj (t.vRay i) (t.vtxDir i) = k • T := hd
  have hpos := t.v_inside (i + 1)
  have hT1 : 𝐁 (t.n (i + 1)) T = 𝐁 (t.n (i + 1)) (t.v (i + 1)) :=
    t.minkB_n_vtxTan_self (fin_ne_add_one i)
  have hT2 : 𝐁 (t.n (i + 2)) T = 0 :=
    t.minkB_n_vtxTan_other (fin_ne_add_two i).symm (fin_add_one_ne_add_two i).symm
  -- a vector of `v_i^⊥ ∩ n_{i+2}^⊥` is a multiple of `T`
  have key : ∀ x : 𝕄, 𝐁 (t.v i) x = 0 → 𝐁 (t.n (i + 2)) x = 0 →
      x = (𝐁 (t.n (i + 1)) x / 𝐁 (t.n (i + 1)) (t.v (i + 1))) • T := fun x h0 h2 => by
    rw [← sub_eq_zero]
    refine t.vtx_eq_zero (i := i) ?_ ?_ ?_
    · rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, hT1]
      field_simp
      ring
    · rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, hT2, h2]; ring
    · rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, t.minkB_v_vtxTan, h0]; ring
  rw [Fv, Fw] at hu
  rcases le_or_gt 0 (𝐁 (t.n (i + 1)) w) with h | h
  · left
    rw [t.rfold_of_nonneg h] at hu
    have e := key w hw0 hu
    set μ := 𝐁 (t.n (i + 1)) w / 𝐁 (t.n (i + 1)) (t.v (i + 1))
    have hμ : 0 < μ := by
      rcases (show 0 ≤ μ from div_nonneg h hpos.le).lt_or_eq with h' | h'
      · exact h'
      · exfalso; rw [← h', zero_smul] at e; exact hw1 e
    refine link_eq_of_dsProj_eq_smul (t.vRay_mem_deSitter i) (div_pos hμ hk) ?_
    rw [hd', smul_smul, div_mul_cancel₀ _ hk.ne']
    exact e
  · right
    rw [t.rfold_of_neg h] at hu
    have hs0 : 𝐁 (t.v i) (t.σ (i + 1) w) = 0 := by
      rw [← t.σ_v (fin_ne_add_one i).symm, t.minkB_σ]
      exact hw0
    have e := key _ hs0 hu
    have hn : 𝐁 (t.n (i + 1)) (t.σ (i + 1) w) = -𝐁 (t.n (i + 1)) w := t.vtx_minkB_n_σ_self _ w
    set μ := 𝐁 (t.n (i + 1)) (t.σ (i + 1) w) / 𝐁 (t.n (i + 1)) (t.v (i + 1))
    have hμ : 0 < μ := div_pos (by rw [hn]; linarith) hpos
    have e' : w = μ • t.σ (i + 1) T := by
      have := congrArg (t.σ (i + 1)) e
      rwa [t.σ_σ, map_smul] at this
    have hg : dsProj (t.vRay i) (t.gP i • t.vtxDir i : Link (t.vRay i)) =
        (‖GammaP.tangent (t.gP i) (t.vtxDir i : TpHS (t.vRay i))‖⁻¹ * k) • t.σ (i + 1) T := by
      rw [dsProj_smul, hd', map_smul, smul_smul]
      congr 1
      show t.σ (i + 1) (t.σ (i + 2) T) = _
      rw [t.σ_vtxTan]
    have hc : 0 < ‖GammaP.tangent (t.gP i) (t.vtxDir i : TpHS (t.vRay i))‖⁻¹ * k :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 (tangent_ne_zero _ _ _))) hk
    refine link_eq_of_dsProj_eq_smul (t.vRay_mem_deSitter i) (div_pos hμ hc) ?_
    rw [hg, smul_smul, div_mul_cancel₀ _ hc.ne']
    exact e'

end DSApex

/-! ## 3. A period of the vertex link sweeps the closed doubled wedge -/

namespace DSApex

open DSCircles

theorem int_not_mem_Ioo {m : ℤ} (h0 : 0 < (m : ℝ)) (h1 : (m : ℝ) < 1) : False := by
  have a : (0 : ℤ) < m := by exact_mod_cast h0
  have b : m < 1 := by exact_mod_cast h1
  omega

variable (t : DSTriangle) (i : Fin 3)

/-- **One period of a lifted developing map running from one end of the doubled wedge to the
other** (the data of `GX.DSTriangle.exists_vertexCircle_sameCone` and `…_oppCone`): it is
injective on `[s₀, s₀ + 1]`, the unfolded side functional is `> 0` inside, and every direction
where the functional is `≥ 0` is reached. -/
theorem period_spec {θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ} (hDc : Continuous D)
    (hDm : StrictMono D) {s₀ : ℝ} (h2 : D (s₀ + 1) < D s₀ + 2)
    (hends : (linkCover (t.vRay i) θ (D s₀) = t.vtxDir i ∧
        linkCover (t.vRay i) θ (D (s₀ + 1)) = t.gP i • t.vtxDir i) ∨
      (linkCover (t.vRay i) θ (D s₀) = t.gP i • t.vtxDir i ∧
        linkCover (t.vRay i) θ (D (s₀ + 1)) = t.vtxDir i))
    (hcross : ∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) :
    InjOn (fun s => linkCover (t.vRay i) θ (D s)) (Icc s₀ (s₀ + 1)) ∧
      (∀ s ∈ Ioo s₀ (s₀ + 1), 0 < Fv t i (linkCover (t.vRay i) θ (D s))) ∧
      ∀ u, 0 ≤ Fv t i u → ∃ s ∈ Icc s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = u := by
  set lc := linkCover (t.vRay i) θ with hlc
  set x₀ := D s₀
  set x₁ := D (s₀ + 1)
  have h01 : x₀ < x₁ := hDm (by linarith)
  have hGc : Continuous fun x => Fv t i (lc x) :=
    (continuous_Fv t i).comp (isCoveringMap_linkCover (t.vRay i) θ).continuous
  -- the zeros of `G`
  have hZ : ∀ x, Fv t i (lc x) = 0 → lc x = lc x₀ ∨ lc x = lc x₁ := fun x hx => by
    rcases eq_of_Fv_eq_zero t i hx with h | h <;> rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact Or.inl (h.trans e0.symm)
    · exact Or.inr (h.trans e1.symm)
    · exact Or.inr (h.trans e1.symm)
    · exact Or.inl (h.trans e0.symm)
  have hG0 : Fv t i (lc x₀) = 0 := by
    rcases hends with ⟨e0, -⟩ | ⟨e0, -⟩
    · rw [e0, Fv_vtxDir]
    · rw [e0, Fv_gP_vtxDir]
  have hG1 : Fv t i (lc x₁) = 0 := by
    rcases hends with ⟨-, e1⟩ | ⟨-, e1⟩
    · rw [e1, Fv_gP_vtxDir]
    · rw [e1, Fv_vtxDir]
  -- injectivity
  have hinj : InjOn (fun s => lc (D s)) (Icc s₀ (s₀ + 1)) := by
    intro s hs s' hs' he
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff (t.vRay i) θ).1 he
    have a1 := hDm.monotone hs.1
    have a2 := hDm.monotone hs.2
    have a3 := hDm.monotone hs'.1
    have a4 := hDm.monotone hs'.2
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        linarith
    rw [hn0] at hn
    simp only [Int.cast_zero, mul_zero, add_zero] at hn
    exact hDm.injective hn.symm
  -- positivity inside
  obtain ⟨sc, hsc, hscd⟩ := hcross
  have hscpos : 0 < Fv t i (lc (D sc)) := by rw [hscd]; exact Fv_vtxDir'_pos t i
  have hnz : ∀ s ∈ Ioo s₀ (s₀ + 1), Fv t i (lc (D s)) ≠ 0 := fun s hs h0 => by
    rcases hZ _ h0 with h | h
    · exact (hs.1.ne' (hinj ⟨hs.1.le, hs.2.le⟩ ⟨le_rfl, by linarith⟩ h))
    · exact (hs.2.ne (hinj ⟨hs.1.le, hs.2.le⟩ ⟨by linarith, le_rfl⟩ h))
  have hpos : ∀ s ∈ Ioo s₀ (s₀ + 1), 0 < Fv t i (lc (D s)) := by
    intro s hs
    by_contra hneg
    push Not at hneg
    have hneg' : Fv t i (lc (D s)) < 0 := lt_of_le_of_ne hneg (hnz s hs)
    have hφ : Continuous fun s => Fv t i (lc (D s)) := hGc.comp hDc
    rcases le_total s sc with h | h
    · obtain ⟨c, hc, hc0⟩ := exists_zero_Ioo hφ h (Or.inr ⟨hneg', hscpos⟩)
      exact hnz c ⟨by linarith [hs.1, hc.1], by linarith [hsc.2, hc.2]⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := exists_zero_Ioo hφ h (Or.inl ⟨hscpos, hneg'⟩)
      exact hnz c ⟨by linarith [hsc.1, hc.1], by linarith [hs.2, hc.2]⟩ hc0
  -- nonnegativity on the closed period
  have hnn : ∀ x ∈ Icc x₀ x₁, 0 ≤ Fv t i (lc x) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (show s₀ ≤ s₀ + 1 by linarith)
      hDc.continuousOn hx
    rcases hs.1.lt_or_eq with h1 | h1
    · rcases hs.2.lt_or_eq with h2' | h2'
      · exact (hpos s ⟨h1, h2'⟩).le
      · rw [h2']; exact hG1.ge
    · rw [← h1]; exact hG0.ge
  -- reduction mod `2` into `[x₀, x₀ + 2)`
  have hred : ∀ x, ∃ x' ∈ Ico x₀ (x₀ + 2), lc x' = lc x := fun x => by
    set n := ⌊(x - x₀) / 2⌋
    have hn1 : (n : ℝ) ≤ (x - x₀) / 2 := Int.floor_le _
    have hn2 : (x - x₀) / 2 < n + 1 := Int.lt_floor_add_one _
    refine ⟨x + 2 * ((-n : ℤ) : ℝ), ⟨?_, ?_⟩, linkCover_add_two_mul _ _ _ _⟩ <;> push_cast <;>
      linarith
  -- no zero of `G` on `(x₁, x₀ + 2)`
  have hnz' : ∀ y ∈ Ioo x₁ (x₀ + 2), Fv t i (lc y) ≠ 0 := fun y hy h0 => by
    rcases hZ y h0 with h | h
    · obtain ⟨m, hm⟩ := (linkCover_eq_linkCover_iff (t.vRay i) θ).1 h.symm
      exact int_not_mem_Ioo (m := m) (by linarith [hy.1]) (by linarith [hy.2])
    · obtain ⟨m, hm⟩ := (linkCover_eq_linkCover_iff (t.vRay i) θ).1 h.symm
      exact int_not_mem_Ioo (m := m) (by linarith [hy.1]) (by linarith [hy.2])
  -- `G < 0` somewhere on `(x₁, x₀ + 2)`
  obtain ⟨um, hum⟩ := exists_Fv_neg t i
  obtain ⟨xm, hxm⟩ := linkCover_surjective (t.vRay i) θ um
  obtain ⟨xm', hxm'I, hxm'e⟩ := hred xm
  have hxm'neg : Fv t i (lc xm') < 0 := by rw [hxm'e, hlc, hxm]; exact hum
  have hxm'out : x₁ < xm' := by
    by_contra h
    push Not at h
    exact absurd (hnn xm' ⟨hxm'I.1, h⟩) (not_le.2 hxm'neg)
  refine ⟨hinj, hpos, fun u hu => ?_⟩
  obtain ⟨x, hx⟩ := linkCover_surjective (t.vRay i) θ u
  obtain ⟨x', hx'I, hx'e⟩ := hred x
  have hu' : 0 ≤ Fv t i (lc x') := by rw [hx'e, hlc, hx]; exact hu
  by_cases hle : x' ≤ x₁
  · obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc (show s₀ ≤ s₀ + 1 by linarith)
      hDc.continuousOn ⟨hx'I.1, hle⟩
    exact ⟨s, hs, by rw [hsx, hx'e, hlc, hx]⟩
  · exfalso
    push Not at hle
    have hpos' : 0 < Fv t i (lc x') := lt_of_le_of_ne hu' (hnz' x' ⟨hle, hx'I.2⟩).symm
    rcases le_total x' xm' with h | h
    · obtain ⟨c, hc, hc0⟩ := exists_zero_Ioo hGc h (Or.inl ⟨hpos', hxm'neg⟩)
      exact hnz' c ⟨by linarith [hc.1], by linarith [hc.2, hxm'I.2]⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := exists_zero_Ioo hGc h (Or.inr ⟨hxm'neg, hpos'⟩)
      exact hnz' c ⟨by linarith [hc.1], by linarith [hc.2, hx'I.2]⟩ hc0

end DSApex

/-! ## 4. The inverse side chart of the double, read near a vertex -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

variable (t : DSTriangle)

theorem fin_add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl

theorem fin_add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl

theorem fin_add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl

theorem fin_add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

theorem ray_smul_coe {c : ℝ} (hc : 0 < c) (r : HS 2) : ray (c • (r : 𝕄)) = r := by
  rw [DSTriangle.ray, rayNormalize_smul_of_pos _ (raySphere_ne_zero r) hc, rayNormalize_raySphere]

/-- **Two points read by the inverse side chart `k` agree** when their unfoldings are positively
proportional and they are on the same copy, or over a side. -/
theorem chartMap_congr {k : Fin 3} {r r' : HS 2} (hr : r ∈ t.Kv k) (hr' : r' ∈ t.Kv k) {c : ℝ}
    (hc : 0 < c) (he : t.rfold k r = c • t.rfold k r')
    (hs : (0 ≤ minkB (t.n k) r ↔ 0 ≤ minkB (t.n k) r') ∨ ∃ j, minkB (t.n j) (t.rfold k r) = 0) :
    t.chartMap k r = t.chartMap k r' := by
  have hw : t.wv k r = t.wv k r' := by rw [wv, wv, he, affOf_smul hc.ne']
  refine t.ext_height_disc ?_ (by rw [t.disc_chartMap hr, t.disc_chartMap hr', hw])
  rw [t.height_chartMap hr, t.height_chartMap hr']
  rcases hs with hs | ⟨j, hj⟩
  · unfold hv
    rw [hw]
    by_cases h : 0 ≤ minkB (t.n k) r
    · rw [if_pos h, if_pos (hs.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hs.2 h'))]
  · have h1 : ‖t.wv k r‖ = 1 := (t.norm_wv_eq_one_iff hr).2 ⟨j, hj⟩
    have h0 : √(1 - ‖t.wv k r‖ ^ 2) = 0 := by rw [h1]; norm_num
    have h0' : √(1 - ‖t.wv k r'‖ ^ 2) = 0 := by rw [← hw, h0]
    unfold hv
    split_ifs <;> simp [h0, h0']

/-- **The vertex `i` is read at `v_i` by the inverse side chart `i + 1`.** -/
theorem vRay_mem_Kv (i : Fin 3) : t.vRay i ∈ t.Kv (i + 1) := by
  have h0 := minkB_n_vRay_of_ne t i (fin_ne_add_one i).symm
  have hr : t.rfold (i + 1) (t.vRay i : 𝕄) = t.vRay i := t.rfold_of_nonneg h0.ge
  refine ⟨?_, ?_⟩ <;> rw [hr]
  · rw [fin_add_one_add_one]; exact (minkB_n_vRay_of_ne t i (fin_ne_add_two i).symm).ge
  · rw [fin_add_one_add_two]; exact (minkB_n_vRay_self t i).le

theorem chartMap_vRay (i : Fin 3) : t.chartMap (i + 1) (t.vRay i) = t.vertex i := by
  have hK := vRay_mem_Kv t i
  have h0 := minkB_n_vRay_of_ne t i (fin_ne_add_one i).symm
  have hr : t.rfold (i + 1) (t.vRay i : 𝕄) = t.vRay i := t.rfold_of_nonneg h0.ge
  have hw : t.wv (i + 1) (t.vRay i) = t.eK (affOf (t.v i)) := by
    rw [wv, hr, coe_vRay, affOf_smul (inv_ne_zero (t.vtx_norm_v_pos i).ne')]
  refine t.ext_height_disc ?_ (by rw [t.disc_chartMap hK, hw]; rfl)
  rw [t.height_chartMap hK, height_vertex, hv, if_pos h0.ge, hw, t.norm_eK_affOf_v]
  norm_num

/-- **The side chart formula inverts the inverse side chart** on the copy read by the sign of
`⟨n_k, r⟩`, or inside the open triangle. -/
theorem devRay_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k)
    (h : 0 ≤ minkB (t.n k) r ∨ ∀ j, 0 < minkB (t.n j) (t.rfold k r)) :
    t.devRay k (t.chartMap k r) = r := by
  have hx := t.rfold_x_pos hr
  rw [devRay, t.foldV_chartMap hr, t.height_chartMap hr]
  obtain ⟨c, hc, hce⟩ : ∃ c, 0 < c ∧ c = ((t.rfold k r).2 0)⁻¹ := ⟨_, inv_pos.2 hx, rfl⟩
  rw [← hce]
  rcases le_or_gt 0 (minkB (t.n k) r) with h0 | h0
  · have hh : 0 ≤ t.hv k r := by rw [hv, if_pos h0]; exact Real.sqrt_nonneg _
    rw [if_pos hh, t.rfold_of_nonneg h0]
    exact ray_smul_coe hc r
  · have hin : ∀ j, 0 < minkB (t.n j) (t.rfold k r) := h.resolve_left (not_le.2 h0)
    have hlt : ‖t.wv k r‖ < 1 := by
      rw [wv, t.norm_eK_lt_iff]
      intro j
      rw [kx_affOf hx.ne', minkB_smul_right]
      exact mul_pos (inv_pos.2 hx) (hin j)
    have hsq : 0 < √(1 - ‖t.wv k r‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg (t.wv k r)])
    have hh : ¬ 0 ≤ t.hv k r := by rw [hv, if_neg (not_le.2 h0)]; linarith
    rw [if_neg hh, map_smul, t.rfold_of_neg h0, t.σ_σ]
    exact ray_smul_coe hc r

/-- **The inverse side chart inverts the side chart formula**, at every point of the double. -/
theorem chartMap_devRay (k : Fin 3) (y : t.DSDouble) :
    t.devRay k y ∈ t.Kv k ∧ t.chartMap k (t.devRay k y) = y := by
  set z := t.foldV y with hz
  have hzT : z ∈ t.T := t.foldV_mem_T y
  have key : ∃ a : ℝ, 0 < a ∧ t.rfold k (t.devRay k y) = a • z ∧
      (0 ≤ t.height y ↔ 0 ≤ minkB (t.n k) (t.devRay k y)) := by
    rw [coe_devRay]
    rcases le_or_gt 0 (t.height y) with h | h
    · simp only [if_pos h]
      have ha0 : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (t.foldV_ne_zero y))
      have hB : 0 ≤ minkB (t.n k) (‖z‖⁻¹ • z) := by
        rw [minkB_smul_right]; exact mul_nonneg ha0.le (hzT k)
      exact ⟨‖z‖⁻¹, ha0, t.rfold_of_nonneg hB, iff_of_true h hB⟩
    · simp only [if_neg (not_le.2 h)]
      have ha0 : 0 < ‖t.σ k z‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y)))
      have hB : minkB (t.n k) (‖t.σ k z‖⁻¹ • t.σ k z) < 0 := by
        rw [minkB_smul_right, t.minkB_n_σ]
        exact mul_neg_of_pos_of_neg ha0 (neg_neg_iff_pos.2 (t.minkB_foldV_pos h.ne k))
      refine ⟨‖t.σ k z‖⁻¹, ha0, ?_, iff_of_false (not_le.2 h) (not_le.2 hB)⟩
      rw [t.rfold_of_neg hB, map_smul, t.σ_σ]
  obtain ⟨a, ha0, hR, hsheet⟩ := key
  have hK : t.devRay k y ∈ t.Kv k := by
    refine ⟨?_, ?_⟩ <;> rw [hR, minkB_smul_right]
    · exact mul_nonneg ha0.le (hzT _)
    · exact mul_nonneg ha0.le (hzT _)
  refine ⟨hK, ?_⟩
  have hw : t.wv k (t.devRay k y) = t.disc y := by
    rw [wv, hR, affOf_smul ha0.ne', hz, eK_affOf_foldV]
  have hsq : √(1 - ‖t.disc y‖ ^ 2) = |t.height y| := by
    have := t.height_sq_add y
    rw [show 1 - ‖t.disc y‖ ^ 2 = t.height y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine t.ext_height_disc ?_ (by rw [t.disc_chartMap hK, hw])
  rw [t.height_chartMap hK, hv, hw, hsq]
  rcases le_or_gt 0 (t.height y) with h | h
  · rw [if_pos (hsheet.1 h), abs_of_nonneg h]
  · rw [if_neg (fun h' => (not_le.2 h) (hsheet.2 h')), abs_of_neg h, neg_neg]

end DSApex

/-! ## 5. A period of the vertex link, and the inverse polar map -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

variable (t : DSTriangle) (i : Fin 3) {L : Type} [TopologicalSpace L]
  {cs : ChartedSpace (Link (t.vRay i)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}

/-- **Developing data of a vertex link sweeping the doubled wedge once per period**: holonomy
`g_i`, the period `[s₀, s₀ + 1]` starting at the side `i + 2`, injective, inside the doubled wedge
(`Fv > 0`) and onto it (`Fv ≥ 0`). -/
structure VertexPeriod (Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData) (s₀ : ℝ) :
    Prop where
  hol : Δ.hol = t.gP i
  d₀ : Δ.d s₀ = t.vtxDir i
  inj : InjOn Δ.d (Icc s₀ (s₀ + 1))
  pos : ∀ s ∈ Ioo s₀ (s₀ + 1), 0 < Fv t i (Δ.d s)
  surj : ∀ u, 0 ≤ Fv t i u → ∃ s ∈ Icc s₀ (s₀ + 1), Δ.d s = u

namespace VertexPeriod

variable {t i} {Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData} {s₀ : ℝ}

theorem dirOf_vlift (s : ℝ) : dirOf (t.vRay i) (Δ.vlift s) = Δ.d s := Δ.dirOf_vlift s

theorem tpMk_vlift (s : ℝ) : tpMk (t.vRay i) (Δ.vlift s) ≠ 0 := Δ.tpMk_vlift_ne s

theorem continuous_vlift : Continuous Δ.vlift := Δ.continuous_vlift

theorem vlift_succ (hV : VertexPeriod t i Δ s₀) (s : ℝ) :
    Δ.vlift (s + 1) = t.σ (i + 1) (t.σ (i + 2) (Δ.vlift s)) := by
  rw [Δ.vlift_add_one, hV.hol]; rfl

theorem d_succ (hV : VertexPeriod t i Δ s₀) : Δ.d (s₀ + 1) = t.gP i • t.vtxDir i := by
  rw [Δ.d_add_one, hV.hol, hV.d₀]

theorem nk_vlift₀ (hV : VertexPeriod t i Δ s₀) : 0 < 𝐁 (t.n (i + 1)) (Δ.vlift s₀) := by
  obtain ⟨a, ha, -, hj⟩ := Fv_dirOf t i (tpMk_vlift (Δ := Δ) s₀)
  have h := hj (i + 1) (fin_ne_add_one i).symm
  rw [dirOf_vlift, hV.d₀] at h
  have h2 := t.minkB_n_dsProj_vtxDir i
  rw [h] at h2
  exact pos_of_mul_pos_right h2 ha.le

theorem nk_vlift₁ (hV : VertexPeriod t i Δ s₀) : 𝐁 (t.n (i + 1)) (Δ.vlift (s₀ + 1)) < 0 := by
  obtain ⟨a, ha, -, hj⟩ := Fv_dirOf t i (tpMk_vlift (Δ := Δ) (s₀ + 1))
  have h := hj (i + 1) (fin_ne_add_one i).symm
  rw [dirOf_vlift, hV.d_succ] at h
  have h2 := t.minkB_n_dsProj_gP_smul_vtxDir i
  rw [h] at h2
  exact neg_of_mul_neg_right h2 ha.le

theorem Fw_vlift_pos (hV : VertexPeriod t i Δ s₀) {s : ℝ} (hs : s ∈ Ioo s₀ (s₀ + 1)) :
    0 < Fw t i (Δ.vlift s) := by
  obtain ⟨a, ha, hF, -⟩ := Fv_dirOf t i (tpMk_vlift (Δ := Δ) s)
  have h := hV.pos s hs
  rw [← dirOf_vlift, hF] at h
  exact pos_of_mul_pos_right h ha.le

theorem Fw_vlift₀ (hV : VertexPeriod t i Δ s₀) : Fw t i (Δ.vlift s₀) = 0 := by
  obtain ⟨a, ha, hF, -⟩ := Fv_dirOf t i (tpMk_vlift (Δ := Δ) s₀)
  rw [dirOf_vlift, hV.d₀, Fv_vtxDir] at hF
  exact (mul_eq_zero.1 hF.symm).resolve_left ha.ne'

theorem Fw_vlift₁ (hV : VertexPeriod t i Δ s₀) : Fw t i (Δ.vlift (s₀ + 1)) = 0 := by
  obtain ⟨a, ha, hF, -⟩ := Fv_dirOf t i (tpMk_vlift (Δ := Δ) (s₀ + 1))
  rw [dirOf_vlift, hV.d_succ, Fv_gP_vtxDir] at hF
  exact (mul_eq_zero.1 hF.symm).resolve_left ha.ne'

theorem Fw_vlift_nonneg (hV : VertexPeriod t i Δ s₀) {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + 1)) :
    0 ≤ Fw t i (Δ.vlift s) := by
  rcases hs.1.lt_or_eq with h1 | h1
  · rcases hs.2.lt_or_eq with h2 | h2
    · exact (hV.Fw_vlift_pos ⟨h1, h2⟩).le
    · rw [h2, hV.Fw_vlift₁]
  · rw [← h1, hV.Fw_vlift₀]

theorem n2_vlift₀ (hV : VertexPeriod t i Δ s₀) : 𝐁 (t.n (i + 2)) (Δ.vlift s₀) = 0 := by
  have h := hV.Fw_vlift₀
  rwa [Fw, t.rfold_of_nonneg hV.nk_vlift₀.le] at h

/-- At the end of the period the lift is unfolded back onto the start. -/
theorem rfold_vlift₁ (hV : VertexPeriod t i Δ s₀) :
    t.rfold (i + 1) (Δ.vlift (s₀ + 1)) = Δ.vlift s₀ := by
  rw [t.rfold_of_neg hV.nk_vlift₁, hV.vlift_succ, t.σ_σ]
  exact minkRefl_of_minkB_eq_zero _ hV.n2_vlift₀

end VertexPeriod

/-- The point at angle `τ` on the segment through `w`, unfolded across the side `i + 1`. -/
theorem arcPt_coords {w : 𝕄} (hw : tpMk (t.vRay i) w ≠ 0) {τ : ℝ} (hs : 0 ≤ Real.sin τ) :
    ∃ c : ℝ, 0 < c ∧ (arcPt (t.vRay i) w τ : 𝕄) = c • arcVec (t.vRay i) w τ ∧
      t.rfold (i + 1) (arcPt (t.vRay i) w τ) = c • arcVec (t.vRay i) (t.rfold (i + 1) w) τ := by
  have hv := arcVec_ne_zero (t.vRay i) hw τ
  refine ⟨‖arcVec (t.vRay i) w τ‖⁻¹, inv_pos.2 (norm_pos_iff.2 hv),
    coe_rayNormalize _ hv, ?_⟩
  rw [show (arcPt (t.vRay i) w τ : 𝕄) = ‖arcVec (t.vRay i) w τ‖⁻¹ • arcVec (t.vRay i) w τ from
    coe_rayNormalize _ hv, rfold_smul t _ (inv_pos.2 (norm_pos_iff.2 hv)), rfold_arcVec t i hs]

theorem minkB_n_arcVec {j : Fin 3} (hj : j ≠ i) (w : 𝕄) (τ : ℝ) :
    𝐁 (t.n j) (arcVec (t.vRay i) w τ) = Real.sin τ * 𝐁 (t.n j) w := by
  rw [arcVec, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkB_smul_right, minkB_n_vRay_of_ne t i hj]; ring

/-- **A uniform radius at the vertex**: for a continuous `w` and a compact `K`, the arcs
`[cos τ v_i + sin τ w(s)]`, `s ∈ K`, unfolded across the side `i + 1`, stay off the side `i` for
`τ ∈ [0, ε]`. -/
theorem exists_eps {w : ℝ → 𝕄} (hw : Continuous w) {K : Set ℝ} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ π / 4 ∧ ∀ s ∈ K, ∀ τ ∈ Icc (0 : ℝ) ε,
      0 < 𝐁 (t.n i) (t.rfold (i + 1) (arcVec (t.vRay i) (w s) τ)) := by
  set H : ℝ × ℝ → ℝ := fun q => 𝐁 (t.n i) (t.rfold (i + 1) (arcVec (t.vRay i) (w q.2) q.1))
  have hH : Continuous H := by
    refine (DSTriangle.continuous_minkB_fix _).comp ((t.continuous_rfold _).comp ?_)
    exact ((Real.continuous_cos.comp continuous_fst).smul continuous_const).add
      ((Real.continuous_sin.comp continuous_fst).smul (hw.comp continuous_snd))
  have h0 : ∀ s, H (0, s) = 𝐁 (t.n i) (t.vRay i : 𝕄) := fun s => by
    simp only [H, arcVec, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    rw [t.rfold_of_nonneg (minkB_n_vRay_of_ne t i (fin_ne_add_one i).symm).ge]
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ K, 0 < H (τ, s) := by
    refine hK.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hH.continuousAt.eventually (lt_mem_nhds ?_)
    rw [h0]; exact minkB_n_vRay_self t i
  obtain ⟨δ, hδ, hδH⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ / 2) (π / 4), lt_min (by linarith) (by positivity), min_le_right _ _,
    fun s hs τ hτ => hδH ?_ s hs⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
  linarith [min_le_left (δ / 2) (π / 4), hτ.2]

end DSApex

/-! ## 6. The inverse polar map on `ℝ × ℝ` -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

variable (t : DSTriangle) (i : Fin 3) {L : Type} [TopologicalSpace L]
  {cs : ChartedSpace (Link (t.vRay i)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}

/-- **A good radius** `ε` at the vertex for the period `[s₀, s₀ + 1]` of `Δ`: the arcs of length
`≤ ε` stay off the side `i`. -/
structure GoodRadius (Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData) (s₀ ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ π / 4
  side : ∀ s ∈ Icc s₀ (s₀ + 1), ∀ τ ∈ Icc (0 : ℝ) ε,
    0 < 𝐁 (t.n i) (t.rfold (i + 1) (arcVec (t.vRay i) (Δ.vlift s) τ))

theorem exists_goodRadius (Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData) (s₀ : ℝ) :
    ∃ ε, GoodRadius t i Δ s₀ ε := by
  obtain ⟨ε, h1, h2, h3⟩ := exists_eps t i Δ.continuous_vlift (isCompact_Icc (a := s₀) (b := s₀ + 1))
  exact ⟨ε, ⟨h1, h2, h3⟩⟩

variable {t i} {Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData} {s₀ ε : ℝ}

theorem GoodRadius.lt_pi (hR : GoodRadius t i Δ s₀ ε) : ε < π := by
  have := hR.le; linarith [Real.pi_pos]

theorem sin_nonneg_of_mem (hR : GoodRadius t i Δ s₀ ε) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε) :
    0 ≤ Real.sin τ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 (hτ.2.trans hR.lt_pi.le)

/-- The three side functionals at the point at angle `τ` of the segment through `Δ.vlift s`. -/
theorem arcPt_vlift_coords (s : ℝ) {τ : ℝ} (hsin : 0 ≤ Real.sin τ) :
    ∃ c : ℝ, 0 < c ∧
      𝐁 (t.n (i + 1)) (arcPt (t.vRay i) (Δ.vlift s) τ : 𝕄) =
        c * (Real.sin τ * 𝐁 (t.n (i + 1)) (Δ.vlift s)) ∧
      𝐁 (t.n (i + 2)) (t.rfold (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ)) =
        c * (Real.sin τ * Fw t i (Δ.vlift s)) ∧
      𝐁 (t.n i) (t.rfold (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ)) =
        c * 𝐁 (t.n i) (t.rfold (i + 1) (arcVec (t.vRay i) (Δ.vlift s) τ)) := by
  obtain ⟨c, hc, h1, h2⟩ := arcPt_coords t i (VertexPeriod.tpMk_vlift (Δ := Δ) s) hsin
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · rw [h1, Causal.Flat.minkB_smul_right, minkB_n_arcVec t i (fin_ne_add_one i).symm]
  · rw [h2, Causal.Flat.minkB_smul_right, minkB_n_arcVec t i (fin_ne_add_two i).symm, Fw]
  · rw [h2, Causal.Flat.minkB_smul_right, rfold_arcVec t i hsin]

theorem VertexPeriod.mem_Kv (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {s : ℝ}
    (hs : s ∈ Icc s₀ (s₀ + 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε) :
    arcPt (t.vRay i) (Δ.vlift s) τ ∈ t.Kv (i + 1) ∧
      0 < 𝐁 (t.n i) (t.rfold (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ)) := by
  have hsin := sin_nonneg_of_mem hR hτ
  obtain ⟨c, hc, -, h2, h3⟩ := arcPt_vlift_coords (Δ := Δ) s hsin
  have hi : 0 < 𝐁 (t.n i) (t.rfold (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ)) := by
    rw [h3]; exact mul_pos hc (hR.side s hs τ hτ)
  refine ⟨⟨?_, ?_⟩, hi⟩
  · rw [fin_add_one_add_one, h2]
    exact mul_nonneg hc.le (mul_nonneg hsin (hV.Fw_vlift_nonneg hs))
  · rw [fin_add_one_add_two]; exact hi.le

theorem VertexPeriod.mem_Vv (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {s : ℝ}
    (hs : s ∈ Ioo s₀ (s₀ + 1)) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) ε) :
    arcPt (t.vRay i) (Δ.vlift s) τ ∈ t.Vv (i + 1) := by
  have hτ' : τ ∈ Icc (0 : ℝ) ε := ⟨hτ.1.le, hτ.2⟩
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 (hτ.2.trans_lt hR.lt_pi)
  obtain ⟨c, hc, -, h2, -⟩ := arcPt_vlift_coords (Δ := Δ) s hsin.le
  refine ⟨?_, ?_⟩
  · rw [fin_add_one_add_one, h2]
    exact mul_pos hc (mul_pos hsin (hV.Fw_vlift_pos hs))
  · rw [fin_add_one_add_two]
    exact (hV.mem_Kv hR ⟨hs.1.le, hs.2.le⟩ hτ').2

/-- **The seam**: the two ends of the period are read at the same point of the double (the side
`i + 2` on the upper copy and its mirror on the lower copy are glued). -/
theorem VertexPeriod.chartMap_seam (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε) :
    t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift (s₀ + 1)) τ) =
      t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s₀) τ) := by
  have hsin := sin_nonneg_of_mem hR hτ
  obtain ⟨c₁, hc₁, -, h1⟩ := arcPt_coords t i (VertexPeriod.tpMk_vlift (Δ := Δ) (s₀ + 1)) hsin
  obtain ⟨c₀, hc₀, -, h0⟩ := arcPt_coords t i (VertexPeriod.tpMk_vlift (Δ := Δ) s₀) hsin
  obtain ⟨c, hc, -, h2, -⟩ := arcPt_vlift_coords (Δ := Δ) (s₀ + 1) hsin
  rw [hV.rfold_vlift₁] at h1
  rw [t.rfold_of_nonneg hV.nk_vlift₀.le] at h0
  refine chartMap_congr t (hV.mem_Kv hR ⟨by linarith, le_rfl⟩ hτ).1
    (hV.mem_Kv hR ⟨le_rfl, by linarith⟩ hτ).1 (div_pos hc₁ hc₀) ?_
    (Or.inr ⟨i + 2, by rw [h2, hV.Fw_vlift₁, mul_zero, mul_zero]⟩)
  rw [h1, h0, smul_smul, div_mul_cancel₀ _ hc₀.ne']

/-- The radius, clamped into `[0, ε]`, and `0` at both ends `0`, `π`. -/
def clampε (ε τ : ℝ) : ℝ := max 0 (min (min τ (π - τ)) ε)

theorem continuous_clampε (ε : ℝ) : Continuous (clampε ε) :=
  continuous_const.max ((continuous_id.min (continuous_const.sub continuous_id)).min
    continuous_const)

theorem clampε_mem (hε : 0 ≤ ε) (τ : ℝ) : clampε ε τ ∈ Icc (0 : ℝ) ε :=
  ⟨le_max_left _ _, max_le hε (min_le_right _ _)⟩

theorem clampε_zero (hε : 0 ≤ ε) : clampε ε 0 = 0 := by
  unfold clampε
  rw [sub_zero, min_eq_left (a := (0 : ℝ)) Real.pi_pos.le, min_eq_left hε, max_self]

theorem clampε_pi (hε : 0 ≤ ε) : clampε ε π = 0 := by
  unfold clampε
  rw [sub_self, min_eq_right Real.pi_pos.le, min_eq_left hε, max_self]

theorem clampε_of_mem (hε : ε ≤ π / 2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε) : clampε ε τ = τ := by
  unfold clampε
  rw [min_eq_left (a := τ) (b := π - τ) (by linarith [hτ.2]), min_eq_left hτ.2,
    max_eq_right hτ.1]

variable (Δ s₀ ε) in
/-- **The inverse polar map**, on `ℝ × ℝ`: `(s, τ)` goes to the point of the double read by the
inverse side chart `i + 1` at angle `τ` (clamped) on the segment of `Δ.vlift s`, `s` reduced into
the period `[s₀, s₀ + 1)`. -/
def polarInv (q : ℝ × ℝ) : t.DSDouble :=
  t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift (s₀ + Int.fract (q.1 - s₀))) (clampε ε q.2))

theorem VertexPeriod.continuous_polarInv (hV : VertexPeriod t i Δ s₀)
    (hR : GoodRadius t i Δ s₀ ε) : Continuous (polarInv Δ s₀ ε) := by
  set f : ℝ × ℝ → ℝ → t.DSDouble := fun x u =>
    t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift (s₀ + u)) (clampε ε x.2))
  have hg : Continuous fun z : (ℝ × ℝ) × ℝ =>
      arcPt (t.vRay i) (Δ.vlift (s₀ + z.2)) (clampε ε z.1.2) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact (continuousAt_arcPt (t.vRay i) (VertexPeriod.tpMk_vlift (Δ := Δ) (s₀ + z.2))
      (clampε ε z.1.2)).comp (f := fun z : (ℝ × ℝ) × ℝ =>
        (Δ.vlift (s₀ + z.2), clampε ε z.1.2))
      ((Δ.continuous_vlift.comp (continuous_const.add continuous_snd)).prodMk
        ((continuous_clampε ε).comp (continuous_snd.comp continuous_fst))).continuousAt
  have hf : ContinuousOn (uncurry f) (univ ×ˢ Icc 0 1) := by
    refine (t.continuousOn_chartMap (i + 1)).comp hg.continuousOn ?_
    rintro ⟨x, u⟩ ⟨-, hu⟩
    exact (hV.mem_Kv hR ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (clampε_mem hR.pos.le _)).1
  have h01 : ∀ x, f x 0 = f x 1 := fun x => by
    simp only [f, add_zero]
    exact (hV.chartMap_seam hR (clampε_mem hR.pos.le _)).symm
  exact hf.comp_fract (continuous_fst.sub continuous_const) h01

theorem polarInv_add_one (s τ : ℝ) : polarInv Δ s₀ ε (s + 1, τ) = polarInv Δ s₀ ε (s, τ) := by
  simp only [polarInv]
  rw [show s + 1 - s₀ = (s - s₀) + 1 by ring, Int.fract_add_one]

theorem polarInv_add_int (s τ : ℝ) (n : ℤ) :
    polarInv Δ s₀ ε (s + n, τ) = polarInv Δ s₀ ε (s, τ) := by
  simp only [polarInv]
  rw [show s + n - s₀ = (s - s₀) + n by ring, Int.fract_add_intCast]

theorem polarInv_zero (hR : GoodRadius t i Δ s₀ ε) (s : ℝ) :
    polarInv Δ s₀ ε (s, 0) = t.vertex i := by
  simp only [polarInv]
  rw [clampε_zero hR.pos.le, arcPt_zero, chartMap_vRay]

theorem polarInv_pi (hR : GoodRadius t i Δ s₀ ε) (s : ℝ) :
    polarInv Δ s₀ ε (s, π) = t.vertex i := by
  simp only [polarInv]
  rw [clampε_pi hR.pos.le, arcPt_zero, chartMap_vRay]

theorem VertexPeriod.polarInv_eq (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε) :
    polarInv Δ s₀ ε (s, τ) = t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ) := by
  simp only [polarInv]
  rw [clampε_of_mem (by linarith [hR.le, Real.pi_pos]) hτ]
  rcases hs.2.lt_or_eq with h | h
  · rw [Int.fract_eq_self.2 ⟨by linarith [hs.1], by linarith⟩, add_sub_cancel]
  · rw [h, add_sub_cancel_left, Int.fract_one, add_zero, hV.chartMap_seam hR hτ]

end DSApex

/-! ## 7. The inverse polar map on `𝔢(L)`, injective on a closed tube about `p̄` -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

section Quotient

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `(s, τ) ↦ [E s, τ]` is a quotient map `ℝ × [0, π] → 𝔢(L)`. -/
theorem isQuotientMap_mkE (Δ : C.DevData) :
    IsQuotientMap fun z : ℝ × Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E z.1) z.2 := by
  have h1 : IsQuotientMap (Prod.map Δ.E id : ℝ × Icc (0 : ℝ) Real.pi → L × Icc (0 : ℝ) Real.pi) :=
    IsOpenMap.isQuotientMap (Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.prodMap
      IsOpenMap.id) (Δ.periodic.isCoveringMap.continuous.prodMap continuous_id)
      (Δ.periodic.surjective.prodMap surjective_id)
  exact (isQuotientMap_quotient_mk' (s := biSuspSetoid L)).comp h1

/-- An eventual property near a regular point `[E s, τ]` of `𝔢(L)`, read on `ℝ × [0, π]`. -/
theorem eventually_mkE (Δ : C.DevData) {s : ℝ} {τ : Icc (0 : ℝ) Real.pi} (h0 : 0 < (τ : ℝ))
    (hπ : (τ : ℝ) < Real.pi) {Q : BiSusp L → Prop}
    (h : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, τ), Q (BiSusp.mk (Δ.E z.1) z.2)) :
    ∀ᶠ x in 𝓝 (BiSusp.mk (Δ.E s) τ), Q x := by
  have hreg : ((Δ.E s, τ) : L × Icc (0 : ℝ) Real.pi) ∈ BiSusp.regSet univ := ⟨trivial, h0, hπ⟩
  show ∀ᶠ x in 𝓝 (BiSusp.mk' (Δ.E s, τ)), Q x
  rw [BiSusp.nhds_mk hreg, eventually_map]
  have hopen : IsOpenMap (Prod.map Δ.E id : ℝ × Icc (0 : ℝ) Real.pi → L × Icc (0 : ℝ) Real.pi) :=
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  filter_upwards [hopen.image_mem_nhds h] with q hq
  obtain ⟨z, hz, rfl⟩ := hq
  exact hz

/-- **A cone chart of `𝔢(L)` along the developing data near `E s`**: some `χ ∈ Δ.suspAtlas` and
`B ∈ Γ_p` with `χ [E s', τ] = B · [cos τ p + sin τ Δ.vlift s']` for `s'` near `s`. -/
theorem exists_suspChart_at (Δ : C.DevData) (s : ℝ) :
    ∃ χ ∈ Δ.suspAtlas, ∃ B : GammaP C.pt, ∃ O : Set ℝ, IsOpen O ∧ s ∈ O ∧
      ∀ s' ∈ O, ∀ τ : Icc (0 : ℝ) Real.pi, 0 < (τ : ℝ) → (τ : ℝ) < Real.pi →
        BiSusp.mk (Δ.E s') τ ∈ χ.source ∧
          χ (BiSusp.mk (Δ.E s') τ) = (B : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift s') τ := by
  letI := C.atlas
  obtain ⟨B, hB⟩ := Δ.dev s
  obtain ⟨eE, hsE, hEe⟩ := Δ.periodic.isCoveringMap.isLocalHomeomorph s
  set ch := chartAt (Link C.pt) (Δ.E s)
  set P : Set ℝ := {s' | s' ∈ eE.source ∧ Δ.E s' ∈ ch.source ∧ Δ.d s' = B • ch (Δ.E s')}
  have hP : P ∈ 𝓝 s := by
    refine Filter.inter_mem (eE.open_source.mem_nhds hsE) (Filter.inter_mem ?_ hB)
    exact Δ.periodic.isCoveringMap.continuous.continuousAt.preimage_mem_nhds
      (ch.open_source.mem_nhds (mem_chart_source _ _))
  set O := interior P
  have hO : IsOpen O := isOpen_interior
  have hsO : s ∈ O := mem_interior_iff_mem_nhds.2 hP
  have hOP : O ⊆ P := interior_subset
  set U := Δ.E '' O
  have hU : IsOpen U := Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap O hO
  have hUch : U ⊆ ch.source := by
    rintro _ ⟨s', hs', rfl⟩
    exact (hOP hs').2.1
  set c := ch.restrOpen U hU
  have hcs : c.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 hUch
  have hEsymm : ∀ s' ∈ O, eE.symm (Δ.E s') = s' := fun s' hs' => by
    rw [hEe]
    exact eE.left_inv (hOP hs').1
  have hUt : U ⊆ eE.target := by
    rintro _ ⟨s', hs', rfl⟩
    rw [hEe]
    exact eE.map_source (hOP hs').1
  set W : L → 𝕄 := fun σ' =>
    (((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (eE.symm σ'))
  have hW1 : ∀ s' ∈ O, W (Δ.E s') =
      (((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s') := fun s' hs' => by
    show (((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ.vlift (eE.symm (Δ.E s'))) = _
    rw [hEsymm s' hs']
  have hW : IsConeLift c W := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hcs]
      refine ((LinearMap.continuous_of_finiteDimensional
        ((((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp
          Δ.continuous_vlift).comp_continuousOn ?_
      exact eE.continuousOn_symm.mono hUt
    · intro σ' _
      exact tpMk_gammaP_ne_zero _ (Δ.tpMk_vlift_ne _)
    · intro σ' hσ'
      rw [hcs] at hσ'
      obtain ⟨s', hs', rfl⟩ := hσ'
      rw [hW1 s' hs', dirOf_gammaP _ _ (Δ.tpMk_vlift_ne s'), Δ.dirOf_vlift, (hOP hs').2.2,
        inv_smul_smul]
      rfl
  have hl : Δ.IsLiftOf c W := by
    intro σ' hσ'
    rw [hcs] at hσ'
    obtain ⟨s', hs', rfl⟩ := hσ'
    refine ⟨s', rfl, B⁻¹, ?_⟩
    filter_upwards [eE.open_source.mem_nhds (hOP hs').1] with s'' hs''
    show (((B⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ.vlift (eE.symm (Δ.E s''))) = _
    rw [hEe, eE.left_inv hs'']
  refine ⟨suspChart c W hW, ⟨c, W, hW, hl, rfl⟩, B⁻¹, O, hO, hsO, fun s' hs' τ h0 hπ => ⟨?_, ?_⟩⟩
  · exact ⟨(Δ.E s', τ), ⟨by rw [hcs]; exact ⟨s', hs', rfl⟩, h0, hπ⟩, rfl⟩
  · rw [suspChart_apply, BiSusp.mk, BiSusp.mk'_eq_mk, suspMap_mk, hW1 s' hs',
      smul_arcPt _ _ (Δ.tpMk_vlift_ne s')]

end Quotient

end DSApex

/-! ## 8. The inverse polar map on `𝔢(L)` -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

variable {t : DSTriangle} {i : Fin 3} {L : Type} [TopologicalSpace L]
  {cs : ChartedSpace (Link (t.vRay i)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}
  {Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData} {s₀ ε : ℝ}

theorem polarInv_fiber (hR : GoodRadius t i Δ s₀ ε) {z z' : ℝ × Icc (0 : ℝ) Real.pi}
    (h : BiSusp.mk (Δ.E z.1) z.2 = BiSusp.mk (Δ.E z'.1) z'.2) :
    polarInv Δ s₀ ε (z.1, z.2) = polarInv Δ s₀ ε (z'.1, z'.2) := by
  rcases BiSusp.mk_eq_mk.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h1
    rw [hn, polarInv_add_int, h2]
  · rw [h1, h2, polarInv_zero hR, polarInv_zero hR]
  · rw [h1, h2, polarInv_pi hR, polarInv_pi hR]

variable (Δ s₀ ε) in
/-- **The inverse polar map** `𝔢(L) → DSDouble`, `[E s, τ] ↦ polarInv (s, τ)`. -/
def apexInv (x : BiSusp L) : t.DSDouble :=
  polarInv Δ s₀ ε (((isQuotientMap_mkE Δ).surjective x).choose.1,
    ((isQuotientMap_mkE Δ).surjective x).choose.2)

theorem apexInv_mk (hR : GoodRadius t i Δ s₀ ε) (s : ℝ) (τ : Icc (0 : ℝ) Real.pi) :
    apexInv Δ s₀ ε (BiSusp.mk (Δ.E s) τ) = polarInv Δ s₀ ε (s, τ) := by
  have h := ((isQuotientMap_mkE Δ).surjective (BiSusp.mk (Δ.E s) τ)).choose_spec
  exact polarInv_fiber hR (z := ((isQuotientMap_mkE Δ).surjective _).choose) (z' := (s, τ)) h

theorem VertexPeriod.continuous_apexInv (hV : VertexPeriod t i Δ s₀)
    (hR : GoodRadius t i Δ s₀ ε) : Continuous (apexInv Δ s₀ ε) := by
  refine (isQuotientMap_mkE Δ).continuous_iff.2 ?_
  have : (apexInv Δ s₀ ε ∘ fun z : ℝ × Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E z.1) z.2) =
      fun z => polarInv Δ s₀ ε (z.1, (z.2 : ℝ)) := funext fun z => apexInv_mk hR z.1 z.2
  rw [this]
  exact (hV.continuous_polarInv hR).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- Every point of the closed tube `{ht ≤ ε}` is `[E s, τ]` with `s` in `[s₀, s₀ + 1)`. -/
theorem exists_rep (x : BiSusp L) :
    ∃ s ∈ Ico s₀ (s₀ + 1), ∃ τ : Icc (0 : ℝ) Real.pi, x = BiSusp.mk (Δ.E s) τ := by
  obtain ⟨σ, τ, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨s', rfl⟩ := Δ.periodic.surjective σ
  refine ⟨s₀ + Int.fract (s' - s₀), ⟨by linarith [Int.fract_nonneg (s' - s₀)],
    by linarith [Int.fract_lt_one (s' - s₀)]⟩, τ, ?_⟩
  rw [show s₀ + Int.fract (s' - s₀) = s' + ((-⌊s' - s₀⌋ : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring, Δ.periodic.add_int]

theorem apexInv_rep (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {s : ℝ}
    (hs : s ∈ Icc s₀ (s₀ + 1)) {τ : Icc (0 : ℝ) Real.pi} (hτ : (τ : ℝ) ≤ ε) :
    apexInv Δ s₀ ε (BiSusp.mk (Δ.E s) τ) =
      t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ) := by
  rw [apexInv_mk hR, hV.polarInv_eq hR hs ⟨τ.2.1, hτ⟩]

/-- **The side chart formula reads back the inverse polar map** on `[s₀, s₀ + 1)`. -/
theorem VertexPeriod.devRay_apexInv (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {s : ℝ} (hs : s ∈ Ico s₀ (s₀ + 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε) :
    t.devRay (i + 1) (t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ)) =
      arcPt (t.vRay i) (Δ.vlift s) τ := by
  have hs' : s ∈ Icc s₀ (s₀ + 1) := ⟨hs.1, hs.2.le⟩
  obtain ⟨hK, hi⟩ := hV.mem_Kv hR hs' hτ
  refine devRay_chartMap t hK ?_
  have hsin := sin_nonneg_of_mem hR hτ
  obtain ⟨c, hc, h1, h2, -⟩ := arcPt_vlift_coords (Δ := Δ) s hsin
  by_cases hk : 0 ≤ 𝐁 (t.n (i + 1)) (arcPt (t.vRay i) (Δ.vlift s) τ : 𝕄)
  · exact Or.inl hk
  right
  push Not at hk
  have hsinpos : 0 < Real.sin τ := by
    rcases hsin.lt_or_eq with h | h
    · exact h
    · rw [h1, ← h, zero_mul, mul_zero] at hk; exact absurd hk (lt_irrefl 0)
  have hvk : 𝐁 (t.n (i + 1)) (Δ.vlift s) < 0 := by
    rw [h1] at hk
    exact neg_of_mul_neg_right (neg_of_mul_neg_right hk hc.le) hsinpos.le
  have hsI : s ∈ Ioo s₀ (s₀ + 1) := ⟨lt_of_le_of_ne hs.1 fun h => by
    rw [← h] at hvk; exact absurd hV.nk_vlift₀ (not_lt.2 hvk.le), hs.2⟩
  intro j
  rcases SphTriangle.fin3_cases i j with rfl | rfl | rfl
  · exact hi
  · rw [minkB_n_rfold]; exact abs_pos.2 hk.ne
  · rw [h2]; exact mul_pos hc (mul_pos hsinpos (hV.Fw_vlift_pos hsI))

/-- **The inverse polar map is injective on the closed tube `{ht ≤ ε}`.** -/
theorem VertexPeriod.injOn_apexInv (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) :
    InjOn (apexInv Δ s₀ ε) {x | BiSusp.ht x ≤ ε} := by
  intro x hx x' hx' he
  obtain ⟨s, hs, τ, rfl⟩ := exists_rep (Δ := Δ) (s₀ := s₀) x
  obtain ⟨s', hs', τ', rfl⟩ := exists_rep (Δ := Δ) (s₀ := s₀) x'
  simp only [mem_setOf_eq, BiSusp.ht_mk] at hx hx'
  rw [apexInv_rep hV hR ⟨hs.1, hs.2.le⟩ hx, apexInv_rep hV hR ⟨hs'.1, hs'.2.le⟩ hx'] at he
  have hr := congrArg (t.devRay (i + 1)) he
  rw [hV.devRay_apexInv hR hs ⟨τ.2.1, hx⟩, hV.devRay_apexInv hR hs' ⟨τ'.2.1, hx'⟩] at hr
  have hπ : ε < Real.pi := hR.lt_pi
  have hw := VertexPeriod.tpMk_vlift (Δ := Δ) s
  have hw' := VertexPeriod.tpMk_vlift (Δ := Δ) s'
  rcases τ.2.1.lt_or_eq with h0 | h0
  · rcases τ'.2.1.lt_or_eq with h0' | h0'
    · have hd := dirOf_arcPt (t.vRay i) hw h0 (by linarith)
      rw [hr, dirOf_arcPt (t.vRay i) hw' h0' (by linarith), VertexPeriod.dirOf_vlift,
        VertexPeriod.dirOf_vlift] at hd
      have hss : s' = s := hV.inj ⟨hs'.1, hs'.2.le⟩ ⟨hs.1, hs.2.le⟩ hd
      subst hss
      have ht := arcAngle_arcPt (t.vRay i) hw h0 (by linarith)
      rw [hr, arcAngle_arcPt (t.vRay i) hw h0' (by linarith)] at ht
      rw [show τ = τ' from Subtype.ext ht.symm]
    · exfalso
      have := tpMk_arcPt_ne_zero (t.vRay i) hw h0 (by linarith)
      rw [hr, show (τ' : ℝ) = 0 from h0'.symm, arcPt_zero] at this
      exact this (tpMk_self _)
  · rcases τ'.2.1.lt_or_eq with h0' | h0'
    · exfalso
      have := tpMk_arcPt_ne_zero (t.vRay i) hw' h0' (by linarith)
      rw [← hr, show (τ : ℝ) = 0 from h0.symm, arcPt_zero] at this
      exact this (tpMk_self _)
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h0.symm, h0'.symm⟩))

end DSApex

/-! ## 9. A neighbourhood of the vertex, and the polar chart -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

variable {t : DSTriangle} {i : Fin 3} {L : Type} [TopologicalSpace L]
  {cs : ChartedSpace (Link (t.vRay i)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}
  {Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData} {s₀ ε : ℝ}

variable (Δ s₀ ε) in
/-- **A good neighbourhood of `v_i` in `HS²`**: open, off the side `i`, and where the angle from
`v_i` along every lift of the period is `< ε`. -/
structure GoodNbhd (O : Set (HS 2)) : Prop where
  isOpen : IsOpen O
  mem : t.vRay i ∈ O
  side : ∀ z ∈ O, 0 < 𝐁 (t.n i) (z : 𝕄)
  angle : ∀ z ∈ O, tpMk (t.vRay i) (z : 𝕄) ≠ 0 → ∀ s ∈ Icc s₀ (s₀ + 1),
    arcAngle (t.vRay i) z (Δ.vlift s) < ε

theorem exists_goodNbhd (hR : GoodRadius t i Δ s₀ ε) : ∃ O, GoodNbhd Δ s₀ ε O := by
  have hK : IsCompact (Icc s₀ (s₀ + 1)) := isCompact_Icc
  obtain ⟨sm, hsm, hmin⟩ := hK.exists_isMinOn (nonempty_Icc.2 (by linarith))
    (((continuous_tpMk (t.vRay i)).comp Δ.continuous_vlift).norm.continuousOn)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn Δ.continuous_vlift.continuousOn
  have hm : 0 < ‖tpMk (t.vRay i) (Δ.vlift sm)‖ :=
    norm_pos_iff.2 (VertexPeriod.tpMk_vlift (Δ := Δ) sm)
  have hev := eventually_arcAngle_lt (t.vRay i) hm hR.pos (M := M)
  have hev2 : ∀ᶠ y : HS 2 in 𝓝 (t.vRay i), 0 < 𝐁 (t.n i) (y : 𝕄) :=
    ((DSTriangle.continuous_minkB_fix _).comp continuous_subtype_val).continuousAt.eventually
      (lt_mem_nhds (minkB_n_vRay_self t i))
  obtain ⟨U, hU, hUp⟩ := (hev.and hev2).exists_mem
  obtain ⟨O, hOU, hO, hPO⟩ := mem_nhds_iff.1 hU
  refine ⟨O, ⟨hO, hPO, fun z hz => (hUp z (hOU hz)).2, fun z hz hz0 s hs => ?_⟩⟩
  exact (hUp z (hOU hz)).1 (Δ.vlift s) fun _ => ⟨hmin hs, hM s hs⟩

variable (t i) in
/-- The neighbourhood of the vertex `i` in the double whose unfoldings lie in `O`. -/
def nbhdN (O : Set (HS 2)) : Set t.DSDouble :=
  {y | t.fold y ∈ O ∧ ray (t.σ (i + 1) (t.foldV y)) ∈ O}

theorem isOpen_nbhdN {O : Set (HS 2)} (hO : IsOpen O) : IsOpen (nbhdN t i O) := by
  have hc : Continuous fun y : t.DSDouble => ray (t.σ (i + 1) (t.foldV y)) :=
    continuous_iff_continuousAt.2 fun y =>
      (continuousAt_ray ((LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y))).comp
        (f := fun y => t.σ (i + 1) (t.foldV y))
        ((t.continuous_σ (i + 1)).comp t.continuous_foldV).continuousAt
  exact (hO.preimage t.continuous_fold).inter (hO.preimage hc)

theorem vertex_mem_nbhdN {O : Set (HS 2)} (hO : t.vRay i ∈ O) : t.vertex i ∈ nbhdN t i O := by
  refine ⟨by rw [t.fold_vertex]; exact hO, ?_⟩
  rw [t.foldV_vertex, map_smul, t.σ_v (fin_ne_add_one i).symm, ← t.foldV_vertex]
  show t.fold (t.vertex i) ∈ O
  rw [t.fold_vertex]; exact hO

theorem devRay_mem_of_mem_nbhdN {O : Set (HS 2)} {y : t.DSDouble} (hy : y ∈ nbhdN t i O) :
    t.devRay (i + 1) y ∈ O := by
  unfold devRay
  split_ifs
  · exact hy.1
  · exact hy.2

theorem side_of_mem_nbhdN {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) {y : t.DSDouble}
    (hy : y ∈ nbhdN t i O) : 0 < 𝐁 (t.n i) (t.foldV y) := by
  have h := hO.side _ hy.1
  rw [fold, coe_ray (t.foldV_ne_zero y), minkB_smul_right] at h
  exact pos_of_mul_pos_right h (inv_nonneg.2 (norm_nonneg _))

/-- **Every point of the neighbourhood is read by the inverse polar map**, at height `< ε`. -/
theorem VertexPeriod.exists_preimage (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) {y : t.DSDouble} (hy : y ∈ nbhdN t i O) :
    ∃ x, BiSusp.ht x < ε ∧ apexInv Δ s₀ ε x = y := by
  by_cases hyv : y = t.vertex i
  · refine ⟨BiSusp.mk (Δ.E 0) ⟨0, le_rfl, Real.pi_pos.le⟩, by simpa using hR.pos, ?_⟩
    rw [apexInv_mk hR, polarInv_zero hR, hyv]
  set z := t.devRay (i + 1) y
  obtain ⟨hzK, hzy⟩ := chartMap_devRay t (i + 1) y
  have hzO : z ∈ O := devRay_mem_of_mem_nbhdN hy
  have hz0 : tpMk (t.vRay i) (z : 𝕄) ≠ 0 := by
    refine (tpMk_ne_zero_iff (t.vRay i)).2 ⟨fun h => hyv ?_, fun h => ?_⟩
    · have h' : t.devRay (i + 1) y = t.vRay i := h
      rw [← hzy, h', chartMap_vRay]
    · have := hO.side z hzO
      rw [h, coe_neg_sphere, Causal.Flat.minkB_neg_right] at this
      linarith [minkB_n_vRay_self t i]
  obtain ⟨a, ha, hF, -⟩ := Fv_dirOf t i hz0
  have hFz : 0 ≤ Fv t i (dirOf (t.vRay i) (z : 𝕄)) := by
    rw [hF]
    refine mul_nonneg ha.le ?_
    have := hzK.1
    rwa [fin_add_one_add_one] at this
  obtain ⟨s, hs, hds⟩ := hV.surj _ hFz
  have hw := VertexPeriod.tpMk_vlift (Δ := Δ) s
  have hdz : dirOf (t.vRay i) (z : 𝕄) = dirOf (t.vRay i) (Δ.vlift s) := by
    rw [VertexPeriod.dirOf_vlift, hds]
  obtain ⟨h0, hπ⟩ := arcAngle_mem (t.vRay i) hz0 hw
  have hlt : arcAngle (t.vRay i) z (Δ.vlift s) < ε := hO.angle z hzO hz0 s hs
  refine ⟨BiSusp.mk (Δ.E s) ⟨arcAngle (t.vRay i) z (Δ.vlift s), h0.le, hπ.le⟩, hlt, ?_⟩
  rw [apexInv_rep hV hR hs hlt.le, arcPt_arcAngle (t.vRay i) hz0 hw hdz, hzy]

variable (Δ s₀ ε) in
/-- The open tube about `p̄` mapped onto the neighbourhood. -/
def tubeV (O : Set (HS 2)) : Set (BiSusp L) :=
  {x | BiSusp.ht x < ε} ∩ apexInv Δ s₀ ε ⁻¹' nbhdN t i O

theorem VertexPeriod.isOpen_tubeV (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) : IsOpen (tubeV Δ s₀ ε O) :=
  (isOpen_lt BiSusp.continuous_ht continuous_const).inter
    ((isOpen_nbhdN hO.isOpen).preimage (hV.continuous_apexInv hR))

theorem tubeV_subset {O : Set (HS 2)} : tubeV Δ s₀ ε O ⊆ {x | BiSusp.ht x ≤ ε} :=
  fun x hx => show BiSusp.ht x ≤ ε from le_of_lt hx.1

theorem VertexPeriod.image_tubeV (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) :
    apexInv Δ s₀ ε '' tubeV Δ s₀ ε O = nbhdN t i O := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hV.exists_preimage hR hO hy
    exact ⟨x, ⟨hx, by rw [mem_preimage, hxy]; exact hy⟩, hxy⟩

theorem VertexPeriod.isOpenMap_apexInv (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) :
    IsOpenMap ((tubeV Δ s₀ ε O).restrict (apexInv Δ s₀ ε)) := by
  haveI : CompactSpace (BiSusp L) :=
    (GammaLinkCircle.mk (t.vRay i) cs hcs hL).suspHomeomorph.symm.compactSpace
  refine isOpenMap_restrict_of_isCompact
    (isClosed_le BiSusp.continuous_ht continuous_const).isCompact (hV.isOpen_tubeV hR hO)
    tubeV_subset (hV.continuous_apexInv hR).continuousOn ((hV.injOn_apexInv hR).mono tubeV_subset)
    (by rw [hV.image_tubeV hR hO]; exact isOpen_nbhdN hO.isOpen) ?_
  rintro x hxK hxV ⟨x', hx', he⟩
  exact hxV (hV.injOn_apexInv hR (tubeV_subset hx') hxK he ▸ hx')

variable (Δ s₀ ε) in
/-- **The inverse polar chart** `𝔢(L) ⇀ DSDouble`, from the open tube about `p̄` onto the
neighbourhood of the vertex `i`. -/
def apexPH (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {O : Set (HS 2)}
    (hO : GoodNbhd Δ s₀ ε O) : OpenPartialHomeomorph (BiSusp L) t.DSDouble :=
  haveI : Nonempty (BiSusp L) :=
    ⟨BiSusp.mk ((GammaLinkCircle.mk (t.vRay i) cs hcs hL).nonempty.some) ⟨0, le_rfl, Real.pi_pos.le⟩⟩
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (((hV.injOn_apexInv hR).mono tubeV_subset).toPartialEquiv _ _)
    (hV.continuous_apexInv hR).continuousOn (hV.isOpenMap_apexInv hR hO) (hV.isOpen_tubeV hR hO)

theorem apexPH_source (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {O : Set (HS 2)}
    (hO : GoodNbhd Δ s₀ ε O) : (apexPH Δ s₀ ε hV hR hO).source = tubeV Δ s₀ ε O := rfl

theorem apexPH_target (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {O : Set (HS 2)}
    (hO : GoodNbhd Δ s₀ ε O) : (apexPH Δ s₀ ε hV hR hO).target = nbhdN t i O :=
  hV.image_tubeV hR hO

theorem apexPH_apply (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {O : Set (HS 2)}
    (hO : GoodNbhd Δ s₀ ε O) (x : BiSusp L) : apexPH Δ s₀ ε hV hR hO x = apexInv Δ s₀ ε x := rfl

end DSApex

/-! ## 10. The polar chart is an HS-isomorphism: the vertex is the apex `p̄` -/

namespace DSApex

open DSTriangle Causal.Flat DSCircles

section Double

variable (t : DSTriangle)

theorem mem_U_chartMap {k l : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.chartMap k r ∈ t.U l ↔
      0 < minkB (t.n (l + 1)) (t.rfold k r) ∧ 0 < minkB (t.n (l + 2)) (t.rfold k r) := by
  have hx := inv_pos.2 (t.rfold_x_pos hr)
  simp only [U, mem_setOf_eq, t.foldV_chartMap hr, minkB_smul_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pos_of_mul_pos_right h1 hx.le, pos_of_mul_pos_right h2 hx.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hx h1, mul_pos hx h2⟩

theorem height_chartMap_nonneg {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k)
    (h : 0 ≤ minkB (t.n k) r) : 0 ≤ t.height (t.chartMap k r) := by
  rw [t.height_chartMap hr, hv, if_pos h]; exact Real.sqrt_nonneg _

theorem height_chartMap_neg {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k)
    (h : minkB (t.n k) r < 0) (hin : ∀ j, 0 < minkB (t.n j) (t.rfold k r)) :
    t.height (t.chartMap k r) < 0 := by
  have hx := t.rfold_x_pos hr
  have hlt : ‖t.wv k r‖ < 1 := by
    rw [wv, t.norm_eK_lt_iff]
    intro j
    rw [kx_affOf hx.ne', minkB_smul_right]
    exact mul_pos (inv_pos.2 hx) (hin j)
  have hsq : 0 < √(1 - ‖t.wv k r‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg (t.wv k r)])
  rw [t.height_chartMap hr, hv, if_neg (not_le.2 h)]
  linarith

theorem devK_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Vv k) : t.devK k (t.chartMap k r) = r :=
  (t.chartPH k).left_inv hr

/-- On the upper copy the side chart `l` reads the inverse side chart `k` back. -/
theorem devK_chartMap_of_nonneg {k l : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k)
    (hU : t.chartMap k r ∈ t.U l) (h : 0 ≤ minkB (t.n k) r) : t.devK l (t.chartMap k r) = r := by
  rw [t.devK_apply hU, devRay, if_pos (height_chartMap_nonneg t hr h), t.foldV_chartMap hr,
    t.rfold_of_nonneg h]
  exact ray_smul_coe (inv_pos.2 (by have := t.rfold_x_pos hr; rwa [t.rfold_of_nonneg h] at this)) r

theorem chg_mul_g (i : Fin 3) : t.chg (i + 1) (i + 2) * t.g i = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  show t.σ (i + 2) (t.σ (i + 1) (t.σ (i + 1) (t.σ (i + 2) x))) = x
  rw [t.σ_σ, t.σ_σ]

end Double

variable {t : DSTriangle} {i : Fin 3} {L : Type} [TopologicalSpace L]
  {cs : ChartedSpace (Link (t.vRay i)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}
  {Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData} {s₀ ε : ℝ}

/-- Below the side `i + 1` the point of the period is over the open triangle. -/
theorem VertexPeriod.interior_of_neg (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {s : ℝ} (hs : s ∈ Ico s₀ (s₀ + 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) ε)
    (hk : 𝐁 (t.n (i + 1)) (arcPt (t.vRay i) (Δ.vlift s) τ : 𝕄) < 0) :
    ∀ j, 0 < 𝐁 (t.n j) (t.rfold (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ)) := by
  have hs' : s ∈ Icc s₀ (s₀ + 1) := ⟨hs.1, hs.2.le⟩
  obtain ⟨-, hi⟩ := hV.mem_Kv hR hs' hτ
  have hsin := sin_nonneg_of_mem hR hτ
  obtain ⟨c, hc, h1, h2, -⟩ := arcPt_vlift_coords (Δ := Δ) s hsin
  have hsinpos : 0 < Real.sin τ := by
    rcases hsin.lt_or_eq with h | h
    · exact h
    · rw [h1, ← h, zero_mul, mul_zero] at hk; exact absurd hk (lt_irrefl 0)
  have hvk : 𝐁 (t.n (i + 1)) (Δ.vlift s) < 0 := by
    rw [h1] at hk
    exact neg_of_mul_neg_right (neg_of_mul_neg_right hk hc.le) hsinpos.le
  have hsI : s ∈ Ioo s₀ (s₀ + 1) := ⟨lt_of_le_of_ne hs.1 fun h => by
    rw [← h] at hvk; exact absurd hV.nk_vlift₀ (not_lt.2 hvk.le), hs.2⟩
  intro j
  rcases SphTriangle.fin3_cases i j with rfl | rfl | rfl
  · exact hi
  · rw [minkB_n_rfold]; exact abs_pos.2 hk.ne
  · rw [h2]; exact mul_pos hc (mul_pos hsinpos (hV.Fw_vlift_pos hsI))

variable (Δ s₀ ε) in
/-- **The polar chart at the vertex `i`**: the inverse of `apexPH`, from the neighbourhood of the
vertex onto the open tube about `p̄`. -/
def apexChart (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {O : Set (HS 2)}
    (hO : GoodNbhd Δ s₀ ε O) : OpenPartialHomeomorph t.DSDouble (BiSusp L) :=
  (apexPH Δ s₀ ε hV hR hO).symm

theorem VertexPeriod.north_mem_tubeV (_hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) :
    BiSusp.mk (Δ.E s₀) ⟨0, le_rfl, Real.pi_pos.le⟩ ∈ tubeV Δ s₀ ε O ∧
      apexInv Δ s₀ ε (BiSusp.mk (Δ.E s₀) ⟨0, le_rfl, Real.pi_pos.le⟩) = t.vertex i := by
  have h : apexInv Δ s₀ ε (BiSusp.mk (Δ.E s₀) ⟨0, le_rfl, Real.pi_pos.le⟩) = t.vertex i := by
    rw [apexInv_mk hR, polarInv_zero hR]
  refine ⟨⟨?_, ?_⟩, h⟩
  · show BiSusp.ht (BiSusp.mk _ _) < ε
    rw [BiSusp.ht_mk]; exact hR.pos
  · rw [mem_preimage, h]; exact vertex_mem_nbhdN hO.mem

/-- **The polar chart is an HS-isomorphism** from a neighbourhood of the vertex `i` of the double
onto the open tube about `p̄` in `𝔢(L)`: on the upper copy and below the seam it reads as the side
chart `i + 1`, at the seam as the side chart `i + 2`, each time up to one element of `Γ_{v_i}`. -/
theorem VertexPeriod.isIso_apexChart (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε)
    {O : Set (HS 2)} (hO : GoodNbhd Δ s₀ ε O) :
    t.dsDoubleStructure.IsIso Δ.suspStructure (apexChart Δ s₀ ε hV hR hO) := by
  set Φ := apexPH Δ s₀ ε hV hR hO with hΦ
  have hsrc : (apexChart Δ s₀ ε hV hR hO).source = nbhdN t i O := apexPH_target hV hR hO
  have hinv : ∀ y ∈ nbhdN t i O, apexInv Δ s₀ ε (apexChart Δ s₀ ε hV hR hO y) = y := fun y hy =>
    Φ.right_inv (by rw [apexPH_target hV hR hO]; exact hy)
  have hmem : ∀ y ∈ nbhdN t i O, apexChart Δ s₀ ε hV hR hO y ∈ tubeV Δ s₀ ε O := fun y hy =>
    Φ.map_target (by rw [apexPH_target hV hR hO]; exact hy)
  obtain ⟨hx₀V, hx₀⟩ := hV.north_mem_tubeV hR hO
  have hπ := hR.lt_pi
  refine SingularHSStructure.isIso_of_exists_chart (fun y hy => ?_) (fun y hy hyA => ?_)
  · rw [hsrc] at hy
    have hxV := hmem y hy
    have hxy := hinv y hy
    set x := apexChart Δ s₀ ε hV hR hO y
    show x ∈ BiSusp.poles L ↔ y ∈ range t.vertex
    constructor
    · rintro (h0 | h0)
      · obtain ⟨σ, τ, hστ⟩ := BiSusp.mk_surjective x
        have hx : x = BiSusp.mk (Δ.E s₀) ⟨0, le_rfl, Real.pi_pos.le⟩ := by
          rw [← hστ] at h0 ⊢
          exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h0, rfl⟩))
        refine ⟨i, ?_⟩
        rw [← hxy, hx, hx₀]
      · exfalso; have := hxV.1; simp only [mem_setOf_eq] at this; linarith
    · rintro ⟨j, rfl⟩
      have hji : j = i := by
        by_contra hji
        have h := side_of_mem_nbhdN hO hy
        rw [t.minkB_foldV_vertex, t.n_v j i (Ne.symm hji), mul_zero] at h
        exact lt_irrefl 0 h
      subst hji
      have : x = BiSusp.mk (Δ.E s₀) ⟨0, le_rfl, Real.pi_pos.le⟩ :=
        hV.injOn_apexInv hR (tubeV_subset hxV) (tubeV_subset hx₀V) (by rw [hxy, hx₀])
      left
      rw [this, BiSusp.ht_mk]
  · rw [hsrc] at hy
    have hxV := hmem y hy
    have hxy := hinv y hy
    set x := apexChart Δ s₀ ε hV hR hO y with hx_def
    obtain ⟨s, hs, τ, hxr⟩ := exists_rep (Δ := Δ) (s₀ := s₀) x
    have hτε : (τ : ℝ) < ε := by have := hxV.1; rw [hxr] at this; simpa using this
    have hτ0 : 0 < (τ : ℝ) := by
      rcases τ.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hyA
        refine ⟨i, ?_⟩
        rw [← hxy, hxr, apexInv_mk hR, show (τ : ℝ) = 0 from h.symm, polarInv_zero hR]
    have hτπ : (τ : ℝ) < Real.pi := by linarith
    obtain ⟨χ, hχ, B, Oo, hOo, hsOo, hχp⟩ := exists_suspChart_at Δ s
    have hyx : y = t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ) := by
      rw [← hxy, hxr, apexInv_rep hV hR ⟨hs.1, hs.2.le⟩ hτε.le]
    -- the transfer from `ℝ × [0, π]` to a neighbourhood of `y`
    have transfer : ∀ e : OpenPartialHomeomorph t.DSDouble (HS 2),
        (∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, τ),
          χ (BiSusp.mk (Δ.E z.1) z.2) = (B : Causal.Flat.lorentz 2) •
            e (apexInv Δ s₀ ε (BiSusp.mk (Δ.E z.1) z.2))) →
        ∀ᶠ y' in 𝓝 y, χ (apexChart Δ s₀ ε hV hR hO y') =
          (B : Causal.Flat.lorentz 2) • e y' := by
      intro e he
      have h1 := eventually_mkE Δ
        (Q := fun x => χ x = (B : Causal.Flat.lorentz 2) • e (apexInv Δ s₀ ε x)) hτ0 hτπ he
      rw [← hxr] at h1
      have hc : ContinuousAt (apexChart Δ s₀ ε hV hR hO) y :=
        (apexChart Δ s₀ ε hV hR hO).continuousAt (by rw [hsrc]; exact hy)
      filter_upwards [hc.eventually h1, (isOpen_nbhdN hO.isOpen).mem_nhds hy] with y' h1' h2'
      rw [h1', hinv y' h2']
    have hev0 : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, τ),
        z.1 ∈ Oo ∧ 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < ε := by
      have hc : Continuous fun z : ℝ × Icc (0 : ℝ) Real.pi => (z.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hOo.mem_nhds hsOo),
        hc.continuousAt.preimage_mem_nhds (lt_mem_nhds hτ0),
        hc.continuousAt.preimage_mem_nhds (gt_mem_nhds hτε)] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    rcases hs.1.lt_or_eq with hs₀ | hs₀
    · -- inside the period: the side chart `i + 1`
      have hsI : s ∈ Ioo s₀ (s₀ + 1) := ⟨hs₀, hs.2⟩
      have hrV := hV.mem_Vv hR hsI ⟨hτ0, hτε.le⟩
      refine ⟨t.devK (i + 1), ⟨i + 1, rfl⟩, ?_, χ, hχ, ?_, B, transfer _ ?_⟩
      · rw [t.devK_source, hyx]
        exact (t.chartMap_mem_U_of_mem_Kv (t.Vv_subset_Kv _ hrV)).2 hrV
      · rw [hxr]; exact (hχp s hsOo τ hτ0 hτπ).1
      · have hIoo : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, τ), z.1 ∈ Ioo s₀ (s₀ + 1) :=
          continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hsI)
        filter_upwards [hev0, hIoo] with z ⟨h1, h2, h3⟩ h4
        rw [(hχp z.1 h1 z.2 h2 (by linarith)).2, apexInv_rep hV hR ⟨h4.1.le, h4.2.le⟩ h3.le,
          devK_chartMap t (hV.mem_Vv hR h4 ⟨h2, h3.le⟩)]
    · -- at the seam: the side chart `i + 2`
      have hs₀' : s = s₀ := hs₀.symm
      subst hs₀'
      have hk₀ := hV.nk_vlift₀
      have hk₁ := hV.nk_vlift₁
      have hW₁ : ∀ᶠ s' in 𝓝 s, 0 < 𝐁 (t.n (i + 1)) (Δ.vlift s') :=
        ((DSTriangle.continuous_minkB_fix _).comp Δ.continuous_vlift).continuousAt.eventually
          (lt_mem_nhds hk₀)
      have hW₂ : ∀ᶠ s' in 𝓝 s, 𝐁 (t.n (i + 1)) (Δ.vlift (s' + 1)) < 0 :=
        ((DSTriangle.continuous_minkB_fix _).comp (Δ.continuous_vlift.comp
          (continuous_add_const 1))).continuousAt.eventually (gt_mem_nhds hk₁)
      have hW₃ : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo (s - 1) (s + 1) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      -- the value of the side chart `i + 2` along the period near the seam
      have key : ∀ s' τ', s' ∈ Ioo (s - 1) (s + 1) → 0 < 𝐁 (t.n (i + 1)) (Δ.vlift s') →
          𝐁 (t.n (i + 1)) (Δ.vlift (s' + 1)) < 0 → 0 < τ' → τ' < ε →
          ∀ τ'' : Icc (0 : ℝ) Real.pi, (τ'' : ℝ) = τ' →
          apexInv Δ s ε (BiSusp.mk (Δ.E s') τ'') ∈ t.U (i + 2) ∧
            t.devK (i + 2) (apexInv Δ s ε (BiSusp.mk (Δ.E s') τ'')) =
              arcPt (t.vRay i) (Δ.vlift s') τ' := by
        intro s' τ' hs' hp hn h0 h1 τ'' hτ''
        have hsin : 0 < Real.sin τ' := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
        rcases le_or_gt s s' with hss | hss
        · -- on the upper side of the seam
          have hsI : s' ∈ Ico s (s + 1) := ⟨hss, hs'.2⟩
          rw [apexInv_rep hV hR ⟨hsI.1, hsI.2.le⟩ (by rw [hτ'']; exact h1.le), hτ'']
          obtain ⟨hK, hi⟩ := hV.mem_Kv hR ⟨hsI.1, hsI.2.le⟩ ⟨h0.le, h1.le⟩
          obtain ⟨c, hc, e1, -, -⟩ := arcPt_vlift_coords (Δ := Δ) s' hsin.le
          have hk : 0 < 𝐁 (t.n (i + 1)) (arcPt (t.vRay i) (Δ.vlift s') τ' : 𝕄) := by
            rw [e1]; exact mul_pos hc (mul_pos hsin hp)
          have hU : t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s') τ') ∈ t.U (i + 2) := by
            rw [mem_U_chartMap t hK, fin_add_two_add_one, fin_add_two_add_two,
              t.rfold_of_nonneg hk.le]
            refine ⟨?_, hk⟩
            have := hi; rwa [t.rfold_of_nonneg hk.le] at this
          exact ⟨hU, devK_chartMap_of_nonneg t hK hU hk.le⟩
        · -- on the lower side of the seam: one period later, below the side `i + 1`
          have hsI : s' + 1 ∈ Ioo s (s + 1) := ⟨by linarith [hs'.1], by linarith⟩
          rw [show Δ.E s' = Δ.E (s' + 1) from (Δ.periodic.add_one s').symm,
            apexInv_rep hV hR ⟨hsI.1.le, hsI.2.le⟩ (by rw [hτ'']; exact h1.le), hτ'']
          set r := arcPt (t.vRay i) (Δ.vlift (s' + 1)) τ'
          obtain ⟨c, hc, e1, -, -⟩ := arcPt_vlift_coords (Δ := Δ) (s' + 1) hsin.le
          have hk : 𝐁 (t.n (i + 1)) (r : 𝕄) < 0 := by
            rw [e1]; exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hsin hn)
          have hin := hV.interior_of_neg hR ⟨hsI.1.le, hsI.2⟩ ⟨h0.le, h1.le⟩ hk
          have hrV := hV.mem_Vv hR hsI ⟨h0, h1.le⟩
          have hK := t.Vv_subset_Kv _ hrV
          have hUk : t.chartMap (i + 1) r ∈ t.U (i + 1) :=
            (t.chartMap_mem_U_of_mem_Kv hK).2 hrV
          have hUl : t.chartMap (i + 1) r ∈ t.U (i + 2) := by
            rw [mem_U_chartMap t hK, fin_add_two_add_one, fin_add_two_add_two]
            exact ⟨hin i, hin (i + 1)⟩
          refine ⟨hUl, ?_⟩
          rw [t.devK_eq_of_height_neg hUk hUl (height_chartMap_neg t hK hk hin),
            devK_chartMap t hrV]
          have hr : r = (t.g i : Causal.Flat.lorentz 2) • arcPt (t.vRay i) (Δ.vlift s') τ' := by
            show arcPt (t.vRay i) (Δ.vlift (s' + 1)) τ' =
              ((t.gP i : GammaP (t.vRay i)) : Causal.Flat.lorentz 2) •
                arcPt (t.vRay i) (Δ.vlift s') τ'
            rw [smul_arcPt (t.vRay i) (t.gP i) (VertexPeriod.tpMk_vlift (Δ := Δ) s'),
              Δ.vlift_add_one, hV.hol]
          rw [show arcPt (t.vRay i) (Δ.vlift (s' + 1)) τ' =
            (t.g i : Causal.Flat.lorentz 2) • arcPt (t.vRay i) (Δ.vlift s') τ' from hr,
            ← mul_smul, chg_mul_g, one_smul]
      have hy2 := key s τ ⟨by linarith, by linarith⟩ hk₀ hk₁ hτ0 hτε τ rfl
      rw [← hxr, hxy] at hy2
      refine ⟨t.devK (i + 2), ⟨i + 2, rfl⟩, by rw [t.devK_source]; exact hy2.1, χ, hχ, ?_, B,
        transfer _ ?_⟩
      · rw [hxr]; exact (hχp s hsOo τ hτ0 hτπ).1
      · have hW : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, τ),
            0 < 𝐁 (t.n (i + 1)) (Δ.vlift z.1) ∧ 𝐁 (t.n (i + 1)) (Δ.vlift (z.1 + 1)) < 0 ∧
              z.1 ∈ Ioo (s - 1) (s + 1) :=
          (continuous_fst.continuousAt (x := ((s, τ) : ℝ × Icc (0 : ℝ) Real.pi))).eventually
            (p := fun s' => 0 < 𝐁 (t.n (i + 1)) (Δ.vlift s') ∧
              𝐁 (t.n (i + 1)) (Δ.vlift (s' + 1)) < 0 ∧ s' ∈ Ioo (s - 1) (s + 1))
            (hW₁.and (hW₂.and hW₃))
        filter_upwards [hev0, hW] with z ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        rw [(hχp z.1 h1 z.2 h2 (by linarith)).2, (key z.1 z.2 h6 h4 h5 h2 h3 z.2 rfl).2]

/-- **The vertex `i` is the apex `p̄` of the suspension of the vertex link** (`IsApexLink`). -/
theorem VertexPeriod.isApexLink (hV : VertexPeriod t i Δ s₀) :
    t.dsDoubleStructure.IsApexLink (t.vertex i) (GammaLinkCircle.mk (t.vRay i) cs hcs hL) := by
  obtain ⟨ε, hR⟩ := exists_goodRadius t i Δ s₀
  obtain ⟨O, hO⟩ := exists_goodNbhd hR
  obtain ⟨hx₀V, hx₀⟩ := hV.north_mem_tubeV hR hO
  refine ⟨Δ, apexChart Δ s₀ ε hV hR hO, ?_, hV.isIso_apexChart hR hO, ?_⟩
  · rw [apexChart, OpenPartialHomeomorph.symm_source, apexPH_target hV hR hO]
    exact vertex_mem_nbhdN hO.mem
  · have h := (apexPH Δ s₀ ε hV hR hO).left_inv hx₀V
    rw [apexPH_apply, hx₀] at h
    rw [apexChart, h, BiSusp.ht_mk]

end DSApex


/-! ## 11. From the vertex circles to the apex links -/

namespace DSApex

open DSTriangle DSCircles

variable (t : DSTriangle) (i : Fin 3) {L : Type} [TopologicalSpace L]
  {cs : ChartedSpace (Link (t.vRay i)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}

/-- **A lifted developing pair running once over the doubled wedge gives a `VertexPeriod`**,
reversing the developing data when the holonomy is `g_i⁻¹`. -/
theorem exists_vertexPeriod {θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ} {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}
    {ρ : GammaP (t.vRay i)} {s₀ : ℝ}
    (hD : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E D f)
    (hf : ∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x)
    (h2 : D (s₀ + 1) < D s₀ + 2)
    (hends : (ρ = t.gP i ∧ linkCover (t.vRay i) θ (D s₀) = t.vtxDir i ∧
        linkCover (t.vRay i) θ (D (s₀ + 1)) = t.gP i • t.vtxDir i) ∨
      (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ (D s₀) = t.gP i • t.vtxDir i ∧
        linkCover (t.vRay i) θ (D (s₀ + 1)) = t.vtxDir i))
    (hcross : ∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) :
    ∃ (Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData) (s₁ : ℝ),
      VertexPeriod t i Δ s₁ := by
  obtain ⟨hE, hDc, hDm, hdev, hDf⟩ := hD
  have hρ : ∀ s, linkCover (t.vRay i) θ (D (s + 1)) = ρ • linkCover (t.vRay i) θ (D s) :=
    fun s => by rw [hDf, hf]
  obtain ⟨Δ₀, -, hd, hhol⟩ := exists_devData (GammaLinkCircle.mk (t.vRay i) cs hcs hL) hE hdev
    (d := fun s => linkCover (t.vRay i) θ (D s)) hρ
  obtain ⟨hinj, hpos, hsurj⟩ := period_spec t i hDc hDm h2 (by
    rcases hends with ⟨-, h1, h3⟩ | ⟨-, h1, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩) hcross
  rcases hends with ⟨hρg, h1, -⟩ | ⟨hρg, -, h3⟩
  · refine ⟨Δ₀, s₀, ⟨by rw [hhol, hρg], by rw [hd]; exact h1, by rw [hd]; exact hinj,
      fun s hs => by rw [hd]; exact hpos s hs, fun u hu => ?_⟩⟩
    obtain ⟨s, hs, hsu⟩ := hsurj u hu
    exact ⟨s, hs, by rw [hd]; exact hsu⟩
  · have hdr : ∀ s, Δ₀.rev.d s = linkCover (t.vRay i) θ (D (-s)) := fun s => by
      show Δ₀.d (-s) = _; rw [hd]
    have hneg : ∀ s, s ∈ Icc (-(s₀ + 1)) (-(s₀ + 1) + 1) ↔ -s ∈ Icc s₀ (s₀ + 1) := fun s => by
      simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    have hnegO : ∀ s, s ∈ Ioo (-(s₀ + 1)) (-(s₀ + 1) + 1) ↔ -s ∈ Ioo s₀ (s₀ + 1) := fun s => by
      simp only [mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    refine ⟨Δ₀.rev, -(s₀ + 1), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · show Δ₀.hol⁻¹ = _; rw [hhol, hρg, inv_inv]
    · rw [hdr, neg_neg]; exact h3
    · intro a ha b hb he
      rw [hdr, hdr] at he
      have := hinj ((hneg a).1 ha) ((hneg b).1 hb) he
      linarith
    · intro s hs
      rw [hdr]; exact hpos _ ((hnegO s).1 hs)
    · intro u hu
      obtain ⟨s, hs, hsu⟩ := hsurj u hu
      refine ⟨-s, (hneg _).2 (by rwa [neg_neg]), ?_⟩
      rw [hdr, neg_neg]; exact hsu

/-- **The polar reading of the chart** (the target's « polar map »): every point `y` of the
neighbourhood of the vertex goes to `[E s, τ]`, `s` in the period, `τ < ε`, where `[cos τ v_i +
sin τ Δ.vlift s]` is the unfolded point `devRay (i + 1) y` (the side chart `i + 1`: the fold on
the upper copy, `σ_{i+1} ∘ fold` on the lower one); off the vertex, `Δ.d s` is its direction from
`v_i` and `τ` its arc angle. -/
theorem VertexPeriod.apexChart_polar {t : DSTriangle} {i : Fin 3} {L : Type} [TopologicalSpace L]
    {cs : ChartedSpace (Link (t.vRay i)) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))} {hL : IsCircle L}
    {Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData} {s₀ ε : ℝ}
    (hV : VertexPeriod t i Δ s₀) (hR : GoodRadius t i Δ s₀ ε) {O : Set (HS 2)}
    (hO : GoodNbhd Δ s₀ ε O) {y : t.DSDouble} (hy : y ∈ (apexChart Δ s₀ ε hV hR hO).source) :
    ∃ s ∈ Ico s₀ (s₀ + 1), ∃ τ : Icc (0 : ℝ) Real.pi, (τ : ℝ) < ε ∧
      apexChart Δ s₀ ε hV hR hO y = BiSusp.mk (Δ.E s) τ ∧
      t.devRay (i + 1) y = arcPt (t.vRay i) (Δ.vlift s) τ ∧
      (y ≠ t.vertex i → 0 < (τ : ℝ) ∧ dirOf (t.vRay i) (t.devRay (i + 1) y : 𝕄) = Δ.d s ∧
        arcAngle (t.vRay i) (t.devRay (i + 1) y) (Δ.vlift s) = τ) := by
  have hy' : y ∈ (apexPH Δ s₀ ε hV hR hO).target := hy
  have hxV : apexChart Δ s₀ ε hV hR hO y ∈ tubeV Δ s₀ ε O :=
    (apexPH Δ s₀ ε hV hR hO).map_target hy'
  have hxy : apexInv Δ s₀ ε (apexChart Δ s₀ ε hV hR hO y) = y :=
    (apexPH Δ s₀ ε hV hR hO).right_inv hy'
  obtain ⟨s, hs, τ, hxr⟩ := exists_rep (Δ := Δ) (s₀ := s₀) (apexChart Δ s₀ ε hV hR hO y)
  have hτε : (τ : ℝ) < ε := by have := hxV.1; rw [hxr] at this; simpa using this
  have hyr : y = t.chartMap (i + 1) (arcPt (t.vRay i) (Δ.vlift s) τ) := by
    rw [← hxy, hxr, apexInv_rep hV hR ⟨hs.1, hs.2.le⟩ hτε.le]
  have hdev : t.devRay (i + 1) y = arcPt (t.vRay i) (Δ.vlift s) τ := by
    rw [hyr, hV.devRay_apexInv hR hs ⟨τ.2.1, hτε.le⟩]
  refine ⟨s, hs, τ, hτε, hxr, hdev, fun hyv => ?_⟩
  have hw := VertexPeriod.tpMk_vlift (Δ := Δ) s
  have hτ0 : 0 < (τ : ℝ) := by
    rcases τ.2.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hyv
      rw [hyr, show (τ : ℝ) = 0 from h.symm, arcPt_zero, chartMap_vRay]
  have hπ : (τ : ℝ) < Real.pi := by linarith [hR.lt_pi]
  refine ⟨hτ0, ?_, ?_⟩
  · rw [hdev, dirOf_arcPt (t.vRay i) hw hτ0 hπ, VertexPeriod.dirOf_vlift]
  · rw [hdev, arcAngle_arcPt (t.vRay i) hw hτ0 hπ]

end DSApex

namespace DSTriangle

open DSApex DSCircles

variable (t : DSTriangle)

/-- **A vertex whose two sides lie in one time cone is the apex of a BTZ-like link** (N52 § 1,
step (c2)): the circle of `GX.DSTriangle.exists_vertexCircle_sameCone` is a link at `p̄` of the
vertex `i` of the double (`IsApexLink`); `.btzFuture` when the cone is past, `.btzPast` when it is
future, positive in both readings. -/
theorem exists_isApexLink_sameCone (i : Fin 3) {K : Set (Link (t.vRay i))}
    (hK : K = dsPastDirs (t.vRay i) ∨ K = dsFutureDirs (t.vRay i))
    (hd : t.vtxDir i ∈ K) (hd' : t.vtxDir' i ∈ K) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      t.dsDoubleStructure.IsApexLink (t.vertex i) C ∧
      (K = dsPastDirs (t.vRay i) → C.HasType .btzFuture) ∧
      (K = dsFutureDirs (t.vRay i) → C.HasType .btzPast) ∧ C.IsPositive ∧ C.IsPositiveGlue := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, ρ, s₀, -, hD, hf, -, -, hfix, hends, -, hcross, h1, h2,
    hpos, hglue⟩ := t.exists_vertexCircle_sameCone i hK hd hd'
  have hlt : D (s₀ + 1) < D s₀ + 2 := by
    have := GTilde.apply_lt_delta_of_fixed hfix (D s₀)
    rw [GTilde.delta_apply] at this
    rw [hD.2.2.2.2]; linarith
  obtain ⟨Δ, s₁, hV⟩ := exists_vertexPeriod t i hD hf hlt hends hcross
  exact ⟨L, inferInstance, _, hV.isApexLink, h1, h2, hpos, hglue⟩

/-- **A vertex whose two sides lie in opposite time cones is the apex of a tachyon** (N52 § 1–2,
step (c2)): the wedge link of `GX.DSTriangle.exists_vertexCircle_oppCone` is a link at `p̄` of the
vertex `i` of the double; a space-like singularity of degree `2`, library-negative, positive of
record (`IsPositiveGlue`, DEC-250 (b)). -/
theorem exists_isApexLink_oppCone (i : Fin 3) {K K' : Set (Link (t.vRay i))}
    (hK : (K = dsPastDirs (t.vRay i) ∧ K' = dsFutureDirs (t.vRay i)) ∨
      (K = dsFutureDirs (t.vRay i) ∧ K' = dsPastDirs (t.vRay i)))
    (hd : t.vtxDir i ∈ K) (hd' : t.vtxDir' i ∈ K') :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      t.dsDoubleStructure.IsApexLink (t.vertex i) C ∧
      C.HasType (.spacelike false 2) ∧ C.IsSpacelikeNegative ∧ C.IsPositiveGlue ∧
      ¬ C.IsSpacelikePositive ∧ ¬ C.IsPositive := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, g, ρ, a, b, s₀, -, hD, hf, -, hab, -, -, hs₀, hs₁, -, -,
    -, -, hends, -, hcross, htype, hneg, hglue, hnpos, hnP⟩ :=
    t.exists_vertexCircle_oppCone i hK hd hd'
  have hlt : D (s₀ + 1) < D s₀ + 2 := by rw [hs₀, hs₁]; linarith
  have hends' : (ρ = t.gP i ∧ linkCover (t.vRay i) θ (D s₀) = t.vtxDir i ∧
        linkCover (t.vRay i) θ (D (s₀ + 1)) = t.gP i • t.vtxDir i) ∨
      (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ (D s₀) = t.gP i • t.vtxDir i ∧
        linkCover (t.vRay i) θ (D (s₀ + 1)) = t.vtxDir i) := by
    rw [hs₀, hs₁, show a + 2 = a + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul]
    rcases hends with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact Or.inl ⟨e1, e3, e2⟩
    · exact Or.inr ⟨e1, e3, e2⟩
  obtain ⟨Δ, s₁, hV⟩ := exists_vertexPeriod t i hD hf hlt hends' hcross
  exact ⟨L, inferInstance, _, hV.isApexLink, htype, hneg, hglue, hnpos, hnP⟩

/-- **Every vertex carries a `VertexPeriod`** (the hypotheses of `VertexPeriod.isApexLink`, as a
Lean term at every vertex of every de Sitter triangle, the kite included). -/
theorem exists_vertexPeriod_at (i : Fin 3) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (t.vRay i)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))) (hL : IsCircle L)
      (Δ : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).DevData) (s₀ : ℝ),
      VertexPeriod t i Δ s₀ := by
  have key : (∃ K : Set (Link (t.vRay i)),
      (K = dsPastDirs (t.vRay i) ∨ K = dsFutureDirs (t.vRay i)) ∧
        t.vtxDir i ∈ K ∧ t.vtxDir' i ∈ K) ∨
      (∃ K K' : Set (Link (t.vRay i)),
        ((K = dsPastDirs (t.vRay i) ∧ K' = dsFutureDirs (t.vRay i)) ∨
          (K = dsFutureDirs (t.vRay i) ∧ K' = dsPastDirs (t.vRay i))) ∧
        t.vtxDir i ∈ K ∧ t.vtxDir' i ∈ K') := by
    rcases t.vtx_cone_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, Or.inl rfl, h1, h2⟩
    · exact Or.inl ⟨_, Or.inr rfl, h1, h2⟩
    · exact Or.inr ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact Or.inr ⟨_, _, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  rcases key with ⟨K, hK, hd, hd'⟩ | ⟨K, K', hK, hd, hd'⟩
  · obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, ρ, s₀, -, hD, hf, -, -, hfix, hends, -, hcross, -⟩ :=
      t.exists_vertexCircle_sameCone i hK hd hd'
    have hlt : D (s₀ + 1) < D s₀ + 2 := by
      have := GTilde.apply_lt_delta_of_fixed hfix (D s₀)
      rw [GTilde.delta_apply] at this
      rw [hD.2.2.2.2]; linarith
    obtain ⟨Δ, s₁, hV⟩ := exists_vertexPeriod t i hD hf hlt hends hcross
    exact ⟨L, inferInstance, cs, hcs, hL, Δ, s₁, hV⟩
  · obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, g, ρ, a, b, s₀, -, hD, hf, -, hab, -, -, hs₀, hs₁, -,
      -, -, -, hends, -, hcross, -⟩ := t.exists_vertexCircle_oppCone i hK hd hd'
    have hlt : D (s₀ + 1) < D s₀ + 2 := by rw [hs₀, hs₁]; linarith
    have hends' : (ρ = t.gP i ∧ linkCover (t.vRay i) θ (D s₀) = t.vtxDir i ∧
          linkCover (t.vRay i) θ (D (s₀ + 1)) = t.gP i • t.vtxDir i) ∨
        (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ (D s₀) = t.gP i • t.vtxDir i ∧
          linkCover (t.vRay i) θ (D (s₀ + 1)) = t.vtxDir i) := by
      rw [hs₀, hs₁, show a + 2 = a + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul]
      rcases hends with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl ⟨e1, e3, e2⟩
      · exact Or.inr ⟨e1, e3, e2⟩
    obtain ⟨Δ, s₁, hV⟩ := exists_vertexPeriod t i hD hf hlt hends' hcross
    exact ⟨L, inferInstance, cs, hcs, hL, Δ, s₁, hV⟩

/-- **Every vertex of the double of a de Sitter triangle with time-like sides is the apex of its
vertex link** (N52 § 1, step (c2)): a link at `p̄`, positive of record, BTZ-like or a
library-negative tachyon of degree `2`. -/
theorem exists_isApexLink (i : Fin 3) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      t.dsDoubleStructure.IsApexLink (t.vertex i) C ∧ C.IsPositiveGlue ∧
      ((C.HasType .btzFuture ∨ C.HasType .btzPast) ∨
        (C.HasType (.spacelike false 2) ∧ C.IsSpacelikeNegative)) := by
  rcases t.vtx_cone_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨L, _, C, hC, hb, -, -, hg⟩ := t.exists_isApexLink_sameCone i (Or.inl rfl) h1 h2
    exact ⟨L, inferInstance, C, hC, hg, Or.inl (Or.inl (hb rfl))⟩
  · obtain ⟨L, _, C, hC, -, hb, -, hg⟩ := t.exists_isApexLink_sameCone i (Or.inr rfl) h1 h2
    exact ⟨L, inferInstance, C, hC, hg, Or.inl (Or.inr (hb rfl))⟩
  · obtain ⟨L, _, C, hC, ht, hn, hg, -, -⟩ :=
      t.exists_isApexLink_oppCone i (Or.inl ⟨rfl, rfl⟩) h1 h2
    exact ⟨L, inferInstance, C, hC, hg, Or.inr ⟨ht, hn⟩⟩
  · obtain ⟨L, _, C, hC, ht, hn, hg, -, -⟩ :=
      t.exists_isApexLink_oppCone i (Or.inr ⟨rfl, rfl⟩) h1 h2
    exact ⟨L, inferInstance, C, hC, hg, Or.inr ⟨ht, hn⟩⟩

/-- **The double of a de Sitter triangle with time-like sides is a singular HS-surface**
(`bbsdef:singular_hs_surface_oriented_surface` as the strict `GX.IsSingularHSSurface`), with links
at `p̄` at its three singular points, positive of record (`IsPositiveGlue`, DEC-250 (b)) in both
readings. -/
theorem isSingularHSSurface_double :
    IsSingularHSSurface t.DSDouble t.dsDoubleStructure ∧ t.dsDoubleStructure.HasApexLinks ∧
      t.dsDoubleStructure.IsPositiveGlue ∧ t.dsDoubleStructure.IsPositiveGlueEvery ∧
      t.dsDoubleStructure.sing.Finite := by
  have hfin : t.dsDoubleStructure.sing.Finite := Set.finite_range t.vertex
  have hlink : ∀ x ∈ t.dsDoubleStructure.sing, ∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L), t.dsDoubleStructure.IsApexLink x C ∧ C.IsPositiveGlue := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, _, C, hC, hg, -⟩ := t.exists_isApexLink i
    exact ⟨L, inferInstance, C, hC, hg⟩
  have hpg : t.dsDoubleStructure.IsPositiveGlue := fun x hx => hlink x hx
  refine ⟨⟨isTopologicalSurface_of_forall_chart fun x => ?_, ?_, fun x hx => ?_⟩, fun x hx => ?_,
    hpg, hpg.isPositiveGlueEvery, hfin⟩
  · by_cases hx : x ∈ t.dsDoubleStructure.sing
    · obtain ⟨L, _, C, ⟨Δ, φ, hxφ, -, -⟩, -⟩ := hlink x hx
      exact ⟨BiSusp L, inferInstance, φ, C.isTopologicalSurface_susp, hxφ⟩
    · obtain ⟨e, -, hxe⟩ := t.dsDoubleStructure.exists_chart hx
      exact ⟨HS 2, inferInstance, e, isTopologicalSurface_hs2, hxe⟩
  · haveI := hfin.to_subtype
    infer_instance
  · obtain ⟨L, _, C, ⟨Δ, φ, hxφ, hφ, -⟩, -⟩ := hlink x hx
    exact ⟨L, inferInstance, C, Δ, φ, hxφ, hφ⟩
  · obtain ⟨L, _, C, hC, -⟩ := hlink x hx
    exact ⟨L, inferInstance, C, hC⟩

end DSTriangle

/-! ## 12. The kite: a black hole, a white hole and a tachyon -/

/-- **The vertex `p` of the kite double is the apex of a BTZ-like future link** (the printed
black hole, l.2250). -/
theorem dsKiteDouble_isApexLink_p :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      dsKiteDouble.IsApexLink (dsKite.vertex 0) C ∧ C.HasType .btzFuture ∧ C.IsPositive ∧
        C.IsPositiveGlue := by
  obtain ⟨hd, hd'⟩ := dsKite_vtx_cones.1
  obtain ⟨L, _, C, hC, h1, -, hp, hg⟩ :=
    dsKite.exists_isApexLink_sameCone 0 (K := dsPastDirs (dsKite.vRay 0)) (Or.inl rfl) hd hd'
  exact ⟨L, inferInstance, C, hC, h1 rfl, hp, hg⟩

/-- **The vertex `q′` of the kite double is the apex of a BTZ-like past link** (the printed white
hole, l.2250–2251). -/
theorem dsKiteDouble_isApexLink_q' :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      dsKiteDouble.IsApexLink (dsKite.vertex 2) C ∧ C.HasType .btzPast ∧ C.IsPositive ∧
        C.IsPositiveGlue := by
  obtain ⟨hd, hd'⟩ := dsKite_vtx_cones.2.1
  obtain ⟨L, _, C, hC, -, h2, hp, hg⟩ :=
    dsKite.exists_isApexLink_sameCone 2 (K := dsFutureDirs (dsKite.vRay 2)) (Or.inr rfl) hd hd'
  exact ⟨L, inferInstance, C, hC, h2 rfl, hp, hg⟩

/-- **The vertex `q` of the kite double is the apex of a tachyon** (l.2251): a space-like link of
degree `2`, library-negative, positive of record (`IsPositiveGlue`, DEC-250 (b)), not
`IsPositive`. -/
theorem dsKiteDouble_isApexLink_q :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      dsKiteDouble.IsApexLink (dsKite.vertex 1) C ∧ C.HasType (.spacelike false 2) ∧
        C.IsSpacelikeNegative ∧ C.IsPositiveGlue ∧ ¬ C.IsSpacelikePositive ∧ ¬ C.IsPositive := by
  obtain ⟨hd, hd'⟩ := dsKite_vtx_cones.2.2
  exact dsKite.exists_isApexLink_oppCone 1 (K := dsPastDirs (dsKite.vRay 1))
    (K' := dsFutureDirs (dsKite.vRay 1)) (Or.inl ⟨rfl, rfl⟩) hd hd'

/-- **The kite double** (N52 § 1, the white hole–black hole quadrilateral): a compact singular
HS-surface `≃ₜ 𝕊²` with three singular points, a future BTZ-like point over `p` (the black hole),
a past BTZ-like point over `q′` (the white hole), and over `q` a tachyon; positive of record
(`IsPositiveGlue`), and **not** positive in the library's convention (`IsPositive` fails at
`q`). -/
theorem dsKiteDouble_isSingularHSSurface :
    IsSingularHSSurface dsKite.DSDouble dsKiteDouble ∧ Nonempty (dsKite.DSDouble ≃ₜ Sph2) ∧
      dsKiteDouble.sing.ncard = 3 ∧
      dsKiteDouble.IsFutureBTZLikeAt (dsKite.vertex 0) ∧
      dsKiteDouble.IsPastBTZLikeAt (dsKite.vertex 2) ∧
      dsKiteDouble.IsPositiveGlue ∧ ¬ dsKiteDouble.IsPositive := by
  obtain ⟨hS, -, hpg, -, -⟩ := dsKite.isSingularHSSurface_double
  obtain ⟨L₀, _, C₀, h₀, ht₀, -, -⟩ := dsKiteDouble_isApexLink_p
  obtain ⟨L₂, _, C₂, h₂, ht₂, -, -⟩ := dsKiteDouble_isApexLink_q'
  obtain ⟨L₁, _, C₁, h₁, -, -, -, -, hnP⟩ := dsKiteDouble_isApexLink_q
  refine ⟨hS, ⟨dsKite.homeoSph2⟩, dsKite.ncard_dsDoubleStructure_sing,
    ⟨L₀, inferInstance, C₀, h₀, Or.inl ht₀⟩, ⟨L₂, inferInstance, C₂, h₂, Or.inl ht₂⟩, hpg, ?_⟩
  intro hP
  obtain ⟨L, _, C, hC, hpos⟩ := hP (dsKite.vertex 1) ⟨1, rfl⟩
  exact hnP (hC.isPositive h₁ hpos)

/-- **The instance of the new hypotheses at the kite** (`dsKite`): a `VertexPeriod`, a
`GoodRadius` and a `GoodNbhd` at each of its three vertices. -/
theorem dsKite_vertexPeriod (i : Fin 3) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (dsKite.vRay i)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (dsKite.vRay i)) (Link (dsKite.vRay i))))
      (hL : IsCircle L) (Δ : (GammaLinkCircle.mk (dsKite.vRay i) cs hcs hL).DevData)
      (s₀ ε : ℝ) (O : Set (HS 2)),
      DSApex.VertexPeriod dsKite i Δ s₀ ∧ DSApex.GoodRadius dsKite i Δ s₀ ε ∧
        DSApex.GoodNbhd Δ s₀ ε O := by
  obtain ⟨L, _, cs, hcs, hL, Δ, s₀, hV⟩ := dsKite.exists_vertexPeriod_at i
  obtain ⟨ε, hR⟩ := DSApex.exists_goodRadius dsKite i Δ s₀
  obtain ⟨O, hO⟩ := DSApex.exists_goodNbhd hR
  exact ⟨L, inferInstance, cs, hcs, hL, Δ, s₀, ε, O, hV, hR, hO⟩

end GX
