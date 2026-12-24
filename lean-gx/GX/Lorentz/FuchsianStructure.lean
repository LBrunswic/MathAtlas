import GX.Lorentz.HypConeSurface

/-!
# BBS § 7.1, `M(S)` as a singular κ = −1 structure: the normal evolution `F(s, x) = (x + sinh s · n) / cosh s` is a homeomorphism of `ℝ × S_n` onto `{P ∈ AdS₃ | |P_t| < 1}` commuting with `G_n`, so every hyperbolic cone structure `Σ` on `S` gives a singular `(G₋₁, X₋₁)`-structure `M(S)` on `ℝ × S`, functorial in `Σ`, isomorphic off the apex line at `2π` to an open set of `ũAdS₃`

Target `T-bbs-s7-fuchsian-kstructure` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N45 § 2; DEC-213, DEC-214, DEC-288 (a)–(b)). No ledger label of
`colI_v1.tex` is certified here and nothing is marked: this is the κ-layer of
`bbslem:spacetime_particle_corresponding_singular` (l.2802–2807), the first step of its proof
(l.2809–2819) under the readings of record DEC-288 (a) (any hyperbolic cone surface) and (b) (the
time `s ∈ ℝ`, `tan t = sinh s`). Refactored by `T-bbs-s7-cone-upper` (DEC-290, N46 § 3): `fuchsK`
and its results are stated on the unoriented layer `GX.UnorientedHypConeStructure`, so they apply to
the structures of record by inheritance. **0 `sorry`**, standard axioms only.

> First we show that $h$ is an $AdS$ metric. The computation is local, so we can assume
> $S=\mathbb H^2$. Thus we can identify $S$ to a geodesic plane in $AdS_3$. […] Let $n$ be the
> normal direction to $S$ then we can consider the normal evolution
> $F:S\times (-\pi/2,\pi/2)\ni(x,t)\mapsto \cos t x +\sin t n\in AdS_3\,.$
> The map $F$ is a diffeomorphism onto an open domain of $AdS_3$ (l.2810–2818)

## Main declarations

* **The normal evolution** `GX.normalEvolPt s x = (cosh s)⁻¹ • (x + sinh s • n)` in `ℝ^{2,2}`,
  the printed `cos t · x + sin t · n`, `t = arctan (sinh s)` (`GX.normalEvolPt_eq_cos_sin`); it maps
  `S_n` into `AdS₃` (`GX.normalEvolPt_mem`) with `P_t = tanh s` (`GX.normalEvolPt_t`).
  `GX.normalEvolPH : OpenPartialHomeomorph (ℝ × S_n) (kModel (−1) 2)`, source `univ`, target
  `GX.normalEvolTarget = {|P_t| < 1}`, inverse `GX.normalEvolInv`
  (`s = arsinh (P_t / √(1 − P_t²))`, `x = (P − P_t n) / √(1 − P_t²)`); its image is exactly the
  target (`GX.range_normalEvol`).
* **Equivariance** `GX.normalEvol_smul`: `F(s, g x) = g F(s, x)` for `g ∈ G_n`, through
  `GX.hypGnToK : G_n →* G₋₁`.
* **`M(S)`**: `GX.fuchsKStructure A : SingularKStructure (−1) (ℝ × S)` for **every** singular
  `(G_n, S_n)`-structure `A` on `S`, singular set `univ ×ˢ A.sing`, atlas the charts
  `GX.fuchsKChart e = F ∘ (id × e)`, `e ∈ A.atlas`; for a hyperbolic cone structure, unoriented
  or of record, `GX.UnorientedHypConeStructure.fuchsK` (`A.fuchsK`).
* **Functoriality** `GX.isIso_fuchsKStructure_prod`: an `IsIso ψ` of `(G_n, S_n)`-structures gives
  the `IsIso (id × ψ)` of the κ-structures (« the computation is local »). At a cone point the line
  `ℝ × {p}` is read in the model `M(HypPlaneCone α)` on the apex line
  (`GX.UnorientedHypConeStructure.exists_isIso_cone`).
* **At `2π`, off the apex line** (`GX.isIso_fuchsAdSChartReg`): `GX.fuchsAdSChartReg`, the
  restriction of `GX.fuchsAdSChart` to `ℝ × (HypPlaneCone (2π) ∖ apex)`, is an `IsIso` of
  `M(HypPlaneCone (2π))` onto `adsCoverStructure`; read in `AdS₃` it is `F`
  (`GX.adsCover_fuchsAdSChart`), and the sector charts are the embedding `GX.hypPlaneEmb`
  (`GX.hypSectorChart_two_pi`).
* **Instances**: `M(HypPlaneCone α)`, every `α > 0` (`GX.fuchsK_selfConeStructure`, singular along
  the apex line); with no singular point, `M(S_n)` of record (`GX.fuchsK_hypSnUpper`), of the upper
  plane (`GX.fuchsK_hypPlaneUpper`), and of the unoriented `S_n` with `F` itself a chart
  (`GX.fuchsK_hypSn`); `α = π, 2π, 3π` and `S_n` of record (`GX.exists_fuchsK_instances`).

## Hypothesis checklist

| the paper / the target (N45 § 2) | here |
|---|---|
| « $S$ a hyperbolic surface with one cone point » (l.2791) | ⚠ weakened (generalised, DEC-288 (a)): any singular `(G_n, S_n)`-structure; no metric, completeness or cone clause is used by the κ-structure, and no time orientation (`UnorientedHypConeStructure`; the record's `upper` field is not used) |
| `t ∈ (−π/2, π/2)` | ✓ the time `s ∈ ℝ`, `t = arctan (sinh s)` (DEC-288 (b)); the printed form is `normalEvolPt_eq_cos_sin` |
| « $F$ is a diffeomorphism onto an open domain » (l.2818) | ⚠ reading: a homeomorphism onto the open set `{|P_t| < 1}`, read topologically (N45 § 2); smoothness is not stated |
| « the computation is local, so we can assume $S = \mathbb H^2$ » (l.2810–2811) | ✓ functoriality in `IsIso`, at every point (`isIso_fuchsKStructure_prod`) |
| changes of charts in `G₋₁` | ✓ by equivariance, `g ∈ G_n ≤ G₋₁` |

## SCOPE (disclosed)

* **Not here.** That `M(S)` is a particle structure along the cone lines with cone angle `θ`
  (T-bbs-s7-fuchsian-particle: needs the line static chart and a time-like circle of every angle),
  its causality (T-bbs-s7-fuchsian-causality), the levels (T-bbs-s7-fuchsian-levels), and the
  pull-back of the metric (`h = cos² t (−ds² + μ)`, l.2818–2819: no Lorentzian metric is defined
  on `S` or `M(S)`, DEC-262 (b)).
* **Both sheets.** `S_n` has two sheets and `F` is defined on both; the image `{|P_t| < 1}` is
  likewise two-sheeted in `x₀`. The charts of an unoriented hyperbolic cone structure may land in
  either sheet; those of a structure of record land in the upper one (DEC-290).
* `HypSn` carries the ambient subtype topology, which is the one used here; its ambient metric is
  never used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict import `GX.Lorentz.HypConeSurface` (DEC-33).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-! ## 1. The normal evolution -/

/-- The normal evolution in `ℝ^{2,2}`: `F(s, x) = (cosh s)⁻¹ • (x + sinh s • n)`. -/
def normalEvolPt (s : ℝ) (x : KAmb 2) : KAmb 2 := (cosh s)⁻¹ • (x + sinh s • adsNormalVec)

theorem normalEvolPt_fst (s : ℝ) (x : KAmb 2) : (normalEvolPt s x).1 = (cosh s)⁻¹ * x.1 := by
  simp [normalEvolPt, adsNormalVec]

theorem normalEvolPt_snd_fst (s : ℝ) (x : KAmb 2) :
    (normalEvolPt s x).2.1 = (cosh s)⁻¹ * (x.2.1 + sinh s) := by
  simp [normalEvolPt, adsNormalVec]; ring

theorem normalEvolPt_snd_snd (s : ℝ) (x : KAmb 2) :
    (normalEvolPt s x).2.2 = (cosh s)⁻¹ • x.2.2 := by
  simp [normalEvolPt, adsNormalVec]

theorem normalEvolPt_mem (s : ℝ) {x : KAmb 2} (hx : x ∈ hypSnSet) :
    normalEvolPt s x ∈ kModel (-1) 2 := by
  obtain ⟨h1, h2⟩ := mem_hypSnSet_iff.1 hx
  have hc := (cosh_pos s).ne'
  simp only [kModel, mem_setOf_eq, kForm, Causal.Flat.minkQ, normalEvolPt_fst,
    normalEvolPt_snd_fst, normalEvolPt_snd_snd, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (cosh_pos s), h1, zero_add]
  field_simp
  nlinarith [cosh_sq s]

theorem normalEvolPt_t (s : ℝ) {x : KAmb 2} (hx : x ∈ hypSnSet) :
    (normalEvolPt s x).2.1 = sinh s / cosh s := by
  rw [normalEvolPt_snd_fst, (mem_hypSnSet_iff.1 hx).1, zero_add, inv_mul_eq_div]

/-- The normal evolution `ℝ × S_n → AdS₃`. -/
def normalEvol (p : ℝ × HypSn) : kModel (-1) 2 := ⟨normalEvolPt p.1 p.2, normalEvolPt_mem p.1 p.2.2⟩

/-- Its image `{P ∈ AdS₃ | |P_t| < 1}`. -/
def normalEvolTarget : Set (kModel (-1) 2) := {P | |(P : KAmb 2).2.1| < 1}

/-- `√(1 − P_t²)`. -/
def normalEvolC (P : KAmb 2) : ℝ := √(1 - P.2.1 ^ 2)

/-- The space part of the inverse, in `ℝ^{2,2}`. -/
def normalEvolInvPt (P : KAmb 2) : KAmb 2 := (normalEvolC P)⁻¹ • (P - P.2.1 • adsNormalVec)

/-- The base point `(1, 0, 0)` of `S_n`. -/
def hypSnBase : HypSn := hypPlaneEmb HypPlaneCone.apex

open Classical in
/-- The inverse of the normal evolution. -/
def normalEvolInv (P : kModel (-1) 2) : ℝ × HypSn :=
  (arsinh ((P : KAmb 2).2.1 / normalEvolC P),
    if h : normalEvolInvPt P ∈ hypSnSet then ⟨_, h⟩ else hypSnBase)

theorem normalEvolC_pos {P : kModel (-1) 2} (hP : P ∈ normalEvolTarget) :
    0 < normalEvolC P := by
  have : (P : KAmb 2).2.1 ^ 2 < 1 := by
    have h : |(P : KAmb 2).2.1| < 1 := hP
    nlinarith [abs_nonneg (P : KAmb 2).2.1, sq_abs (P : KAmb 2).2.1]
  exact sqrt_pos.2 (by linarith)

theorem normalEvolC_sq {P : kModel (-1) 2} (hP : P ∈ normalEvolTarget) :
    normalEvolC P ^ 2 = 1 - (P : KAmb 2).2.1 ^ 2 := by
  have : (P : KAmb 2).2.1 ^ 2 < 1 := by
    have h : |(P : KAmb 2).2.1| < 1 := hP
    nlinarith [abs_nonneg (P : KAmb 2).2.1, sq_abs (P : KAmb 2).2.1]
  exact sq_sqrt (by linarith)

theorem adsCoords_eq_one (P : kModel (-1) 2) :
    (P : KAmb 2).1 ^ 2 + (P : KAmb 2).2.1 ^ 2 - ‖(P : KAmb 2).2.2‖ ^ 2 = 1 := by
  have h := P.2
  simp only [kModel, mem_setOf_eq, kForm, Causal.Flat.minkQ] at h
  linarith

theorem normalEvolInvPt_fst (P : KAmb 2) :
    (normalEvolInvPt P).1 = (normalEvolC P)⁻¹ * P.1 := by
  simp [normalEvolInvPt, adsNormalVec]

theorem normalEvolInvPt_snd_fst (P : KAmb 2) : (normalEvolInvPt P).2.1 = 0 := by
  simp [normalEvolInvPt, adsNormalVec]

theorem normalEvolInvPt_snd_snd (P : KAmb 2) :
    (normalEvolInvPt P).2.2 = (normalEvolC P)⁻¹ • P.2.2 := by
  simp [normalEvolInvPt, adsNormalVec]

theorem normalEvolInvPt_mem {P : kModel (-1) 2} (hP : P ∈ normalEvolTarget) :
    normalEvolInvPt P ∈ hypSnSet := by
  refine mem_hypSnSet_iff.2 ⟨normalEvolInvPt_snd_fst _, ?_⟩
  have hC := normalEvolC_pos hP
  have hC2 := normalEvolC_sq hP
  have hk := adsCoords_eq_one P
  rw [normalEvolInvPt_fst, normalEvolInvPt_snd_snd, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hC]
  field_simp
  nlinarith

theorem continuous_normalEvol : Continuous normalEvol := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.smul ((continuous_cosh.comp continuous_fst).inv₀ fun p => (cosh_pos _).ne') ?_
  exact (continuous_subtype_val.comp continuous_snd).add
    ((continuous_sinh.comp continuous_fst).smul continuous_const)

theorem continuousOn_normalEvolC :
    ContinuousOn (fun P : kModel (-1) 2 => (normalEvolC P)⁻¹) normalEvolTarget := by
  refine ContinuousOn.inv₀ ?_ fun P hP => (normalEvolC_pos hP).ne'
  exact (continuous_const.sub
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).pow 2)).sqrt.continuousOn

theorem continuousOn_normalEvolInv : ContinuousOn normalEvolInv normalEvolTarget := by
  have ht : Continuous fun P : kModel (-1) 2 => (P : KAmb 2).2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  refine ContinuousOn.prodMk ?_ ?_
  · have h1 : ContinuousOn (fun P : kModel (-1) 2 => (P : KAmb 2).2.1 * (normalEvolC P)⁻¹)
        normalEvolTarget := ht.continuousOn.mul continuousOn_normalEvolC
    refine continuous_arsinh.comp_continuousOn (h1.congr fun P _ => ?_)
    simp only [div_eq_mul_inv]
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h2 : ContinuousOn (fun P : kModel (-1) 2 => normalEvolInvPt P) normalEvolTarget :=
      continuousOn_normalEvolC.smul
        ((continuous_subtype_val.sub (ht.smul continuous_const)).continuousOn)
    refine h2.congr fun P hP => ?_
    simp only [Function.comp_apply, dif_pos (normalEvolInvPt_mem hP)]

theorem isOpen_normalEvolTarget : IsOpen normalEvolTarget :=
  isOpen_lt (continuous_abs.comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) continuous_const

theorem normalEvol_t (p : ℝ × HypSn) : (normalEvol p : KAmb 2).2.1 = sinh p.1 / cosh p.1 :=
  normalEvolPt_t p.1 p.2.2

theorem normalEvol_mem_target (p : ℝ × HypSn) : normalEvol p ∈ normalEvolTarget := by
  show |(normalEvol p : KAmb 2).2.1| < 1
  rw [normalEvol_t, abs_div, abs_of_pos (cosh_pos _), div_lt_one (cosh_pos _)]
  exact abs_lt_of_sq_lt_sq (by nlinarith [cosh_sq p.1]) (cosh_pos _).le

theorem normalEvolC_normalEvol (p : ℝ × HypSn) : normalEvolC (normalEvol p) = (cosh p.1)⁻¹ := by
  rw [normalEvolC, normalEvol_t]
  have hc := cosh_pos p.1
  have : 1 - (sinh p.1 / cosh p.1) ^ 2 = ((cosh p.1)⁻¹) ^ 2 := by
    field_simp; nlinarith [cosh_sq p.1]
  rw [this, sqrt_sq (inv_pos.2 hc).le]

theorem normalEvolInv_normalEvol (p : ℝ × HypSn) : normalEvolInv (normalEvol p) = p := by
  have hc := (cosh_pos p.1).ne'
  have hx := mem_hypSnSet_iff.1 p.2.2
  have hpt : normalEvolInvPt (normalEvol p) = p.2 := by
    have ht := normalEvol_t p
    simp only [normalEvol] at ht ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [normalEvolInvPt_fst, show normalEvolC (normalEvolPt p.1 p.2) = (cosh p.1)⁻¹ from
        normalEvolC_normalEvol p, normalEvolPt_fst, inv_inv]
      field_simp
    · rw [normalEvolInvPt_snd_fst, hx.1]
    · rw [normalEvolInvPt_snd_snd, show normalEvolC (normalEvolPt p.1 p.2) = (cosh p.1)⁻¹ from
        normalEvolC_normalEvol p, normalEvolPt_snd_snd, inv_inv, smul_smul, mul_inv_cancel₀ hc,
        one_smul]
  have hmem : normalEvolInvPt (normalEvol p) ∈ hypSnSet := hpt ▸ p.2.2
  refine Prod.ext ?_ ?_
  · show arsinh ((normalEvol p : KAmb 2).2.1 / normalEvolC (normalEvol p)) = p.1
    rw [normalEvol_t, normalEvolC_normalEvol, div_inv_eq_mul, div_mul_cancel₀ _ hc, arsinh_sinh]
  · unfold normalEvolInv
    dsimp only
    rw [dif_pos hmem]
    exact Subtype.ext hpt

theorem normalEvol_normalEvolInv {P : kModel (-1) 2} (hP : P ∈ normalEvolTarget) :
    normalEvol (normalEvolInv P) = P := by
  have hC := normalEvolC_pos hP
  have hC2 := normalEvolC_sq hP
  have hmem := normalEvolInvPt_mem hP
  have h2 : (normalEvolInv P).2 = ⟨normalEvolInvPt P, hmem⟩ := by
    unfold normalEvolInv; dsimp only; rw [dif_pos hmem]
  set u := (P : KAmb 2).2.1 / normalEvolC P with hu
  have h1 : (normalEvolInv P).1 = arsinh u := rfl
  have hcosh : cosh (arsinh u) = (normalEvolC P)⁻¹ := by
    rw [cosh_arsinh]
    have : 1 + u ^ 2 = ((normalEvolC P)⁻¹) ^ 2 := by
      rw [hu]; field_simp; linarith
    rw [this, sqrt_sq (inv_pos.2 hC).le]
  apply Subtype.ext
  show normalEvolPt (normalEvolInv P).1 ((normalEvolInv P).2 : KAmb 2) = P
  rw [h1, h2]
  show (cosh (arsinh u))⁻¹ • (normalEvolInvPt P + sinh (arsinh u) • adsNormalVec) = P
  rw [hcosh, inv_inv, sinh_arsinh]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.smul_fst, Prod.fst_add, normalEvolInvPt_fst, smul_eq_mul]
    simp [adsNormalVec]; field_simp
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, normalEvolInvPt_snd_fst,
      smul_eq_mul, hu]
    simp [adsNormalVec]; field_simp
  · simp only [Prod.smul_snd, Prod.snd_add, normalEvolInvPt_snd_snd]
    simp [adsNormalVec, smul_smul, mul_inv_cancel₀ hC.ne']

/-- **The normal evolution as an open partial homeomorphism**, source everything, target
`{|P_t| < 1}`. -/
def normalEvolPH : OpenPartialHomeomorph (ℝ × HypSn) (kModel (-1) 2) where
  toFun := normalEvol
  invFun := normalEvolInv
  source := univ
  target := normalEvolTarget
  map_source' p _ := normalEvol_mem_target p
  map_target' _ _ := trivial
  left_inv' p _ := normalEvolInv_normalEvol p
  right_inv' _ hP := normalEvol_normalEvolInv hP
  open_source := isOpen_univ
  open_target := isOpen_normalEvolTarget
  continuousOn_toFun := continuous_normalEvol.continuousOn
  continuousOn_invFun := continuousOn_normalEvolInv

/-- **The printed form** (`colI_v1.tex` l.2817): `F(s, x) = cos t · x + sin t · n` with
`t = arctan (sinh s) ∈ (−π/2, π/2)` (DEC-288 (b)). -/
theorem normalEvolPt_eq_cos_sin (s : ℝ) (x : KAmb 2) :
    normalEvolPt s x = cos (arctan (sinh s)) • x + sin (arctan (sinh s)) • adsNormalVec := by
  rw [cos_arctan_sinh, sin_arctan_sinh, normalEvolPt, smul_add, smul_smul, one_div,
    div_eq_inv_mul]

/-- **The image of the normal evolution is `{|P_t| < 1}`.** -/
theorem range_normalEvol : range normalEvol = normalEvolTarget := by
  ext P
  constructor
  · rintro ⟨p, rfl⟩; exact normalEvol_mem_target p
  · intro hP; exact ⟨_, normalEvol_normalEvolInv hP⟩

/-! ## 2. Equivariance -/

/-- `G_n ≤ G₋₁`. -/
def hypGnToK : hypGn →* kGroup (-1) 2 := Subgroup.inclusion inf_le_left

theorem normalEvol_smul (g : hypGn) (s : ℝ) (x : HypSn) :
    normalEvol (s, g • x) = hypGnToK g • normalEvol (s, x) := by
  apply Subtype.ext
  show normalEvolPt s ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) x) =
    (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (normalEvolPt s x)
  have hn : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsNormalVec = adsNormalVec := g.2.2
  simp only [normalEvolPt, map_smul, map_add, hn]

/-! ## 3. The κ-structure `M(S)` -/

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The chart `F ∘ (id × e)`. -/
def fuchsKChart (e : OpenPartialHomeomorph S HypSn) :
    OpenPartialHomeomorph (ℝ × S) (kModel (-1) 2) :=
  ((OpenPartialHomeomorph.refl ℝ).prod e).trans normalEvolPH

theorem fuchsKChart_source (e : OpenPartialHomeomorph S HypSn) :
    (fuchsKChart e).source = univ ×ˢ e.source := by
  simp [fuchsKChart, normalEvolPH]

theorem fuchsKChart_apply (e : OpenPartialHomeomorph S HypSn) (p : ℝ × S) :
    fuchsKChart e p = normalEvol (p.1, e p.2) := rfl

/-- **`M(S)`**: the singular κ = −1 structure on `ℝ × S`. -/
def fuchsKStructure (A : SingularChartStructure hypGn HypSn S) :
    SingularKStructure (-1) (ℝ × S) where
  sing := univ ×ˢ A.sing
  atlas := {E | ∃ e ∈ A.atlas, E = fuchsKChart e}
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    rw [fuchsKChart_source, fuchsKChart_source] at hx
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx.1.2 hx.2.2
    refine ⟨hypGnToK g, ?_⟩
    filter_upwards [(continuous_snd.tendsto x).eventually hg] with z hz
    rw [fuchsKChart_apply, fuchsKChart_apply, hz, normalEvol_smul]
  support_eq := by
    ext x
    rw [mem_support, mem_compl_iff, mem_prod, not_and]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩ -
      rw [fuchsKChart_source] at hx
      have h : x.2 ∈ support A.atlas := mem_support.2 ⟨e, he, hx.2⟩
      rw [A.support_eq] at h
      exact h
    · intro h
      obtain ⟨e, he, hx⟩ := mem_support.1 (by rw [A.support_eq]; exact h trivial)
      exact ⟨_, ⟨e, he, rfl⟩, by rw [fuchsKChart_source]; exact ⟨trivial, hx⟩⟩

theorem fuchsKStructure_sing (A : SingularChartStructure hypGn HypSn S) :
    (fuchsKStructure A).sing = univ ×ˢ A.sing := rfl

/-- **Functoriality.** -/
theorem isIso_fuchsKStructure_prod {A : SingularChartStructure hypGn HypSn S}
    {B : SingularChartStructure hypGn HypSn S'} {ψ : OpenPartialHomeomorph S S'}
    (hψ : A.IsIso B ψ) :
    (fuchsKStructure A).IsIso (fuchsKStructure B) ((OpenPartialHomeomorph.refl ℝ).prod ψ) := by
  refine ⟨fun x hx => ?_, fun x hx hxs E hE hxE E' hE' hxE' => ?_⟩
  · rw [OpenPartialHomeomorph.prod_source] at hx
    simp only [OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq,
      fuchsKStructure_sing, mem_prod, mem_univ, true_and]
    exact hψ.1 x.2 hx.2
  · obtain ⟨e, he, rfl⟩ := hE
    obtain ⟨e', he', rfl⟩ := hE'
    rw [OpenPartialHomeomorph.prod_source] at hx
    rw [fuchsKChart_source] at hxE hxE'
    have hxs' : x.2 ∉ A.sing := fun h => hxs ⟨trivial, h⟩
    obtain ⟨g, hg⟩ := hψ.2 x.2 hx.2 hxs' e he hxE.2 e' he' hxE'.2
    refine ⟨hypGnToK g, ?_⟩
    filter_upwards [(continuous_snd.tendsto x).eventually hg] with z hz
    simp only [OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq,
      fuchsKChart_apply]
    rw [hz, normalEvol_smul]

/-! ## 4. Hyperbolic cone structures: `M(S)`, and its cone points read in the model -/

namespace UnorientedHypConeStructure

/-- **`M(S)` of a hyperbolic cone structure** `Σ` on `S`, unoriented or of record (by
inheritance, `A.fuchsK` for `A : HypConeStructure S`). -/
def fuchsK (A : UnorientedHypConeStructure S) : SingularKStructure (-1) (ℝ × S) :=
  fuchsKStructure A.toSingularChartStructure

theorem fuchsK_sing (A : UnorientedHypConeStructure S) : A.fuchsK.sing = univ ×ˢ A.sing := rfl

/-- **The cone lines of `M(S)` are read in the model `M(HypPlaneCone α)`**: at a cone point `p` of
angle `α`, `id × φ` is an isomorphism of `M(S)` onto an open set of `M(HypPlaneCone α)` sending the
line `ℝ × {p}` onto the apex line. -/
theorem exists_isIso_cone (A : UnorientedHypConeStructure S) {p : S} (hp : p ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
      (∀ s : ℝ, (s, p) ∈ ((OpenPartialHomeomorph.refl ℝ).prod φ).source ∧
        ((OpenPartialHomeomorph.refl ℝ).prod φ) (s, p) = (s, HypPlaneCone.apex)) ∧
      A.fuchsK.IsIso (fuchsKStructure (hypConeStructure α))
        ((OpenPartialHomeomorph.refl ℝ).prod φ) := by
  obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone p hp
  refine ⟨α, hα, φ, fun s => ⟨?_, ?_⟩, isIso_fuchsKStructure_prod hiso⟩
  · rw [OpenPartialHomeomorph.prod_source]; exact ⟨trivial, hpφ⟩
  · simp only [OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq, hφp]

end UnorientedHypConeStructure

/-! ## 5. At `2π`, off the apex line, `M(HypPlaneCone (2π))` is `ũAdS₃` through `fuchsAdSChart` -/

/-- Read in `AdS₃`, the Fuchsian chart at `2π` is the normal evolution of `S_n`. -/
theorem adsCover_fuchsAdSChart (z : ℝ × HypPlaneCone (2 * π)) :
    adsCover (fuchsAdSChart z) = normalEvol (z.1, hypPlaneEmb z.2) := by
  obtain ⟨s, x⟩ := z
  obtain ⟨P, rfl⟩ := HypPlaneCone.mk_surjective x
  apply Subtype.ext
  show adsCoverMap (fuchsAdSChart (s, HypPlaneCone.mk P)) = normalEvolPt s (hypPlanePt P)
  rw [adsCoverMap_fuchsAdSChart, cos_arctan_sinh, sin_arctan_sinh, normalEvolPt, smul_add,
    smul_smul, one_div, div_eq_inv_mul]

/-- Off the apex, the sector charts of `HypPlaneCone (2π)` are the embedding into `S_n`. -/
theorem hypSectorChart_two_pi {φ₀ δ : ℝ} {h1 : δ ≤ 2 * π / 4} {h2 : δ ≤ π / 2}
    {w : HypPlaneCone (2 * π)} (hw : 0 < HypPlaneCone.rad w) :
    HypPlaneCone.hypSectorChart (2 * π) φ₀ δ h1 h2 w = hypPlaneEmb w := by
  rw [HypPlaneCone.hypSectorChart_apply]
  congr 1
  conv_rhs => rw [← HypPlaneCone.mk_rad_dirOf hw]
  congr 2
  rw [AddCircle.coe_add, coe_angRep, add_sub_cancel]

/-- **The Fuchsian chart at `2π`, off the apex line.** -/
def fuchsAdSChartReg : OpenPartialHomeomorph (ℝ × HypPlaneCone (2 * π)) (AdSCover 2) :=
  fuchsAdSChart.restrOpen (univ ×ˢ {HypPlaneCone.apex}ᶜ)
    (isOpen_univ.prod isClosed_singleton.isOpen_compl)

theorem fuchsAdSChartReg_source :
    fuchsAdSChartReg.source = univ ×ˢ {HypPlaneCone.apex}ᶜ := by
  rw [fuchsAdSChartReg, OpenPartialHomeomorph.restrOpen_source, fuchsAdSChart_source, univ_inter]

/-- **At `2π`, off the apex line, `M(HypPlaneCone (2π))` is an open set of `ũAdS₃`**: the Fuchsian
chart is an isomorphism of singular κ-structures onto `adsCoverStructure`. -/
theorem isIso_fuchsAdSChartReg :
    (fuchsKStructure (hypConeStructure (2 * π))).IsIso adsCoverStructure fuchsAdSChartReg := by
  refine ⟨fun x hx => ?_, fun x hx _ E hE hxE e' he' hxe' => ?_⟩
  · rw [fuchsAdSChartReg_source] at hx
    simp only [adsCoverStructure_sing, mem_empty_iff_false, false_iff, fuchsKStructure_sing,
      hypConeStructure_sing, mem_prod, mem_univ, true_and]
    exact hx.2
  · obtain ⟨c, ⟨φ₀, δ, h1, h2, rfl⟩, rfl⟩ := hE
    change e' ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2) at he'
    rw [maximalAtlas_adsCover] at he'
    obtain ⟨g, hg⟩ := he' _ hxe'
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg
    refine ⟨g⁻¹, ?_⟩
    have hsrc : (fuchsKChart (HypPlaneCone.hypSectorChart (2 * π) φ₀ δ h1 h2)).source ∈ 𝓝 x :=
      (fuchsKChart _).open_source.mem_nhds hxE
    filter_upwards [(fuchsAdSChartReg.continuousAt hx).eventually hg, hsrc] with z hz hzs
    rw [fuchsKChart_source, HypPlaneCone.hypSectorChart_source] at hzs
    rw [fuchsKChart_apply, hypSectorChart_two_pi hzs.2.1, ← adsCover_fuchsAdSChart]
    have hz' : adsCover (fuchsAdSChart z) = g • e' (fuchsAdSChartReg z) := hz
    rw [hz', inv_smul_smul]

/-- The comparison is not vacuous: its source contains `(0, x)` for every `x` off the apex. -/
theorem mem_fuchsAdSChartReg_source (s : ℝ) {x : HypPlaneCone (2 * π)}
    (hx : x ≠ HypPlaneCone.apex) : (s, x) ∈ fuchsAdSChartReg.source := by
  rw [fuchsAdSChartReg_source]; exact ⟨trivial, hx⟩

/-! ## 6. Instances -/

/-- **`M(HypPlaneCone α)`**, every `α > 0`: singular along the apex line. -/
theorem fuchsKStructure_hypConeStructure_sing (α : ℝ) [Fact (0 < α)] :
    (fuchsKStructure (hypConeStructure α)).sing = univ ×ˢ {HypPlaneCone.apex} := rfl

/-- **`M(HypPlaneCone α)` of the model's self structure**, every `α > 0`: singular along the apex
line, which is read in the model by the identity (`UnorientedHypConeStructure.exists_isIso_cone`). -/
theorem fuchsK_selfConeStructure (α : ℝ) [Fact (0 < α)] :
    (HypPlaneCone.selfConeStructure α).fuchsK.sing = univ ×ˢ {HypPlaneCone.apex} ∧
      ∃ (β : ℝ) (_ : Fact (0 < β)) (φ : OpenPartialHomeomorph (HypPlaneCone α) (HypPlaneCone β)),
        (HypPlaneCone.selfConeStructure α).fuchsK.IsIso (fuchsKStructure (hypConeStructure β))
          ((OpenPartialHomeomorph.refl ℝ).prod φ) := by
  refine ⟨rfl, ?_⟩
  obtain ⟨β, hβ, φ, -, h⟩ :=
    (HypPlaneCone.selfConeStructure α).exists_isIso_cone (p := HypPlaneCone.apex) rfl
  exact ⟨β, hβ, φ, h⟩

/-- **`M(S_n)`, unoriented**: no singular point, and the normal evolution itself is a chart. -/
theorem fuchsK_hypSn :
    hypSnConeStructure.fuchsK.sing = ∅ ∧ fuchsKChart (OpenPartialHomeomorph.refl HypSn) ∈
      hypSnConeStructure.fuchsK.atlas := by
  refine ⟨by simp [UnorientedHypConeStructure.fuchsK_sing, hypSnConeStructure], ?_⟩
  exact ⟨_, rfl, rfl⟩

/-- **`M(S_n)` of record**: no singular point, and the normal evolution, on the upper sheet and
composed with the antipodal map on the lower sheet, gives the two charts. -/
theorem fuchsK_hypSnUpper :
    hypSnUpperStructure.fuchsK.sing = ∅ ∧ fuchsKChart hypSnUpperChart ∈
      hypSnUpperStructure.fuchsK.atlas ∧
      fuchsKChart hypSnLowerChart ∈ hypSnUpperStructure.fuchsK.atlas := by
  refine ⟨by simp [UnorientedHypConeStructure.fuchsK_sing, hypSnUpperStructure], ?_, ?_⟩
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr rfl, rfl⟩

/-- **`M(upper plane)`**: no singular point, and `F ∘ (id × hypPlaneOPH)` is a chart. -/
theorem fuchsK_hypPlaneUpper :
    hypPlaneUpperStructure.fuchsK.sing = ∅ ∧ fuchsKChart hypPlaneOPH ∈
      hypPlaneUpperStructure.fuchsK.atlas := by
  refine ⟨by simp [UnorientedHypConeStructure.fuchsK_sing, hypPlaneUpperStructure], ?_⟩
  exact ⟨_, rfl, rfl⟩

/-- The instances at the angles `π`, `2π`, `3π`, and `M(S_n)` (of record). -/
theorem exists_fuchsK_instances :
    (∃ A : HypConeStructure (HypPlaneCone π), A.fuchsK.sing = univ ×ˢ {HypPlaneCone.apex}) ∧
    (∃ A : HypConeStructure (HypPlaneCone (2 * π)),
      A.fuchsK.sing = univ ×ˢ {HypPlaneCone.apex}) ∧
    (∃ A : HypConeStructure (HypPlaneCone (3 * π)),
      A.fuchsK.sing = univ ×ˢ {HypPlaneCone.apex}) ∧
    (∃ A : HypConeStructure HypSn, A.fuchsK.sing = ∅) := by
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
  exact ⟨⟨_, (fuchsK_selfConeStructure π).1⟩, ⟨_, (fuchsK_selfConeStructure (2 * π)).1⟩,
    ⟨_, (fuchsK_selfConeStructure (3 * π)).1⟩, ⟨_, fuchsK_hypSnUpper.1⟩⟩

end GX
