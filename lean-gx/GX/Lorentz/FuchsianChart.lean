import GX.Lorentz.HypPlaneCone
import GX.Lorentz.ConeSliceRegular
import GX.Lorentz.StaticParticleDomain

/-!
# The Fuchsian chart `Ψ_α : ℝ × HypPlaneCone α → ℝ × H_α` is a causal isomorphism of the static spacetime over the hyperbolic cone onto the static domain `{|τ| < π/2 − σ}`, by an exact identity of the two laws of cosines; at `α = 2π` it is the paper's normal evolution `F` onto `adsStaticDomain`

Target `T-bbs-s7-fuchsian-chart` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N44 § 3). No ledger label of `colI_v1.tex` is certified here and nothing
is marked: the chart is the model, at the cone point, of the proof of
`bbslem:spacetime_particle_corresponding_singular` (l.2802–2820), a research step behind
T-bbs-s7-fuchsian-spacetime. **0 `sorry`**, standard axioms only.

> Let $n$ be the normal direction to $S$ then we can consider the normal evolution
> $F:S\times (-\pi/2,\pi/2)\ni(x,t)\mapsto \cos t x +\sin t n\in AdS_3\,.$
> The map $F$ is a diffeomorphism onto an open domain of $AdS_3$ (l.2813–2818)
>
> `tan τ = sinh s / cosh r`, `tan σ = sinh r / cosh s`, `φ` unchanged. […] So
> `d_hyp ≤ |Δs| ⟺ d_sph ≤ |Δτ|`, with the cosine of `min(δ, π)` on both sides. (N44 § 3, **[r]**)

## Main declarations

* **The exact identity** (`GX.cos_sphLaw_fuchs_sub`): with `τ = arctan(sinh s / cosh r)`
  (`GX.fuchsTime`), `σ = arctan(sinh r / cosh s)` (`GX.fuchsRad`) and
  `K = √(sinh² s + cosh² r) = √(1 + sinh² s + sinh² r)` (`GX.fuchsK`, symmetric),
  `cos d_sph − cos Δτ = (cosh Δs − cosh d_hyp) / (K₁ K₂)` for the same angle in both laws.
* **Exactness of both relations** (`GX.hypLaw_le_iff_sphLaw_fuchs`, `GX.hypLaw_lt_iff_sphLaw_fuchs`):
  `d_hyp ≤ s₂ − s₁ ⟺ d_sph ≤ τ₂ − τ₁`, and the same with `<`; the time orientation on each side by
  `GX.fuchsTime_le_of_abs_sub_le` (`|Δr| ≤ Δs ⇒ Δτ ≥ 0`) and `GX.le_of_abs_fuchsRad_sub_le`
  (`|Δσ| ≤ Δτ ⇒ Δs ≥ 0`); on the cones, `GX.dist_le_iff_fuchsMap`, `GX.dist_lt_iff_fuchsMap`.
* **The chart** `GX.fuchsChart α` (an `OpenPartialHomeomorph`, source everything, target
  `GX.fuchsDomain α = {|τ| < π/2 − d(apex, ·)}`, the static domain of
  `GX.SphHemiCone.isCauchySurfaceOn_staticDomain_timeBound`): the map `GX.fuchsMap`
  (`(s, (r, θ)) ↦ (τ, (σ, θ))`, well defined on the apex, `GX.fuchsSpace`), its inverse
  `GX.fuchsInvMap` (`sinh s = sin τ / W`, `sinh r = sin σ / W`, `W = √(cos² σ − sin² τ)`); both
  continuous through the identity (`GX.continuous_fuchsMap`, `GX.continuousOn_fuchsInvMap`).
* **The causal isomorphism** `GX.chartIso_fuchsChart` (`Causal.ChartIso` from
  `Causal.staticCausality (HypPlaneCone α)` onto `Causal.staticCausality (SphHemiCone α)`, every open
  set, both relations), and `GX.isCausalIso_fuchsChart` onto the restriction to the domain. It
  rests on a model-free transfer, `GX.chartIso_staticCausality_of_dist`: a chart of static
  spacetimes over geodesic spaces carrying the two global relations `d ≤ Δt`, `d < Δt` is a
  `ChartIso` (`GX.staticLe_image`: a causal graph is carried to a curve of strictly increasing time,
  reparametrised by its time; `GX.staticLt_image`: a short first piece in a ball, then push-up).
* **The slices** `{s = 0}` and `{τ = 0}` correspond (`GX.fuchsChart_preimage_slice`,
  `GX.fuchsChart_image_slice`), the apex lines too (`GX.fuchsMap_apex`).
* **At `α = 2π`**: `GX.fuchsAdSChart` (followed by `GX.sphHemiConeTwoPiIso` and
  `GX.adsStaticHomeo⁻¹`) has image `adsStaticDomain` (`GX.image_fuchsAdSChart`), is a `ChartIso`
  onto `GX.adsCoverCausality` (`GX.chartIso_fuchsAdSChart`), and read in `ℝ^{2,2}` it is the
  paper's `F`: `π(Ψ(s, x)) = cos t · x + sin t · n`, `t = arctan(sinh s)`, `x = (cosh r, 0, sinh r e^{iθ})`
  on `AdS₃ ∩ n^⊥` (`GX.adsCoverMap_fuchsAdSChart`, `GX.hypPlanePt_mem`,
  `GX.kPolar_hypPlanePt_adsNormalVec`, isometric: `GX.kPolar_hypPlanePt`).
* **Instances**: `α = π`, `α = 3π` (`GX.chartIso_fuchsChart_pi`, `…_three_pi`), and a numerical
  pair (`GX.fuchs_instance`).

## Hypothesis checklist

| N44 § 3 / the target | here |
|---|---|
| `α > 0` | ✓ `[Fact (0 < α)]`, only for the `ChartIso` (the geodesic structures); the chart, its inverse and the identity hold for every `α` |
| both laws through `min(δ, π)` | ✓ the angle `angDist` is the same in `HypPlaneCone` and `SphHemiCone`; the identity holds for every angle |
| `|Δτ| < π` on the domain | ✓ used through `|τ| < π/2` (`abs_fuchsTime_lt`) |
| the strict form for `≪` | ✓ `hypLaw_lt_iff_sphLaw_fuchs` |
| time orientation (`∂_s τ ≥ |∂_r τ|`) | ✓ in the integrated form `|Δr| ≤ Δs ⇒ Δτ ≥ 0`, by `sinh` monotone; the converse by `sin` on the domain |

## SCOPE (disclosed)

* The normal evolution is matched in `ℝ^{2,2}` through `adsCoverMap` for the points
  `x(r, θ) = (cosh r, 0, sinh r e^{iθ})` of `S = n^⊥`, an isometric parametrisation of `S` by
  `HypPlaneCone (2π)` (`GX.kPolar_hypPlanePt`: `−⟨x, y⟩ = cosh d`); it is not composed here with
  `GX.hypPlaneConeTwoPiIso` (which reads `ℍ²` in the upper half-plane). Surjectivity onto `S` is
  not stated.
* The pull-back of the metric (`h = cos² t (−ds² + μ)`, l.2818–2819) is not formalized (no
  Lorentzian metric is defined on `S` or `M(S)`); the causal structure is the formal content.
* The general transfer `GX.chartIso_staticCausality_of_dist` is model-free (a candidate for
  lean-causal).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

namespace GX

open Set Real Metric Topology

/-! ## 1. The coordinates of the chart and the exact identity of the two laws of cosines -/

/-- The static time `τ = arctan(sinh s / cosh r)` of the Fuchsian chart. -/
noncomputable def fuchsTime (s r : ℝ) : ℝ := arctan (sinh s / cosh r)

/-- The spherical radius `σ = arctan(sinh r / cosh s)` of the Fuchsian chart. -/
noncomputable def fuchsRad (s r : ℝ) : ℝ := arctan (sinh r / cosh s)

/-- The common normaliser `K = √(sinh² s + cosh² r) = √(1 + sinh² s + sinh² r)`. -/
noncomputable def fuchsK (s r : ℝ) : ℝ := √(sinh s ^ 2 + cosh r ^ 2)

theorem fuchsK_pos (s r : ℝ) : 0 < fuchsK s r :=
  sqrt_pos.2 (by positivity)

theorem fuchsK_sq (s r : ℝ) : fuchsK s r ^ 2 = sinh s ^ 2 + cosh r ^ 2 :=
  sq_sqrt (by positivity)

theorem fuchsK_symm (s r : ℝ) : √(sinh r ^ 2 + cosh s ^ 2) = fuchsK s r := by
  rw [fuchsK]; congr 1; rw [cosh_sq, cosh_sq]; ring

/-- `cos (arctan (a / b)) = b / √(a² + b²)` for `b > 0`. -/
theorem cos_arctan_div {a b : ℝ} (hb : 0 < b) : cos (arctan (a / b)) = b / √(a ^ 2 + b ^ 2) := by
  have h : √(1 + (a / b) ^ 2) = √(a ^ 2 + b ^ 2) / b := by
    rw [show 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 by field_simp; ring,
      sqrt_div' _ (sq_nonneg b), sqrt_sq hb.le]
  rw [cos_arctan, h, one_div_div]

/-- `sin (arctan (a / b)) = a / √(a² + b²)` for `b > 0`. -/
theorem sin_arctan_div {a b : ℝ} (hb : 0 < b) : sin (arctan (a / b)) = a / √(a ^ 2 + b ^ 2) := by
  have h : √(1 + (a / b) ^ 2) = √(a ^ 2 + b ^ 2) / b := by
    rw [show 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 by field_simp; ring,
      sqrt_div' _ (sq_nonneg b), sqrt_sq hb.le]
  rw [sin_arctan, h, div_div_div_cancel_right₀ hb.ne']

theorem cos_fuchsTime (s r : ℝ) : cos (fuchsTime s r) = cosh r / fuchsK s r :=
  cos_arctan_div (cosh_pos r)

theorem sin_fuchsTime (s r : ℝ) : sin (fuchsTime s r) = sinh s / fuchsK s r :=
  sin_arctan_div (cosh_pos r)

theorem cos_fuchsRad (s r : ℝ) : cos (fuchsRad s r) = cosh s / fuchsK s r := by
  rw [fuchsRad, cos_arctan_div (cosh_pos s), fuchsK_symm]

theorem sin_fuchsRad (s r : ℝ) : sin (fuchsRad s r) = sinh r / fuchsK s r := by
  rw [fuchsRad, sin_arctan_div (cosh_pos s), fuchsK_symm]

/-- **The exact identity of the two laws of cosines** under the Fuchsian chart:
`cos d_sph − cos Δτ = (cosh Δs − cosh d_hyp) / (K₁ K₂)`, the same angle `a` in both laws. -/
theorem cos_sphLaw_fuchs_sub (s₁ r₁ s₂ r₂ a : ℝ) :
    cos (sphLaw (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a) - cos (fuchsTime s₂ r₂ - fuchsTime s₁ r₁) =
      (cosh (s₂ - s₁) - cosh (hypLaw r₁ r₂ a)) / (fuchsK s₁ r₁ * fuchsK s₂ r₂) := by
  rw [cos_sphLaw, cos_sub, cosh_hypLaw, cosh_sub, cos_fuchsTime, cos_fuchsTime, sin_fuchsTime,
    sin_fuchsTime, cos_fuchsRad, cos_fuchsRad, sin_fuchsRad, sin_fuchsRad]
  have h1 := (fuchsK_pos s₁ r₁).ne'
  have h2 := (fuchsK_pos s₂ r₂).ne'
  field_simp
  ring

theorem fuchsRad_nonneg (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ fuchsRad s r :=
  arctan_nonneg.2 (div_nonneg (sinh_nonneg_iff.2 hr) (cosh_pos s).le)

theorem fuchsRad_lt (s r : ℝ) : fuchsRad s r < π / 2 := arctan_lt_pi_div_two _

theorem abs_fuchsTime_lt (s r : ℝ) : |fuchsTime s r| < π / 2 :=
  abs_lt.2 ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

theorem abs_arctan (x : ℝ) : |arctan x| = arctan |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by have := arctan_strictMono.monotone h; rwa [arctan_zero] at this), arctan_neg]

/-- **The chart lands in the static domain**: `|τ| + σ < π/2`. -/
theorem abs_fuchsTime_add_fuchsRad_lt (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |fuchsTime s r| + fuchsRad s r < π / 2 := by
  have hsr : 0 ≤ sinh r := sinh_nonneg_iff.2 hr
  have hs : |sinh s| < cosh s := by rw [abs_sinh, ← cosh_abs]; exact sinh_lt_cosh _
  have hr' : sinh r < cosh r := sinh_lt_cosh r
  have hcr := cosh_pos r
  have hcs := cosh_pos s
  have hprod : |sinh s / cosh r| * (sinh r / cosh s) < 1 := by
    rw [abs_div, abs_of_pos hcr, div_mul_div_comm, div_lt_one (by positivity)]
    calc |sinh s| * sinh r ≤ |sinh s| * cosh r := by gcongr
      _ < cosh s * cosh r := by gcongr
      _ = cosh r * cosh s := mul_comm _ _
  rw [fuchsTime, abs_arctan, fuchsRad, arctan_add hprod]
  exact arctan_lt_pi_div_two _

/-- `sin x ≤ sin y` for `x ≤ y`, `x ≥ −π/2`, `x + y ≤ π`. -/
theorem sin_le_sin_of_add_le {x y : ℝ} (hxy : x ≤ y) (hx : -(π / 2) ≤ x) (hs : x + y ≤ π) :
    sin x ≤ sin y := by
  rcases le_total y (π / 2) with hy | hy
  · exact sin_le_sin_of_le_of_le_pi_div_two hx hy hxy
  · rw [← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two hx (by linarith) (by linarith)

/-- `sin x ≤ sin y` for `x ≤ y`, `y ≤ π/2`, `x + y ≥ −π`. -/
theorem sin_le_sin_of_neg_le_add {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ π / 2) (hs : -π ≤ x + y) :
    sin x ≤ sin y := by
  have := sin_le_sin_of_add_le (x := -y) (y := -x) (by linarith) (by linarith) (by linarith)
  rw [sin_neg, sin_neg] at this
  linarith

/-- **The time orientation, hyperbolic side**: `|Δr| ≤ Δs` gives `Δτ ≥ 0`. -/
theorem fuchsTime_le_of_abs_sub_le {s₁ r₁ s₂ r₂ : ℝ} (h : |r₂ - r₁| ≤ s₂ - s₁) :
    fuchsTime s₁ r₁ ≤ fuchsTime s₂ r₂ := by
  refine arctan_strictMono.monotone ?_
  rw [div_le_div_iff₀ (cosh_pos r₁) (cosh_pos r₂)]
  have e1 : sinh s₁ * cosh r₂ = (sinh (s₁ + r₂) + sinh (s₁ - r₂)) / 2 := by
    rw [sinh_add, sinh_sub]; ring
  have e2 : sinh s₂ * cosh r₁ = (sinh (s₂ + r₁) + sinh (s₂ - r₁)) / 2 := by
    rw [sinh_add, sinh_sub]; ring
  rw [abs_le] at h
  have h1 : sinh (s₁ + r₂) ≤ sinh (s₂ + r₁) := sinh_le_sinh.2 (by linarith)
  have h2 : sinh (s₁ - r₂) ≤ sinh (s₂ - r₁) := sinh_le_sinh.2 (by linarith)
  rw [e1, e2]; linarith

theorem sinh_eq_fuchsK_mul_sin (s r : ℝ) : sinh s = fuchsK s r * sin (fuchsTime s r) := by
  rw [sin_fuchsTime]; field_simp [(fuchsK_pos s r).ne']

theorem cosh_eq_fuchsK_mul_cos (s r : ℝ) : cosh s = fuchsK s r * cos (fuchsRad s r) := by
  rw [cos_fuchsRad]; field_simp [(fuchsK_pos s r).ne']

/-- **The time orientation, spherical side**: `|Δσ| ≤ Δτ` gives `Δs ≥ 0`. -/
theorem le_of_abs_fuchsRad_sub_le {s₁ r₁ s₂ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h : |fuchsRad s₂ r₂ - fuchsRad s₁ r₁| ≤ fuchsTime s₂ r₂ - fuchsTime s₁ r₁) : s₁ ≤ s₂ := by
  set τ₁ := fuchsTime s₁ r₁
  set τ₂ := fuchsTime s₂ r₂
  set σ₁ := fuchsRad s₁ r₁
  set σ₂ := fuchsRad s₂ r₂
  have d₁ := abs_fuchsTime_add_fuchsRad_lt s₁ hr₁
  have d₂ := abs_fuchsTime_add_fuchsRad_lt s₂ hr₂
  have n₁ := fuchsRad_nonneg s₁ hr₁
  have n₂ := fuchsRad_nonneg s₂ hr₂
  have a₁ := abs_lt.1 (abs_fuchsTime_lt s₁ r₁)
  have a₂ := abs_lt.1 (abs_fuchsTime_lt s₂ r₂)
  have b₁' := neg_abs_le τ₁
  have b₂' := neg_abs_le τ₂
  have b₂ := le_abs_self τ₂
  rw [abs_le] at h
  have key : sin τ₁ * cos σ₂ ≤ sin τ₂ * cos σ₁ := by
    have e1 : sin τ₁ * cos σ₂ = (sin (τ₁ + σ₂) + sin (τ₁ - σ₂)) / 2 := by
      rw [sin_add, sin_sub]; ring
    have e2 : sin τ₂ * cos σ₁ = (sin (τ₂ + σ₁) + sin (τ₂ - σ₁)) / 2 := by
      rw [sin_add, sin_sub]; ring
    have h1 : sin (τ₁ + σ₂) ≤ sin (τ₂ + σ₁) :=
      sin_le_sin_of_add_le (by linarith) (by linarith) (by linarith)
    have h2 : sin (τ₁ - σ₂) ≤ sin (τ₂ - σ₁) :=
      sin_le_sin_of_neg_le_add (by linarith) (by linarith) (by linarith)
    rw [e1, e2]; linarith
  have hsinh : sinh (s₂ - s₁) = fuchsK s₁ r₁ * fuchsK s₂ r₂ * (sin τ₂ * cos σ₁ - sin τ₁ * cos σ₂) := by
    rw [sinh_sub, sinh_eq_fuchsK_mul_sin s₂ r₂, sinh_eq_fuchsK_mul_sin s₁ r₁,
      cosh_eq_fuchsK_mul_cos s₁ r₁, cosh_eq_fuchsK_mul_cos s₂ r₂]; ring
  have : 0 ≤ sinh (s₂ - s₁) := by
    rw [hsinh]
    exact mul_nonneg (mul_pos (fuchsK_pos _ _) (fuchsK_pos _ _)).le (by linarith)
  linarith [sinh_nonneg_iff.1 this]

/-- The identity of `cos_sphLaw_fuchs_sub`, solved for `cosh Δs − cosh d_hyp`. -/
theorem cosh_sub_cosh_hypLaw_fuchs (s₁ r₁ s₂ r₂ a : ℝ) :
    cosh (s₂ - s₁) - cosh (hypLaw r₁ r₂ a) =
      (cos (sphLaw (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a) -
        cos (fuchsTime s₂ r₂ - fuchsTime s₁ r₁)) * (fuchsK s₁ r₁ * fuchsK s₂ r₂) := by
  rw [cos_sphLaw_fuchs_sub]
  have h1 := (fuchsK_pos s₁ r₁).ne'
  have h2 := (fuchsK_pos s₂ r₂).ne'
  field_simp

/-- **The causal relation is exact under the chart**: `d_hyp ≤ s₂ − s₁ ⟺ d_sph ≤ τ₂ − τ₁`, for
every angle `a` (the same angle `min(δ, π)` enters both laws). -/
theorem hypLaw_le_iff_sphLaw_fuchs {s₁ r₁ s₂ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : ℝ) :
    hypLaw r₁ r₂ a ≤ s₂ - s₁ ↔
      sphLaw (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a ≤ fuchsTime s₂ r₂ - fuchsTime s₁ r₁ := by
  have hX := cosh_sub_cosh_hypLaw_fuchs s₁ r₁ s₂ r₂ a
  have hK := mul_pos (fuchsK_pos s₁ r₁) (fuchsK_pos s₂ r₂)
  have a₁ := abs_lt.1 (abs_fuchsTime_lt s₁ r₁)
  have a₂ := abs_lt.1 (abs_fuchsTime_lt s₂ r₂)
  have hd0 := hypLaw_nonneg r₁ r₂ a
  have hs0 := sphLaw_nonneg (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a
  have hsπ := sphLaw_le_pi (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a
  constructor
  · intro h
    have habs : |r₂ - r₁| ≤ s₂ - s₁ := by
      rw [abs_sub_comm]; exact (abs_sub_le_hypLaw hr₁ hr₂ a).trans h
    have hτ := fuchsTime_le_of_abs_sub_le habs
    have hc : cosh (hypLaw r₁ r₂ a) ≤ cosh (s₂ - s₁) :=
      cosh_le_cosh.2 (by rw [abs_of_nonneg hd0, abs_of_nonneg (by linarith)]; exact h)
    by_contra hlt
    rw [not_le] at hlt
    have := cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.2 hτ) hsπ hlt
    nlinarith
  · intro h
    have hσ1 := sin_nonneg_of_nonneg_of_le_pi (fuchsRad_nonneg s₁ hr₁)
      (by linarith [fuchsRad_lt s₁ r₁, pi_pos])
    have hσ2 := sin_nonneg_of_nonneg_of_le_pi (fuchsRad_nonneg s₂ hr₂)
      (by linarith [fuchsRad_lt s₂ r₂, pi_pos])
    have hσπ : |fuchsRad s₁ r₁ - fuchsRad s₂ r₂| ≤ π := by
      rw [abs_le]; constructor <;> linarith [fuchsRad_nonneg s₁ hr₁, fuchsRad_nonneg s₂ hr₂,
        fuchsRad_lt s₁ r₁, fuchsRad_lt s₂ r₂, pi_pos]
    have habs : |fuchsRad s₂ r₂ - fuchsRad s₁ r₁| ≤ fuchsTime s₂ r₂ - fuchsTime s₁ r₁ := by
      rw [abs_sub_comm]; exact (abs_sub_le_sphLaw hσ1 hσ2 hσπ a).trans h
    have hs := le_of_abs_fuchsRad_sub_le hr₁ hr₂ habs
    have hc := cos_le_cos_of_nonneg_of_le_pi hs0 (by linarith) h
    have hX0 : cosh (hypLaw r₁ r₂ a) ≤ cosh (s₂ - s₁) := by nlinarith
    have := cosh_le_cosh.1 hX0
    rwa [abs_of_nonneg hd0, abs_of_nonneg (by linarith)] at this

/-- **The chronological relation is exact under the chart**: `d_hyp < s₂ − s₁ ⟺ d_sph < τ₂ − τ₁`. -/
theorem hypLaw_lt_iff_sphLaw_fuchs {s₁ r₁ s₂ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : ℝ) :
    hypLaw r₁ r₂ a < s₂ - s₁ ↔
      sphLaw (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a < fuchsTime s₂ r₂ - fuchsTime s₁ r₁ := by
  have hX := cosh_sub_cosh_hypLaw_fuchs s₁ r₁ s₂ r₂ a
  have hK := mul_pos (fuchsK_pos s₁ r₁) (fuchsK_pos s₂ r₂)
  have a₁ := abs_lt.1 (abs_fuchsTime_lt s₁ r₁)
  have a₂ := abs_lt.1 (abs_fuchsTime_lt s₂ r₂)
  have hd0 := hypLaw_nonneg r₁ r₂ a
  have hs0 := sphLaw_nonneg (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a
  have hsπ := sphLaw_le_pi (fuchsRad s₁ r₁) (fuchsRad s₂ r₂) a
  constructor
  · intro h
    have hτ := ((hypLaw_le_iff_sphLaw_fuchs hr₁ hr₂ a).1 h.le)
    have hτ' : 0 ≤ fuchsTime s₂ r₂ - fuchsTime s₁ r₁ := hs0.trans hτ
    have hc : cosh (hypLaw r₁ r₂ a) < cosh (s₂ - s₁) :=
      cosh_lt_cosh.2 (by rw [abs_of_nonneg hd0, abs_of_nonneg (by linarith)]; exact h)
    by_contra hlt
    rw [not_lt] at hlt
    have := cos_le_cos_of_nonneg_of_le_pi hτ' hsπ hlt
    nlinarith
  · intro h
    have hs := (hypLaw_le_iff_sphLaw_fuchs hr₁ hr₂ a).2 h.le
    have hc := cos_lt_cos_of_nonneg_of_le_pi hs0 (by linarith) h
    have hX0 : cosh (hypLaw r₁ r₂ a) < cosh (s₂ - s₁) := by nlinarith
    have := cosh_lt_cosh.1 hX0
    rwa [abs_of_nonneg hd0, abs_of_nonneg (by linarith)] at this

/-! ## 2. The inverse coordinates -/

/-- `W = √(cos² σ − sin² τ)`, positive on the static domain `|τ| + σ < π/2`. -/
noncomputable def fuchsW (τ σ : ℝ) : ℝ := √(cos σ ^ 2 - sin τ ^ 2)

/-- The hyperbolic time `s = arsinh(sin τ / W)` of the inverse chart. -/
noncomputable def fuchsInvTime (τ σ : ℝ) : ℝ := arsinh (sin τ / fuchsW τ σ)

/-- The hyperbolic radius `r = arsinh(sin σ / W)` of the inverse chart. -/
noncomputable def fuchsInvRad (τ σ : ℝ) : ℝ := arsinh (sin σ / fuchsW τ σ)

theorem fuchsW_fuchs (s r : ℝ) : fuchsW (fuchsTime s r) (fuchsRad s r) = (fuchsK s r)⁻¹ := by
  have hK := fuchsK_pos s r
  rw [fuchsW, cos_fuchsRad, sin_fuchsTime, div_pow, div_pow, ← sub_div, cosh_sq',
    show 1 + sinh s ^ 2 - sinh s ^ 2 = 1 by ring, sqrt_div' _ (sq_nonneg _), sqrt_one,
    sqrt_sq hK.le, one_div]

theorem fuchsInvTime_fuchs (s r : ℝ) : fuchsInvTime (fuchsTime s r) (fuchsRad s r) = s := by
  have hK := (fuchsK_pos s r).ne'
  rw [fuchsInvTime, fuchsW_fuchs, sin_fuchsTime, div_inv_eq_mul, div_mul_cancel₀ _ hK,
    arsinh_sinh]

theorem fuchsInvRad_fuchs (s r : ℝ) : fuchsInvRad (fuchsTime s r) (fuchsRad s r) = r := by
  have hK := (fuchsK_pos s r).ne'
  rw [fuchsInvRad, fuchsW_fuchs, sin_fuchsRad, div_inv_eq_mul, div_mul_cancel₀ _ hK,
    arsinh_sinh]

theorem fuchsInvRad_nonneg {τ σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ π) : 0 ≤ fuchsInvRad τ σ :=
  arsinh_nonneg_iff.2 (div_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 h1) (sqrt_nonneg _))

theorem fuchsInvRad_zero (τ : ℝ) : fuchsInvRad τ 0 = 0 := by
  rw [fuchsInvRad, sin_zero, zero_div, arsinh_zero]

theorem fuchsRad_zero (s : ℝ) : fuchsRad s 0 = 0 := by
  rw [fuchsRad, sinh_zero, zero_div, arctan_zero]

section Domain

variable {τ σ : ℝ} (h0 : 0 ≤ σ) (hd : |τ| + σ < π / 2)
include h0 hd

theorem fuchsW_sq : fuchsW τ σ ^ 2 = cos σ ^ 2 - sin τ ^ 2 := by
  rw [fuchsW, sq_sqrt]
  have e : cos σ ^ 2 - sin τ ^ 2 = cos (σ + τ) * cos (σ - τ) := by
    rw [cos_add, cos_sub]; nlinarith [sin_sq_add_cos_sq σ, sin_sq_add_cos_sq τ]
  rw [e]
  have h := le_abs_self τ
  have h' := neg_abs_le τ
  exact (mul_pos (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)).le

theorem fuchsW_pos : 0 < fuchsW τ σ := by
  rw [fuchsW]
  apply sqrt_pos.2
  have e : cos σ ^ 2 - sin τ ^ 2 = cos (σ + τ) * cos (σ - τ) := by
    rw [cos_add, cos_sub]; nlinarith [sin_sq_add_cos_sq σ, sin_sq_add_cos_sq τ]
  rw [e]
  have h' := neg_abs_le τ
  have h := le_abs_self τ
  exact mul_pos (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem cos_pos_of_dom_left : 0 < cos σ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [abs_nonneg τ]⟩

theorem cos_pos_of_dom_right : 0 < cos τ := by
  have := abs_lt.1 (show |τ| < π / 2 by linarith)
  exact cos_pos_of_mem_Ioo ⟨this.1, this.2⟩

theorem cosh_fuchsInvTime : cosh (fuchsInvTime τ σ) = cos σ / fuchsW τ σ := by
  have hW := fuchsW_pos h0 hd
  have hW2 := fuchsW_sq h0 hd
  have hc := cos_pos_of_dom_left h0 hd
  rw [fuchsInvTime, cosh_arsinh]
  rw [show 1 + (sin τ / fuchsW τ σ) ^ 2 = cos σ ^ 2 / fuchsW τ σ ^ 2 by
    field_simp; linarith, sqrt_div' _ (sq_nonneg _), sqrt_sq hc.le, sqrt_sq hW.le]

theorem cosh_fuchsInvRad : cosh (fuchsInvRad τ σ) = cos τ / fuchsW τ σ := by
  have hW := fuchsW_pos h0 hd
  have hW2 := fuchsW_sq h0 hd
  have hc := cos_pos_of_dom_right h0 hd
  rw [fuchsInvRad, cosh_arsinh]
  rw [show 1 + (sin σ / fuchsW τ σ) ^ 2 = cos τ ^ 2 / fuchsW τ σ ^ 2 by
    field_simp; nlinarith [sin_sq_add_cos_sq σ, sin_sq_add_cos_sq τ],
    sqrt_div' _ (sq_nonneg _), sqrt_sq hc.le, sqrt_sq hW.le]

theorem fuchsTime_fuchsInv : fuchsTime (fuchsInvTime τ σ) (fuchsInvRad τ σ) = τ := by
  have hW := (fuchsW_pos h0 hd).ne'
  have hτ := abs_lt.1 (show |τ| < π / 2 by linarith)
  rw [fuchsTime, cosh_fuchsInvRad h0 hd, fuchsInvTime, sinh_arsinh,
    div_div_div_cancel_right₀ hW, ← tan_eq_sin_div_cos, arctan_tan hτ.1 hτ.2]

theorem fuchsRad_fuchsInv : fuchsRad (fuchsInvTime τ σ) (fuchsInvRad τ σ) = σ := by
  have hW := (fuchsW_pos h0 hd).ne'
  rw [fuchsRad, cosh_fuchsInvTime h0 hd, fuchsInvRad, sinh_arsinh,
    div_div_div_cancel_right₀ hW, ← tan_eq_sin_div_cos,
    arctan_tan (by linarith [pi_pos]) (by linarith [abs_nonneg τ])]

end Domain

/-! ## 3. Equality of points of the two cones in polar coordinates -/

theorem eq_of_angDist_eq_zero {α : ℝ} {θ₁ θ₂ : AddCircle α} (h : angDist θ₁ θ₂ = 0) : θ₁ = θ₂ := by
  by_contra hne
  have h1 : 0 < ‖θ₁ - θ₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : 0 < angDist θ₁ θ₂ := lt_min h1 pi_pos
  linarith

namespace HypPlaneCone

variable {α : ℝ}

/-- Two polar points give the same point of the hyperbolic cone iff they have the same radius and,
off the apex, the same direction. -/
theorem mk_eq_mk_iff_polar {p q : HypPlaneConePoint α} :
    mk p = mk q ↔ p.r = q.r ∧ (p.r = 0 ∨ p.θ = q.θ) := by
  constructor
  · intro h
    have hd := mk_eq_mk_iff.1 h
    have hr : p.r = q.r := by
      have := HypPlaneConePoint.abs_r_sub_le_dist p q
      rw [hd] at this
      linarith [abs_nonneg (p.r - q.r), abs_sub_le_iff.1 this]
    refine ⟨hr, ?_⟩
    rw [HypPlaneConePoint.dist_def, ← hr] at hd
    have hc := cosh_hypLaw p.r p.r (angDist p.θ q.θ)
    rw [hd, cosh_zero] at hc
    have hm : sinh p.r ^ 2 * (1 - cos (angDist p.θ q.θ)) = 0 := by nlinarith [cosh_sq p.r]
    rcases mul_eq_zero.1 hm with h1 | h1
    · left; exact sinh_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · right
      have h0 := angDist_nonneg p.θ q.θ
      have hπ := angDist_le_pi p.θ q.θ
      have : cos (angDist p.θ q.θ) = 1 := by linarith
      exact eq_of_angDist_eq_zero
        ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 this)
  · rintro ⟨hr, h | h⟩
    · exact mk_eq_mk_of_r_eq_zero h (hr ▸ h)
    · exact mk_eq_mk_iff.2 (by rw [HypPlaneConePoint.dist_same_dir h, hr, sub_self, abs_zero])

end HypPlaneCone

namespace SphHemiCone

variable {α : ℝ}

/-- Two polar points give the same point of `H_α` iff they have the same radius and, off the apex,
the same direction. -/
theorem mk_eq_mk_iff_polar {p q : SphHemiConePoint α} :
    mk p = mk q ↔ p.σ = q.σ ∧ (p.σ = 0 ∨ p.θ = q.θ) := by
  constructor
  · intro h
    have hd := mk_eq_mk_iff.1 h
    have hr : p.σ = q.σ := by
      have := SphHemiConePoint.abs_σ_sub_le_dist p q
      rw [hd] at this
      linarith [abs_nonneg (p.σ - q.σ), abs_sub_le_iff.1 this]
    refine ⟨hr, ?_⟩
    rw [SphHemiConePoint.dist_def, ← hr] at hd
    have hc := cos_sphLaw p.σ p.σ (angDist p.θ q.θ)
    rw [hd, cos_zero] at hc
    have hm : sin p.σ ^ 2 * (1 - cos (angDist p.θ q.θ)) = 0 := by
      nlinarith [sin_sq_add_cos_sq p.σ]
    rcases mul_eq_zero.1 hm with h1 | h1
    · left
      exact (sin_eq_zero_iff_of_lt_of_lt (by linarith [p.σ_nonneg, pi_pos])
        (by linarith [p.σ_lt, pi_pos])).1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · right
      have h0 := angDist_nonneg p.θ q.θ
      have hπ := angDist_le_pi p.θ q.θ
      have : cos (angDist p.θ q.θ) = 1 := by linarith
      exact eq_of_angDist_eq_zero
        ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 this)
  · rintro ⟨hr, h | h⟩
    · exact mk_eq_mk_of_σ_eq_zero h (hr ▸ h)
    · exact mk_eq_mk_iff.2 (by rw [SphHemiConePoint.dist_same_dir h, hr, sub_self, abs_zero])

end SphHemiCone

/-! ## 4. The chart on the cones -/

variable {α : ℝ}

/-- The polar point `(σ, θ)`, `σ = arctan(sinh r / cosh s)`, of the Fuchsian chart at time `s`. -/
noncomputable def fuchsPt (s : ℝ) (p : HypPlaneConePoint α) : SphHemiConePoint α :=
  ⟨fuchsRad s p.r, p.θ, fuchsRad_nonneg s p.r_nonneg, fuchsRad_lt s p.r⟩

/-- The polar point `(r, θ)`, `r = arsinh(sin σ / W)`, of the inverse chart at time `τ`. -/
noncomputable def fuchsInvPt (τ : ℝ) (q : SphHemiConePoint α) : HypPlaneConePoint α :=
  ⟨fuchsInvRad τ q.σ, q.θ, fuchsInvRad_nonneg q.σ_nonneg (by linarith [q.σ_lt, pi_pos])⟩

/-- The space part of the Fuchsian chart at time `s`, `(r, θ) ↦ (arctan(sinh r / cosh s), θ)`. -/
noncomputable def fuchsSpace (s : ℝ) : HypPlaneCone α → SphHemiCone α :=
  SeparationQuotient.lift (fun p => SphHemiCone.mk (fuchsPt s p)) fun p q h => by
    have h' : HypPlaneCone.mk p = HypPlaneCone.mk q := SeparationQuotient.mk_eq_mk.2 h
    obtain ⟨hr, h0⟩ := HypPlaneCone.mk_eq_mk_iff_polar.1 h'
    refine SphHemiCone.mk_eq_mk_iff_polar.2 ⟨by simp [fuchsPt, hr], ?_⟩
    rcases h0 with h0 | h0
    · left; simp [fuchsPt, h0, fuchsRad_zero]
    · right; exact h0

/-- The space part of the inverse chart at time `τ`. -/
noncomputable def fuchsInvSpace (τ : ℝ) : SphHemiCone α → HypPlaneCone α :=
  SeparationQuotient.lift (fun q => HypPlaneCone.mk (fuchsInvPt τ q)) fun p q h => by
    have h' : SphHemiCone.mk p = SphHemiCone.mk q := SeparationQuotient.mk_eq_mk.2 h
    obtain ⟨hr, h0⟩ := SphHemiCone.mk_eq_mk_iff_polar.1 h'
    refine HypPlaneCone.mk_eq_mk_iff_polar.2 ⟨by simp [fuchsInvPt, hr], ?_⟩
    rcases h0 with h0 | h0
    · left; simp [fuchsInvPt, h0, fuchsInvRad_zero]
    · right; exact h0

theorem fuchsSpace_mk (s : ℝ) (p : HypPlaneConePoint α) :
    fuchsSpace s (HypPlaneCone.mk p) = SphHemiCone.mk (fuchsPt s p) := rfl

theorem fuchsInvSpace_mk (τ : ℝ) (q : SphHemiConePoint α) :
    fuchsInvSpace τ (SphHemiCone.mk q) = HypPlaneCone.mk (fuchsInvPt τ q) := rfl

theorem rad_fuchsSpace (s : ℝ) (x : HypPlaneCone α) :
    SphHemiCone.rad (fuchsSpace s x) = fuchsRad s (HypPlaneCone.rad x) := by
  obtain ⟨p, rfl⟩ := HypPlaneCone.mk_surjective x
  rw [fuchsSpace_mk, SphHemiCone.rad_mk, HypPlaneCone.rad_mk]; rfl

theorem rad_fuchsInvSpace (τ : ℝ) (y : SphHemiCone α) :
    HypPlaneCone.rad (fuchsInvSpace τ y) = fuchsInvRad τ (SphHemiCone.rad y) := by
  obtain ⟨q, rfl⟩ := SphHemiCone.mk_surjective y
  rw [fuchsInvSpace_mk, SphHemiCone.rad_mk, HypPlaneCone.rad_mk]; rfl

/-- **The Fuchsian chart** `Ψ_α : ℝ × HypPlaneCone α → ℝ × SphHemiCone α`,
`(s, (r, θ)) ↦ (τ, (σ, θ))`, `tan τ = sinh s / cosh r`, `tan σ = sinh r / cosh s`. -/
noncomputable def fuchsMap (α : ℝ) (p : ℝ × HypPlaneCone α) : ℝ × SphHemiCone α :=
  (fuchsTime p.1 (HypPlaneCone.rad p.2), fuchsSpace p.1 p.2)

/-- The inverse of the Fuchsian chart, `(τ, (σ, θ)) ↦ (s, (r, θ))`, `sinh s = sin τ / W`,
`sinh r = sin σ / W`, `W = √(cos² σ − sin² τ)`; meaningful on the static domain. -/
noncomputable def fuchsInvMap (α : ℝ) (q : ℝ × SphHemiCone α) : ℝ × HypPlaneCone α :=
  (fuchsInvTime q.1 (SphHemiCone.rad q.2), fuchsInvSpace q.1 q.2)

theorem fuchsInvMap_fuchsMap (p : ℝ × HypPlaneCone α) : fuchsInvMap α (fuchsMap α p) = p := by
  obtain ⟨s, x⟩ := p
  obtain ⟨p, rfl⟩ := HypPlaneCone.mk_surjective x
  show (fuchsInvTime (fuchsTime s (HypPlaneCone.rad (HypPlaneCone.mk p)))
      (SphHemiCone.rad (fuchsSpace s (HypPlaneCone.mk p))),
    fuchsInvSpace (fuchsTime s (HypPlaneCone.rad (HypPlaneCone.mk p)))
      (fuchsSpace s (HypPlaneCone.mk p))) = (s, HypPlaneCone.mk p)
  rw [rad_fuchsSpace, HypPlaneCone.rad_mk, fuchsInvTime_fuchs, fuchsSpace_mk, fuchsInvSpace_mk]
  congr 2
  ext
  · exact fuchsInvRad_fuchs s p.r
  · rfl

/-- The static domain `{|τ| < π/2 − d(apex, x)}` of `ℝ × H_α`. -/
noncomputable abbrev fuchsDomain (α : ℝ) : TopologicalSpace.Opens (ℝ × SphHemiCone α) :=
  staticDomain _ _ (SphHemiCone.lipschitzWith_timeBound (α := α)).continuous
    (SphHemiCone.lipschitzWith_timeBound (α := α)).continuous

theorem mem_fuchsDomain {q : ℝ × SphHemiCone α} :
    q ∈ fuchsDomain α ↔ |q.1| + SphHemiCone.rad q.2 < π / 2 := by
  rw [fuchsDomain, mem_staticDomain_self_iff]
  constructor <;> intro h <;> linarith

theorem fuchsMap_mem (p : ℝ × HypPlaneCone α) : fuchsMap α p ∈ fuchsDomain α := by
  rw [mem_fuchsDomain]
  simp only [fuchsMap, rad_fuchsSpace]
  exact abs_fuchsTime_add_fuchsRad_lt _ (HypPlaneCone.rad_nonneg _)

theorem fuchsMap_fuchsInvMap {q : ℝ × SphHemiCone α} (hq : q ∈ fuchsDomain α) :
    fuchsMap α (fuchsInvMap α q) = q := by
  obtain ⟨τ, y⟩ := q
  obtain ⟨q, rfl⟩ := SphHemiCone.mk_surjective y
  rw [mem_fuchsDomain] at hq
  simp only [SphHemiCone.rad_mk] at hq
  show (fuchsTime (fuchsInvTime τ (SphHemiCone.rad (SphHemiCone.mk q)))
      (HypPlaneCone.rad (fuchsInvSpace τ (SphHemiCone.mk q))),
    fuchsSpace (fuchsInvTime τ (SphHemiCone.rad (SphHemiCone.mk q)))
      (fuchsInvSpace τ (SphHemiCone.mk q))) = (τ, SphHemiCone.mk q)
  rw [rad_fuchsInvSpace, SphHemiCone.rad_mk, fuchsTime_fuchsInv q.σ_nonneg hq, fuchsInvSpace_mk,
    fuchsSpace_mk]
  congr 2
  ext
  · exact fuchsRad_fuchsInv q.σ_nonneg hq
  · rfl

/-! ## 5. Continuity, through the identity of the two laws -/

/-- **The identity of the two laws on the cones**: for `x, y` in the hyperbolic cone,
`cos d(Ψ_s₁ x, Ψ_s₂ y) = cos Δτ + (cosh Δs − cosh d(x, y)) / (K₁ K₂)`. -/
theorem cos_dist_fuchsSpace (s₁ s₂ : ℝ) (x y : HypPlaneCone α) :
    cos (dist (fuchsSpace s₁ x) (fuchsSpace s₂ y)) =
      cos (fuchsTime s₂ (HypPlaneCone.rad y) - fuchsTime s₁ (HypPlaneCone.rad x)) +
        (cosh (s₂ - s₁) - cosh (dist x y)) /
          (fuchsK s₁ (HypPlaneCone.rad x) * fuchsK s₂ (HypPlaneCone.rad y)) := by
  obtain ⟨p, rfl⟩ := HypPlaneCone.mk_surjective x
  obtain ⟨q, rfl⟩ := HypPlaneCone.mk_surjective y
  rw [fuchsSpace_mk, fuchsSpace_mk, SphHemiCone.dist_mk, SphHemiConePoint.dist_def,
    HypPlaneCone.dist_mk, HypPlaneConePoint.dist_def, HypPlaneCone.rad_mk, HypPlaneCone.rad_mk]
  have := cos_sphLaw_fuchs_sub s₁ p.r s₂ q.r (angDist p.θ q.θ)
  simp only [fuchsPt]
  linarith

theorem dist_fuchsSpace (s₁ s₂ : ℝ) (x y : HypPlaneCone α) :
    dist (fuchsSpace s₁ x) (fuchsSpace s₂ y) =
      arccos (cos (fuchsTime s₂ (HypPlaneCone.rad y) - fuchsTime s₁ (HypPlaneCone.rad x)) +
        (cosh (s₂ - s₁) - cosh (dist x y)) /
          (fuchsK s₁ (HypPlaneCone.rad x) * fuchsK s₂ (HypPlaneCone.rad y))) := by
  rw [← cos_dist_fuchsSpace, arccos_cos dist_nonneg]
  obtain ⟨p, rfl⟩ := HypPlaneCone.mk_surjective x
  obtain ⟨q, rfl⟩ := HypPlaneCone.mk_surjective y
  rw [fuchsSpace_mk, fuchsSpace_mk, SphHemiCone.dist_mk, SphHemiConePoint.dist_def]
  exact sphLaw_le_pi _ _ _

theorem continuous_fuchsTime_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => fuchsTime (f x) (g x) :=
  continuous_arctan.comp ((continuous_sinh.comp hf).div (continuous_cosh.comp hg)
    fun _ => (cosh_pos _).ne')

theorem continuous_fuchsK_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => fuchsK (f x) (g x) :=
  (((continuous_sinh.comp hf).pow 2).add ((continuous_cosh.comp hg).pow 2)).sqrt

theorem HypPlaneCone.continuous_rad : Continuous (HypPlaneCone.rad (α := α)) :=
  continuous_const.dist continuous_id

/-- **The Fuchsian chart is continuous.** -/
theorem continuous_fuchsMap : Continuous (fuchsMap α) := by
  have hr := HypPlaneCone.continuous_rad (α := α)
  show Continuous fun p : ℝ × HypPlaneCone α =>
    (fuchsTime p.1 (HypPlaneCone.rad p.2), fuchsSpace p.1 p.2)
  refine (continuous_fuchsTime_comp continuous_fst (hr.comp continuous_snd)).prodMk ?_
  rw [continuous_iff_continuous_dist]
  simp only [dist_fuchsSpace]
  have c11 : Continuous fun P : (ℝ × HypPlaneCone α) × (ℝ × HypPlaneCone α) => P.1.1 :=
    continuous_fst.comp continuous_fst
  have c21 : Continuous fun P : (ℝ × HypPlaneCone α) × (ℝ × HypPlaneCone α) => P.2.1 :=
    continuous_fst.comp continuous_snd
  have c12 : Continuous fun P : (ℝ × HypPlaneCone α) × (ℝ × HypPlaneCone α) => P.1.2 :=
    continuous_snd.comp continuous_fst
  have c22 : Continuous fun P : (ℝ × HypPlaneCone α) × (ℝ × HypPlaneCone α) => P.2.2 :=
    continuous_snd.comp continuous_snd
  refine continuous_arccos.comp ((continuous_cos.comp
    ((continuous_fuchsTime_comp c21 (hr.comp c22)).sub
    (continuous_fuchsTime_comp c11 (hr.comp c12)))).add
    (Continuous.div ((continuous_cosh.comp (c21.sub c11)).sub (continuous_cosh.comp (c12.dist c22)))
      ((continuous_fuchsK_comp c11 (hr.comp c12)).mul (continuous_fuchsK_comp c21 (hr.comp c22)))
      fun P => (mul_pos (fuchsK_pos _ _) (fuchsK_pos _ _)).ne'))

/-- On the static domain, `cosh d` of the inverse images is the identity of the two laws read
backwards. -/
theorem cosh_dist_fuchsInvSpace {q₁ q₂ : ℝ × SphHemiCone α} (h₁ : q₁ ∈ fuchsDomain α)
    (h₂ : q₂ ∈ fuchsDomain α) :
    cosh (dist (fuchsInvSpace q₁.1 q₁.2) (fuchsInvSpace q₂.1 q₂.2)) =
      cosh (fuchsInvTime q₂.1 (SphHemiCone.rad q₂.2) - fuchsInvTime q₁.1 (SphHemiCone.rad q₁.2)) -
        fuchsK (fuchsInvTime q₁.1 (SphHemiCone.rad q₁.2))
            (fuchsInvRad q₁.1 (SphHemiCone.rad q₁.2)) *
          fuchsK (fuchsInvTime q₂.1 (SphHemiCone.rad q₂.2))
            (fuchsInvRad q₂.1 (SphHemiCone.rad q₂.2)) *
          (cos (dist q₁.2 q₂.2) - cos (q₂.1 - q₁.1)) := by
  have e₁ := fuchsMap_fuchsInvMap h₁
  have e₂ := fuchsMap_fuchsInvMap h₂
  have c := cos_dist_fuchsSpace (fuchsInvMap α q₁).1 (fuchsInvMap α q₂).1
    (fuchsInvMap α q₁).2 (fuchsInvMap α q₂).2
  have t₁ : fuchsTime (fuchsInvMap α q₁).1 (HypPlaneCone.rad (fuchsInvMap α q₁).2) = q₁.1 :=
    congrArg Prod.fst e₁
  have t₂ : fuchsTime (fuchsInvMap α q₂).1 (HypPlaneCone.rad (fuchsInvMap α q₂).2) = q₂.1 :=
    congrArg Prod.fst e₂
  have y₁ : fuchsSpace (fuchsInvMap α q₁).1 (fuchsInvMap α q₁).2 = q₁.2 := congrArg Prod.snd e₁
  have y₂ : fuchsSpace (fuchsInvMap α q₂).1 (fuchsInvMap α q₂).2 = q₂.2 := congrArg Prod.snd e₂
  rw [t₁, t₂, y₁, y₂] at c
  simp only [fuchsInvMap, rad_fuchsInvSpace] at c ⊢
  have hK := mul_pos (fuchsK_pos (fuchsInvTime q₁.1 (SphHemiCone.rad q₁.2))
      (fuchsInvRad q₁.1 (SphHemiCone.rad q₁.2)))
    (fuchsK_pos (fuchsInvTime q₂.1 (SphHemiCone.rad q₂.2))
      (fuchsInvRad q₂.1 (SphHemiCone.rad q₂.2)))
  rw [c, add_sub_cancel_left, mul_div_cancel₀ _ hK.ne']
  ring

theorem fuchsW_pos_of_mem {q : ℝ × SphHemiCone α} (h : q ∈ fuchsDomain α) :
    0 < fuchsW q.1 (SphHemiCone.rad q.2) :=
  fuchsW_pos (SphHemiCone.rad_nonneg _) (mem_fuchsDomain.1 h)

theorem continuous_fuchsW_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => fuchsW (f x) (g x) :=
  (((continuous_cos.comp hg).pow 2).sub ((continuous_sin.comp hf).pow 2)).sqrt

theorem continuous_fuchsInvTime_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hW : ∀ x, fuchsW (f x) (g x) ≠ 0) :
    Continuous fun x => fuchsInvTime (f x) (g x) :=
  continuous_arsinh.comp ((continuous_sin.comp hf).div (continuous_fuchsW_comp hf hg) hW)

theorem continuous_fuchsInvRad_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hW : ∀ x, fuchsW (f x) (g x) ≠ 0) :
    Continuous fun x => fuchsInvRad (f x) (g x) :=
  continuous_arsinh.comp ((continuous_sin.comp hg).div (continuous_fuchsW_comp hf hg) hW)

/-- **The inverse chart is continuous on the static domain.** -/
theorem continuousOn_fuchsInvMap : ContinuousOn (fuchsInvMap α) (fuchsDomain α) := by
  rw [continuousOn_iff_continuous_restrict]
  set D := ((fuchsDomain α : TopologicalSpace.Opens (ℝ × SphHemiCone α)) : Set (ℝ × SphHemiCone α))
  have hr := SphHemiCone.continuous_rad (α := α)
  have cτ : Continuous fun q : D => (q : ℝ × SphHemiCone α).1 :=
    continuous_fst.comp continuous_subtype_val
  have cσ : Continuous fun q : D => SphHemiCone.rad (q : ℝ × SphHemiCone α).2 :=
    hr.comp (continuous_snd.comp continuous_subtype_val)
  have hW : ∀ q : D, fuchsW (q : ℝ × SphHemiCone α).1
      (SphHemiCone.rad (q : ℝ × SphHemiCone α).2) ≠ 0 := fun q => (fuchsW_pos_of_mem q.2).ne'
  have cs := continuous_fuchsInvTime_comp cτ cσ hW
  have cr := continuous_fuchsInvRad_comp cτ cσ hW
  show Continuous fun q : D => (fuchsInvTime (q : ℝ × SphHemiCone α).1
    (SphHemiCone.rad (q : ℝ × SphHemiCone α).2),
      fuchsInvSpace (q : ℝ × SphHemiCone α).1 (q : ℝ × SphHemiCone α).2)
  refine cs.prodMk ?_
  rw [continuous_iff_continuous_dist]
  have e : (fun P : D × D => dist (fuchsInvSpace (P.1 : ℝ × SphHemiCone α).1
      (P.1 : ℝ × SphHemiCone α).2) (fuchsInvSpace (P.2 : ℝ × SphHemiCone α).1
      (P.2 : ℝ × SphHemiCone α).2)) = fun P => arcosh
        (cosh (fuchsInvTime (P.2 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.2 : ℝ × SphHemiCone α).2) -
          fuchsInvTime (P.1 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.1 : ℝ × SphHemiCone α).2)) -
        fuchsK (fuchsInvTime (P.1 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.1 : ℝ × SphHemiCone α).2))
          (fuchsInvRad (P.1 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.1 : ℝ × SphHemiCone α).2)) *
        fuchsK (fuchsInvTime (P.2 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.2 : ℝ × SphHemiCone α).2))
          (fuchsInvRad (P.2 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.2 : ℝ × SphHemiCone α).2)) *
        (cos (dist (P.1 : ℝ × SphHemiCone α).2 (P.2 : ℝ × SphHemiCone α).2) -
          cos ((P.2 : ℝ × SphHemiCone α).1 - (P.1 : ℝ × SphHemiCone α).1))) := by
    funext P
    rw [← cosh_dist_fuchsInvSpace P.1.2 P.2.2, arcosh_cosh dist_nonneg]
  rw [e]
  have hcosh : ∀ P : D × D, 1 ≤ cosh (fuchsInvTime (P.2 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.2 : ℝ × SphHemiCone α).2) -
          fuchsInvTime (P.1 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.1 : ℝ × SphHemiCone α).2)) -
        fuchsK (fuchsInvTime (P.1 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.1 : ℝ × SphHemiCone α).2))
          (fuchsInvRad (P.1 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.1 : ℝ × SphHemiCone α).2)) *
        fuchsK (fuchsInvTime (P.2 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.2 : ℝ × SphHemiCone α).2))
          (fuchsInvRad (P.2 : ℝ × SphHemiCone α).1
            (SphHemiCone.rad (P.2 : ℝ × SphHemiCone α).2)) *
        (cos (dist (P.1 : ℝ × SphHemiCone α).2 (P.2 : ℝ × SphHemiCone α).2) -
          cos ((P.2 : ℝ × SphHemiCone α).1 - (P.1 : ℝ × SphHemiCone α).1)) := fun P => by
    rw [← cosh_dist_fuchsInvSpace P.1.2 P.2.2]; exact one_le_cosh _
  refine continuousOn_arcosh.comp_continuous ?_ hcosh
  have f1 : Continuous fun P : D × D => P.1 := continuous_fst
  have f2 : Continuous fun P : D × D => P.2 := continuous_snd
  have c1 := cs.comp f1
  have c2 := cs.comp f2
  have k1 := continuous_fuchsK_comp (cs.comp f1) (cr.comp f1)
  have k2 := continuous_fuchsK_comp (cs.comp f2) (cr.comp f2)
  have d : Continuous fun P : D × D =>
      dist (P.1 : ℝ × SphHemiCone α).2 (P.2 : ℝ × SphHemiCone α).2 :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).dist
      ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)
  exact (continuous_cosh.comp (c2.sub c1)).sub ((k1.mul k2).mul ((continuous_cos.comp d).sub
    (continuous_cos.comp ((cτ.comp f2).sub (cτ.comp f1)))))

/-! ## 6. A model-free transfer: maps of static spacetimes preserving the global relations -/

section StaticTransfer

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **The image of a static causal curve.** A map `f` of `ℝ × X` into `ℝ × Y`, continuous and
injective on `U`, which carries the global causal relation `d ≤ Δt` of pairs of `U` to the global
causal relation of their images, carries `≤_U` to `≤_{f(U)}`: the image of a causal graph is a
curve along which the time is strictly increasing, and reparametrised by its time it is again a
1-Lipschitz graph. -/
theorem staticLe_image {f : ℝ × X → ℝ × Y} {U : Set (ℝ × X)} (hf : ContinuousOn f U)
    (hinj : InjOn f U)
    (hle : ∀ p ∈ U, ∀ q ∈ U, dist p.2 q.2 ≤ q.1 - p.1 → dist (f p).2 (f q).2 ≤ (f q).1 - (f p).1)
    {p q : ℝ × X} (h : Causal.staticLe U p q) : Causal.staticLe (f '' U) (f p) (f q) := by
  obtain ⟨hpq, γ, hγp, hγq, hc⟩ := h
  set a := p.1 with ha
  set b := q.1 with hb
  set c : ℝ → ℝ × Y := fun t => f (t, γ t) with hcdef
  have hmem : ∀ t ∈ Icc a b, ((t, γ t) : ℝ × X) ∈ U := hc.mem
  have hca : c a = f p := by rw [hcdef]; dsimp only; rw [hγp]
  have hcb : c b = f q := by rw [hcdef]; dsimp only; rw [hγq]
  have hpair : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' →
      dist (c t).2 (c t').2 ≤ (c t').1 - (c t).1 := by
    intro t ht t' ht' htt'
    refine hle _ (hmem t ht) _ (hmem t' ht') ?_
    have := hc.lip t ht t' ht'
    rw [one_mul, abs_of_nonpos (by linarith)] at this
    simpa using (by linarith : dist (γ t) (γ t') ≤ t' - t)
  have hcont : ContinuousOn c (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hc.lip.continuousOn) hmem
  have hτc : ContinuousOn (fun t => (c t).1) (Icc a b) := continuous_fst.comp_continuousOn hcont
  have hmono : StrictMonoOn (fun t => (c t).1) (Icc a b) := by
    intro t ht t' ht' hlt
    have h1 := hpair t ht t' ht' hlt.le
    rcases (dist_nonneg.trans h1).lt_or_eq with h2 | h2
    · simp only; linarith
    · exfalso
      have h3 : dist (c t).2 (c t').2 = 0 := le_antisymm (h2 ▸ h1) dist_nonneg
      have h4 : c t = c t' := Prod.ext (by linarith) (dist_eq_zero.1 h3)
      have h5 := hinj (hmem t ht) (hmem t' ht') h4
      exact hlt.ne (congrArg Prod.fst h5)
  have hab : (c a).1 ≤ (c b).1 :=
    hmono.monotoneOn ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  have hivt : ∀ u : Icc (c a).1 (c b).1, ∃ t ∈ Icc a b, (c t).1 = u := fun u =>
    intermediate_value_Icc hpq hτc u.2
  choose T hTmem hTval using hivt
  set γ' : ℝ → Y := fun u => (c (T (projIcc _ _ hab u))).2 with hγ'
  have hT : ∀ u ∈ Icc (c a).1 (c b).1, c (T (projIcc _ _ hab u)) = (u, γ' u) := by
    intro u hu
    refine Prod.ext ?_ rfl
    rw [hTval, projIcc_of_mem _ hu]
  have hTa : T (projIcc _ _ hab (c a).1) = a := by
    refine hmono.injOn (hTmem _) ⟨le_rfl, hpq⟩ ?_
    rw [hTval, projIcc_left]
  have hTb : T (projIcc _ _ hab (c b).1) = b := by
    refine hmono.injOn (hTmem _) ⟨hpq, le_rfl⟩ ?_
    rw [hTval, projIcc_right]
  refine ⟨by rw [← hca, ← hcb]; exact hab, γ', ?_, ?_, ⟨?_, ?_⟩⟩
  · rw [← hca, hγ']; dsimp only; rw [hTa]
  · rw [← hcb, hγ']; dsimp only; rw [hTb]
  · intro u hu u' hu'
    rw [← hca, ← hcb] at hu hu'
    rw [one_mul]
    have key : ∀ v ∈ Icc (c a).1 (c b).1, ∀ v' ∈ Icc (c a).1 (c b).1, v ≤ v' →
        dist (γ' v) (γ' v') ≤ v' - v := by
      intro v hv v' hv' hvv'
      have hTT : T (projIcc _ _ hab v) ≤ T (projIcc _ _ hab v') := by
        by_contra hlt
        rw [not_le] at hlt
        have := hmono (hTmem _) (hTmem _) hlt
        simp only [hTval, projIcc_of_mem _ hv, projIcc_of_mem _ hv'] at this
        linarith
      have := hpair _ (hTmem _) _ (hTmem _) hTT
      rw [hT v hv, hT v' hv'] at this
      exact this
    rcases le_total u u' with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith [key u hu u' hu' h]
    · rw [dist_comm, abs_of_nonneg (by linarith)]; exact key u' hu' u hu h
  · intro u hu
    rw [← hca, ← hcb] at hu
    rw [← hT u hu]
    exact ⟨_, hmem _ (hTmem _), rfl⟩

/-- **The image of a static chronological curve**, for a map carrying both global relations and
an open image: a short first piece is chronological by the global strict relation inside a ball of
the image, the rest causal by `staticLe_image`, and push-up joins them. -/
theorem staticLt_image [Causal.GeodesicSpace Y] {f : ℝ × X → ℝ × Y} {U : Set (ℝ × X)}
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hU : IsOpen (f '' U))
    (hle : ∀ p ∈ U, ∀ q ∈ U, dist p.2 q.2 ≤ q.1 - p.1 → dist (f p).2 (f q).2 ≤ (f q).1 - (f p).1)
    (hlt : ∀ p ∈ U, ∀ q ∈ U, dist p.2 q.2 < q.1 - p.1 → dist (f p).2 (f q).2 < (f q).1 - (f p).1)
    {p q : ℝ × X} (h : Causal.staticLt U p q) : Causal.staticLt (f '' U) (f p) (f q) := by
  obtain ⟨hpq, L, hL, γ, hγp, hγq, hc⟩ := h
  have hL0 : 0 ≤ L := hc.lip.nonneg hpq
  have hmem : ∀ t ∈ Icc p.1 q.1, ((t, γ t) : ℝ × X) ∈ U := hc.mem
  have hp : ((p.1, γ p.1) : ℝ × X) = p := Prod.ext rfl hγp
  have hpU : p ∈ U := hp ▸ hmem p.1 ⟨le_rfl, hpq.le⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU (f p) ⟨p, hpU, rfl⟩
  have hcont : ContinuousOn (fun t => f (t, γ t)) (Icc p.1 q.1) :=
    hf.comp (continuousOn_id.prodMk hc.lip.continuousOn) hmem
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousOn_iff.1 hcont p.1 ⟨le_rfl, hpq.le⟩ (ρ / 2)
    (half_pos hρ)
  set t₀ := min (p.1 + δ / 2) q.1 with ht₀
  have ht₀a : p.1 < t₀ := lt_min (by linarith) hpq
  have ht₀b : t₀ ≤ q.1 := min_le_right _ _
  have ht₀δ : t₀ ≤ p.1 + δ / 2 := min_le_left _ _
  set m : ℝ × X := (t₀, γ t₀) with hm
  have hmU : m ∈ U := hmem t₀ ⟨ht₀a.le, ht₀b⟩
  have hdm : dist (f m) (f p) < ρ / 2 := by
    have := hδc t₀ ⟨ht₀a.le, ht₀b⟩ (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rwa [hp] at this
  have h1 : Causal.staticLt (f '' U) (f p) (f m) := by
    refine Causal.staticLt_of_ball (ρ := ρ) (fun z hz => hball hz) ?_ ?_
    · refine hlt p hpU m hmU ?_
      have := hc.lip p.1 ⟨le_rfl, hpq.le⟩ t₀ ⟨ht₀a.le, ht₀b⟩
      rw [hγp, abs_of_neg (by linarith)] at this
      calc dist p.2 m.2 ≤ L * -(p.1 - t₀) := this
        _ < t₀ - p.1 := by nlinarith
    · have : |(f m).1 - (f p).1| ≤ dist (f m) (f p) := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      linarith [le_abs_self ((f m).1 - (f p).1)]
  have h2 : Causal.staticLe U m q :=
    ⟨ht₀b, γ, rfl, hγq, (hc.mono hL.le).restrict ht₀a.le le_rfl⟩
  exact Causal.staticLt_of_staticLt_of_staticLe hU h1 (staticLe_image hf hinj hle h2)

/-- **A chart of static spacetimes preserving the two global relations is a `Causal.ChartIso`.**
`e : ℝ × X ⇀ ℝ × Y`, with `d(x, y) ≤ t − s ⟺ d(e x, e y) ≤ e(t) − e(s)` and the same with `<`
for all pairs of its source, carries `≤_U` and `≪_U` to `≤_{e(U)}` and `≪_{e(U)}` for every
open `U` of its source. -/
theorem chartIso_staticCausality_of_dist [Causal.GeodesicSpace X] [Causal.GeodesicSpace Y]
    (e : OpenPartialHomeomorph (ℝ × X) (ℝ × Y))
    (hle : ∀ p ∈ e.source, ∀ q ∈ e.source,
      (dist p.2 q.2 ≤ q.1 - p.1 ↔ dist (e p).2 (e q).2 ≤ (e q).1 - (e p).1))
    (hlt : ∀ p ∈ e.source, ∀ q ∈ e.source,
      (dist p.2 q.2 < q.1 - p.1 ↔ dist (e p).2 (e q).2 < (e q).1 - (e p).1)) :
    Causal.ChartIso (Causal.staticCausality X) (Causal.staticCausality Y) e := by
  intro U hU x hx y hy
  have hUs : (U : Set (ℝ × X)) ⊆ e.source := hU
  have himg : ((Causal.chartImage e U : TopologicalSpace.Opens (ℝ × Y)) : Set (ℝ × Y)) =
      e '' U := Causal.coe_chartImage_of_le hU
  have hVt : e '' (U : Set (ℝ × X)) ⊆ e.target := fun _ ⟨z, hz, hze⟩ => hze ▸ e.map_source (hUs hz)
  have hback : e.symm '' (e '' (U : Set (ℝ × X))) = U :=
    e.toPartialEquiv.symm_image_image_of_subset_source hUs
  have hopen : IsOpen (e '' (U : Set (ℝ × X))) := e.isOpen_image_of_subset_source U.isOpen hUs
  have hopen' : IsOpen (e.symm '' (e '' (U : Set (ℝ × X)))) := by
    rw [hback]; exact U.isOpen
  have hcont : ContinuousOn e U := e.continuousOn.mono hUs
  have hinj : InjOn e U := e.injOn.mono hUs
  have hcont' : ContinuousOn e.symm (e '' U) := e.continuousOn_symm.mono hVt
  have hinj' : InjOn e.symm (e '' U) := e.symm.injOn.mono hVt
  have hle' : ∀ a ∈ e '' (U : Set (ℝ × X)), ∀ b ∈ e '' (U : Set (ℝ × X)),
      dist a.2 b.2 ≤ b.1 - a.1 → dist (e.symm a).2 (e.symm b).2 ≤ (e.symm b).1 - (e.symm a).1 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [e.left_inv (hUs ha), e.left_inv (hUs hb)]
    exact (hle a (hUs ha) b (hUs hb)).2 h
  have hlt' : ∀ a ∈ e '' (U : Set (ℝ × X)), ∀ b ∈ e '' (U : Set (ℝ × X)),
      dist a.2 b.2 < b.1 - a.1 → dist (e.symm a).2 (e.symm b).2 < (e.symm b).1 - (e.symm a).1 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [e.left_inv (hUs ha), e.left_inv (hUs hb)]
    exact (hlt a (hUs ha) b (hUs hb)).2 h
  rw [Causal.staticCausality.le_iff, Causal.staticCausality.le_iff, Causal.staticCausality.lt_iff,
    Causal.staticCausality.lt_iff, himg]
  refine ⟨⟨fun h => staticLe_image hcont hinj
      (fun a ha b hb => (hle a (hUs ha) b (hUs hb)).1) h, fun h => ?_⟩,
    ⟨fun h => staticLt_image hcont hinj hopen
      (fun a ha b hb => (hle a (hUs ha) b (hUs hb)).1)
      (fun a ha b hb => (hlt a (hUs ha) b (hUs hb)).1) h, fun h => ?_⟩⟩
  · have := staticLe_image hcont' hinj' hle' h
    rwa [hback, e.left_inv (hUs hx), e.left_inv (hUs hy)] at this
  · have := staticLt_image hcont' hinj' hopen' hle' hlt' h
    rwa [hback, e.left_inv (hUs hx), e.left_inv (hUs hy)] at this

end StaticTransfer

/-! ## 7. The Fuchsian chart is a causal isomorphism onto the static domain -/

/-- **The Fuchsian chart** `Ψ_α` as an open partial homeomorphism: source all of
`ℝ × HypPlaneCone α`, target the static domain `{|τ| < π/2 − d(apex, x)}` of `ℝ × H_α`. -/
noncomputable def fuchsChart (α : ℝ) :
    OpenPartialHomeomorph (ℝ × HypPlaneCone α) (ℝ × SphHemiCone α) where
  toFun := fuchsMap α
  invFun := fuchsInvMap α
  source := univ
  target := fuchsDomain α
  map_source' x _ := fuchsMap_mem x
  map_target' _ _ := mem_univ _
  left_inv' x _ := fuchsInvMap_fuchsMap x
  right_inv' _ hq := fuchsMap_fuchsInvMap hq
  open_source := isOpen_univ
  open_target := (fuchsDomain α).isOpen
  continuousOn_toFun := continuous_fuchsMap.continuousOn
  continuousOn_invFun := continuousOn_fuchsInvMap

@[simp] theorem fuchsChart_apply (p : ℝ × HypPlaneCone α) : fuchsChart α p = fuchsMap α p := rfl

@[simp] theorem fuchsChart_source : (fuchsChart α).source = univ := rfl

@[simp] theorem fuchsChart_target : (fuchsChart α).target = fuchsDomain α := rfl

theorem fuchsMap_mk (s : ℝ) (p : HypPlaneConePoint α) :
    fuchsMap α (s, HypPlaneCone.mk p) = (fuchsTime s p.r, SphHemiCone.mk (fuchsPt s p)) := by
  rw [fuchsMap, HypPlaneCone.rad_mk]; rfl

/-- **The causal relation, exactly**: `d_hyp(x, y) ≤ s₂ − s₁ ⟺ d_sph(Ψx, Ψy) ≤ τ₂ − τ₁`. -/
theorem dist_le_iff_fuchsMap (p q : ℝ × HypPlaneCone α) :
    dist p.2 q.2 ≤ q.1 - p.1 ↔
      dist (fuchsMap α p).2 (fuchsMap α q).2 ≤ (fuchsMap α q).1 - (fuchsMap α p).1 := by
  obtain ⟨s₁, x⟩ := p
  obtain ⟨s₂, y⟩ := q
  obtain ⟨P, rfl⟩ := HypPlaneCone.mk_surjective x
  obtain ⟨Q, rfl⟩ := HypPlaneCone.mk_surjective y
  rw [fuchsMap_mk, fuchsMap_mk]
  exact hypLaw_le_iff_sphLaw_fuchs P.r_nonneg Q.r_nonneg _

/-- **The chronological relation, exactly**: `d_hyp(x, y) < s₂ − s₁ ⟺ d_sph(Ψx, Ψy) < τ₂ − τ₁`. -/
theorem dist_lt_iff_fuchsMap (p q : ℝ × HypPlaneCone α) :
    dist p.2 q.2 < q.1 - p.1 ↔
      dist (fuchsMap α p).2 (fuchsMap α q).2 < (fuchsMap α q).1 - (fuchsMap α p).1 := by
  obtain ⟨s₁, x⟩ := p
  obtain ⟨s₂, y⟩ := q
  obtain ⟨P, rfl⟩ := HypPlaneCone.mk_surjective x
  obtain ⟨Q, rfl⟩ := HypPlaneCone.mk_surjective y
  rw [fuchsMap_mk, fuchsMap_mk]
  exact hypLaw_lt_iff_sphLaw_fuchs P.r_nonneg Q.r_nonneg _

/-- **The Fuchsian chart is a causal isomorphism** (`Causal.ChartIso`) from
`Causal.staticCausality (HypPlaneCone α)` onto `Causal.staticCausality (SphHemiCone α)` on the
static domain `{|τ| < π/2 − d(apex, x)}`: for every open `U` of `ℝ × HypPlaneCone α` and
`x, y ∈ U`, `x ≤_U y ⟺ Ψx ≤_{Ψ(U)} Ψy` and `x ≪_U y ⟺ Ψx ≪_{Ψ(U)} Ψy`. -/
theorem chartIso_fuchsChart [Fact (0 < α)] :
    Causal.ChartIso (Causal.staticCausality (HypPlaneCone α))
      (Causal.staticCausality (SphHemiCone α)) (fuchsChart α) :=
  chartIso_staticCausality_of_dist _ (fun p _ q _ => dist_le_iff_fuchsMap p q)
    (fun p _ q _ => dist_lt_iff_fuchsMap p q)

/-- The image of the Fuchsian chart is the whole static domain. -/
theorem image_fuchsChart : fuchsChart α '' univ = (fuchsDomain α : Set (ℝ × SphHemiCone α)) := by
  rw [← fuchsChart_source, (fuchsChart α).image_source_eq_target, fuchsChart_target]

/-- `τ = 0 ⟺ s = 0`. -/
theorem fuchsTime_eq_zero_iff {s r : ℝ} : fuchsTime s r = 0 ↔ s = 0 := by
  rw [fuchsTime, arctan_eq_zero_iff, div_eq_zero_iff, sinh_eq_zero]
  exact ⟨fun h => h.resolve_right (cosh_pos r).ne', Or.inl⟩

/-- **The slice `s = 0` goes onto the slice `τ = 0`**: the preimage of `{τ = 0}` is `{s = 0}`,
and the image of `{s = 0}` is the whole slice `{τ = 0}` of `ℝ × H_α` (which lies in the static
domain), the Cauchy surface of `GX.SphHemiCone.isCauchySurfaceOn_staticDomain_timeBound`. -/
theorem fuchsChart_preimage_slice :
    fuchsChart α ⁻¹' {q | q.1 = 0} = {p : ℝ × HypPlaneCone α | p.1 = 0} := by
  ext p
  simp only [mem_preimage, mem_setOf_eq, fuchsChart_apply, fuchsMap]
  exact fuchsTime_eq_zero_iff

theorem fuchsChart_image_slice :
    fuchsChart α '' {p : ℝ × HypPlaneCone α | p.1 = 0} = {q : ℝ × SphHemiCone α | q.1 = 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (fuchsChart_preimage_slice (α := α) ▸ hp : p ∈ fuchsChart α ⁻¹' {q | q.1 = 0})
  · intro hq
    have hD : q ∈ fuchsDomain α := by
      rw [mem_fuchsDomain, show q.1 = 0 from hq, abs_zero, zero_add]
      exact SphHemiCone.rad_lt _
    refine ⟨fuchsInvMap α q, ?_, fuchsMap_fuchsInvMap hD⟩
    have : fuchsChart α (fuchsInvMap α q) ∈ {q : ℝ × SphHemiCone α | q.1 = 0} := by
      rw [fuchsChart_apply, fuchsMap_fuchsInvMap hD]; exact hq
    rwa [← mem_preimage, fuchsChart_preimage_slice] at this

/-- The apex line `{r = 0}` goes onto the apex line `{σ = 0}`: `Ψ(s, apex) = (arctan(sinh s), apex)`. -/
theorem fuchsMap_apex (s : ℝ) :
    fuchsMap α (s, HypPlaneCone.apex) = (arctan (sinh s), SphHemiCone.apex) := by
  rw [HypPlaneCone.apex, fuchsMap_mk]
  simp only [fuchsTime, cosh_zero, div_one, Prod.mk.injEq, true_and]
  exact SphHemiCone.mk_eq_apex (fuchsRad_zero s)

/-! ## 8. At `α = 2π`: the paper's normal evolution `F` onto `adsStaticDomain` -/

/-- `ℝ × H_{2π} ≃ₜ ℝ × AdSHemi 2`, the identity on the time and `GX.sphHemiConeTwoPiIso` on the
space. -/
noncomputable def fuchsHemiHomeo : ℝ × SphHemiCone (2 * π) ≃ₜ ℝ × AdSHemi 2 :=
  Homeomorph.prodCongr (Homeomorph.refl ℝ) sphHemiConeTwoPiIso.toHomeomorph

/-- **The Fuchsian chart at `α = 2π`, into `ũAdS₃`**: `Ψ_{2π}` followed by
`GX.sphHemiConeTwoPiIso` and `GX.adsStaticHomeo⁻¹`. -/
noncomputable def fuchsAdSChart : OpenPartialHomeomorph (ℝ × HypPlaneCone (2 * π)) (AdSCover 2) :=
  ((fuchsChart (2 * π)).trans fuchsHemiHomeo.toOpenPartialHomeomorph).trans
    adsStaticHomeo.symm.toOpenPartialHomeomorph

theorem fuchsAdSChart_apply (p : ℝ × HypPlaneCone (2 * π)) :
    fuchsAdSChart p = adsStaticHomeo.symm (fuchsHemiHomeo (fuchsMap (2 * π) p)) := rfl

theorem fuchsAdSChart_source : fuchsAdSChart.source = univ := by
  simp [fuchsAdSChart, fuchsChart]

/-- The point `(cosh r, 0, sinh r e^{iθ})` of the totally geodesic plane `S = n^⊥ ∩ AdS₃`,
`n = (0, 1, 0)`, at distance `r` from `(1, 0, 0)` in the direction `θ`. -/
noncomputable def hypPlanePt (P : HypPlaneConePoint (2 * π)) : KAmb 2 :=
  (cosh P.r, (0, sinh P.r • Complex.orthonormalBasisOneI.repr (AddCircle.toCircle P.θ : ℂ)))

/-- The unit time-like normal `n = (0, 1, 0)` of `S`. -/
noncomputable def adsNormalVec : KAmb 2 := (0, (1, 0))

theorem norm_repr_toCircle (θ : AddCircle (2 * π)) :
    ‖Complex.orthonormalBasisOneI.repr (AddCircle.toCircle θ : ℂ)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]

/-- `x(r, θ)` lies on `AdS₃ = {F₋₁ = 1}`. -/
theorem hypPlanePt_mem (P : HypPlaneConePoint (2 * π)) : hypPlanePt P ∈ kModel (-1) 2 := by
  simp only [kModel, mem_setOf_eq, kForm, hypPlanePt, Causal.Flat.minkQ, norm_smul,
    norm_repr_toCircle, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [cosh_sq P.r]

/-- `x(r, θ)` is orthogonal to `n`: it lies on the plane `S = n^⊥`. -/
theorem kPolar_hypPlanePt_adsNormalVec (P : HypPlaneConePoint (2 * π)) :
    kPolar (-1) (hypPlanePt P) adsNormalVec = 0 := by
  simp [kPolar, hypPlanePt, adsNormalVec, Causal.Flat.minkB]

/-- `⟨e^{iθ₁}, e^{iθ₂}⟩ = cos(min(δ, π))` on the circle of length `2π`. -/
theorem inner_repr_toCircle (θ₁ θ₂ : AddCircle (2 * π)) :
    inner ℝ (Complex.orthonormalBasisOneI.repr (AddCircle.toCircle θ₁ : ℂ))
      (Complex.orthonormalBasisOneI.repr (AddCircle.toCircle θ₂ : ℂ)) = cos (angDist θ₁ θ₂) := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    norm_repr_toCircle, norm_repr_toCircle, ← dist_eq_norm, LinearIsometryEquiv.dist_map]
  have h := GX.Cone.dist_toPlane ⟨1, θ₁, zero_le_one⟩ ⟨1, θ₂, zero_le_one⟩
  rw [GX.ConePoint.dist_def] at h
  simp only [GX.Cone.toPlane, Complex.ofReal_one, one_mul] at h
  rw [h]
  have := GX.coneE_sq 1 1 (angDist θ₁ θ₂)
  linear_combination (-1 / 2 : ℝ) * this

/-- **`x(r, θ)` parametrises `S` isometrically**: `−⟨x(P), x(Q)⟩_{2,2} = cosh d(P, Q)`, the
distance of `HypPlaneCone (2π)` (the hyperboloid model of `S = n^⊥ ∩ AdS₃`). -/
theorem kPolar_hypPlanePt (P Q : HypPlaneConePoint (2 * π)) :
    kPolar (-1) (hypPlanePt P) (hypPlanePt Q) =
      cosh (dist (HypPlaneCone.mk P) (HypPlaneCone.mk Q)) := by
  rw [HypPlaneCone.cosh_dist_mk, ← inner_repr_toCircle]
  simp only [kPolar, hypPlanePt, Causal.Flat.minkB, mul_zero, neg_zero, zero_add,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem cos_arctan_sinh (s : ℝ) : cos (arctan (sinh s)) = 1 / cosh s := by
  rw [cos_arctan, ← cosh_sq', sqrt_sq (cosh_pos s).le]

theorem sin_arctan_sinh (s : ℝ) : sin (arctan (sinh s)) = sinh s / cosh s := by
  rw [sin_arctan, ← cosh_sq', sqrt_sq (cosh_pos s).le]

/-- **The Fuchsian chart at `α = 2π` is the paper's normal evolution** (`colI_v1.tex` l.2817,
`F(x, t) = cos t x + sin t n`): read in `ℝ^{2,2}` through the covering map, the image of
`(s, x(r, θ))` is `cos t · x(r, θ) + sin t · n` with `t = arctan(sinh s) ∈ (−π/2, π/2)`. -/
theorem adsCoverMap_fuchsAdSChart (s : ℝ) (P : HypPlaneConePoint (2 * π)) :
    adsCoverMap (fuchsAdSChart (s, HypPlaneCone.mk P)) =
      cos (arctan (sinh s)) • hypPlanePt P + sin (arctan (sinh s)) • adsNormalVec := by
  rw [fuchsAdSChart_apply, fuchsMap_mk]
  set q := fuchsPt s P with hq
  have hcσ : 0 < cos q.σ := q.cos_σ_pos
  have hrad : adsRad q.gnomonic = (cos q.σ)⁻¹ := by
    rw [adsRad, SphHemiConePoint.norm_gnomonic, ← inv_sqrt_one_add_tan_sq hcσ, inv_inv]
  have htan : tan q.σ = cos (arctan (sinh s)) * sinh P.r := by
    rw [cos_arctan_sinh, show q.σ = fuchsRad s P.r from rfl, fuchsRad, tan_arctan]
    field_simp
  have hg : q.gnomonic = (cos (arctan (sinh s)) * sinh P.r) •
      Complex.orthonormalBasisOneI.repr (AddCircle.toCircle P.θ : ℂ) := by
    rw [← htan]
    show Complex.orthonormalBasisOneI.repr (((tan q.σ : ℝ) : ℂ) * (AddCircle.toCircle P.θ : ℂ)) = _
    rw [← Complex.real_smul, LinearIsometryEquiv.map_smul]
  have hK := (fuchsK_pos s P.r).ne'
  have hc := (cosh_pos s).ne'
  have hσ : q.σ = fuchsRad s P.r := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show adsRad q.gnomonic * cos (fuchsTime s P.r) = _
    rw [hrad, hσ, cos_fuchsRad, cos_fuchsTime]
    simp only [hypPlanePt, adsNormalVec, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
      add_zero]
    rw [cos_arctan_sinh]
    field_simp
  · show adsRad q.gnomonic * sin (fuchsTime s P.r) = _
    rw [hrad, hσ, cos_fuchsRad, sin_fuchsTime]
    simp only [hypPlanePt, adsNormalVec, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [sin_arctan_sinh]
    field_simp
  · show q.gnomonic = _
    rw [hg]
    simp only [hypPlanePt, adsNormalVec, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero,
      smul_smul]

/-- **The image of the Fuchsian chart at `α = 2π` is `adsStaticDomain`**, the domain
`{|θ| + d(Y, Y₀) < π/2}` of `ũAdS₃` on which the slice `θ = 0` is a Cauchy surface. It is
maximal: `GX.StaticMaximal.adsStaticDomain_isMaximalCauchy` (`GX/Lorentz/StaticMaximal.lean`). -/
theorem image_fuchsAdSChart :
    fuchsAdSChart '' univ = (adsStaticDomain : Set (AdSCover 2)) := by
  have h1 : fuchsAdSChart '' univ =
      (fun q => adsStaticHomeo.symm (fuchsHemiHomeo q)) '' (fuchsChart (2 * π) '' univ) := by
    rw [image_image]; rfl
  rw [h1, image_fuchsChart]
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, mem_fuchsDomain] at hq
    rw [SetLike.mem_coe, mem_adsStaticDomain]
    have hd : adsSphDist (adsCentre 0) (adsStaticHomeo.symm (fuchsHemiHomeo q)) =
        SphHemiCone.rad q.2 := by
      have : adsSphDist (adsCentre 0) (adsStaticHomeo.symm (fuchsHemiHomeo q)) =
          dist (fuchsHemiHomeo q).2 (AdSHemi.of 0) := by
        rw [dist_comm, AdSHemi.dist_eq]; rfl
      rw [this, ← sphHemiConeTwoPiIso_apex, dist_comm]
      exact sphHemiConeTwoPiIso.dist_eq _ _
    rw [hd]
    exact hq
  · intro hz
    rw [SetLike.mem_coe, mem_adsStaticDomain] at hz
    set q := fuchsHemiHomeo.symm (adsStaticHomeo z) with hqdef
    refine ⟨q, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_fuchsDomain]
      have hz' : adsStaticHomeo.symm (fuchsHemiHomeo q) = z := by
        rw [hqdef, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
      have hd : adsSphDist (adsCentre 0) (adsStaticHomeo.symm (fuchsHemiHomeo q)) =
          SphHemiCone.rad q.2 := by
        have : adsSphDist (adsCentre 0) (adsStaticHomeo.symm (fuchsHemiHomeo q)) =
            dist (fuchsHemiHomeo q).2 (AdSHemi.of 0) := by
          rw [dist_comm, AdSHemi.dist_eq]; rfl
        rw [this, ← sphHemiConeTwoPiIso_apex, dist_comm]
        exact sphHemiConeTwoPiIso.dist_eq _ _
      rw [hz'] at hd
      rw [← hd]
      have : q.1 = z.angle := rfl
      rw [this]; exact hz
    · show adsStaticHomeo.symm (fuchsHemiHomeo (fuchsHemiHomeo.symm (adsStaticHomeo z))) = z
      rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- **At `α = 2π` the Fuchsian chart is a causal isomorphism into `ũAdS₃`** (`Causal.ChartIso`
from `Causal.staticCausality (HypPlaneCone (2π))`, i.e. the static `ℝ × ℍ²`, onto
`GX.adsCoverCausality` on `adsStaticDomain`). -/
theorem chartIso_fuchsAdSChart :
    Causal.ChartIso (Causal.staticCausality (HypPlaneCone (2 * π))) adsCoverCausality
      fuchsAdSChart := by
  have h1 : Causal.ChartIso (Causal.staticCausality (HypPlaneCone (2 * π)))
      (Causal.staticCausality (AdSHemi 2))
      ((fuchsChart (2 * π)).trans fuchsHemiHomeo.toOpenPartialHomeomorph) := by
    refine chartIso_staticCausality_of_dist _ (fun p _ q _ => ?_) (fun p _ q _ => ?_)
    · have := dist_le_iff_fuchsMap p q
      simpa [fuchsHemiHomeo, sphHemiConeTwoPiIso.dist_eq] using this
    · have := dist_lt_iff_fuchsMap p q
      simpa [fuchsHemiHomeo, sphHemiConeTwoPiIso.dist_eq] using this
  exact ChartIso.trans_isCausalIso h1 isCausalIso_adsStaticHomeo.symm

/-- **The causal isomorphism onto the restriction**: `Ψ_α` is a causal isomorphism
(`Causal.IsCausalIso`) from `Causal.staticCausality (HypPlaneCone α)` onto the restriction of
`Causal.staticCausality (SphHemiCone α)` to the static domain, read on the subtypes
(`GX.isCausalIso_restrict_of_chartIso`). -/
theorem isCausalIso_fuchsChart [Fact (0 < α)] :
    Causal.IsCausalIso
      ((Causal.staticCausality (HypPlaneCone α)).restrict ⊤).toSubtype
      ((Causal.staticCausality (SphHemiCone α)).restrict (fuchsDomain α)).toSubtype
      ((fuchsChart α).homeomorphOfImageSubsetSource
        (s := ((⊤ : TopologicalSpace.Opens (ℝ × HypPlaneCone α)) : Set (ℝ × HypPlaneCone α)))
        (t := (fuchsDomain α : Set (ℝ × SphHemiCone α))) (fun x _ => mem_univ x)
        (by rw [TopologicalSpace.Opens.coe_top]; exact image_fuchsChart)) :=
  isCausalIso_restrict_of_chartIso chartIso_fuchsChart (fun x _ => mem_univ x)
    (by rw [TopologicalSpace.Opens.coe_top]; exact image_fuchsChart)

/-! ## 9. Instances -/

/-- **Instance (`α = π`)**: the Fuchsian chart of the cone of angle `π` is a causal isomorphism
onto the static domain of `ℝ × H_π`. -/
theorem chartIso_fuchsChart_pi :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    Causal.ChartIso (Causal.staticCausality (HypPlaneCone π))
      (Causal.staticCausality (SphHemiCone π)) (fuchsChart π) :=
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  chartIso_fuchsChart

/-- **Instance (`α = 3π`)**: the Fuchsian chart of the cone of angle `3π` is a causal isomorphism
onto the static domain of `ℝ × H_{3π}`. -/
theorem chartIso_fuchsChart_three_pi :
    haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
    Causal.ChartIso (Causal.staticCausality (HypPlaneCone (3 * π)))
      (Causal.staticCausality (SphHemiCone (3 * π))) (fuchsChart (3 * π)) :=
  haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
  chartIso_fuchsChart

/-- **Instance of the identity**: at `s = 0`, `r = 1`, two directions at angle `π/2`
(`d_hyp = arcosh(cosh² 1)`), the time `s₂ = 2` is causally after `s₁ = 0` in both charts:
`d_hyp ≤ 2` and, correspondingly, `d_sph ≤ τ₂ − τ₁`. -/
theorem fuchs_instance :
    hypLaw 1 1 (π / 2) ≤ 2 - 0 ∧
      sphLaw (fuchsRad 0 1) (fuchsRad 2 1) (π / 2) ≤ fuchsTime 2 1 - fuchsTime 0 1 := by
  have h : hypLaw 1 1 (π / 2) ≤ 2 - 0 := by
    have := hypLaw_le_add (r := 1) (s := 1) zero_le_one zero_le_one (π / 2)
    linarith
  exact ⟨h, (hypLaw_le_iff_sphLaw_fuchs zero_le_one zero_le_one _).1 h⟩

end GX
