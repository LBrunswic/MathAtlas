import GX.BBS.ExtLeafCCC
import GX.BBS.CutTachyonDisk
import GX.BBS.CTCOwn

/-!
# A closed causal HS-surface with a closed leaf continued through a tachyon: `bbscor:Lclosed` fails if « CCC » means the curves of the regular part, and `bbslem:CTC` if it means them in `Σ` but not in `e(Σ)`

Research target `T-bbs-lclosed-tachyon-cycle` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 2), on `bbscor:Lclosed`,
`bbslem:CTC` and `bbsdef:Hcausal` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2046–2053, l.1066–1071, l.1114–1118) and OQ-193.
**No label is marked**: this file is a counterexample to one reading. 0 `sorry`, standard axioms only.

> the singular AdS-manifold $e(\Sigma)$ contains closed causal curves (CCC in short) if and only if the de Sitter region of
> $\Sigma$ contains CCC. (l.1068–1069)
>
> A singular HS-surface is causal if it admits no singularity of degree $\geq 4$ and no CCC. (l.1116)
>
> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity. (l.2047–2048)

## The surface

`ζ > 0`, `q = e^ζ`. In the null coordinates `α = t + y`, `β = t − y`, `X = x` of `ℝ^{1,2}` (`al`, `be`, `xx`; `Q = X² − αβ`), a **sheet** is
`(a, s) ↦ [(e^a (1 + s), e^{−a} (1 − s), s)]`, `−1 ≤ s ≤ 1` (`dev`): it is `ℍ²₊`, for `2s² < 1`, with two circles of photons and beyond each a band of
`dS²` that ends on a light-like line, `β = 0` at `s = 1` and `α = 0` at `s = −1`; `a ↦ a + ζ` is the boost `B_ζ`. The second sheet is its image by
`T : (α, β, X) ↦ (−α, −β, X)`, over `ℍ²₋`. The end `s = 1` of each sheet is glued to the end `s = −1` of the other by `g ∈ SO₀(1,2)` (`gZ`), which on the
line reads `a ↦ ψ(a)`, `e^{ψ(a)} = 1 + q − q e^{−a}` for `0 ≤ a ≤ ζ`, `ψ(a + ζ) = ψ(a) + ζ` (`psi`). At `a ∈ ζℤ` the two isometries `g` and
`B_ζ⁻¹ g B_ζ` meet: this is a tachyon, one on each seam. In other words: the regular HS-torus, minus in each de Sitter annulus the open strip between its two compact
leaves of one foliation, the two leaves being glued to each other (by hand, not a statement here; it is the surface of N64 § 2 with `m = e^{2ζ}`).

## Main declarations

* **The structure** `surf ζ : SingularHSStructure (Tor ζ)`, on the torus `Tor ζ = ℝ/ζ × ℝ/4`, singular at `tac ζ b`, `b = false, true`.
* **`surface`**: `surf ζ` is a closed connected singular HS-surface, causal in the sense of record (`IsClosedCausalHSSurface`: no singular point of degree `≥ 4`, no closed causal
  curve of the regular part, `no_ccc`). It has two singular points, in `S₂` (space-like, degree `2`), of non-trivial holonomy; both are positive in the literal reading
  of l.906–921 (`IsPositive`), neither in the convention of record (`IsPositiveGlueAt`).
* **`lclosed_fails`**: a de Sitter region `T`, a circle `K ⊆ T` which is a closed leaf of `𝓕₁` continued through one tachyon `t ∈ K` (`y ⇝ t ⇝ y` for every other `y ∈ K`, which is
  regular), so `HasClosedExtLeafIn (surf ζ) 1 T`; and a regular `p ∈ T ∖ K` whose leaf, continued through the tachyons, has `α`-limit set exactly `K`. It spirals to `K`, and `LimitPrinted` fails for it.
* **`ctc_fails`**: for every lifted structure over `surf ζ` (there is one), `e(Σ)` has a closed causal curve (`IsClosedOwnCurve`, the notion of record of `bbslem:CTC`), and `Σ` has one through a
  tachyon (`HasExtCCC κ`, `κ ≤ 0`), but none in its regular part.
* **`lclosed_regular_reading_false`**: for closed connected surfaces, without sign and with the literal sign, the corollary is false if « CCC » means the curves of the regular part.
* **`ctc_mixed_reading_false`**: the lemma is false for them if « CCC » means the curves of the regular part in `Σ`, the curves of `e(Σ)` being allowed to cross the singular lines (l.1032–1033). With the
  curves that avoid the singular points on both sides the lemma holds, for every surface (`GX.LiftedSingularHSStructure.bbslem_CTC_iff_reg`, `GX.BBS.CTCOnlyIf`).
* **Tools.** `exists_isIso`: near each tachyon the surface is HS-isomorphic to the surgered disc `GX.CutDatum.Glued` of `bbsrem:cuttachyon2` (`datum`, `datum_sign`). `sheet`, `core`,
  `local_time`: the time function. `leaf_of_path`; `arc_iff`, `band_iff`: the leaves near the seam. `limitSet_cp`.

## Proof

*No closed causal curve.* On a sheet over `ℍ²₊`, two causally related points of `dS²` satisfy `|s′| ≤ |s|`, with equality only if they are equal or on the
light-like line; on the other sheet the reverse. So `cos (π h/2)` (`tau`), `h` the height in `ℝ/4`, does not decrease along a causal curve; on a closed one it is constant,
and the curve is a point, or stays on a seam minus its tachyon, an open arc, where `a` is monotone (`eta`).

*The leaves.* An arc of a leaf that meets the arc of the seam stays on it, by connectedness: so the half-leaves of its points end at the tachyon on both sides. The leaf
`r ↦ [(r, 2 + r, 1 + r)]`, `r → 0⁺`, stays in the sheet, `s → 1` and `a → −∞`: it accumulates at every point of the seam. Its past, continued through the tachyons, is itself: a
half-leaf with this limit set does not come from one point.

## Hypothesis checklist

| roadmap (T-bbs-lclosed-tachyon-cycle) / BBS | here |
|---|---|
| closed, connected, singular HS-surface of record (l.1862) | ✓ `surface` |
| no singular point of degree `≥ 4`, no closed causal curve of the regular part (OQ-139 (a), DEC-231) | ✓ `surface` |
| a closed leaf continued through a tachyon of non-trivial holonomy | ✓ `lclosed_fails` |
| a leaf that spirals to it, whose limit set is « neither empty nor a BTZ-like singularity » | ✓ `lclosed_fails`: it is the closed leaf |
| the tachyon positive in the literal reading, not in the convention of record | ✓ `surface`, for both |
| consequence for `bbscor:Lclosed`, for `bbslem:CTC` | ✓ `lclosed_regular_reading_false`, `ctc_mixed_reading_false` |
| « one tachyon » (N64 § 2) | ⚠ one on each closed leaf, two on the surface |

## SCOPE (disclosed)

* **(a) Nothing printed is refuted.** The author means the sign of record (OQ-179, DEC-388), which is not the one of this surface; which curves « CCC » means at l.1116 and l.2044 is OQ-193, closed without an answer. With the curves of `bbslem:CTC` the
  corollary is `GX.ExtLeafCCC.leaves_limitSets`; with positivity of record it is `GX.Thierry.leaves_limitSets` (no point of trivial holonomy in `S₂`).
* **(b)** Of the two printed clauses for `α`-limits, both fail at `p`. Nothing is said here of the `ω`-limit set of this leaf, nor of `𝓕₂`.
* **(c)** The first corollary (`bbscor:de_sitter_region_homeomorphic`) is not studied here. It holds on the surface (`GX.DSShapesRegular.dsRegions_shapes`); by hand the two de Sitter regions are annuli.
* **(d)** The sphere with one tachyon of `T-bbs-ext-leaf-ccc` (`AUDIT-2.json`) and its parabolic variant (`AUDIT-1.json`) are not built.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal only through the imports (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

namespace LclosedCycle

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2
/-- The quadratic form of `ℝ^{1,2}`. -/
local notation "𝖰" => Causal.Flat.minkQ

open Causal.Flat (minkB IsFutureCausal IsFutureTimelike lorentz)

/-! ## 1. Null coordinates -/

/-- `α = t + y`. -/
def al (v : 𝕄) : ℝ := v.1 + v.2 1
/-- `β = t − y`. -/
def be (v : 𝕄) : ℝ := v.1 - v.2 1
/-- `X = x`. -/
def xx (v : 𝕄) : ℝ := v.2 0
/-- The vector of null coordinates `(α, β, X)`. -/
def nul (a b x : ℝ) : 𝕄 := mink3 ((a + b) / 2) x ((a - b) / 2)

@[simp] theorem al_nul (a b x : ℝ) : al (nul a b x) = a := by simp [al, nul]; ring
@[simp] theorem be_nul (a b x : ℝ) : be (nul a b x) = b := by simp [be, nul]; ring
@[simp] theorem xx_nul (a b x : ℝ) : xx (nul a b x) = x := by simp [xx, nul]

theorem ext_nul {v w : 𝕄} (h1 : al v = al w) (h2 : be v = be w) (h3 : xx v = xx w) : v = w := by
  simp only [al, be, xx] at h1 h2 h3
  exact mink3_ext (by linarith) h3 (by linarith)

@[simp] theorem al_add (v w : 𝕄) : al (v + w) = al v + al w := by simp [al]; ring
@[simp] theorem be_add (v w : 𝕄) : be (v + w) = be v + be w := by simp [be]; ring
@[simp] theorem xx_add (v w : 𝕄) : xx (v + w) = xx v + xx w := by simp [xx]
@[simp] theorem al_smul (c : ℝ) (v : 𝕄) : al (c • v) = c * al v := by simp [al]; ring
@[simp] theorem be_smul (c : ℝ) (v : 𝕄) : be (c • v) = c * be v := by simp [be]; ring
@[simp] theorem xx_smul (c : ℝ) (v : 𝕄) : xx (c • v) = c * xx v := by simp [xx]
@[simp] theorem al_sub (v w : 𝕄) : al (v - w) = al v - al w := by simp [al]; ring
@[simp] theorem be_sub (v w : 𝕄) : be (v - w) = be v - be w := by simp [be]; ring
@[simp] theorem xx_sub (v w : 𝕄) : xx (v - w) = xx v - xx w := by simp [xx]
@[simp] theorem al_neg (v : 𝕄) : al (-v) = -al v := by simp [al]; ring
@[simp] theorem be_neg (v : 𝕄) : be (-v) = -be v := by simp [be]; ring
@[simp] theorem xx_neg (v : 𝕄) : xx (-v) = -xx v := by simp [xx]

theorem continuous_al : Continuous al := by unfold al; fun_prop
theorem continuous_be : Continuous be := by unfold be; fun_prop
theorem continuous_xx : Continuous xx := by unfold xx; fun_prop
theorem continuous_nul : Continuous fun p : ℝ × ℝ × ℝ => nul p.1 p.2.1 p.2.2 := by
  unfold nul mink3
  refine Continuous.prodMk (by fun_prop) ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_snd.comp continuous_snd
  · show Continuous fun p : ℝ × ℝ × ℝ => (p.1 - p.2.1) / 2
    fun_prop

theorem minkQ_nul (v : 𝕄) : 𝖰 v = xx v ^ 2 - al v * be v := by
  rw [minkQ_coords]; simp only [al, be, xx]; ring

theorem minkB_nul (v w : 𝕄) : minkB v w = xx v * xx w - (al v * be w + be v * al w) / 2 := by
  rw [minkB_coords]; simp only [al, be, xx]; ring

theorem isFutureCausal_nul (v : 𝕄) : IsFutureCausal v ↔ 0 ≤ al v ∧ 0 ≤ be v ∧ xx v ^ 2 ≤ al v * be v := by
  unfold Causal.Flat.IsFutureCausal
  rw [minkQ_nul]
  have h : v.1 = (al v + be v) / 2 := by simp only [al, be]; ring
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 0 ≤ al v * be v := by nlinarith [sq_nonneg (xx v)]
    refine ⟨?_, ?_, by linarith⟩
    · by_contra hn
      push Not at hn
      nlinarith
    · by_contra hn
      push Not at hn
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith⟩

theorem isFutureTimelike_nul (v : 𝕄) : IsFutureTimelike v ↔ 0 < al v ∧ 0 < be v ∧ xx v ^ 2 < al v * be v := by
  unfold Causal.Flat.IsFutureTimelike
  rw [minkQ_nul]
  have h : v.1 = (al v + be v) / 2 := by simp only [al, be]; ring
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 0 < al v * be v := by nlinarith [sq_nonneg (xx v)]
    refine ⟨?_, ?_, by linarith⟩
    · by_contra hn
      push Not at hn
      nlinarith
    · by_contra hn
      push Not at hn
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith⟩

/-! ## 2. Rays -/

/-- The ray `[v]`. -/
def ray (v : 𝕄) : HS 2 := rayNormalize (HS.pole 2) v

theorem coe_ray {v : 𝕄} (hv : v ≠ 0) : ((ray v : HS 2) : 𝕄) = ‖v‖⁻¹ • v := coe_rayNormalize _ hv

theorem ray_coe (σ : HS 2) : ray (σ : 𝕄) = σ := rayNormalize_raySphere _ σ

theorem ray_smul {v : 𝕄} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) : ray (c • v) = ray v :=
  rayNormalize_smul_of_pos _ hv hc

theorem ray_eq_iff {v w : 𝕄} (hv : v ≠ 0) (hw : w ≠ 0) : ray v = ray w ↔ ∃ c : ℝ, 0 < c ∧ v = c • w := by
  constructor
  · intro h
    have h1 := congrArg (fun σ : HS 2 => (σ : 𝕄)) h
    simp only [coe_ray hv, coe_ray hw] at h1
    have hv' := norm_pos_iff.2 hv
    refine ⟨‖v‖ * ‖w‖⁻¹, mul_pos hv' (inv_pos.2 (norm_pos_iff.2 hw)), ?_⟩
    rw [mul_smul, ← h1, smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
  · rintro ⟨c, hc, rfl⟩
    exact ray_smul hw hc

theorem rayNormalize_eq_ray (σ : HS 2) {v : 𝕄} (hv : v ≠ 0) : rayNormalize σ v = ray v :=
  rayNormalize_eq_of_ne _ _ hv

theorem smul_ray (A : lorentz 2) {v : 𝕄} (hv : v ≠ 0) : A • ray v = ray ((A : 𝕄 ≃ₗ[ℝ] 𝕄) v) :=
  lorentz_smul_rayNormalize A hv _

theorem continuousAt_ray {v : 𝕄} (hv : v ≠ 0) : ContinuousAt ray v := continuousAt_rayNormalize _ hv

theorem ray_mem_deSitter {v : 𝕄} (hv : v ≠ 0) : ray v ∈ HS.piece 2 .deSitter ↔ 0 < 𝖰 v := by
  show 0 < 𝖰 ((ray v : HS 2) : 𝕄) ↔ _
  rw [coe_ray hv, Causal.Flat.minkQ_smul]
  exact mul_pos_iff_of_pos_left (by have := norm_pos_iff.2 hv; positivity)

/-- The homeomorphism of `HS²` of a linear automorphism. -/
def linHomeo (A : 𝕄 ≃ₗ[ℝ] 𝕄) : HS 2 ≃ₜ HS 2 where
  toFun := linRaySmul A
  invFun := linRaySmul A⁻¹
  left_inv σ := by rw [← linRaySmul_mul, inv_mul_cancel, linRaySmul_one]
  right_inv σ := by rw [← linRaySmul_mul, mul_inv_cancel, linRaySmul_one]
  continuous_toFun := continuous_linRaySmul _
  continuous_invFun := continuous_linRaySmul _

theorem linHomeo_ray (A : 𝕄 ≃ₗ[ℝ] 𝕄) {v : 𝕄} (hv : v ≠ 0) : linHomeo A (ray v) = ray (A v) := by
  have hA : A v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hv
  show linRaySmul A (ray v) = _
  rw [linRaySmul_eq_iff]
  refine ⟨‖v‖⁻¹ * ‖A v‖, mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) (norm_pos_iff.2 hA), ?_⟩
  rw [coe_ray hv, coe_ray hA, map_smul, mul_smul, smul_smul ‖A v‖, mul_inv_cancel₀ (norm_ne_zero_iff.2 hA), one_smul]

theorem linHomeo_mul (A B : 𝕄 ≃ₗ[ℝ] 𝕄) (σ : HS 2) : linHomeo (A * B) σ = linHomeo A (linHomeo B σ) :=
  linRaySmul_mul A B σ

theorem linHomeo_one (σ : HS 2) : linHomeo 1 σ = σ := linRaySmul_one σ

theorem smul_eq_linHomeo (A : lorentz 2) (σ : HS 2) : A • σ = linHomeo (A : 𝕄 ≃ₗ[ℝ] 𝕄) σ := rfl

/-! ## 3. The elements of `O(1,2)` used -/

/-- A linear automorphism of `ℝ^{1,2}` in null coordinates. -/
def nulEquiv (f g : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ)
    (ha : ∀ a b x a' b' x', f (a + a') (b + b') (x + x') = f a b x + f a' b' x')
    (hs : ∀ c a b x, f (c * a) (c * b) (c * x) = c • f a b x)
    (h1 : ∀ a b x, g (f a b x).1 (f a b x).2.1 (f a b x).2.2 = (a, b, x))
    (h2 : ∀ a b x, f (g a b x).1 (g a b x).2.1 (g a b x).2.2 = (a, b, x)) : 𝕄 ≃ₗ[ℝ] 𝕄 where
  toFun v := nul (f (al v) (be v) (xx v)).1 (f (al v) (be v) (xx v)).2.1 (f (al v) (be v) (xx v)).2.2
  invFun v := nul (g (al v) (be v) (xx v)).1 (g (al v) (be v) (xx v)).2.1 (g (al v) (be v) (xx v)).2.2
  map_add' v w := by apply ext_nul <;> simp [ha]
  map_smul' c v := by apply ext_nul <;> simp [hs]
  left_inv v := by apply ext_nul <;> simp [h1]
  right_inv v := by apply ext_nul <;> simp [h2]

/-- `T : (α, β, X) ↦ (−α, −β, X)`, which reverses the time. -/
def tL : 𝕄 ≃ₗ[ℝ] 𝕄 := nulEquiv (fun a b x => (-a, -b, x)) (fun a b x => (-a, -b, x))
  (by intros; ext <;> simp; all_goals ring) (by intros; ext <;> simp) (by intros; simp) (by intros; simp)

@[simp] theorem al_tL (v : 𝕄) : al (tL v) = -al v := al_nul _ _ _
@[simp] theorem be_tL (v : 𝕄) : be (tL v) = -be v := be_nul _ _ _
@[simp] theorem xx_tL (v : 𝕄) : xx (tL v) = xx v := xx_nul _ _ _

theorem tL_tL (v : 𝕄) : tL (tL v) = v := by apply ext_nul <;> simp

theorem tL_mul_tL : tL * tL = 1 := LinearEquiv.ext tL_tL

/-- `(α, β, X) ↦ (β, α, −X)`, the rotation by `π`. -/
def sL : 𝕄 ≃ₗ[ℝ] 𝕄 := nulEquiv (fun a b x => (b, a, -x)) (fun a b x => (b, a, -x))
  (by intros; ext <;> simp; all_goals ring) (by intros; ext <;> simp) (by intros; simp) (by intros; simp)

@[simp] theorem al_sL (v : 𝕄) : al (sL v) = be v := al_nul _ _ _
@[simp] theorem be_sL (v : 𝕄) : be (sL v) = al v := be_nul _ _ _
@[simp] theorem xx_sL (v : 𝕄) : xx (sL v) = -xx v := xx_nul _ _ _

theorem minkQ_tL (v : 𝕄) : 𝖰 (tL v) = 𝖰 v := by rw [minkQ_nul, minkQ_nul]; simp

/-- **`T A T`**, for `A ∈ SO₀(1,2)`. -/
def conjT (A : lorentz 2) : lorentz 2 :=
  ⟨tL * (A : 𝕄 ≃ₗ[ℝ] 𝕄) * tL, fun v => by
      show 𝖰 (tL ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (tL v))) = _
      rw [minkQ_tL, Causal.Flat.lorentz.minkQ_apply A.2, minkQ_tL], fun v hv => by
      show IsFutureCausal (tL ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (tL v)))
      have h1 : IsFutureCausal (-(tL v)) := by
        rw [isFutureCausal_nul] at hv ⊢; simpa using hv
      have h2 := Causal.Flat.lorentz.isFutureCausal_apply A.2 h1
      rw [map_neg, isFutureCausal_nul] at h2
      rw [isFutureCausal_nul]
      simpa using h2, by
      have h1 : LinearMap.det (tL : 𝕄 →ₗ[ℝ] 𝕄) * LinearMap.det (tL : 𝕄 →ₗ[ℝ] 𝕄) = 1 := by
        rw [← LinearMap.det_comp]
        have : ((tL : 𝕄 →ₗ[ℝ] 𝕄) ∘ₗ (tL : 𝕄 →ₗ[ℝ] 𝕄)) = LinearMap.id := LinearMap.ext tL_tL
        rw [this, LinearMap.det_id]
      show LinearMap.det ((tL : 𝕄 →ₗ[ℝ] 𝕄) ∘ₗ ((A : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄) ∘ₗ (tL : 𝕄 →ₗ[ℝ] 𝕄)) = 1
      rw [LinearMap.det_comp, LinearMap.det_comp, Causal.Flat.lorentz.det_eq_one A.2, one_mul, h1]⟩

theorem coe_conjT (A : lorentz 2) (v : 𝕄) : (conjT A : 𝕄 ≃ₗ[ℝ] 𝕄) v = tL ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (tL v)) := rfl

/-- `T` as a homeomorphism of `HS²`. -/
def tH : HS 2 ≃ₜ HS 2 := linHomeo tL

theorem tH_tH (σ : HS 2) : tH (tH σ) = σ := by
  show linHomeo tL (linHomeo tL σ) = σ
  rw [← linHomeo_mul, tL_mul_tL, linHomeo_one]

theorem conjT_smul (A : lorentz 2) (σ : HS 2) : conjT A • σ = tH (A • tH σ) := by
  show linHomeo (tL * (A : 𝕄 ≃ₗ[ℝ] 𝕄) * tL) σ = _
  rw [linHomeo_mul, linHomeo_mul]; rfl

theorem tH_smul (A : lorentz 2) (σ : HS 2) : tH (A • σ) = conjT A • tH σ := by
  rw [conjT_smul, tH_tH]

section Param

variable (q : ℝ) (hq : 0 < q)

/-- The seam isometry `g`. -/
def gL : 𝕄 ≃ₗ[ℝ] 𝕄 := nulEquiv
  (fun a b x => ((1 + q) ^ 2 / q * a + q * b - 2 * (1 + q) * x, a / q, (1 + q) / q * a - x))
  (fun a b x => (q * b, (a + (1 + q) ^ 2 * b - 2 * (1 + q) * x) / q, (1 + q) * b - x))
  (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)
  (by intros; ext <;> simp <;> field_simp <;> ring) (by intros; ext <;> simp <;> field_simp <;> ring)

theorem al_gL (v : 𝕄) : al (gL q hq v) = (1 + q) ^ 2 / q * al v + q * be v - 2 * (1 + q) * xx v := al_nul _ _ _
theorem be_gL (v : 𝕄) : be (gL q hq v) = al v / q := be_nul _ _ _
theorem xx_gL (v : 𝕄) : xx (gL q hq v) = (1 + q) / q * al v - xx v := xx_nul _ _ _

theorem minkQ_gL (v : 𝕄) : 𝖰 (gL q hq v) = 𝖰 v := by
  rw [minkQ_nul, minkQ_nul, al_gL, be_gL, xx_gL]
  field_simp
  ring

/-- **The seam isometry `g ∈ SO₀(1,2)`.** -/
def gS : lorentz 2 := ⟨gL q hq, minkQ_gL q hq, fun v hv => by
    have hQ := minkQ_gL q hq v
    rw [isFutureCausal_nul] at hv ⊢
    obtain ⟨h1, h2, h3⟩ := hv
    rw [minkQ_nul, minkQ_nul] at hQ
    have h4 : 0 ≤ be (gL q hq v) := by rw [be_gL]; positivity
    refine ⟨?_, h4, by nlinarith⟩
    rcases h1.eq_or_lt with h | h
    · have hx : xx v = 0 := by
        rw [← h, zero_mul] at h3
        nlinarith [sq_nonneg (xx v)]
      rw [al_gL, ← h, hx]; nlinarith [mul_nonneg hq.le h2]
    · have h5 : 0 < be (gL q hq v) := by rw [be_gL]; positivity
      by_contra hn
      push Not at hn
      nlinarith [sq_nonneg (xx (gL q hq v))], by
    rw [det_eq_vol3]
    have e : ∀ v : 𝕄, (gL q hq : 𝕄 →ₗ[ℝ] 𝕄) v = nul ((1 + q) ^ 2 / q * al v + q * be v - 2 * (1 + q) * xx v)
      (al v / q) ((1 + q) / q * al v - xx v) := fun v => rfl
    rw [e, e, e, vol3_eq]
    simp only [nul, al, be, xx, mink3_fst, mink3_snd_zero, mink3_snd_one]
    field_simp
    ring⟩

theorem coe_gS (v : 𝕄) : (gS q hq : 𝕄 ≃ₗ[ℝ] 𝕄) v = gL q hq v := rfl

end Param

/-- **The boost** `B_c : (α, β, X) ↦ (e^c α, e^{−c} β, X)`. -/
def bo (c : ℝ) : lorentz 2 := HS.boost 1 c

theorem al_bo (c : ℝ) (v : 𝕄) : al ((bo c : 𝕄 ≃ₗ[ℝ] 𝕄) v) = Real.exp c * al v := by
  have := Real.cosh_add_sinh c
  rw [bo, HS.boost_apply]; simp [al]; linear_combination (v.1 + v.2 1) * this
theorem be_bo (c : ℝ) (v : 𝕄) : be ((bo c : 𝕄 ≃ₗ[ℝ] 𝕄) v) = Real.exp (-c) * be v := by
  have := Real.cosh_sub_sinh c
  rw [bo, HS.boost_apply]; simp [be]; linear_combination (v.1 - v.2 1) * this
theorem xx_bo (c : ℝ) (v : 𝕄) : xx ((bo c : 𝕄 ≃ₗ[ℝ] 𝕄) v) = xx v := by
  rw [bo, HS.boost_apply]; simp [xx]

theorem conjT_bo (c : ℝ) : conjT (bo c) = bo c := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [coe_conjT]
  apply ext_nul <;> simp [al_bo, be_bo, xx_bo]

theorem tH_bo_smul (c : ℝ) (σ : HS 2) : tH (bo c • σ) = bo c • tH σ := by rw [tH_smul, conjT_bo]

/-! ## 4. The sheet -/

/-- The vector `(e^a (1 + s), e^{−a} (1 − s), s)`. -/
def vec (p : ℝ × ℝ) : 𝕄 := nul (Real.exp p.1 * (1 + p.2)) (Real.exp (-p.1) * (1 - p.2)) p.2

theorem al_vec (p : ℝ × ℝ) : al (vec p) = Real.exp p.1 * (1 + p.2) := al_nul _ _ _
theorem be_vec (p : ℝ × ℝ) : be (vec p) = Real.exp (-p.1) * (1 - p.2) := be_nul _ _ _
theorem xx_vec (p : ℝ × ℝ) : xx (vec p) = p.2 := xx_nul _ _ _

theorem al_mul_be_vec (p : ℝ × ℝ) : al (vec p) * be (vec p) = 1 - p.2 ^ 2 := by
  rw [al_vec, be_vec, Real.exp_neg]; field_simp; ring

theorem minkQ_vec (p : ℝ × ℝ) : 𝖰 (vec p) = 2 * p.2 ^ 2 - 1 := by
  rw [minkQ_nul, al_mul_be_vec, xx_vec]; ring

theorem vec_ne (p : ℝ × ℝ) : vec p ≠ 0 := by
  intro h
  have h1 := al_mul_be_vec p
  have h2 := xx_vec p
  rw [h] at h1 h2
  have h3 : xx (0 : 𝕄) = 0 := by simp [xx]
  have h4 : al (0 : 𝕄) = 0 := by simp [al]
  rw [h3] at h2
  rw [h4, ← h2] at h1
  norm_num at h1

theorem continuous_vec : Continuous vec := by
  have h : Continuous fun p : ℝ × ℝ => (Real.exp p.1 * (1 + p.2), Real.exp (-p.1) * (1 - p.2), p.2) := by fun_prop
  exact continuous_nul.comp h

/-- The developing map of a sheet. -/
def dev (p : ℝ × ℝ) : HS 2 := ray (vec p)

theorem continuous_dev : Continuous dev := continuous_iff_continuousAt.2 fun p =>
  ContinuousAt.comp (continuousAt_ray (vec_ne p)) continuous_vec.continuousAt

theorem sL_vec (p : ℝ × ℝ) : sL (vec (-p)) = vec p := by
  apply ext_nul <;> simp only [al_sL, be_sL, xx_sL, al_vec, be_vec, xx_vec, Prod.fst_neg, Prod.snd_neg, neg_neg] <;> ring

theorem dev_eq_sL (p : ℝ × ℝ) : dev p = linHomeo sL (dev (-p)) := by
  rw [dev, dev, linHomeo_ray _ (vec_ne _), sL_vec]

theorem bo_vec (c : ℝ) (p : ℝ × ℝ) : (bo c : 𝕄 ≃ₗ[ℝ] 𝕄) (vec p) = vec (p.1 + c, p.2) := by
  apply ext_nul
  · rw [al_bo, al_vec, al_vec, Real.exp_add]; ring
  · rw [be_bo, be_vec, be_vec, neg_add, Real.exp_add]; ring
  · rw [xx_bo, xx_vec, xx_vec]

theorem bo_dev (c : ℝ) (p : ℝ × ℝ) : bo c • dev p = dev (p.1 + c, p.2) := by
  rw [dev, smul_ray _ (vec_ne _), bo_vec]; rfl

/-- The scale `√(X² + αβ)`, `1` on the vectors `vec p`. -/
def lam (v : 𝕄) : ℝ := Real.sqrt (xx v ^ 2 + al v * be v)

theorem continuous_lam : Continuous lam :=
  Real.continuous_sqrt.comp ((continuous_xx.pow 2).add (continuous_al.mul continuous_be))

theorem lam_smul {c : ℝ} (hc : 0 < c) (v : 𝕄) : lam (c • v) = c * lam v := by
  rw [lam, xx_smul, al_smul, be_smul, show (c * xx v) ^ 2 + c * al v * (c * be v) = c ^ 2 * (xx v ^ 2 + al v * be v) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, lam]

theorem lam_vec (p : ℝ × ℝ) : lam (vec p) = 1 := by
  rw [lam, al_mul_be_vec, xx_vec]; ring_nf; exact Real.sqrt_one

/-- The inverse of the developing map on `{s > −1}`. -/
def devInv (σ : HS 2) : ℝ × ℝ :=
  (Real.log (al (σ : 𝕄) / (lam (σ : 𝕄) + xx (σ : 𝕄))), xx (σ : 𝕄) / lam (σ : 𝕄))

theorem coe_dev (p : ℝ × ℝ) : ∃ c : ℝ, 0 < c ∧ ((dev p : HS 2) : 𝕄) = c • vec p :=
  ⟨‖vec p‖⁻¹, inv_pos.2 (norm_pos_iff.2 (vec_ne p)), coe_ray (vec_ne p)⟩

theorem devInv_dev {p : ℝ × ℝ} (hp : -1 < p.2) : devInv (dev p) = p := by
  obtain ⟨c, hc, h⟩ := coe_dev p
  have h1 : 0 < 1 + p.2 := by linarith
  refine Prod.ext ?_ ?_
  · simp only [devInv]
    rw [h, lam_smul hc, lam_vec, al_smul, xx_smul, al_vec, xx_vec,
      show c * (Real.exp p.1 * (1 + p.2)) / (c * 1 + c * p.2) = Real.exp p.1 by field_simp]
    exact Real.log_exp _
  · simp only [devInv]
    rw [h, lam_smul hc, lam_vec, xx_smul, xx_vec]; field_simp

/-- The image of `{s > −1}`. -/
def tgt : Set (HS 2) := {σ | 0 < al (σ : 𝕄) ∧ 0 < xx (σ : 𝕄) ^ 2 + al (σ : 𝕄) * be (σ : 𝕄) ∧ 0 < lam (σ : 𝕄) + xx (σ : 𝕄)}

theorem isOpen_tgt : IsOpen tgt := by
  have h : Continuous fun σ : HS 2 => (σ : 𝕄) := continuous_subtype_val
  have h1 := continuous_al.comp h
  have h2 := continuous_be.comp h
  have h3 := continuous_xx.comp h
  have h4 := continuous_lam.comp h
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const ((h3.pow 2).add (h1.mul h2))).inter
    (isOpen_lt continuous_const (h4.add h3)))

theorem dev_devInv {σ : HS 2} (hσ : σ ∈ tgt) : dev (devInv σ) = σ ∧ -1 < (devInv σ).2 := by
  obtain ⟨h1, h2, h3⟩ := hσ
  set v : 𝕄 := (σ : 𝕄) with hv
  have hl : 0 < lam v := Real.sqrt_pos.2 h2
  have hl2 : lam v ^ 2 = xx v ^ 2 + al v * be v := Real.sq_sqrt h2.le
  have e1 : Real.exp (devInv σ).1 = al v / (lam v + xx v) := Real.exp_log (div_pos h1 h3)
  have e2 : (devInv σ).2 = xx v / lam v := rfl
  constructor
  · have : vec (devInv σ) = (lam v)⁻¹ • v := by
      apply ext_nul
      · rw [al_vec, e1, e2, al_smul]; field_simp
      · rw [be_vec, Real.exp_neg, e1, e2, be_smul]; field_simp; linear_combination hl2
      · rw [xx_vec, e2, xx_smul]; field_simp
    rw [dev, this, ray_smul (raySphere_ne_zero σ) (inv_pos.2 hl), ray_coe]
  · rw [e2, lt_div_iff₀ hl]; linarith

theorem dev_mem_tgt {p : ℝ × ℝ} (hp : -1 < p.2) : dev p ∈ tgt := by
  obtain ⟨c, hc, h⟩ := coe_dev p
  have h1 : 0 < 1 + p.2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [h, al_smul, al_vec]; positivity
  · rw [h, al_smul, be_smul, xx_smul, xx_vec, show (c * p.2) ^ 2 + c * al (vec p) * (c * be (vec p)) = c ^ 2 * (p.2 ^ 2 + al (vec p) * be (vec p)) by ring,
      al_mul_be_vec]; nlinarith [sq_pos_of_pos hc]
  · rw [h, lam_smul hc, lam_vec, xx_smul, xx_vec]; nlinarith

theorem continuousOn_devInv : ContinuousOn devInv tgt := by
  have h : Continuous fun σ : HS 2 => (σ : 𝕄) := continuous_subtype_val
  have h1 := continuous_al.comp h
  have h3 := continuous_xx.comp h
  have h4 := continuous_lam.comp h
  refine ContinuousOn.prodMk (ContinuousOn.log ?_ fun σ hσ => (div_pos hσ.1 hσ.2.2).ne') ?_
  · exact h1.continuousOn.div (h4.add h3).continuousOn fun σ hσ => hσ.2.2.ne'
  · exact h3.continuousOn.div h4.continuousOn fun σ hσ => (Real.sqrt_pos.2 hσ.2.1).ne'

/-- The developing map on `{s > −1}`. -/
def devPH : OpenPartialHomeomorph (ℝ × ℝ) (HS 2) where
  toFun := dev
  invFun := devInv
  source := {p | -1 < p.2}
  target := tgt
  map_source' _ hp := dev_mem_tgt hp
  map_target' _ hσ := (dev_devInv hσ).2
  left_inv' _ hp := devInv_dev hp
  right_inv' _ hσ := (dev_devInv hσ).1
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_tgt
  continuousOn_toFun := continuous_dev.continuousOn
  continuousOn_invFun := continuousOn_devInv

/-- The developing map on `{s < 1}`. -/
def devPH' : OpenPartialHomeomorph (ℝ × ℝ) (HS 2) :=
  ((Homeomorph.neg (ℝ × ℝ)).transOpenPartialHomeomorph devPH).transHomeomorph (linHomeo sL)

theorem devPH'_apply (p : ℝ × ℝ) : devPH' p = dev p := (dev_eq_sL p).symm

theorem devPH'_source : devPH'.source = {p | p.2 < 1} := by
  ext p
  show -1 < (-p).2 ↔ p.2 < 1
  rw [Prod.snd_neg]; constructor <;> intro h <;> linarith

theorem devPH'_target : devPH'.target = {σ | linHomeo sL σ ∈ tgt} := by
  ext σ
  have : (linHomeo sL).symm σ = linHomeo sL σ := by
    rw [Homeomorph.symm_apply_eq, ← linHomeo_mul, show sL * sL = 1 from LinearEquiv.ext fun v => by
      apply ext_nul <;> simp [LinearEquiv.mul_apply], linHomeo_one]
  show (linHomeo sL).symm σ ∈ tgt ↔ _
  rw [this]; rfl

/-! ## 5. The seam map and the twist -/

section Twist

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- `ψ − id` on `[0, ζ]`. -/
def psi0 (x : ℝ) : ℝ := Real.log (1 + Real.exp ζ - Real.exp ζ * Real.exp (-x)) - x

/-- **The seam map**: the homeomorphism of `ℝ` with `e^{ψ(x)} = 1 + e^ζ − e^{ζ − x}` on `[0, ζ]` that commutes with
the translation by `ζ`. -/
def psi (x : ℝ) : ℝ := x + AddCircle.liftIco ζ 0 (psi0 ζ) (x : AddCircle ζ)

omit hζ in
theorem psi_arg_pos {x : ℝ} (hx : 0 ≤ x) : 1 ≤ 1 + Real.exp ζ - Real.exp ζ * Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [Real.exp_pos ζ]

omit hζ in
theorem psi0_zero : psi0 ζ 0 = 0 := by simp [psi0]

omit hζ in
theorem psi0_self : psi0 ζ ζ = 0 := by
  rw [psi0, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_sub_cancel_left, Real.log_exp, sub_self]

theorem continuous_psi : Continuous (psi ζ) := by
  have hq : Continuous fun x : ℝ => (x : AddCircle ζ) := AddCircle.continuous_mk' ζ
  refine continuous_id.add (Continuous.comp (g := AddCircle.liftIco ζ 0 (psi0 ζ)) (AddCircle.liftIco_zero_continuous ?_ ?_) hq)
  · rw [psi0_zero, psi0_self]
  · refine (ContinuousOn.log (by fun_prop) fun x hx => ?_).sub continuousOn_id
    have := psi_arg_pos ζ hx.1
    linarith

theorem psi_add (x : ℝ) (m : ℤ) : psi ζ (x + m * ζ) = psi ζ x + m * ζ := by
  have : ((x + m * ζ : ℝ) : AddCircle ζ) = (x : AddCircle ζ) := by
    rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩
  rw [psi, psi, this]; ring

theorem exp_psi {x : ℝ} (hx : x ∈ Icc 0 ζ) : Real.exp (psi ζ x) = 1 + Real.exp ζ - Real.exp ζ * Real.exp (-x) := by
  have key : psi ζ x = Real.log (1 + Real.exp ζ - Real.exp ζ * Real.exp (-x)) := by
    rcases hx.2.eq_or_lt with rfl | h
    · have h0 : ((x : ℝ) : AddCircle x) = ((0 : ℝ) : AddCircle x) := by
        rw [AddCircle.coe_period]; rfl
      rw [psi, h0, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hζ.out⟩, psi0_zero, add_zero]
      have := psi0_self x
      rw [psi0] at this; linarith
    · rw [psi, AddCircle.liftIco_zero_coe_apply ⟨hx.1, h⟩, psi0]; ring
  rw [key, Real.exp_log (by linarith [psi_arg_pos ζ hx.1])]

theorem psi_zero : psi ζ 0 = 0 := by
  have := exp_psi ζ (x := 0) ⟨le_rfl, hζ.out.le⟩
  rw [neg_zero, Real.exp_zero, mul_one, add_sub_cancel_right] at this
  exact Real.exp_eq_one_iff _ |>.1 this

theorem strictMonoOn_psi : StrictMonoOn (psi ζ) (Icc 0 ζ) := by
  intro x hx y hy h
  rw [← Real.exp_lt_exp, exp_psi ζ hx, exp_psi ζ hy]
  have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
  nlinarith [Real.exp_pos ζ]

/-- `ψ` keeps the periods. -/
theorem psi_mem (x : ℝ) : ⌊x / ζ⌋ * ζ ≤ psi ζ x ∧ psi ζ x < (⌊x / ζ⌋ + 1) * ζ := by
  have h0 := hζ.out
  set n := ⌊x / ζ⌋
  have h1 : (n : ℝ) * ζ ≤ x := by
    have := Int.floor_le (x / ζ); rwa [le_div_iff₀ h0] at this
  have h2 : x < (n + 1) * ζ := by
    have := Int.lt_floor_add_one (x / ζ); rwa [div_lt_iff₀ h0] at this
  have hy : x = (x - n * ζ) + n * ζ := by ring
  have hy0 : x - n * ζ ∈ Icc 0 ζ := ⟨by linarith, by linarith⟩
  have h3 : psi ζ ζ = ζ := by
    have := psi_add ζ 0 1
    rw [psi_zero] at this; simpa using this
  have h4 : 0 ≤ psi ζ (x - n * ζ) := by
    rw [← psi_zero ζ]; exact (strictMonoOn_psi ζ).monotoneOn ⟨le_rfl, h0.le⟩ hy0 hy0.1
  have h5 : psi ζ (x - n * ζ) < ζ := by
    conv_rhs => rw [← h3]
    exact strictMonoOn_psi ζ hy0 ⟨h0.le, le_rfl⟩ (by linarith)
  rw [hy, psi_add]
  constructor <;> linarith

theorem strictMono_psi : StrictMono (psi ζ) := by
  have h0 := hζ.out
  intro x y h
  have hn : ⌊x / ζ⌋ ≤ ⌊y / ζ⌋ := Int.floor_le_floor (by gcongr)
  rcases hn.eq_or_lt with hn | hn
  · have h1 : (⌊x / ζ⌋ : ℝ) * ζ ≤ x := by
      have := Int.floor_le (x / ζ); rwa [le_div_iff₀ h0] at this
    have h2 : y < (⌊x / ζ⌋ + 1) * ζ := by
      have := Int.lt_floor_add_one (y / ζ); rwa [div_lt_iff₀ h0, ← hn] at this
    set n := ⌊x / ζ⌋
    have := strictMonoOn_psi ζ (a := x - n * ζ) (b := y - n * ζ) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have e1 := psi_add ζ (x - n * ζ) n
    have e2 := psi_add ζ (y - n * ζ) n
    rw [sub_add_cancel] at e1 e2
    linarith
  · have h1 := (psi_mem ζ x).2
    have h2 := (psi_mem ζ y).1
    have h3 : ((⌊x / ζ⌋ : ℝ) + 1) ≤ ⌊y / ζ⌋ := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right h3 h0.le
    linarith

theorem abs_psi_sub_le (x : ℝ) : |psi ζ x - x| ≤ ζ := by
  have h0 := hζ.out
  have h1 : (⌊x / ζ⌋ : ℝ) * ζ ≤ x := by
    have := Int.floor_le (x / ζ); rwa [le_div_iff₀ h0] at this
  have h2 : x < (⌊x / ζ⌋ + 1) * ζ := by
    have := Int.lt_floor_add_one (x / ζ); rwa [div_lt_iff₀ h0] at this
  have h3 := psi_mem ζ x
  rw [abs_le]; constructor <;> linarith

/-- The weight: `0` for `s ≤ −1`, `1` for `s ≥ 1`. -/
def wt (s : ℝ) : ℝ := max 0 (min 1 ((1 + s) / 2))

theorem continuous_wt : Continuous wt := by unfold wt; fun_prop

theorem wt_mem (s : ℝ) : 0 ≤ wt s ∧ wt s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem wt_one : wt 1 = 1 := by norm_num [wt]
theorem wt_neg_one : wt (-1) = 0 := by norm_num [wt]

/-- The first coordinate of the twist. -/
def tw (a s : ℝ) : ℝ := (1 - wt s) * a + wt s * psi ζ a

theorem strictMono_tw (s : ℝ) : StrictMono fun a => tw ζ a s := by
  intro a b h
  have h1 := strictMono_psi ζ h
  obtain ⟨h2, h3⟩ := wt_mem s
  show (1 - wt s) * a + wt s * psi ζ a < (1 - wt s) * b + wt s * psi ζ b
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4]; linarith
  · nlinarith

theorem abs_tw_sub_le (a s : ℝ) : |tw ζ a s - a| ≤ ζ := by
  have h1 := abs_psi_sub_le ζ a
  obtain ⟨h2, h3⟩ := wt_mem s
  rw [show tw ζ a s - a = wt s * (psi ζ a - a) by unfold tw; ring, abs_mul, abs_of_nonneg h2]
  nlinarith [abs_nonneg (psi ζ a - a)]

theorem continuous_tw : Continuous fun p : ℝ × ℝ => tw ζ p.1 p.2 := by
  have h1 := continuous_wt.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have h2 := (continuous_psi ζ).comp (continuous_fst (X := ℝ) (Y := ℝ))
  exact ((continuous_const.sub h1).mul continuous_fst).add (h1.mul h2)

theorem surjective_tw (s : ℝ) : Function.Surjective fun a => tw ζ a s := by
  have hc : Continuous fun a => tw ζ a s := (continuous_tw ζ).comp (continuous_id.prodMk continuous_const)
  refine hc.surjective ?_ ?_
  · exact tendsto_atTop_mono (f := fun a => a - ζ) (fun a => by have := (abs_le.1 (abs_tw_sub_le ζ a s)).1; linarith)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
  · exact tendsto_atBot_mono (fun a => (by have := (abs_le.1 (abs_tw_sub_le ζ a s)).2; linarith : tw ζ a s ≤ a + ζ))
      (tendsto_atBot_add_const_right _ _ tendsto_id)

/-- **The twist** of the sheet: the identity at `s = −1`, `ψ` at `s = 1`. -/
def Phi : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (tw ζ p.1 p.2, p.2)
  invFun p := ((surjective_tw ζ p.2 p.1).choose, p.2)
  left_inv p := Prod.ext ((strictMono_tw ζ p.2).injective (surjective_tw ζ p.2 (tw ζ p.1 p.2)).choose_spec) rfl
  right_inv p := Prod.ext (surjective_tw ζ p.2 p.1).choose_spec rfl
  continuous_toFun := (continuous_tw ζ).prodMk continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (continuous_iff_continuousAt.2 fun p => ?_) continuous_snd
    set f : ℝ × ℝ → ℝ := fun p => (surjective_tw ζ p.2 p.1).choose
    have hf : ∀ p, tw ζ (f p) p.2 = p.1 := fun p => (surjective_tw ζ p.2 p.1).choose_spec
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    have h1 : ContinuousAt (fun p' : ℝ × ℝ => p'.1 - tw ζ (f p - ε) p'.2) p :=
      (continuous_fst.sub ((continuous_tw ζ).comp (continuous_const.prodMk continuous_snd))).continuousAt
    have h2 : ContinuousAt (fun p' : ℝ × ℝ => tw ζ (f p + ε) p'.2 - p'.1) p :=
      (((continuous_tw ζ).comp (continuous_const.prodMk continuous_snd)).sub continuous_fst).continuousAt
    have h3 : 0 < p.1 - tw ζ (f p - ε) p.2 := by
      have := strictMono_tw ζ p.2 (show f p - ε < f p by linarith)
      simp only [hf] at this; linarith
    have h4 : 0 < tw ζ (f p + ε) p.2 - p.1 := by
      have := strictMono_tw ζ p.2 (show f p < f p + ε by linarith)
      simp only [hf] at this; linarith
    filter_upwards [h1.eventually (lt_mem_nhds h3), h2.eventually (lt_mem_nhds h4)] with p' g1 g2
    have e1 : f p - ε < f p' := (strictMono_tw ζ p'.2).lt_iff_lt.1 (by simp only [hf]; linarith)
    have e2 : f p' < f p + ε := (strictMono_tw ζ p'.2).lt_iff_lt.1 (by simp only [hf]; linarith)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem Phi_apply (p : ℝ × ℝ) : Phi ζ p = (tw ζ p.1 p.2, p.2) := rfl

theorem Phi_one (a : ℝ) : Phi ζ (a, 1) = (psi ζ a, 1) := by rw [Phi_apply]; simp [tw, wt_one]
theorem Phi_neg_one (a : ℝ) : Phi ζ (a, -1) = (a, -1) := by rw [Phi_apply]; simp [tw, wt_neg_one]

theorem tw_add (a s : ℝ) (m : ℤ) : tw ζ (a + m * ζ) s = tw ζ a s + m * ζ := by
  unfold tw; rw [psi_add]; ring

/-! ## 6. The two readings at the seam -/

/-- The reading on the side `s ≤ 1`. -/
def Lf (z : ℝ × ℝ) : HS 2 := dev (Phi ζ z)

/-- The seam isometry for `ζ`. -/
def gZ : lorentz 2 := gS (Real.exp ζ) (Real.exp_pos ζ)

/-- The reading on the side `s ≥ 1`. -/
def Rf (z : ℝ × ℝ) : HS 2 := gZ ζ • tH (Lf ζ (z.1, z.2 - 2))

theorem continuous_Lf : Continuous (Lf ζ) := continuous_dev.comp (Phi ζ).continuous

theorem continuous_Rf : Continuous (Rf ζ) :=
  (continuous_const_smul _).comp (tH.continuous.comp ((continuous_Lf ζ).comp
    (continuous_fst.prodMk (continuous_snd.sub continuous_const))))

theorem Lf_add (z : ℝ × ℝ) (m : ℤ) : Lf ζ (z.1 + m * ζ, z.2) = bo (m * ζ) • Lf ζ z := by
  rw [Lf, Lf, bo_dev, Phi_apply, Phi_apply]
  simp only [tw_add]

theorem Lf_one (a : ℝ) : Lf ζ (a, 1) = ray (nul (2 * Real.exp (psi ζ a)) 0 1) := by
  rw [Lf, Phi_one, dev]
  congr 1
  apply ext_nul <;> simp only [al_vec, be_vec, xx_vec, al_nul, be_nul, xx_nul] <;> ring

theorem Rf_vec (z : ℝ × ℝ) : Rf ζ z = ray (gL (Real.exp ζ) (Real.exp_pos ζ) (tL (vec (Phi ζ (z.1, z.2 - 2))))) := by
  have h : tL (vec (Phi ζ (z.1, z.2 - 2))) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (vec_ne _)
  rw [Rf, Lf, dev, tH, linHomeo_ray _ (vec_ne _), smul_ray _ h]; rfl

theorem Rf_one (a : ℝ) : Rf ζ (a, 1) = ray (nul (2 * (1 + Real.exp ζ - Real.exp ζ * Real.exp (-a))) 0 1) := by
  rw [Rf_vec, show ((a, 1) : ℝ × ℝ).2 - 2 = -1 by norm_num, Phi_neg_one]
  congr 1
  apply ext_nul <;>
    simp only [al_gL, be_gL, xx_gL, al_tL, be_tL, xx_tL, al_vec, be_vec, xx_vec, al_nul, be_nul, xx_nul] <;> ring

/-- **The two readings agree on `[0, ζ] × {1}`.** -/
theorem Lf_eq_Rf {a : ℝ} (ha : a ∈ Icc 0 ζ) : Lf ζ (a, 1) = Rf ζ (a, 1) := by
  rw [Lf_one, Rf_one, exp_psi ζ ha]

end Twist

/-! ## 7. The charts on the cover -/

section Charts

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- The reading of the surface near the seam `s = 1`. -/
def E0 (z : ℝ × ℝ) : HS 2 := if z.2 ≤ 1 then Lf ζ z else Rf ζ z

/-- `Lf` on `{s > −1}`. -/
def LfPH : OpenPartialHomeomorph (ℝ × ℝ) (HS 2) := (Phi ζ).transOpenPartialHomeomorph devPH

/-- The shift `(a, s) ↦ (a, s − 2)`. -/
def shift : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.addRight ((0, -2) : ℝ × ℝ)

theorem shift_apply (z : ℝ × ℝ) : shift z = (z.1, z.2 - 2) := by
  show z + (0, -2) = _
  ext <;> simp; ring

/-- `Rf` on `{s < 3}`. -/
def RfPH : OpenPartialHomeomorph (ℝ × ℝ) (HS 2) :=
  ((shift.trans (Phi ζ)).transOpenPartialHomeomorph devPH').transHomeomorph
    (tH.trans (linHomeo (gZ ζ : 𝕄 ≃ₗ[ℝ] 𝕄)))

theorem LfPH_apply (z : ℝ × ℝ) : LfPH ζ z = Lf ζ z := rfl
theorem LfPH_source : (LfPH ζ).source = {z | -1 < z.2} := rfl

theorem RfPH_apply (z : ℝ × ℝ) : RfPH ζ z = Rf ζ z := by
  show linHomeo (gZ ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (tH (devPH' (Phi ζ (shift z)))) = _
  rw [devPH'_apply, shift_apply]; rfl

theorem RfPH_source : (RfPH ζ).source = {z | z.2 < 3} := by
  ext z
  show Phi ζ (shift z) ∈ devPH'.source ↔ _
  rw [devPH'_source, shift_apply, Phi_apply]
  show z.2 - 2 < 1 ↔ z.2 < 3
  constructor <;> intro h <;> linarith

theorem be_Lf (z : ℝ × ℝ) : ∃ c : ℝ, 0 < c ∧ be (Lf ζ z : 𝕄) = c * (1 - z.2) := by
  obtain ⟨c, hc, h⟩ := coe_dev (Phi ζ z)
  refine ⟨c * Real.exp (-(Phi ζ z).1), by positivity, ?_⟩
  rw [Lf, h, be_smul, be_vec]
  show c * (_ * (1 - z.2)) = _
  ring

theorem be_Rf (z : ℝ × ℝ) : ∃ c : ℝ, 0 < c ∧ be (Rf ζ z : 𝕄) = c * (1 - z.2) := by
  have h0 : gL (Real.exp ζ) (Real.exp_pos ζ) (tL (vec (Phi ζ (z.1, z.2 - 2)))) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 ((LinearEquiv.map_ne_zero_iff _).2 (vec_ne _))
  rw [Rf_vec, coe_ray h0, be_smul, be_gL, al_tL, al_vec]
  have hc := inv_pos.2 (norm_pos_iff.2 h0)
  set c := ‖gL (Real.exp ζ) (Real.exp_pos ζ) (tL (vec (Phi ζ (z.1, z.2 - 2))))‖⁻¹
  refine ⟨c * (Real.exp (Phi ζ (z.1, z.2 - 2)).1 / Real.exp ζ), by positivity, ?_⟩
  show c * (-(_ * (1 + (z.2 - 2))) / _) = _
  ring

/-- The open box `]0, ζ[ × ]0, 2[`. -/
def box : Set (ℝ × ℝ) := Ioo 0 ζ ×ˢ Ioo 0 2

omit hζ in
theorem isOpen_box : IsOpen (box ζ) := isOpen_Ioo.prod isOpen_Ioo

open Classical in
/-- **The chart across the open seam.** -/
theorem exists_seamPH : ∃ C : OpenPartialHomeomorph (ℝ × ℝ) (HS 2), C.source = box ζ ∧ ∀ z, C z = E0 ζ z := by
  have s1 : ((LfPH ζ).restrOpen (box ζ) (isOpen_box ζ)).source = box ζ := by
    rw [OpenPartialHomeomorph.restrOpen_source, LfPH_source]
    exact inter_eq_right.2 fun z hz => show -1 < z.2 by linarith [hz.2.1]
  have s2 : ((RfPH ζ).restrOpen (box ζ) (isOpen_box ζ)).source = box ζ := by
    rw [OpenPartialHomeomorph.restrOpen_source, RfPH_source]
    exact inter_eq_right.2 fun z hz => show z.2 < 3 by linarith [hz.2.2]
  have a2 : ∀ z, (RfPH ζ).restrOpen (box ζ) (isOpen_box ζ) z = Rf ζ z := RfPH_apply ζ
  have a1 : ∀ z, (LfPH ζ).restrOpen (box ζ) (isOpen_box ζ) z = Lf ζ z := LfPH_apply ζ
  have im : ∀ {c x : ℝ}, 0 < c → (0 ≤ c * (1 - x) ↔ x ≤ 1) := fun hc => by
    rw [mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  refine ⟨((LfPH ζ).restrOpen (box ζ) (isOpen_box ζ)).piecewise ((RfPH ζ).restrOpen (box ζ) (isOpen_box ζ))
    {z | z.2 ≤ 1} {σ | 0 ≤ be (σ : 𝕄)} (fun z _ => ?_) (fun z _ => ?_) (by rw [s1, s2]) (fun z hz => ?_), ?_, fun z => ?_⟩
  · obtain ⟨c, hc, h⟩ := be_Lf ζ z
    show 0 ≤ be _ ↔ z.2 ≤ 1
    rw [a1, h, im hc]
  · obtain ⟨c, hc, h⟩ := be_Rf ζ z
    show 0 ≤ be _ ↔ z.2 ≤ 1
    rw [a2, h, im hc]
  · have h1 : z.2 = 1 := frontier_le_subset_eq continuous_snd continuous_const hz.2
    have h2 := hz.1
    rw [s1] at h2
    rw [a1, a2, show z = (z.1, 1) from Prod.ext rfl h1]
    exact Lf_eq_Rf ζ ⟨h2.1.1.le, h2.1.2.le⟩
  · show Set.ite _ _ _ = _
    rw [s1, s2, Set.ite_same]
  · unfold E0
    by_cases h : z.2 ≤ 1
    · rw [if_pos h, ← a1]
      exact Set.piecewise_eq_of_mem {z : ℝ × ℝ | z.2 ≤ 1} _ _ h
    · rw [if_neg h, ← a2]
      exact Set.piecewise_eq_of_notMem {z : ℝ × ℝ | z.2 ≤ 1} _ _ h

/-! ## 8. The torus -/

instance fact_four : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

/-- **The underlying surface**: the torus `ℝ/ζ × ℝ/4`. -/
abbrev Tor : Type := AddCircle ζ × AddCircle (4 : ℝ)

/-- The height of the sheet: `0`, `2`. -/
def ht : Bool → ℝ
  | false => 0
  | true => 2

/-- The point of the torus of coordinates `z` in the sheet `b`. -/
def pt (b : Bool) (z : ℝ × ℝ) : Tor ζ := ((z.1 : AddCircle ζ), ((z.2 + ht b : ℝ) : AddCircle (4 : ℝ)))

omit hζ in
theorem continuous_pt (b : Bool) : Continuous (pt ζ b) := by
  have h1 : Continuous fun x : ℝ => (x : AddCircle ζ) := AddCircle.continuous_mk' ζ
  have h2 : Continuous fun x : ℝ => (x : AddCircle (4 : ℝ)) := AddCircle.continuous_mk' 4
  exact (h1.comp continuous_fst).prodMk (h2.comp (continuous_snd.add continuous_const))

omit hζ in
theorem isOpenMap_pt (b : Bool) : IsOpenMap (pt ζ b) := by
  have h1 : IsOpenMap fun x : ℝ => (x : AddCircle ζ) := QuotientAddGroup.isOpenMap_coe
  have h2 : IsOpenMap fun x : ℝ => (x : AddCircle (4 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  exact h1.prodMap (h2.comp (Homeomorph.addRight (ht b)).isOpenMap)

omit hζ in
theorem pt_eq_iff {b b' : Bool} {z z' : ℝ × ℝ} : pt ζ b z = pt ζ b' z' ↔
    ∃ m j : ℤ, z'.1 = z.1 + m * ζ ∧ z'.2 + ht b' = z.2 + ht b + 4 * j := by
  have key : ∀ p x y : ℝ, ((x : AddCircle p) = (y : AddCircle p) ↔ ∃ m : ℤ, y = x + m * p) := fun p x y => by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact exists_congr fun m => by rw [zsmul_eq_mul]; constructor <;> intro h <;> linarith
  rw [pt, pt, Prod.mk.injEq, key, key]
  constructor
  · rintro ⟨⟨m, h1⟩, j, h2⟩; exact ⟨m, j, h1, by linarith⟩
  · rintro ⟨m, j, h1, h2⟩; exact ⟨⟨m, h1⟩, j, by linarith⟩

omit hζ in
theorem map_nhds_pt (b : Bool) (z : ℝ × ℝ) : map (pt ζ b) (𝓝 z) = 𝓝 (pt ζ b z) :=
  (isOpenMap_pt ζ b).map_nhds_eq (continuous_pt ζ b).continuousAt

omit hζ in
theorem eventually_pt {b : Bool} {z : ℝ × ℝ} {P : Tor ζ → Prop} :
    (∀ᶠ x in 𝓝 (pt ζ b z), P x) ↔ ∀ᶠ y in 𝓝 z, P (pt ζ b y) := by
  rw [← map_nhds_pt, eventually_map]

/-- The fundamental domain of a sheet. -/
def dom : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 < ζ ∧ -1 < z.2 ∧ z.2 ≤ 1}

theorem exists_rep (x : Tor ζ) : ∃ b, ∃ z ∈ dom ζ, pt ζ b z = x := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨a, ha, rfl⟩ := AddCircle.coe_image_Ico_eq ζ 0 ▸ mem_univ x1
  obtain ⟨h, hh, rfl⟩ := AddCircle.coe_image_Ioc_eq (4 : ℝ) (-1) ▸ mem_univ x2
  rw [zero_add] at ha
  by_cases h1 : h ≤ 1
  · exact ⟨false, (a, h), ⟨ha.1, ha.2, hh.1, h1⟩, by simp [pt, ht]⟩
  · refine ⟨true, (a, h - 2), ⟨ha.1, ha.2, by show -1 < h - 2; linarith, ?_⟩, by simp [pt, ht]⟩
    show h - 2 ≤ 1
    linarith [hh.2]

omit hζ in
/-- Two points of the cover over one point of the torus, heights at distance `< 2`. -/
theorem pt_eq_height {b b' : Bool} {z z' : ℝ × ℝ} (h : pt ζ b z = pt ζ b' z') (h1 : z.2 - 2 < z'.2) (h2 : z'.2 < z.2 + 2) :
    b = b' ∧ z'.2 = z.2 ∧ ∃ m : ℤ, z'.1 = z.1 + m * ζ := by
  obtain ⟨m, j, e1, e2⟩ := (pt_eq_iff ζ).1 h
  have key : b = b' ∧ j = 0 := by
    have hj : -1 ≤ j ∧ j ≤ 1 := by
      constructor
      · by_contra hn
        have : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        cases b <;> cases b' <;> simp only [ht] at e2 <;> linarith
      · by_contra hn
        have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
        cases b <;> cases b' <;> simp only [ht] at e2 <;> linarith
    obtain ⟨l1, l2⟩ := hj
    interval_cases j <;> cases b <;> cases b' <;> simp only [ht] at e2 <;> first | exact ⟨rfl, rfl⟩ | (exfalso; norm_num at e2; linarith)
  obtain ⟨rfl, rfl⟩ := key
  exact ⟨rfl, by simpa using e2, m, e1⟩

omit hζ in
/-- The same, heights at distance between `0` and `4`. -/
theorem pt_eq_height' {b b' : Bool} {z z' : ℝ × ℝ} (h : pt ζ b z = pt ζ b' z') (h1 : z.2 - 4 < z'.2) (h2 : z'.2 < z.2) :
    b' = !b ∧ z'.2 = z.2 - 2 ∧ ∃ m : ℤ, z'.1 = z.1 + m * ζ := by
  have hb : pt ζ b z = pt ζ (!b) (z.1, z.2 - 2) := by
    refine (pt_eq_iff ζ).2 ?_
    cases b
    · exact ⟨0, 0, by simp, by simp [ht]⟩
    · exact ⟨0, -1, by simp, by simp [ht]; ring⟩
  obtain ⟨e1, e2, e3⟩ := pt_eq_height ζ (hb.symm.trans h) (by show z.2 - 2 - 2 < _; linarith) (by show _ < z.2 - 2 + 2; linarith)
  exact ⟨e1.symm, e2, e3⟩

theorem int_eq_zero_of_period {m : ℤ} (h1 : -ζ < m * ζ) (h2 : m * ζ < ζ) : m = 0 := by
  have h0 := hζ.out
  have c1 : (m : ℝ) < 1 := by by_contra hn; push Not at hn; nlinarith
  have c2 : (-1 : ℝ) < m := by by_contra hn; push Not at hn; nlinarith
  have : m < 1 := by exact_mod_cast c1
  have : -1 < m := by exact_mod_cast c2
  omega

/-- Representatives in the fundamental domain are unique. -/
theorem rep_unique {b b' : Bool} {z z' : ℝ × ℝ} (hz : z ∈ dom ζ) (hz' : z' ∈ dom ζ) (h : pt ζ b z = pt ζ b' z') :
    b = b' ∧ z = z' := by
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  obtain ⟨e1, e2, m, e3⟩ := pt_eq_height ζ h (by linarith) (by linarith)
  obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith) (by linarith)
  exact ⟨e1, Prod.ext (by rw [e3]; simp) e2.symm⟩

/-! ## 9. The structure -/

/-- `T` on the sheet `true`. -/
def tk : Bool → HS 2 ≃ₜ HS 2
  | false => Homeomorph.refl _
  | true => tH

/-- The conjugation by `tk`. -/
def ck : Bool → lorentz 2 → lorentz 2
  | false => id
  | true => conjT

theorem tk_smul (b : Bool) (A : lorentz 2) (σ : HS 2) : tk b (A • σ) = ck b A • tk b σ := by
  cases b
  · rfl
  · exact tH_smul A σ

theorem tk_tH (b : Bool) (σ : HS 2) : tk b (tH σ) = tk (!b) σ := by
  cases b
  · rfl
  · exact tH_tH σ

theorem tk_tk (b : Bool) (σ : HS 2) : tk b (tk b σ) = σ := by
  cases b
  · rfl
  · exact tH_tH σ

theorem ck_bo (b : Bool) (c : ℝ) : ck b (bo c) = bo c := by
  cases b
  · rfl
  · exact conjT_bo c

/-- **A chart of the surface**: no tachyon is in the source of `e`, and `e` reads, near every point, as `E0` up to `SO₀(1,2)`. -/
def Good (e : OpenPartialHomeomorph (Tor ζ) (HS 2)) : Prop :=
  ∀ b, ∀ z ∈ dom ζ, pt ζ b z ∈ e.source → z ≠ (0, 1) ∧
    ∃ g : lorentz 2, ∀ᶠ y in 𝓝 z, e (pt ζ b y) = g • tk b (E0 ζ y)

theorem Good.compat {e e' : OpenPartialHomeomorph (Tor ζ) (HS 2)} (h : Good ζ e) (h' : Good ζ e') {x : Tor ζ}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) : ∃ g : lorentz 2, ∀ᶠ y in 𝓝 x, e' y = g • e y := by
  obtain ⟨b, z, hz, rfl⟩ := exists_rep ζ x
  obtain ⟨-, g, hg⟩ := h b z hz hx
  obtain ⟨-, g', hg'⟩ := h' b z hz hx'
  refine ⟨g' * g⁻¹, (eventually_pt ζ).2 ?_⟩
  filter_upwards [hg, hg'] with y a1 a2
  rw [a1, a2, mul_smul, inv_smul_smul]

omit hζ in
/-- **A chart of the cover goes down.** -/
theorem exists_down (b : Bool) (C : OpenPartialHomeomorph (ℝ × ℝ) (HS 2)) (h : InjOn (pt ζ b) C.source) :
    ∃ e : OpenPartialHomeomorph (Tor ζ) (HS 2), e.source = pt ζ b '' C.source ∧ ∀ z ∈ C.source, e (pt ζ b z) = C z := by
  let l : OpenPartialHomeomorph (ℝ × ℝ) (Tor ζ) := OpenPartialHomeomorph.ofContinuousOpenRestrict (h.toPartialEquiv _ _)
    (continuous_pt ζ b).continuousOn ((isOpenMap_pt ζ b).restrict C.open_source) C.open_source
  have hl : ∀ z, l z = pt ζ b z := fun _ => rfl
  have ls : l.source = C.source := rfl
  have lt : l.target = pt ζ b '' C.source := rfl
  refine ⟨l.symm.trans C, ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine inter_eq_left.2 fun x hx => ?_
    show l.symm x ∈ C.source
    rw [← ls]; exact l.map_target (by rwa [lt])
  · show C (l.symm (pt ζ b z)) = C z
    rw [← hl, l.left_inv (by rwa [ls])]

theorem E0_of_lt {z : ℝ × ℝ} (h : z.2 < 1) : ∀ᶠ y in 𝓝 z, E0 ζ y = Lf ζ y := by
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with y hy
  exact if_pos (le_of_lt hy)

/-- Charts off the seams. -/
theorem exists_good_interior (b : Bool) {z : ℝ × ℝ} (h1 : -1 < z.2) (h2 : z.2 < 1) :
    ∃ e, Good ζ e ∧ pt ζ b z ∈ e.source := by
  have h0 := hζ.out
  let U : Set (ℝ × ℝ) := Ioo (z.1 - ζ / 2) (z.1 + ζ / 2) ×ˢ Ioo (-1) 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let C := ((LfPH ζ).restrOpen U hU).transHomeomorph (tk b)
  have hC : C.source = U := by
    show ((LfPH ζ).restrOpen U hU).source = U
    rw [OpenPartialHomeomorph.restrOpen_source, LfPH_source]
    exact inter_eq_right.2 fun z hz => show -1 < z.2 from hz.2.1
  have hCv : ∀ y, C y = tk b (Lf ζ y) := fun _ => rfl
  obtain ⟨e, he, hev⟩ := exists_down ζ b C (by
    rw [hC]
    intro y hy y' hy' h
    obtain ⟨-, e2, m, e3⟩ := pt_eq_height ζ h (by linarith [hy.2.2, hy'.2.1]) (by linarith [hy.2.1, hy'.2.2])
    obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith [hy.1.2, hy'.1.1]) (by linarith [hy.1.1, hy'.1.2])
    exact Prod.ext (by rw [e3]; simp) e2.symm)
  refine ⟨e, fun b' z' hz' hx => ?_, by rw [he, hC]; exact ⟨z, ⟨⟨by linarith, by linarith⟩, h1, h2⟩, rfl⟩⟩
  rw [he, hC] at hx
  obtain ⟨y, hy, hyz⟩ := hx
  obtain ⟨rfl, e2, m, e3⟩ := pt_eq_height ζ hyz (by linarith [hy.2.2, hz'.2.2.1]) (by linarith [hy.2.1, hz'.2.2.2])
  have hz1 : z'.2 < 1 := by rw [e2]; exact hy.2.2
  refine ⟨fun h => by rw [h] at hz1; exact lt_irrefl _ hz1, bo ((-m : ℤ) * ζ), ?_⟩
  have hc : Continuous fun w : ℝ × ℝ => (w.1 + (-m : ℤ) * ζ, w.2) := by fun_prop
  have hyU : (z'.1 + (-m : ℤ) * ζ, z'.2) = y := Prod.ext (by rw [e3]; push_cast; ring) e2
  filter_upwards [E0_of_lt ζ hz1, hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hyU]; exact hy))] with w hw hwU
  have e4 : pt ζ b w = pt ζ b (w.1 + (-m : ℤ) * ζ, w.2) := (pt_eq_iff ζ).2 ⟨-m, 0, rfl, by simp⟩
  rw [e4, hev _ (by rw [hC]; exact hwU), hCv, hw, Lf_add, tk_smul, ck_bo]

theorem Rf_eq (z : ℝ × ℝ) : Rf ζ (z.1, z.2 + 2) = gZ ζ • tH (Lf ζ z) := by
  rw [Rf]; simp

omit hζ in
theorem pt_not (b : Bool) (z : ℝ × ℝ) : pt ζ (!b) z = pt ζ b (z.1, z.2 + 2) := by
  refine (pt_eq_iff ζ).2 ?_
  cases b
  · exact ⟨0, 0, by simp, by simp [ht]⟩
  · exact ⟨0, 1, by simp, by simp [ht]; ring⟩

/-- Charts at the points of the open seams. -/
theorem exists_good_seam (b : Bool) : ∃ e, Good ζ e ∧ pt ζ b '' box ζ = e.source ∧
    (∀ z ∈ box ζ, e (pt ζ b z) = tk b (E0 ζ z)) := by
  obtain ⟨C₀, hC₀, hCv₀⟩ := exists_seamPH ζ
  let C := C₀.transHomeomorph (tk b)
  have hC : C.source = box ζ := hC₀
  have hCv : ∀ y, C y = tk b (E0 ζ y) := fun y => congrArg (tk b) (hCv₀ y)
  obtain ⟨e, he, hev⟩ := exists_down ζ b C (by
    rw [hC]
    intro y hy y' hy' h
    obtain ⟨-, e2, m, e3⟩ := pt_eq_height ζ h (by linarith [hy.2.2, hy'.2.1]) (by linarith [hy.2.1, hy'.2.2])
    obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith [hy.1.2, hy'.1.1]) (by linarith [hy.1.1, hy'.1.2])
    exact Prod.ext (by rw [e3]; simp) e2.symm)
  rw [hC] at he hev
  refine ⟨e, fun b' z hz hx => ?_, he.symm, fun z hz => by rw [hev z hz, hCv]⟩
  rw [he] at hx
  obtain ⟨y, hy, hyz⟩ := hx
  rcases le_or_gt y.2 1 with hy1 | hy1
  · obtain ⟨rfl, e2, m, e3⟩ := pt_eq_height ζ hyz (by linarith [hy.2.2, hz.2.2.1]) (by linarith [hy.2.1, hz.2.2.2])
    obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith [hy.1.2, hz.1]) (by linarith [hy.1.1, hz.2.1])
    have hyz' : z = y := Prod.ext (by rw [e3]; simp) e2
    refine ⟨fun h => ?_, 1, ?_⟩
    · have := hy.1.1; rw [← hyz', h] at this; exact lt_irrefl _ this
    · filter_upwards [(isOpen_box ζ).mem_nhds (hyz' ▸ hy)] with w hw
      rw [hev w hw, hCv, one_smul]
  · obtain ⟨rfl, e2, m, e3⟩ := pt_eq_height' ζ hyz (by linarith [hy.2.2, hz.2.2.1]) (by linarith [hz.2.2.2])
    obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith [hy.1.2, hz.1]) (by linarith [hy.1.1, hz.2.1])
    have hyz' : (z.1, z.2 + 2) = y := Prod.ext (by rw [e3]; simp) (by show z.2 + 2 = y.2; linarith)
    have hz1 : z.2 < 1 := by linarith [hy.2.2]
    refine ⟨fun h => by rw [h] at hz1; exact lt_irrefl _ hz1, ck b (gZ ζ), ?_⟩
    have hc : Continuous fun w : ℝ × ℝ => (w.1, w.2 + 2) := by fun_prop
    have hO : box ζ ∩ {w | 1 < w.2} ∈ 𝓝 (z.1, z.2 + 2) := by
      rw [hyz']
      exact ((isOpen_box ζ).inter (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hy, hy1⟩
    filter_upwards [E0_of_lt ζ hz1, hc.continuousAt.preimage_mem_nhds hO] with w hw hwU
    rw [pt_not, hev _ hwU.1, hCv, E0, if_neg (not_le.2 hwU.2), Rf_eq, hw, tk_smul, tk_tH]

/-- **The surface**: the singular HS-structure on the torus, singular at the two points `(0, 1)`, `(0, 3)`. -/
def surf : SingularHSStructure (Tor ζ) where
  sing := {x | ∃ b, x = pt ζ b (0, 1)}
  atlas := {e | Good ζ e}
  compatible _ he _ he' := symm_trans_mem_gxGroupoid fun _ hx => he.compat ζ he' hx.1 hx.2
  support_eq := by
    have hd : ((0 : ℝ), (1 : ℝ)) ∈ dom ζ := ⟨le_rfl, hζ.out, by norm_num, le_rfl⟩
    ext x
    rw [mem_support]
    constructor
    · rintro ⟨e, he, hx⟩ ⟨b, rfl⟩
      exact (he b _ hd hx).1 rfl
    · intro hx
      obtain ⟨b, z, hz, rfl⟩ := exists_rep ζ x
      rcases hz.2.2.2.lt_or_eq with h | h
      · exact exists_good_interior ζ b hz.2.2.1 h
      · have ha : 0 < z.1 := hz.1.lt_of_ne fun h' => hx ⟨b, by rw [show z = (0, 1) from Prod.ext h'.symm h]⟩
        obtain ⟨e, he, hs, -⟩ := exists_good_seam ζ b
        exact ⟨e, he, hs ▸ mem_image_of_mem _ ⟨⟨ha, hz.2.1⟩, by show 0 < z.2 ∧ z.2 < 2; rw [h]; norm_num⟩⟩

end Charts

/-! ## 10. The neighbourhood of a tachyon -/

section Tachyon

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- The seam isometry over `[−ζ, 0]`. -/
def gM : lorentz 2 := bo (-ζ) * gZ ζ * bo ζ

/-- The gluing isometry at the tachyon. -/
def gG : lorentz 2 := gM ζ * (gZ ζ)⁻¹

/-- The reading on the side `s ≥ 1`, by the seam isometry over `[−ζ, 0]`. -/
def Rm (z : ℝ × ℝ) : HS 2 := gM ζ • tH (Lf ζ (z.1, z.2 - 2))

theorem Rm_eq_gG (z : ℝ × ℝ) : Rm ζ z = gG ζ • Rf ζ z := by
  rw [Rm, Rf, gG, mul_smul, inv_smul_smul]

theorem Rm_eq (z : ℝ × ℝ) : Rm ζ z = bo (-ζ) • Rf ζ (z.1 + ζ, z.2) := by
  have h := Lf_add ζ (z.1, z.2 - 2) 1
  simp only [Int.cast_one, one_mul] at h
  rw [Rm, gM, Rf, h, tH_bo_smul, mul_smul, mul_smul]

theorem continuous_Rm : Continuous (Rm ζ) := by
  have : Rm ζ = fun z => gG ζ • Rf ζ z := funext (Rm_eq_gG ζ)
  rw [this]; exact (continuous_const_smul _).comp (continuous_Rf ζ)

/-- On `[−ζ, 0] × {1}` the readings `Lf` and `Rm` agree. -/
theorem Lf_eq_Rm {a : ℝ} (ha : a ∈ Icc (-ζ) 0) : Lf ζ (a, 1) = Rm ζ (a, 1) := by
  have h := Lf_add ζ (a, 1) 1
  simp only [Int.cast_one, one_mul] at h
  have hb : ∀ σ : HS 2, bo (-ζ) • bo ζ • σ = σ := fun σ => by
    have hv := raySphere_ne_zero σ
    rw [← ray_coe σ, smul_ray _ hv, smul_ray _ ((LinearEquiv.map_ne_zero_iff _).2 hv)]
    congr 1
    apply ext_nul
    · rw [al_bo, al_bo, ← mul_assoc, ← Real.exp_add]; simp
    · rw [be_bo, be_bo, ← mul_assoc, ← Real.exp_add]; simp
    · rw [xx_bo, xx_bo]
  rw [Rm_eq]
  show _ = bo (-ζ) • Rf ζ (a + ζ, 1)
  rw [← Lf_eq_Rf ζ ⟨by linarith [ha.1], by linarith [ha.2]⟩, h, hb]

/-- `T` as a linear map, on the sheet `true`. -/
def tkL : Bool → 𝕄 ≃ₗ[ℝ] 𝕄
  | false => 1
  | true => tL

theorem tk_ray (b : Bool) {v : 𝕄} (hv : v ≠ 0) : tk b (ray v) = ray (tkL b v) := by
  cases b
  · rfl
  · exact linHomeo_ray _ hv

theorem tkL_tkL (b : Bool) (v : 𝕄) : tkL b (tkL b v) = v := by
  cases b
  · rfl
  · exact tL_tL v

theorem coe_ck (b : Bool) (A : lorentz 2) (v : 𝕄) : (ck b A : 𝕄 ≃ₗ[ℝ] 𝕄) v = tkL b ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (tkL b v)) := by
  cases b
  · rfl
  · rfl

theorem minkB_tkL (b : Bool) (v w : 𝕄) : minkB (tkL b v) (tkL b w) = minkB v w := by
  cases b
  · rfl
  · show minkB (tL v) (tL w) = _
    rw [minkB_nul, minkB_nul]; simp

/-- The vector `(r, 0, 1)` of the closed leaf. -/
def lv (r : ℝ) : 𝕄 := nul r 0 1

theorem lv_ne (r : ℝ) : lv r ≠ 0 := fun h => by
  have := congrArg xx h
  simp [lv, xx] at this
  simp [nul] at this

theorem tkL_ne (b : Bool) {v : 𝕄} (hv : v ≠ 0) : tkL b v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hv

theorem ray_lv_inj {r r' : ℝ} (h : ray (lv r) = ray (lv r')) : r = r' := by
  obtain ⟨c, -, h⟩ := (ray_eq_iff (lv_ne r) (lv_ne r')).1 h
  have h1 := congrArg xx h
  have h2 := congrArg al h
  simp only [lv, xx_smul, xx_nul, al_smul, al_nul] at h1 h2
  rw [mul_one] at h1
  rw [h2, ← h1, one_mul]

omit hζ in
theorem gM_lv : ((gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (nul 0 (-2) (-1))) = lv 2 := by
  show (bo (-ζ) : 𝕄 ≃ₗ[ℝ] 𝕄) (gL (Real.exp ζ) (Real.exp_pos ζ) ((bo ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (nul 0 (-2) (-1)))) = _
  have h1 : Real.exp ζ * Real.exp (-ζ) = 1 := by rw [← Real.exp_add]; simp
  apply ext_nul
  · simp only [al_bo, al_gL, be_bo, xx_bo, lv, al_nul, be_nul, xx_nul]
    linear_combination (2 - 2 * Real.exp (-ζ)) * h1
  · simp only [be_bo, be_gL, al_bo, lv, al_nul, be_nul]; simp
  · simp only [xx_bo, xx_gL, al_bo, lv, xx_nul, al_nul]; simp

omit hζ in
theorem gZ_lv : ((gZ ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (nul 0 (-2) (-1))) = lv 2 := by
  show gL (Real.exp ζ) (Real.exp_pos ζ) (nul 0 (-2) (-1)) = _
  apply ext_nul <;> simp only [al_gL, be_gL, xx_gL, lv, al_nul, be_nul, xx_nul] <;> ring

omit hζ in
theorem gG_lv : ((gG ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (lv 2)) = lv 2 := by
  show (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄) ((((gZ ζ)⁻¹ : lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (lv 2)) = lv 2
  have : (((gZ ζ)⁻¹ : lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (lv 2) = nul 0 (-2) (-1) := by
    show (gZ ζ : 𝕄 ≃ₗ[ℝ] 𝕄).symm (lv 2) = _
    rw [LinearEquiv.symm_apply_eq, gZ_lv]
  rw [this, gM_lv]

/-! ### The star-shaped neighbourhood -/

/-- The inverse of the linear part of `Rm`. -/
def nM : 𝕄 ≃ₗ[ℝ] 𝕄 := tL * (((gM ζ)⁻¹ : lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

omit hζ in
theorem nM_lv : nM ζ (lv 2) = nul 0 2 (-1) := by
  show tL ((gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄).symm (lv 2)) = _
  have : (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄).symm (lv 2) = nul 0 (-2) (-1) := by rw [LinearEquiv.symm_apply_eq, gM_lv]
  rw [this]; apply ext_nul <;> simp

/-- The linear conditions of the neighbourhood of the tachyon. -/
structure Uc (v : 𝕄) : Prop where
  c1 : 0 < xx v
  c2 : 0 < al v
  c3 : 0 < 4 * xx v - al v
  c4 : 0 < xx v + 4 * be v
  c5 : 0 < Real.exp ζ * al v - 2 * xx v
  c6 : 0 < 2 * Real.exp ζ * xx v - al v
  c7 : 0 < xx v - be v
  d1 : 0 < be (nM ζ v)
  d2 : 0 < -xx (nM ζ v)
  d3 : 0 < -(4 * xx (nM ζ v)) - be (nM ζ v)
  d4 : 0 < -xx (nM ζ v) + 4 * al (nM ζ v)

omit hζ in
variable {ζ} in
theorem Uc.add {v w : 𝕄} (h : Uc ζ v) (h' : Uc ζ w) : Uc ζ (v + w) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, d1, d2, d3, d4⟩ := h'
  constructor <;> simp only [map_add, al_add, be_add, xx_add, mul_add] <;> linarith

omit hζ in
variable {ζ} in
theorem Uc.smul {v : 𝕄} (h : Uc ζ v) {c : ℝ} (hc : 0 < c) : Uc ζ (c • v) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4⟩ := h
  constructor <;> simp only [map_smul, al_smul, be_smul, xx_smul]
  · exact mul_pos hc a1
  · exact mul_pos hc a2
  · nlinarith [mul_pos hc a3]
  · nlinarith [mul_pos hc a4]
  · nlinarith [mul_pos hc a5]
  · nlinarith [mul_pos hc a6]
  · nlinarith [mul_pos hc a7]
  · exact mul_pos hc b1
  · nlinarith [mul_pos hc b2]
  · nlinarith [mul_pos hc b3]
  · nlinarith [mul_pos hc b4]

omit hζ in
theorem Uc_smul_iff {v : 𝕄} {c : ℝ} (hc : 0 < c) : Uc ζ (c • v) ↔ Uc ζ v := by
  refine ⟨fun h => ?_, fun h => h.smul hc⟩
  have := h.smul (inv_pos.2 hc)
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

omit hζ in
theorem Uc_ray {v : 𝕄} (hv : v ≠ 0) : Uc ζ (ray v : 𝕄) ↔ Uc ζ v := by
  rw [coe_ray hv]; exact Uc_smul_iff ζ (inv_pos.2 (norm_pos_iff.2 hv))

theorem Uc_lv : Uc ζ (lv 2) := by
  have h0 := hζ.out
  have h1 : 1 < Real.exp ζ := Real.one_lt_exp_iff.2 h0
  constructor <;> try simp only [nM_lv]
  all_goals simp only [lv, al_nul, be_nul, xx_nul]; linarith

omit hζ in
theorem isOpen_Uc : IsOpen {v : 𝕄 | Uc ζ v} := by
  have hn : Continuous (nM ζ) := LinearMap.continuous_of_finiteDimensional (nM ζ : 𝕄 →ₗ[ℝ] 𝕄)
  have a := continuous_al
  have b := continuous_be
  have x := continuous_xx
  have a' := continuous_al.comp hn
  have b' := continuous_be.comp hn
  have x' := continuous_xx.comp hn
  have : {v : 𝕄 | Uc ζ v} = {v | 0 < xx v} ∩ {v | 0 < al v} ∩ {v | 0 < 4 * xx v - al v} ∩ {v | 0 < xx v + 4 * be v} ∩
      {v | 0 < Real.exp ζ * al v - 2 * xx v} ∩ {v | 0 < 2 * Real.exp ζ * xx v - al v} ∩ {v | 0 < xx v - be v} ∩
      {v | 0 < (be ∘ nM ζ) v} ∩ {v | 0 < -(xx ∘ nM ζ) v} ∩ {v | 0 < -(4 * (xx ∘ nM ζ) v) - (be ∘ nM ζ) v} ∩
      {v | 0 < -(xx ∘ nM ζ) v + 4 * (al ∘ nM ζ) v} := by
    ext v
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, b1⟩, b2⟩, b3⟩, b4⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, b1⟩, b2⟩, b3⟩, b4⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4⟩
  rw [this]
  refine IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter
    (IsOpen.inter (IsOpen.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> refine isOpen_lt continuous_const ?_
  · exact x
  · exact a
  · exact (continuous_const.mul x).sub a
  · exact x.add (continuous_const.mul b)
  · exact (continuous_const.mul a).sub (continuous_const.mul x)
  · exact (continuous_const.mul x).sub a
  · exact x.sub b
  · exact b'
  · exact x'.neg
  · exact (continuous_const.mul x').neg.sub b'
  · exact x'.neg.add (continuous_const.mul a')

/-- `Uc` gives the domain of the inverse of `Lf`. -/
theorem Uc.mem_tgt {v : 𝕄} (h1 : 0 < xx v) (h2 : 0 < al v) (h3 : 0 < 4 * xx v - al v) (h4 : 0 < xx v + 4 * be v) :
    0 < xx v ^ 2 + al v * be v ∧ 0 < lam v + xx v := by
  refine ⟨?_, by have := Real.sqrt_nonneg (xx v ^ 2 + al v * be v); unfold lam; linarith⟩
  rcases le_or_gt 0 (be v) with h | h
  · nlinarith [mul_nonneg h2.le h]
  · nlinarith [mul_pos h1 h4, mul_pos h3 (neg_pos.2 h)]

/-- The apex. -/
def xb (b : Bool) : HS 2 := ray (tkL b (lv 2))

/-- The direction of the cut. -/
def wb (b : Bool) : 𝕄 := tkL b (nul 1 0 0)

theorem coe_xb (b : Bool) : ∃ c : ℝ, 0 < c ∧ (xb b : 𝕄) = c • tkL b (lv 2) :=
  ⟨_, inv_pos.2 (norm_pos_iff.2 (tkL_ne b (lv_ne 2))), coe_ray (tkL_ne b (lv_ne 2))⟩

theorem minkQ_tkL (b : Bool) (v : 𝕄) : 𝖰 (tkL b v) = 𝖰 v := by
  rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkQ_eq_minkB, minkB_tkL]

theorem xb_mem (b : Bool) : xb b ∈ HS.piece 2 .deSitter := by
  rw [xb, ray_mem_deSitter (tkL_ne b (lv_ne 2)), minkQ_tkL, minkQ_nul]
  simp [lv]

theorem nullTangent (b : Bool) : IsNullTangent (xb b) (wb b) := by
  obtain ⟨c, -, h⟩ := coe_xb b
  refine ⟨?_, ?_, tkL_ne b fun h => ?_⟩
  · rw [h, Causal.Flat.minkB_smul_left, wb, minkB_tkL, minkB_nul]; simp [lv]
  · rw [wb, minkQ_tkL, minkQ_nul]; simp
  · have h1 := congrArg al h
    rw [al_nul] at h1
    simp [al] at h1

/-- The disc. -/
def Ub (b : Bool) : Set (HS 2) := {σ | Uc ζ (tkL b (σ : 𝕄))}

theorem isStarNhd (b : Bool) : IsStarNhd (xb b) (Ub ζ b) := by
  obtain ⟨c, hc, h⟩ := coe_xb b
  have hx : Uc ζ (tkL b (xb b : 𝕄)) := by
    rw [h, map_smul, tkL_tkL]; exact (Uc_lv ζ).smul hc
  refine ⟨?_, hx, fun σ hσ => ?_, fun σ hσ a ha => ?_⟩
  · have hn : Continuous (tkL b) := LinearMap.continuous_of_finiteDimensional (tkL b : 𝕄 →ₗ[ℝ] 𝕄)
    exact (isOpen_Uc ζ).preimage (hn.comp continuous_subtype_val)
  · have h1 : (σ : 𝕄) = tkL b (tkL b σ) := (tkL_tkL b _).symm
    rw [h, h1, Causal.Flat.minkB_smul_left, minkB_tkL, minkB_nul]
    refine mul_pos hc ?_
    have := hσ.c7
    simp only [lv, al_nul, be_nul, xx_nul]; linarith
  · have h1 : Uc ζ (tkL b (a • (xb b : 𝕄) + (σ : 𝕄))) := by
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_smul, zero_add]; exact hσ
      · rw [map_add, map_smul]; exact (hx.smul ha).add hσ
    have h2 : a • (xb b : 𝕄) + (σ : 𝕄) ≠ 0 := fun h' => by
      have := h1.c1
      rw [h', map_zero] at this
      simp [xx] at this
    show Uc ζ (tkL b (rayNormalize (xb b) _ : HS 2))
    rw [rayNormalize_eq_ray _ h2, coe_ray h2, map_smul]
    exact h1.smul (inv_pos.2 (norm_pos_iff.2 h2))

omit hζ in
theorem tk_mem_Ub {b : Bool} {σ : HS 2} : tk b σ ∈ Ub ζ b ↔ Uc ζ (σ : 𝕄) := by
  have h := tk_ray b (raySphere_ne_zero σ)
  rw [ray_coe] at h
  rw [h, Ub, mem_setOf_eq, coe_ray (tkL_ne b (raySphere_ne_zero σ)), map_smul, tkL_tkL]
  exact Uc_smul_iff ζ (inv_pos.2 (norm_pos_iff.2 (tkL_ne b (raySphere_ne_zero σ))))

/-- **The datum of the surgery** at the tachyon of the sheet `b`. -/
def datum (b : Bool) : CutDatum where
  x := xb b
  hx := xb_mem b
  w := wb b
  hw := nullTangent b
  γ := ⟨ck b (gG ζ), by
    obtain ⟨c, -, h⟩ := coe_xb b
    show (ck b (gG ζ) : 𝕄 ≃ₗ[ℝ] 𝕄) (xb b : 𝕄) = _
    rw [h, map_smul, coe_ck, tkL_tkL, gG_lv]⟩
  src := !b
  U := Ub ζ b
  hU := isStarNhd ζ b

/-- The side of the line of the leaf is the sign of `β`. -/
theorem futureSide_iff (b : Bool) (v : 𝕄) : FutureSide (wb b) v ↔ 0 < be v := by
  have h1 : al (wb b) = if b then -1 else 1 := by cases b <;> simp [wb, tkL]
  have h2 : be (wb b) = 0 := by cases b <;> simp [wb, tkL]
  have h3 : xx (wb b) = 0 := by cases b <;> simp [wb, tkL]
  constructor
  · rintro ⟨t, h⟩
    have := ((isFutureTimelike_nul _).1 h).2.1
    rwa [be_add, be_smul, h2, mul_zero, add_zero] at this
  · intro h
    set k := (xx v ^ 2 + 1) / be v - al v
    have hk : (al v + k) * be v = xx v ^ 2 + 1 := by simp only [k]; field_simp; ring
    refine ⟨if b then -k else k, (isFutureTimelike_nul _).2 ?_⟩
    simp only [al_add, be_add, xx_add, al_smul, be_smul, xx_smul, h1, h2, h3, mul_zero, add_zero]
    have e : (if b then -k else k) * (if b then -1 else 1) = k := by cases b <;> simp
    rw [e, hk]
    refine ⟨?_, h, by linarith⟩
    simp only [k]; rw [add_sub_cancel]; positivity

theorem mem_lineSide_iff' (b c : Bool) (σ : HS 2) : σ ∈ lineSide (wb b) c ↔ if c then 0 ≤ be (σ : 𝕄) else be (σ : 𝕄) ≤ 0 := by
  cases c
  · show ¬ FutureSide _ _ ↔ _
    rw [futureSide_iff]; simp
  · show ¬ FutureSide _ _ ↔ _
    rw [futureSide_iff]; simp

theorem be_tk (b : Bool) (σ : HS 2) : ∃ c : ℝ, 0 < c ∧ be (tk b σ : 𝕄) = c * (if b then -be (σ : 𝕄) else be (σ : 𝕄)) := by
  have h := tk_ray b (raySphere_ne_zero σ)
  rw [ray_coe] at h
  refine ⟨_, inv_pos.2 (norm_pos_iff.2 (tkL_ne b (raySphere_ne_zero σ))), ?_⟩
  rw [h, coe_ray (tkL_ne b (raySphere_ne_zero σ)), be_smul]
  cases b <;> simp [tkL]

theorem tk_mem_lineSide (b c : Bool) (σ : HS 2) : tk b σ ∈ lineSide (wb b) c ↔ if c = b then be (σ : 𝕄) ≤ 0 else 0 ≤ be (σ : 𝕄) := by
  obtain ⟨k, hk, h⟩ := be_tk b σ
  rw [mem_lineSide_iff', h]
  cases b <;> cases c <;> simp <;> constructor <;> intro h' <;> nlinarith

/-- The ray of the cut. -/
theorem tk_mem_openRay (b : Bool) {r : ℝ} : tk b (ray (lv r)) ∈ openRay (xb b) (wb b) ↔ 2 < r := by
  obtain ⟨c, hc, h⟩ := coe_xb b
  have key : ∀ s, rayPt (xb b) (wb b) s = tk b (ray (lv (2 + c⁻¹ * s))) := fun s => by
    have h1 : (xb b : 𝕄) + s • wb b = c • tkL b (lv (2 + c⁻¹ * s)) := by
      rw [h, wb, ← map_smul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      apply ext_nul
      · simp only [lv, al_add, al_smul, al_nul]; field_simp
      · simp only [lv, be_add, be_smul, be_nul]; ring
      · simp only [lv, xx_add, xx_smul, xx_nul]; ring
    have h2 := tkL_ne b (lv_ne (2 + c⁻¹ * s))
    rw [rayPt, h1, rayNormalize_eq_ray _ (smul_ne_zero hc.ne' h2), ray_smul h2 hc, tk_ray b (lv_ne _)]
  constructor
  · rintro ⟨s, hs, h1⟩
    rw [key] at h1
    have := ray_lv_inj ((tk b).injective h1)
    rw [← this]
    have := mul_pos (inv_pos.2 hc) hs
    linarith
  · intro hr
    refine ⟨c * (r - 2), mul_pos hc (by linarith), ?_⟩
    rw [key, inv_mul_cancel_left₀ hc.ne']; congr 3; ring

end Tachyon

section TachyonIso

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- `Rm` on `{s < 3}`. -/
def RmPH : OpenPartialHomeomorph (ℝ × ℝ) (HS 2) :=
  ((shift.trans (Phi ζ)).transOpenPartialHomeomorph devPH').transHomeomorph
    (tH.trans (linHomeo (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄)))

theorem RmPH_apply (z : ℝ × ℝ) : RmPH ζ z = Rm ζ z := by
  show linHomeo (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (tH (devPH' (Phi ζ (shift z)))) = _
  rw [devPH'_apply, shift_apply]; rfl

theorem RmPH_source : (RmPH ζ).source = {z | z.2 < 3} := by
  ext z
  show Phi ζ (shift z) ∈ devPH'.source ↔ _
  rw [devPH'_source, shift_apply, Phi_apply]
  show z.2 - 2 < 1 ↔ z.2 < 3
  constructor <;> intro h <;> linarith

theorem Uc.mem_LfPH {σ : HS 2} (h : Uc ζ (σ : 𝕄)) : σ ∈ (LfPH ζ).target :=
  ⟨h.c2, Uc.mem_tgt h.c1 h.c2 h.c3 h.c4⟩

theorem Uc.mem_RmPH {σ : HS 2} (h : Uc ζ (σ : 𝕄)) : σ ∈ (RmPH ζ).target := by
  show (tH.trans (linHomeo (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄))).symm σ ∈ devPH'.target
  have hσ := raySphere_ne_zero σ
  have h1 : (tH.trans (linHomeo (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄))).symm σ = ray (nM ζ σ) := by
    rw [Homeomorph.symm_apply_eq]
    show σ = linHomeo (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (linHomeo tL (ray _))
    have h2 : nM ζ σ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hσ
    rw [linHomeo_ray _ h2, linHomeo_ray _ ((LinearEquiv.map_ne_zero_iff _).2 h2)]
    conv_lhs => rw [← ray_coe σ]
    congr 1
    show _ = (gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (tL (tL ((gM ζ : 𝕄 ≃ₗ[ℝ] 𝕄).symm σ)))
    rw [tL_tL, LinearEquiv.apply_symm_apply]
  rw [h1, devPH'_target, mem_setOf_eq]
  have h2 : nM ζ σ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hσ
  have h3 : sL (nM ζ σ) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 h2
  rw [linHomeo_ray _ h2]
  have hc := inv_pos.2 (norm_pos_iff.2 h3)
  have h4 : 0 < xx (sL (nM ζ σ)) := by rw [xx_sL]; exact h.d2
  have h5 : 0 < al (sL (nM ζ σ)) := by rw [al_sL]; exact h.d1
  have h6 := Uc.mem_tgt h4 h5 (by rw [xx_sL, al_sL]; linarith [h.d3]) (by rw [xx_sL, be_sL]; exact h.d4)
  show 0 < al _ ∧ 0 < _ ∧ 0 < _
  rw [coe_ray h3, al_smul, be_smul, xx_smul, lam_smul hc]
  refine ⟨mul_pos hc h5, ?_, by rw [← mul_add]; exact mul_pos hc h6.2⟩
  have := mul_pos (sq_pos_of_pos hc) h6.1
  linarith [this, show ∀ c x a b : ℝ, (c * x) ^ 2 + c * a * (c * b) = c ^ 2 * (x ^ 2 + a * b) from fun c x a b => by ring,
    show (‖sL (nM ζ σ)‖⁻¹ * xx (sL (nM ζ σ))) ^ 2 + ‖sL (nM ζ σ)‖⁻¹ * al (sL (nM ζ σ)) * (‖sL (nM ζ σ)‖⁻¹ * be (sL (nM ζ σ))) =
      ‖sL (nM ζ σ)‖⁻¹ ^ 2 * (xx (sL (nM ζ σ)) ^ 2 + al (sL (nM ζ σ)) * be (sL (nM ζ σ))) by ring]

theorem be_Rm (z : ℝ × ℝ) : ∃ c : ℝ, 0 < c ∧ be (Rm ζ z : 𝕄) = c * (1 - z.2) := by
  obtain ⟨c, hc, h⟩ := be_Rf ζ (z.1 + ζ, z.2)
  rw [Rm_eq]
  obtain ⟨c', hc', h'⟩ := HS.exists_coe_smul (bo (-ζ)) (Rf ζ (z.1 + ζ, z.2))
  refine ⟨c' * (Real.exp (- -ζ) * c), by positivity, ?_⟩
  rw [h', be_smul, be_bo, h]; ring

/-- The neighbourhood of the tachyon in the cover. -/
def Vn : Set (ℝ × ℝ) := {z | |z.1| < ζ / 2 ∧ 0 < z.2 ∧ z.2 < 2 ∧ (z.2 ≤ 1 → Uc ζ (Lf ζ z : 𝕄)) ∧ (1 ≤ z.2 → Uc ζ (Rm ζ z : 𝕄))}

theorem isOpen_Vn : IsOpen (Vn ζ) := by
  have e : Vn ζ = {z | |z.1| < ζ / 2} ∩ {z | 0 < z.2} ∩ {z | z.2 < 2} ∩ ({z | 1 < z.2} ∪ {z | Uc ζ (Lf ζ z : 𝕄)}) ∩
      ({z | z.2 < 1} ∪ {z | Uc ζ (Rm ζ z : 𝕄)}) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, (lt_or_ge 1 z.2).imp id h4⟩, (lt_or_ge z.2 1).imp id h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h3, fun h => h4.resolve_left (not_lt.2 h), fun h => h5.resolve_left (not_lt.2 h)⟩
  rw [e]
  refine ((((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_const)).inter ((isOpen_lt continuous_const continuous_snd).union ?_)).inter
    ((isOpen_lt continuous_snd continuous_const).union ?_)
  · exact (isOpen_Uc ζ).preimage (continuous_subtype_val.comp (continuous_Lf ζ))
  · exact (isOpen_Uc ζ).preimage (continuous_subtype_val.comp (continuous_Rm ζ))

theorem Lf_zero : Lf ζ (0, 1) = ray (lv 2) := by rw [Lf_one, psi_zero, Real.exp_zero, mul_one]; rfl

theorem zero_mem_Vn : ((0 : ℝ), (1 : ℝ)) ∈ Vn ζ := by
  have h0 := hζ.out
  have h1 : Uc ζ (Lf ζ (0, 1) : 𝕄) := by rw [Lf_zero]; exact (Uc_ray ζ (lv_ne 2)).2 (Uc_lv ζ)
  refine ⟨by simp; linarith, by norm_num, by norm_num, fun _ => h1, fun _ => ?_⟩
  rw [← Lf_eq_Rm ζ ⟨by linarith, le_rfl⟩]; exact h1

/-- A point of the left side is on the cut iff it is on the seam, after the tachyon. -/
theorem Lf_mem_openRay {b : Bool} {z : ℝ × ℝ} : tk b (Lf ζ z) ∈ openRay (xb b) (wb b) ↔ z.2 = 1 ∧ 0 < z.1 := by
  have hψ : ∀ a, 2 < 2 * Real.exp (psi ζ a) ↔ 0 < a := fun a => by
    rw [show (2 : ℝ) < 2 * Real.exp (psi ζ a) ↔ 1 < Real.exp (psi ζ a) by constructor <;> intro h <;> linarith,
      Real.one_lt_exp_iff]
    conv_lhs => rw [← psi_zero ζ]
    exact (strictMono_psi ζ).lt_iff_lt
  constructor
  · intro h
    have h1 : ∀ c, tk b (Lf ζ z) ∈ lineSide (wb b) c := fun c => by
      obtain ⟨s, -, h⟩ := h
      rw [← h]; exact CutGlue.rayPt_mem_lineSide (xb_mem b) (nullTangent b) s c
    have h2 := (tk_mem_lineSide b b _).1 (h1 b)
    have h3 := (tk_mem_lineSide b (!b) _).1 (h1 (!b))
    rw [if_pos rfl] at h2
    rw [if_neg (by simp)] at h3
    obtain ⟨c, hc, h4⟩ := be_Lf ζ z
    rw [h4] at h2 h3
    have h5 : z.2 = 1 := by
      have : 1 - z.2 = 0 := by nlinarith
      linarith
    have h6 : z = (z.1, 1) := Prod.ext rfl h5
    rw [h6, Lf_one] at h
    exact ⟨h5, (hψ _).1 ((tk_mem_openRay b).1 h)⟩
  · rintro ⟨h1, h2⟩
    rw [show z = (z.1, 1) from Prod.ext rfl h1, Lf_one]
    exact (tk_mem_openRay b).2 ((hψ _).2 h2)

theorem gG_Lf {a : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ ζ) : gG ζ • Lf ζ (a, 1) = Rm ζ (a, 1) := by
  rw [Lf_eq_Rf ζ ⟨h1, h2⟩, Rm_eq_gG]

theorem left_mem {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) (h : z.2 ≤ 1) :
    (tk b (Lf ζ z), !b) ∈ CutPts (datum ζ b).x (datum ζ b).w (datum ζ b).γ (datum ζ b).src (datum ζ b).U := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := hz
  refine ⟨(tk_mem_Ub ζ).2 (z4 h), (tk_mem_lineSide b (!b) _).2 ?_, fun hr => ?_⟩
  · rw [if_neg (by simp)]
    obtain ⟨c, hc, h4⟩ := be_Lf ζ z
    rw [h4]; exact mul_nonneg hc.le (by linarith)
  · obtain ⟨h1, h2⟩ := (Lf_mem_openRay ζ).1 hr
    show (glueMap (datum ζ b).γ (!b) (!b) : lorentz 2) • tk b (Lf ζ z) ∈ Ub ζ b
    rw [glueMap_src]
    show ck b (gG ζ) • tk b (Lf ζ z) ∈ Ub ζ b
    have e : gG ζ • Lf ζ z = Rm ζ z := by
      rw [show z = (z.1, 1) from Prod.ext rfl h1]
      exact gG_Lf ζ h2.le (by linarith [(abs_lt.1 z1).2, hζ.out])
    rw [← tk_smul, e]
    exact (tk_mem_Ub ζ).2 (z5 h1.ge)

theorem right_mem {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) (h : 1 ≤ z.2) :
    (tk b (Rm ζ z), b) ∈ CutPts (datum ζ b).x (datum ζ b).w (datum ζ b).γ (datum ζ b).src (datum ζ b).U := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := hz
  obtain ⟨c, hc, h4⟩ := be_Rm ζ z
  refine ⟨(tk_mem_Ub ζ).2 (z5 h), (tk_mem_lineSide b b _).2 ?_, fun hr => ?_⟩
  · rw [if_pos rfl, h4]; nlinarith
  · have h1 : tk b (Rm ζ z) ∈ lineSide (wb b) (!b) := by
      obtain ⟨s, -, h⟩ := hr
      have h' : rayPt (xb b) (wb b) s = tk b (Rm ζ z) := h
      rw [← h']; exact CutGlue.rayPt_mem_lineSide (xb_mem b) (nullTangent b) s _
    have h3 := (tk_mem_lineSide b (!b) _).1 h1
    rw [if_neg (by simp), h4] at h3
    have h5 : z.2 = 1 := by
      have : 0 ≤ 1 - z.2 := by by_contra hn; push Not at hn; nlinarith
      linarith
    have e : z = (z.1, 1) := Prod.ext rfl h5
    have h6 : 0 < z.1 := by
      by_contra hn
      push Not at hn
      have h7 : tk b (Lf ζ z) ∈ openRay (xb b) (wb b) := by
        rw [e, Lf_eq_Rm ζ ⟨by linarith [(abs_lt.1 z1).1, hζ.out], hn⟩, ← e]; exact hr
      exact absurd ((Lf_mem_openRay ζ).1 h7).2 (not_lt.2 hn)
    have h8 : (glueMap (datum ζ b).γ (!b) b : lorentz 2) = (ck b (gG ζ))⁻¹ := by
      have := glueMap_not (datum ζ b).γ (!b) (!b)
      rw [Bool.not_not, glueMap_src] at this
      rw [this]; rfl
    show (glueMap (datum ζ b).γ (!b) b : lorentz 2) • tk b (Rm ζ z) ∈ Ub ζ b
    have e' : gG ζ • Lf ζ z = Rm ζ z := by
      rw [e]; exact gG_Lf ζ h6.le (by linarith [(abs_lt.1 z1).2, hζ.out])
    rw [h8, ← e', tk_smul, inv_smul_smul]
    exact (tk_mem_Ub ζ).2 (z4 h5.le)

/-- The points of the two sides over the seam are glued. -/
theorem glued_seam {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) (h : z.2 = 1) :
    (datum ζ b).proj ⟨_, left_mem ζ hz h.le⟩ = (datum ζ b).proj ⟨_, right_mem ζ hz h.ge⟩ := by
  have hb := abs_lt.1 hz.1
  have h0 := hζ.out
  have e : z = (z.1, 1) := Prod.ext rfl h
  rw [CutDatum.proj_eq_proj]
  rcases le_or_gt z.1 0 with h1 | h1
  · refine Or.inr (Or.inl ⟨?_, fun h2 => ?_⟩)
    · show tk b (Lf ζ z) = tk b (Rm ζ z)
      rw [e, Lf_eq_Rm ζ ⟨by linarith, h1⟩]
    · exact absurd ((Lf_mem_openRay ζ).1 h2).2 (not_lt.2 h1)
  · refine Or.inr (Or.inr ⟨(Lf_mem_openRay ζ).2 ⟨h, h1⟩, by simp, ?_⟩)
    show tk b (Rm ζ z) = (glueMap (datum ζ b).γ (!b) (!b) : lorentz 2) • tk b (Lf ζ z)
    rw [glueMap_src]
    show _ = ck b (gG ζ) • tk b (Lf ζ z)
    rw [← tk_smul, e, gG_Lf ζ h1.le (by linarith)]

open Classical in
/-- The neighbourhood of the tachyon, onto the surgered disc. -/
def Fn (b : Bool) (z : ℝ × ℝ) : (datum ζ b).Glued :=
  if h : z ∈ Vn ζ ∧ z.2 ≤ 1 then (datum ζ b).proj ⟨_, left_mem ζ h.1 h.2⟩
  else if h : z ∈ Vn ζ ∧ 1 ≤ z.2 then (datum ζ b).proj ⟨_, right_mem ζ h.1 h.2⟩ else (datum ζ b).apex

theorem Fn_left {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) (h : z.2 ≤ 1) :
    Fn ζ b z = (datum ζ b).proj ⟨_, left_mem ζ hz h⟩ := dif_pos ⟨hz, h⟩

theorem Fn_right {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) (h : 1 ≤ z.2) :
    Fn ζ b z = (datum ζ b).proj ⟨_, right_mem ζ hz h⟩ := by
  rcases h.eq_or_lt with h' | h'
  · rw [Fn_left ζ hz h'.ge, glued_seam ζ hz h'.symm]
  · rw [Fn, dif_neg (fun h2 => absurd h2.2 (not_le.2 h')), dif_pos ⟨hz, h⟩]

theorem continuousOn_Fn (b : Bool) : ContinuousOn (Fn ζ b) (Vn ζ) := by
  intro z hz
  have hV := (isOpen_Vn ζ).mem_nhds hz
  refine ContinuousAt.continuousWithinAt ?_
  have key : ∀ (m : ℝ × ℝ → HS 2 × Bool) (hm : Continuous m) (S : Set (ℝ × ℝ)) (p : (datum ζ b).Pts), p.1 = m z →
      Fn ζ b z = (datum ζ b).proj p → (∀ y ∈ Vn ζ, y ∈ S → ∃ p' : (datum ζ b).Pts, p'.1 = m y ∧ Fn ζ b y = (datum ζ b).proj p') →
      ContinuousWithinAt (Fn ζ b) S z := by
    intro m hm S p hp hF hS N hN
    rw [hF] at hN
    obtain ⟨M, hM, hMN⟩ := (mem_nhds_subtype _ _ _).1 (CutDatum.continuous_proj.continuousAt.preimage_mem_nhds hN)
    rw [hp] at hM
    show ∀ᶠ y in 𝓝[S] z, Fn ζ b y ∈ N
    filter_upwards [nhdsWithin_le_nhds (hm.continuousAt.preimage_mem_nhds hM), nhdsWithin_le_nhds hV, self_mem_nhdsWithin]
      with y h1 h2 h3
    obtain ⟨p', h4, h5⟩ := hS y h2 h3
    rw [h5]
    exact hMN (show p'.1 ∈ M by rw [h4]; exact h1)
  have hL : ContinuousWithinAt (Fn ζ b) {y | y.2 ≤ 1} z := by
    by_cases h : z.2 ≤ 1
    · exact key (fun y => (tk b (Lf ζ y), !b)) (((tk b).continuous.comp (continuous_Lf ζ)).prodMk continuous_const) _
        ⟨_, left_mem ζ hz h⟩ rfl (Fn_left ζ hz h) fun y hy hy' => ⟨_, rfl, Fn_left ζ hy hy'⟩
    · exact continuousWithinAt_of_notMem_closure (by
        rw [(isClosed_le continuous_snd continuous_const).closure_eq]; exact h)
  have hR : ContinuousWithinAt (Fn ζ b) {y | 1 ≤ y.2} z := by
    by_cases h : 1 ≤ z.2
    · exact key (fun y => (tk b (Rm ζ y), b)) (((tk b).continuous.comp (continuous_Rm ζ)).prodMk continuous_const) _
        ⟨_, right_mem ζ hz h⟩ rfl (Fn_right ζ hz h) fun y hy hy' => ⟨_, rfl, Fn_right ζ hy hy'⟩
    · exact continuousWithinAt_of_notMem_closure (by
        rw [(isClosed_le continuous_const continuous_snd).closure_eq]; exact h)
  have := hL.union hR
  rwa [show {y : ℝ × ℝ | y.2 ≤ 1} ∪ {y | 1 ≤ y.2} = univ from eq_univ_of_forall fun y => le_total y.2 1,
    continuousWithinAt_univ] at this

/-- The inverse, before the gluing. -/
def g0 (b : Bool) (p : (datum ζ b).Pts) : ℝ × ℝ :=
  if p.1.2 = b then (RmPH ζ).symm (tk b p.1.1) else (LfPH ζ).symm (tk b p.1.1)

theorem Pts_Uc {b : Bool} (p : (datum ζ b).Pts) : Uc ζ (tk b p.1.1 : 𝕄) := by
  have h : p.1.1 ∈ Ub ζ b := p.2.1
  rw [← tk_tk b p.1.1] at h
  exact (tk_mem_Ub ζ).1 h

theorem g0_right {b : Bool} {p : (datum ζ b).Pts} (h : p.1.2 = b) : Rm ζ (g0 ζ b p) = tk b p.1.1 ∧ 1 ≤ (g0 ζ b p).2 ∧ (g0 ζ b p).2 < 3 := by
  have h1 := Pts_Uc ζ p
  have h2 : Rm ζ (g0 ζ b p) = tk b p.1.1 := by
    rw [g0, if_pos h, ← RmPH_apply]; exact (RmPH ζ).right_inv (h1.mem_RmPH ζ)
  have h3 : (g0 ζ b p).2 < 3 := by
    rw [g0, if_pos h]
    have := (RmPH ζ).map_target (h1.mem_RmPH ζ)
    rwa [RmPH_source] at this
  refine ⟨h2, ?_, h3⟩
  have h4 : p.1.1 ∈ lineSide (wb b) p.1.2 := p.2.2.1
  rw [← tk_tk b p.1.1, tk_mem_lineSide, if_pos h, ← h2] at h4
  obtain ⟨c, hc, h5⟩ := be_Rm ζ (g0 ζ b p)
  rw [h5] at h4
  by_contra hn
  push Not at hn
  nlinarith

theorem g0_left {b : Bool} {p : (datum ζ b).Pts} (h : p.1.2 = !b) : Lf ζ (g0 ζ b p) = tk b p.1.1 ∧ (g0 ζ b p).2 ≤ 1 ∧ -1 < (g0 ζ b p).2 := by
  have h1 := Pts_Uc ζ p
  have h' : p.1.2 ≠ b := by rw [h]; simp
  have h2 : Lf ζ (g0 ζ b p) = tk b p.1.1 := by
    rw [g0, if_neg h', ← LfPH_apply]; exact (LfPH ζ).right_inv (h1.mem_LfPH ζ)
  have h3 : -1 < (g0 ζ b p).2 := by
    rw [g0, if_neg h']
    exact (LfPH ζ).map_target (h1.mem_LfPH ζ)
  refine ⟨h2, ?_, h3⟩
  have h4 : p.1.1 ∈ lineSide (wb b) p.1.2 := p.2.2.1
  rw [← tk_tk b p.1.1, tk_mem_lineSide, if_neg h', ← h2] at h4
  obtain ⟨c, hc, h5⟩ := be_Lf ζ (g0 ζ b p)
  rw [h5] at h4
  by_contra hn
  push Not at hn
  nlinarith

theorem g0_eq_right {b : Bool} {p : (datum ζ b).Pts} (h : p.1.2 = b) {z : ℝ × ℝ} (hz : z.2 < 3) (hp : tk b p.1.1 = Rm ζ z) : g0 ζ b p = z := by
  rw [g0, if_pos h, hp, ← RmPH_apply]; exact (RmPH ζ).left_inv (by rw [RmPH_source]; exact hz)

theorem g0_eq_left {b : Bool} {p : (datum ζ b).Pts} (h : p.1.2 = !b) {z : ℝ × ℝ} (hz : -1 < z.2) (hp : tk b p.1.1 = Lf ζ z) : g0 ζ b p = z := by
  rw [g0, if_neg (by rw [h]; simp), hp, ← LfPH_apply]; exact (LfPH ζ).left_inv hz

theorem abs_of_Uc {a : ℝ} (h : Uc ζ (Lf ζ (a, 1) : 𝕄)) : -ζ < a ∧ a < ζ := by
  rw [Lf_one] at h
  replace h := (Uc_ray ζ (lv_ne _)).1 h
  have h1 := h.c5
  have h2 := h.c6
  simp only [lv, al_nul, xx_nul] at h1 h2
  have e1 : psi ζ (-ζ) = -ζ := by
    have := psi_add ζ 0 (-1)
    rw [psi_zero] at this; simpa using this
  have e2 : psi ζ ζ = ζ := by
    have := psi_add ζ 0 1
    rw [psi_zero] at this; simpa using this
  constructor
  · rw [← (strictMono_psi ζ).lt_iff_lt, e1, ← Real.exp_lt_exp]
    have : Real.exp ζ * Real.exp (-ζ) = 1 := by rw [← Real.exp_add]; simp
    by_contra hn
    push Not at hn
    nlinarith [Real.exp_pos ζ]
  · rw [← (strictMono_psi ζ).lt_iff_lt, e2, ← Real.exp_lt_exp]; linarith

theorem g0_seam {b : Bool} {p p' : (datum ζ b).Pts} (h : p.1.2 = !b) (h' : p'.1.2 = b)
    (hr : CutRel (datum ζ b).x (datum ζ b).w (datum ζ b).γ (datum ζ b).src p.1 p'.1) : g0 ζ b p = g0 ζ b p' := by
  obtain ⟨h1, h2, h3⟩ := g0_left ζ h
  set z := g0 ζ b p
  have hp : p.1.1 = tk b (Lf ζ z) := by rw [h1, tk_tk]
  have hU : Uc ζ (Lf ζ z : 𝕄) := by rw [h1]; exact Pts_Uc ζ p
  have seam : p.1.1 ∈ lineSide (wb b) b → z.2 = 1 := fun h5 => by
    rw [hp, tk_mem_lineSide, if_pos rfl] at h5
    obtain ⟨c, hc, h6⟩ := be_Lf ζ z
    rw [h6] at h5
    by_contra hn
    have : z.2 < 1 := lt_of_le_of_ne h2 hn
    nlinarith
  rcases hr with hr | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩
  · rw [hr, h'] at h; simp at h
  · have h5 := seam (by have h7 := p'.2.2.1; rw [h'] at h7; rw [hr1]; exact h7)
    have e : z = (z.1, 1) := Prod.ext rfl h5
    have h6 : z.1 ≤ 0 := by
      by_contra hn
      push Not at hn
      exact hr2 (by rw [hp]; exact (Lf_mem_openRay ζ).2 ⟨h5, hn⟩)
    rw [e] at hU
    refine (g0_eq_right ζ h' (by rw [h5]; norm_num) ?_).symm
    rw [← hr1, ← h1, e, Lf_eq_Rm ζ ⟨(abs_of_Uc ζ hU).1.le, h6⟩]
  · rw [hp] at hr1
    obtain ⟨h5, h6⟩ := (Lf_mem_openRay ζ).1 hr1
    have e : z = (z.1, 1) := Prod.ext rfl h5
    rw [e] at hU
    refine (g0_eq_right ζ h' (by rw [h5]; norm_num) ?_).symm
    rw [hr3, h]
    show tk b ((glueMap (datum ζ b).γ (!b) (!b) : lorentz 2) • p.1.1) = _
    rw [glueMap_src, hp]
    show tk b (ck b (gG ζ) • tk b (Lf ζ z)) = _
    rw [← tk_smul, tk_tk, e, gG_Lf ζ h6.le (abs_of_Uc ζ hU).2.le]

theorem g0_rel {b : Bool} {p p' : (datum ζ b).Pts}
    (hr : CutRel (datum ζ b).x (datum ζ b).w (datum ζ b).γ (datum ζ b).src p.1 p'.1) : g0 ζ b p = g0 ζ b p' := by
  have hb : ∀ c : Bool, c = b ∨ c = !b := fun c => by cases b <;> cases c <;> simp
  have hs := hr.symm (datum ζ b).hx (datum ζ b).hw
  rcases hb p.1.2 with h | h <;> rcases hb p'.1.2 with h' | h'
  · have : p = p' := Subtype.ext (by
      rcases hr with hr | ⟨hr1, hr2⟩ | ⟨-, hr2, -⟩
      · exact hr
      · exact Prod.ext hr1 (h.trans h'.symm)
      · rw [h, h'] at hr2; simp at hr2)
    rw [this]
  · exact (g0_seam ζ h' h hs).symm
  · exact g0_seam ζ h h' hr
  · have : p = p' := Subtype.ext (by
      rcases hr with hr | ⟨hr1, hr2⟩ | ⟨-, hr2, -⟩
      · exact hr
      · exact Prod.ext hr1 (h.trans h'.symm)
      · rw [h, h'] at hr2; simp at hr2)
    rw [this]

/-- The inverse of `Fn`. -/
def Gn (b : Bool) : (datum ζ b).Glued → ℝ × ℝ := Quotient.lift (g0 ζ b) fun _ _ h => g0_rel ζ h

theorem Gn_proj (b : Bool) (p : (datum ζ b).Pts) : Gn ζ b ((datum ζ b).proj p) = g0 ζ b p := rfl

theorem continuous_g0 (b : Bool) : Continuous (g0 ζ b) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h1 : Continuous fun q : (datum ζ b).Pts => tk b q.1.1 := (tk b).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have h2 : ∀ᶠ q : (datum ζ b).Pts in 𝓝 p, q.1.2 = p.1.2 :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.eventually
      (show ∀ᶠ c in 𝓝 p.1.2, c = p.1.2 by rw [nhds_discrete]; exact rfl)
  have hU := Pts_Uc ζ p
  by_cases h : p.1.2 = b
  · refine ContinuousAt.congr (f := fun q => (RmPH ζ).symm (tk b q.1.1)) ?_ ?_
    · exact ContinuousAt.comp (g := (RmPH ζ).symm) ((RmPH ζ).continuousAt_symm (hU.mem_RmPH ζ)) h1.continuousAt
    · filter_upwards [h2] with q hq
      rw [g0, if_pos (hq.trans h)]
  · refine ContinuousAt.congr (f := fun q => (LfPH ζ).symm (tk b q.1.1)) ?_ ?_
    · exact ContinuousAt.comp (g := (LfPH ζ).symm) ((LfPH ζ).continuousAt_symm (hU.mem_LfPH ζ)) h1.continuousAt
    · filter_upwards [h2] with q hq
      rw [g0, if_neg (by rw [hq]; exact h)]

theorem continuous_Gn (b : Bool) : Continuous (Gn ζ b) := (continuous_g0 ζ b).quotient_lift _

theorem Gn_Fn {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) : Gn ζ b (Fn ζ b z) = z := by
  rcases le_total z.2 1 with h | h
  · rw [Fn_left ζ hz h, Gn_proj]
    exact g0_eq_left ζ rfl (by linarith [hz.2.1]) (tk_tk b _)
  · rw [Fn_right ζ hz h, Gn_proj]
    exact g0_eq_right ζ rfl (by linarith [hz.2.2.1]) (tk_tk b _)

theorem Fn_g0 {b : Bool} {p : (datum ζ b).Pts} (hz : g0 ζ b p ∈ Vn ζ) : Fn ζ b (g0 ζ b p) = (datum ζ b).proj p := by
  by_cases h : p.1.2 = b
  · obtain ⟨h1, h2, -⟩ := g0_right ζ h
    rw [Fn_right ζ hz h2]
    congr 1
    exact Subtype.ext (Prod.ext (by show tk b (Rm ζ (g0 ζ b p)) = _; rw [h1, tk_tk]) h.symm)
  · have h' : p.1.2 = !b := by cases b <;> cases hp : p.1.2 <;> simp_all
    obtain ⟨h1, h2, -⟩ := g0_left ζ h'
    rw [Fn_left ζ hz h2]
    congr 1
    exact Subtype.ext (Prod.ext (by show tk b (Lf ζ (g0 ζ b p)) = _; rw [h1, tk_tk]) h'.symm)

/-- **The neighbourhood `Vn` is an open subset of the surgered disc.** -/
def FPH (b : Bool) : OpenPartialHomeomorph (ℝ × ℝ) (datum ζ b).Glued where
  toFun := Fn ζ b
  invFun := Gn ζ b
  source := Vn ζ
  target := Gn ζ b ⁻¹' Vn ζ
  map_source' z hz := by rw [mem_preimage, Gn_Fn ζ hz]; exact hz
  map_target' _ hs := hs
  left_inv' _ hz := Gn_Fn ζ hz
  right_inv' s hs := by
    obtain ⟨p, rfl⟩ := CutDatum.proj_surjective s
    exact Fn_g0 ζ hs
  open_source := isOpen_Vn ζ
  open_target := (isOpen_Vn ζ).preimage (continuous_Gn ζ b)
  continuousOn_toFun := continuousOn_Fn ζ b
  continuousOn_invFun := (continuous_Gn ζ b).continuousOn

end TachyonIso

/-! ## 11. The tachyons of the surface -/

section Links

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

theorem good_at {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {b b' : Bool} {τ : ℝ × ℝ → ℝ × ℝ} (hc : Continuous τ)
    (hτ : ∀ y, pt ζ b y = pt ζ b' (τ y)) {z : ℝ × ℝ} (hz : τ z ∈ dom ζ) (hx : pt ζ b z ∈ e.source) :
    τ z ≠ (0, 1) ∧ ∃ g : lorentz 2, ∀ᶠ y in 𝓝 z, e (pt ζ b y) = g • tk b' (E0 ζ (τ y)) := by
  rw [hτ] at hx
  obtain ⟨h1, g, hg⟩ := he b' _ hz hx
  refine ⟨h1, g, ?_⟩
  filter_upwards [hc.continuousAt.eventually hg] with y hy
  rw [hτ, hy]

/-- The period to add to come back to `[0, ζ[`. -/
theorem exists_period {a : ℝ} (h1 : -ζ < a) (h2 : a < ζ) : ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ 0 ≤ a + m * ζ ∧ a + m * ζ < ζ := by
  have h0 := hζ.out
  rcases le_or_gt 0 a with h | h
  · exact ⟨0, Or.inl rfl, by simpa using h, by simpa using h2⟩
  · exact ⟨1, Or.inr rfl, by push_cast; linarith, by push_cast; linarith⟩

theorem inv_eq (A : lorentz 2) {σ τ : HS 2} (h : A • σ = τ) : σ = A⁻¹ • τ := by rw [← h, inv_smul_smul]

/-- The two shifted seam isometries. -/
theorem Rm_period {m : ℤ} (hm : m = 0 ∨ m = 1) : ∃ A : lorentz 2, ∀ y : ℝ × ℝ, Rf ζ (y.1 + m * ζ, y.2) = A • Rm ζ y := by
  rcases hm with rfl | rfl
  · refine ⟨(gG ζ)⁻¹, fun y => ?_⟩
    simp only [Int.cast_zero, zero_mul, add_zero]
    exact inv_eq _ (Rm_eq_gG ζ y).symm
  · refine ⟨(bo (-ζ))⁻¹, fun y => ?_⟩
    simp only [Int.cast_one, one_mul]
    exact inv_eq _ (Rm_eq ζ y).symm

theorem read_left {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {b : Bool} {z : ℝ × ℝ} (h1 : -ζ < z.1) (h2 : z.1 < ζ)
    (h3 : -1 < z.2) (h4 : z.2 ≤ 1) (hx : pt ζ b z ∈ e.source) :
    ∃ g : lorentz 2, ∀ᶠ y in 𝓝 z, y.2 ≤ 1 → e (pt ζ b y) = g • tk b (Lf ζ y) := by
  obtain ⟨m, -, h5, h6⟩ := exists_period ζ h1 h2
  obtain ⟨-, g, hg⟩ := good_at ζ he (b := b) (b' := b) (τ := fun y => (y.1 + m * ζ, y.2)) (by fun_prop)
    (fun y => (pt_eq_iff ζ).2 ⟨m, 0, rfl, by simp⟩) ⟨h5, h6, h3, h4⟩ hx
  refine ⟨g * bo (m * ζ), ?_⟩
  filter_upwards [hg] with y hy hy1
  rw [hy, E0, if_pos hy1, Lf_add, tk_smul, ck_bo, mul_smul]

theorem read_right {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {b : Bool} {z : ℝ × ℝ} (h1 : -ζ < z.1) (h2 : z.1 < ζ)
    (h3 : 1 ≤ z.2) (h4 : z.2 < 2) (hx : pt ζ b z ∈ e.source) :
    ∃ g : lorentz 2, ∀ᶠ y in 𝓝 z, 1 ≤ y.2 → e (pt ζ b y) = g • tk b (Rm ζ y) := by
  obtain ⟨m, hm, h5, h6⟩ := exists_period ζ h1 h2
  rcases h3.eq_or_lt with h | h
  · obtain ⟨h7, g, hg⟩ := good_at ζ he (b := b) (b' := b) (τ := fun y => (y.1 + m * ζ, y.2)) (by fun_prop)
      (fun y => (pt_eq_iff ζ).2 ⟨m, 0, rfl, by simp⟩) ⟨h5, h6, by show -1 < z.2; linarith, h.ge⟩ hx
    have h8 : 0 < z.1 + m * ζ := h5.lt_of_ne fun h' => h7 (Prod.ext h'.symm h.symm)
    obtain ⟨A, hA⟩ := Rm_period ζ hm
    refine ⟨g * ck b A, ?_⟩
    have hc : Continuous fun y : ℝ × ℝ => y.1 + m * ζ := by fun_prop
    filter_upwards [hg, hc.continuousAt.eventually (lt_mem_nhds h8), hc.continuousAt.eventually (gt_mem_nhds h6)] with y hy a1 a2 hy1
    have : E0 ζ (y.1 + m * ζ, y.2) = Rf ζ (y.1 + m * ζ, y.2) := by
      rcases hy1.eq_or_lt with h' | h'
      · rw [E0, if_pos h'.ge, ← h', Lf_eq_Rf ζ ⟨le_of_lt a1, le_of_lt a2⟩]
      · exact if_neg (not_le.2 h')
    rw [hy, this, hA, tk_smul, mul_smul]
  · have hτ : Continuous fun y : ℝ × ℝ => (y.1 + m * ζ, y.2 - 2) := by fun_prop
    obtain ⟨-, g, hg⟩ := good_at ζ he (b := b) (b' := !b) (τ := fun y => (y.1 + m * ζ, y.2 - 2)) hτ
      (fun y => by rw [pt_not]; exact (pt_eq_iff ζ).2 ⟨m, 0, rfl, by simp⟩)
      ⟨h5, h6, by show -1 < z.2 - 2; linarith, by show z.2 - 2 ≤ 1; linarith⟩ hx
    refine ⟨g * bo (m * ζ) * ck b (gM ζ)⁻¹, ?_⟩
    filter_upwards [hg, continuous_snd.continuousAt.eventually (gt_mem_nhds h4)] with y hy a2 hy1
    have h7 : tH (Lf ζ (y.1, y.2 - 2)) = (gM ζ)⁻¹ • Rm ζ y := inv_eq _ rfl
    have h8 := Lf_add ζ (y.1, y.2 - 2) m
    rw [hy, E0, if_pos (show y.2 - 2 ≤ 1 by linarith), h8, tk_smul, ck_bo, ← tk_tH, h7, tk_smul, mul_smul, mul_smul]

theorem mem_atlas_surf {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} : e ∈ (surf ζ).atlas ↔ Good ζ e := Iff.rfl

theorem Vn_bounds {z : ℝ × ℝ} (hz : z ∈ Vn ζ) : -ζ < z.1 ∧ z.1 < ζ := by
  have := abs_lt.1 hz.1
  have := hζ.out
  constructor <;> linarith

theorem pt_injOn_Vn (b : Bool) : InjOn (pt ζ b) (Vn ζ) := by
  intro y hy y' hy' h
  have h1 := abs_lt.1 hy.1
  have h2 := abs_lt.1 hy'.1
  obtain ⟨-, e2, m, e3⟩ := pt_eq_height ζ h (by linarith [hy.2.2.1, hy'.2.1]) (by linarith [hy.2.1, hy'.2.2.1])
  obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith) (by linarith)
  exact Prod.ext (by rw [e3]; simp) e2.symm

theorem Fn_zero (b : Bool) : Fn ζ b (0, 1) = (datum ζ b).apex := by
  rw [Fn_left ζ (zero_mem_Vn ζ) le_rfl, CutDatum.proj_eq_apex_iff]
  show tk b (Lf ζ (0, 1)) = xb b
  rw [Lf_zero, tk_ray b (lv_ne 2)]; rfl

theorem pt_mem_sing {b : Bool} {z : ℝ × ℝ} (hz : z ∈ Vn ζ) : pt ζ b z ∈ (surf ζ).sing ↔ z = (0, 1) := by
  constructor
  · rintro ⟨b', h⟩
    have h1 := Vn_bounds ζ hz
    obtain ⟨-, e2, m, e3⟩ := pt_eq_height ζ h (by show z.2 - 2 < 1; linarith [hz.2.2.1]) (by show 1 < z.2 + 2; linarith [hz.2.1])
    have e3' : 0 = z.1 + m * ζ := e3
    obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith) (by linarith)
    exact Prod.ext (by simpa using e3'.symm) e2.symm
  · rintro rfl; exact ⟨b, rfl⟩

/-- **Near each tachyon the surface is the surgered disc.** -/
theorem exists_isIso (b : Bool) : ∃ φ : OpenPartialHomeomorph (Tor ζ) (datum ζ b).Glued,
    pt ζ b (0, 1) ∈ φ.source ∧ φ (pt ζ b (0, 1)) = (datum ζ b).apex ∧ (surf ζ).IsIso (datum ζ b).hsStructure φ := by
  let l : OpenPartialHomeomorph (ℝ × ℝ) (Tor ζ) := OpenPartialHomeomorph.ofContinuousOpenRestrict ((pt_injOn_Vn ζ b).toPartialEquiv _ _)
    (continuous_pt ζ b).continuousOn ((isOpenMap_pt ζ b).restrict (isOpen_Vn ζ)) (isOpen_Vn ζ)
  have hl : ∀ z, l z = pt ζ b z := fun _ => rfl
  have ls : l.source = Vn ζ := rfl
  let φ := l.symm.trans (FPH ζ b)
  have hsrc : ∀ x, x ∈ φ.source ↔ ∃ z ∈ Vn ζ, pt ζ b z = x := fun x => by
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · rintro ⟨h1, -⟩; exact h1
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      show l.symm (l z) ∈ Vn ζ
      rw [l.left_inv hz]; exact hz
  have hval : ∀ z ∈ Vn ζ, φ (pt ζ b z) = Fn ζ b z := fun z hz => by
    show Fn ζ b (l.symm (l z)) = _
    rw [l.left_inv hz]
  have h01 := zero_mem_Vn ζ
  refine ⟨φ, (hsrc _).2 ⟨_, h01, rfl⟩, by rw [hval _ h01, Fn_zero], ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (hsrc x).1 hx
    rw [hval z hz, pt_mem_sing ζ hz]
    show Fn ζ b z = _ ↔ _
    constructor
    · intro h
      rw [← Fn_zero] at h
      rw [← Gn_Fn ζ (b := b) hz, h, Gn_Fn ζ h01]
    · rintro rfl; exact Fn_zero ζ b
  · intro x hx hxs e he hxe e' he' hxe'
    -- the charts of the surface are charts of the disc
    have key : φ.symm.trans e ∈ (datum ζ b).hsAtlas := by
      have hinv : ∀ p : (datum ζ b).Pts, (datum ζ b).proj p ∈ φ.symm.source → g0 ζ b p ∈ Vn ζ ∧
          φ.symm ((datum ζ b).proj p) = pt ζ b (g0 ζ b p) := fun p hp => by
        obtain ⟨z, hz, h⟩ := (hsrc _).1 (φ.symm.map_source hp)
        have h2 : Fn ζ b z = (datum ζ b).proj p := by
          rw [← hval z hz, h]; exact φ.right_inv hp
        have h3 : g0 ζ b p = z := by rw [← Gn_proj, ← h2, Gn_Fn ζ hz]
        exact ⟨h3 ▸ hz, by rw [h3, h]⟩
      refine ⟨fun h => ?_, fun p hp => ?_⟩
      · obtain ⟨h1, h2⟩ := h
        have h4 := hinv (datum ζ b).apexPt h1
        have h5 : g0 ζ b (datum ζ b).apexPt = (0, 1) := by
          rw [← Gn_proj]; show Gn ζ b (datum ζ b).apex = _
          rw [← Fn_zero, Gn_Fn ζ h01]
        have h6 : φ.symm (datum ζ b).apex ∈ e.source := h2
        rw [show (datum ζ b).apex = (datum ζ b).proj (datum ζ b).apexPt from rfl, h4.2, h5] at h6
        exact (he b _ ⟨le_rfl, hζ.out, by norm_num, le_rfl⟩ h6).1 rfl
      · obtain ⟨h1, h2⟩ := hp
        obtain ⟨h3, h4⟩ := hinv p h1
        have h5 : pt ζ b (g0 ζ b p) ∈ e.source := by rw [← h4]; exact h2
        have hb := Vn_bounds ζ h3
        have hev : ∀ᶠ q in 𝓝 p, (datum ζ b).proj q ∈ φ.symm.source :=
          CutDatum.continuous_proj.continuousAt.preimage_mem_nhds (φ.symm.open_source.mem_nhds h1)
        have hside : ∀ᶠ q : (datum ζ b).Pts in 𝓝 p, q.1.2 = p.1.2 :=
          (continuous_snd.comp continuous_subtype_val).continuousAt.eventually
            (show ∀ᶠ c in 𝓝 p.1.2, c = p.1.2 by rw [nhds_discrete]; exact rfl)
        have hg0 := (continuous_g0 ζ b).continuousAt (x := p)
        by_cases h : p.1.2 = b
        · obtain ⟨h6, h7, h8⟩ := g0_right ζ h
          obtain ⟨g, hg⟩ := read_right ζ he hb.1 hb.2 h7 h3.2.2.1 h5
          refine ⟨g, ?_⟩
          filter_upwards [hev, hside, hg0.eventually hg] with q a1 a2 a3
          obtain ⟨c1, c2, -⟩ := g0_right ζ (a2.trans h)
          show e (φ.symm _) = _
          rw [(hinv q a1).2, a3 c2, c1, tk_tk]
        · have h' : p.1.2 = !b := by cases b <;> cases hp : p.1.2 <;> simp_all
          obtain ⟨h6, h7, h8⟩ := g0_left ζ h'
          obtain ⟨g, hg⟩ := read_left ζ he hb.1 hb.2 h8 h7 h5
          refine ⟨g, ?_⟩
          filter_upwards [hev, hside, hg0.eventually hg] with q a1 a2 a3
          obtain ⟨c1, c2, -⟩ := g0_left ζ (a2.trans h')
          show e (φ.symm _) = _
          rw [(hinv q a1).2, a3 c2, c1, tk_tk]
    have hφx := φ.map_source hx
    obtain ⟨g, hg⟩ := CutDatum.hsAtlas_eventually key he' (z := φ x) ⟨hφx, by
      show φ.symm (φ x) ∈ e.source
      rw [φ.left_inv hx]; exact hxe⟩ hxe'
    refine ⟨g, ?_⟩
    filter_upwards [(φ.continuousAt hx).eventually hg, φ.open_source.mem_nhds hx] with y a1 a2
    rw [a1]
    show g • e (φ.symm (φ y)) = _
    rw [φ.left_inv a2]

/-! ### The sign -/

theorem dsHat_ray {v : 𝕄} (h : 𝖰 v = 1) : dsHat (ray v) = v := by
  have hv : v ≠ 0 := fun h' => by rw [h', Causal.Flat.minkQ_zero] at h; norm_num at h
  have := norm_pos_iff.2 hv
  rw [dsHat, coe_ray hv, Causal.Flat.minkQ_smul, h, mul_one, Real.sqrt_sq (by positivity), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem dsLe_ray {v w : 𝕄} (hv : 𝖰 v = 1) (hw : 𝖰 w = 1) : DSLe (ray v) (ray w) ↔ IsFutureCausal (w - v) := by
  have hv' : v ≠ 0 := fun h' => by rw [h', Causal.Flat.minkQ_zero] at hv; norm_num at hv
  have hw' : w ≠ 0 := fun h' => by rw [h', Causal.Flat.minkQ_zero] at hw; norm_num at hw
  unfold DSLe
  rw [dsHat_ray hv, dsHat_ray hw, ray_mem_deSitter hv', ray_mem_deSitter hw', hv, hw]
  simp

theorem minkQ_lv (r : ℝ) : 𝖰 (lv r) = 1 := by rw [minkQ_nul]; simp [lv]

theorem dsLe_lv {r r' : ℝ} : DSLe (ray (lv r)) (ray (lv r')) ↔ r ≤ r' := by
  rw [dsLe_ray (minkQ_lv _) (minkQ_lv _), isFutureCausal_nul]
  simp [lv]

theorem dsLe_tH {σ τ : HS 2} : DSLe (tH σ) (tH τ) ↔ DSLe τ σ := by
  have key : ∀ σ : HS 2, σ ∈ HS.piece 2 .deSitter → (tH σ ∈ HS.piece 2 .deSitter ∧ dsHat (tH σ) = tL (dsHat σ)) := fun σ hσ => by
    have h1 : 𝖰 (dsHat σ) = 1 := minkQ_dsHat hσ
    have h2 : dsHat σ ≠ 0 := fun h' => by rw [h', Causal.Flat.minkQ_zero] at h1; norm_num at h1
    have h3 : ray (dsHat σ) = σ := by
      rw [dsHat, ray_smul (raySphere_ne_zero σ) (inv_pos.2 (Real.sqrt_pos.2 hσ)), ray_coe]
    have h4 : tH σ = ray (tL (dsHat σ)) := by
      conv_lhs => rw [← h3]
      exact linHomeo_ray _ h2
    have h5 : 𝖰 (tL (dsHat σ)) = 1 := by rw [minkQ_tL, h1]
    have h6 : tL (dsHat σ) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 h2
    rw [h4]
    exact ⟨(ray_mem_deSitter h6).2 (by rw [h5]; norm_num), dsHat_ray h5⟩
  have key' : ∀ σ : HS 2, tH σ ∈ HS.piece 2 .deSitter → σ ∈ HS.piece 2 .deSitter := fun σ h => by
    have := (key _ h).1; rwa [tH_tH] at this
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a1 := key' _ h1
    have a2 := key' _ h2
    refine ⟨a2, a1, ?_⟩
    rw [(key _ a1).2, (key _ a2).2, isFutureCausal_nul] at h3
    rw [isFutureCausal_nul]
    simp only [al_sub, be_sub, xx_sub, al_tL, be_tL, xx_tL] at h3 ⊢
    exact ⟨by linarith [h3.1], by linarith [h3.2.1], by nlinarith [h3.2.2]⟩
  · rintro ⟨a2, a1, h3⟩
    refine ⟨(key _ a1).1, (key _ a2).1, ?_⟩
    rw [(key _ a1).2, (key _ a2).2, isFutureCausal_nul]
    rw [isFutureCausal_nul] at h3
    simp only [al_sub, be_sub, xx_sub, al_tL, be_tL, xx_tL] at h3 ⊢
    exact ⟨by linarith [h3.1], by linarith [h3.2.1], by nlinarith [h3.2.2]⟩

/-- On the closed leaf the reading `Rm` is `(e^{ζ} + 1 − e^{−a}) e^{−ζ}`. -/
theorem Rm_one (a : ℝ) : Rm ζ (a, 1) = ray (lv (2 * (1 + Real.exp ζ - Real.exp (-a)) * Real.exp (-ζ))) := by
  have h : Rm ζ (a, 1) = bo (-ζ) • Rf ζ (a + ζ, 1) := Rm_eq ζ (a, 1)
  rw [h, Rf_one]
  show bo (-ζ) • ray (lv _) = _
  rw [smul_ray _ (lv_ne _)]
  congr 1
  have h2 : Real.exp ζ * Real.exp (-(a + ζ)) = Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
  apply ext_nul
  · rw [al_bo]; simp only [lv, al_nul]; rw [h2]; ring
  · rw [be_bo]; simp only [lv, be_nul, mul_zero]
  · rw [xx_bo]; simp only [lv, xx_nul]

/-- **The gluing isometry pushes the seam to the past** (on the sheet `false`). -/
theorem push_le {a : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ ζ) :
    2 * (1 + Real.exp ζ - Real.exp (-a)) * Real.exp (-ζ) ≤ 2 * Real.exp (psi ζ a) := by
  rw [exp_psi ζ ⟨h1, h2⟩]
  have h3 : Real.exp ζ * Real.exp (-ζ) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 1 < Real.exp ζ := Real.one_lt_exp_iff.2 hζ.out
  have h6 : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.2 (by linarith [hζ.out])
  have h7 := Real.exp_pos (-ζ)
  set w := Real.exp (-a)
  set q := Real.exp ζ
  set r := Real.exp (-ζ)
  have : 1 + q - q * w - (1 + q - w) * r = (1 - w) * (q - r) := by linear_combination -h3
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (show 0 ≤ q - r by linarith)]

theorem push_lt {a : ℝ} (h1 : 0 < a) (h2 : a ≤ ζ) :
    2 * (1 + Real.exp ζ - Real.exp (-a)) * Real.exp (-ζ) < 2 * Real.exp (psi ζ a) := by
  rw [exp_psi ζ ⟨h1.le, h2⟩]
  have h3 : Real.exp ζ * Real.exp (-ζ) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h5 : 1 < Real.exp ζ := Real.one_lt_exp_iff.2 hζ.out
  have h6 : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.2 (by linarith [hζ.out])
  set w := Real.exp (-a)
  set q := Real.exp ζ
  set r := Real.exp (-ζ)
  have : 1 + q - q * w - (1 + q - w) * r = (1 - w) * (q - r) := by linear_combination -h3
  nlinarith [mul_pos (sub_pos.2 h4) (show 0 < q - r by linarith)]

theorem gamma_ne_one (b : Bool) : (datum ζ b).γ ≠ 1 := by
  intro h
  have h1 : (ck b (gG ζ)) = 1 := congrArg Subtype.val h
  have h2 := congrArg (fun A : lorentz 2 => A • tk b (Lf ζ (ζ, 1))) h1
  simp only [one_smul] at h2
  rw [← tk_smul, gG_Lf ζ hζ.out.le le_rfl, Rm_one ζ] at h2
  have h3 := (tk b).injective h2
  rw [Lf_one] at h3
  exact (push_lt ζ hζ.out le_rfl).ne (ray_lv_inj h3)

/-- **Both tachyons are positive in the literal reading and not in the convention of record.** -/
theorem datum_sign (b : Bool) : (datum ζ b).hsStructure.IsPositiveAt (datum ζ b).apex ∧
    ¬ (datum ζ b).hsStructure.IsPositiveGlueAt (datum ζ b).apex := by
  have hp := CutDatum.positive_iff (datum ζ b) (gamma_ne_one ζ b)
  -- the points of the ray in the disc
  have key : ∀ y ∈ (datum ζ b).U ∩ openRay (datum ζ b).x (datum ζ b).w, ∃ a, 0 < a ∧ a < ζ ∧ y = tk b (Lf ζ (a, 1)) ∧
      ((datum ζ b).γ : lorentz 2) • y = tk b (Rm ζ (a, 1)) := by
    rintro y ⟨hy1, hy2⟩
    have hy3 : Uc ζ (tk b y : 𝕄) := by
      have h : y ∈ Ub ζ b := hy1
      rw [← tk_tk b y] at h; exact (tk_mem_Ub ζ).1 h
    have h1 : ∃ r, tk b y = ray (lv r) := by
      have h2 : ∀ c, tk b (tk b y) ∈ lineSide (wb b) c := fun c => by
        rw [tk_tk]
        obtain ⟨s, -, h⟩ := hy2
        rw [← h]; exact CutGlue.rayPt_mem_lineSide (xb_mem b) (nullTangent b) s c
      have a1 := (tk_mem_lineSide b b _).1 (h2 b)
      have a2 := (tk_mem_lineSide b (!b) _).1 (h2 (!b))
      rw [if_pos rfl] at a1
      rw [if_neg (by simp)] at a2
      have a3 : be (tk b y : 𝕄) = 0 := le_antisymm a1 a2
      have a4 := hy3.c1
      refine ⟨al (tk b y : 𝕄) / xx (tk b y : 𝕄), ?_⟩
      conv_lhs => rw [← ray_coe (tk b y)]
      refine (ray_eq_iff (raySphere_ne_zero _) (lv_ne _)).2 ⟨_, a4, ?_⟩
      apply ext_nul
      · rw [al_smul, lv, al_nul]; field_simp
      · rw [be_smul, lv, be_nul, a3, mul_zero]
      · rw [xx_smul, lv, xx_nul, mul_one]
    obtain ⟨r, hr⟩ := h1
    have hyr : y = tk b (ray (lv r)) := by rw [← hr, tk_tk]
    have hr2 : 2 < r := by rw [hyr] at hy2; exact (tk_mem_openRay b).1 hy2
    obtain ⟨a, ha⟩ : ∃ a, psi ζ a = Real.log (r / 2) := by
      obtain ⟨a, ha⟩ := surjective_tw ζ 1 (Real.log (r / 2))
      exact ⟨a, by simpa [tw, wt_one] using ha⟩
    have ha' : 2 * Real.exp (psi ζ a) = r := by rw [ha, Real.exp_log (by linarith)]; ring
    have hL : Lf ζ (a, 1) = ray (lv r) := by rw [Lf_one, ha']; rfl
    have hya : y = tk b (Lf ζ (a, 1)) := by rw [hL, hyr]
    have h3 : 0 < a := by rw [hya] at hy2; exact ((Lf_mem_openRay ζ).1 hy2).2
    have h4 : a < ζ := by rw [hr, ← hL] at hy3; exact (abs_of_Uc ζ hy3).2
    refine ⟨a, h3, h4, hya, ?_⟩
    show ck b (gG ζ) • y = _
    rw [hya, ← tk_smul, gG_Lf ζ h3.le h4.le]
  have le1 : ∀ a, 0 < a → a < ζ → DSLe (Rm ζ (a, 1)) (Lf ζ (a, 1)) ∧ ¬ DSLe (Lf ζ (a, 1)) (Rm ζ (a, 1)) := fun a h1 h2 => by
    rw [Rm_one ζ, Lf_one]
    exact ⟨dsLe_lv.2 (push_le ζ h1.le h2.le), fun h => absurd (dsLe_lv.1 h) (not_le.2 (push_lt ζ h1 h2.le))⟩
  -- a point of the ray
  have hne : ∃ y, y ∈ (datum ζ b).U ∩ openRay (datum ζ b).x (datum ζ b).w := by
    have h1 : ∀ᶠ a : ℝ in 𝓝 0, (a, (1 : ℝ)) ∈ Vn ζ :=
      (show Continuous fun a : ℝ => (a, (1 : ℝ)) by fun_prop).continuousAt.preimage_mem_nhds ((isOpen_Vn ζ).mem_nhds (zero_mem_Vn ζ))
    obtain ⟨a, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨_, (tk_mem_Ub ζ).2 (h2.2.2.2.1 le_rfl), (Lf_mem_openRay ζ (b := b)).2 ⟨rfl, h3⟩⟩
  obtain ⟨y₀, hy₀⟩ := hne
  cases b
  · obtain ⟨h1, h2⟩ := hp.1 rfl
    refine ⟨h2.2 fun y hy => ?_, fun h => ?_⟩
    · obtain ⟨a, a1, a2, a3, a4⟩ := key y hy
      rw [CutGlue.isCausalPast_iff_dsLe, a4, a3]; exact (le1 a a1 a2).1
    · obtain ⟨a, a1, a2, a3, a4⟩ := key y₀ hy₀
      have h3 := h1.1 h y₀ hy₀
      rw [CutGlue.isCausalFuture_iff_dsLe, a4, a3] at h3
      exact (le1 a a1 a2).2 h3
  · obtain ⟨h1, h2⟩ := hp.2 rfl
    refine ⟨h2.2 fun y hy => ?_, fun h => ?_⟩
    · obtain ⟨a, a1, a2, a3, a4⟩ := key y hy
      rw [CutGlue.isCausalFuture_iff_dsLe, a4, a3]; exact dsLe_tH.2 (le1 a a1 a2).1
    · obtain ⟨a, a1, a2, a3, a4⟩ := key y₀ hy₀
      have h3 := h1.1 h y₀ hy₀
      rw [CutGlue.isCausalPast_iff_dsLe, a4, a3] at h3
      exact (le1 a a1 a2).2 (dsLe_tH.1 h3)

end Links

/-! ## 12. The surface is a closed singular HS-surface; its two singular points -/

section Surface

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- The tachyon of the sheet `b`. -/
def tac (b : Bool) : Tor ζ := pt ζ b (0, 1)

theorem sing_surf : (surf ζ).sing = {x | ∃ b, x = tac ζ b} := rfl

theorem isApexLink_iff (b : Bool) {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L) :
    (surf ζ).IsApexLink (tac ζ b) C ↔ (datum ζ b).hsStructure.IsApexLink (datum ζ b).apex C := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_isIso ζ b
  rw [← h2]; exact (ConeRecut.isApexLink_iff_of_isIso h3 h1 C).symm

/-- The links of the tachyons: over a point of `dS²`, of degree `2`, not regular. -/
theorem link_tac (b : Bool) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (h : (surf ζ).IsApexLink (tac ζ b) C) :
    C.pt ∈ HS.piece 2 .deSitter ∧ ¬ C.IsRegular ∧ (C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2)) :=
  CutDatum.apex_link (datum ζ b) (gamma_ne_one ζ b) ((isApexLink_iff ζ b C).1 h)

theorem exists_link_tac (b : Bool) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), (surf ζ).IsApexLink (tac ζ b) C := by
  obtain ⟨L, _, cs, hcs, hL, h⟩ := exists_isCutGlueLink (datum ζ b).hx (datum ζ b).w (datum ζ b).γ (datum ζ b).src
  exact ⟨L, inferInstance, GammaLinkCircle.mk (datum ζ b).x cs hcs hL,
    (isApexLink_iff ζ b _).2 (h.isApexLink (datum ζ b).hx (datum ζ b).hw (datum ζ b).hU)⟩

theorem finite_sing : (surf ζ).sing.Finite := by
  have : (surf ζ).sing = range (tac ζ) := by
    ext x; exact ⟨fun ⟨b, h⟩ => ⟨b, h.symm⟩, fun ⟨b, h⟩ => ⟨b, h.symm⟩⟩
  rw [this]; exact finite_range _

theorem tac_ne : tac ζ false ≠ tac ζ true := fun h => by
  have := (rep_unique ζ (b := false) (b' := true) (z := (0, 1)) (z' := (0, 1))
    ⟨le_rfl, hζ.out, by norm_num, le_rfl⟩ ⟨le_rfl, hζ.out, by norm_num, le_rfl⟩ h).1
  simp at this

/-- Two singular points. -/
theorem ncard_sing : (surf ζ).sing.ncard = 2 := by
  have : (surf ζ).sing = {tac ζ false, tac ζ true} := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩; cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  rw [this, ncard_pair (tac_ne ζ)]

omit hζ in
/-- Charts of the torus into `ℝ²`. -/
theorem isTopologicalSurface_tor [Fact (0 < ζ)] : IsTopologicalSurface (Tor ζ) := by
  refine ⟨inferInstance, fun x => ?_⟩
  have h0 : 0 < ζ := Fact.out
  obtain ⟨b, z, -, rfl⟩ := exists_rep ζ x
  let U : Set (ℝ × ℝ) := Ioo (z.1 - ζ / 2) (z.1 + ζ / 2) ×ˢ Ioo (z.2 - 1) (z.2 + 1)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hinj : InjOn (pt ζ b) U := by
    intro y hy y' hy' h
    obtain ⟨-, e2, m, e3⟩ := pt_eq_height ζ h (by linarith [hy.2.2, hy'.2.1]) (by linarith [hy.2.1, hy'.2.2])
    obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith [hy.1.2, hy'.1.1]) (by linarith [hy.1.1, hy'.1.2])
    exact Prod.ext (by rw [e3]; simp) e2.symm
  let l : OpenPartialHomeomorph (ℝ × ℝ) (Tor ζ) := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv _ _)
    (continuous_pt ζ b).continuousOn ((isOpenMap_pt ζ b).restrict hU) hU
  let ψ : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph
  refine ⟨l.symm.transHomeomorph ψ, ?_⟩
  show pt ζ b z ∈ l.target
  exact ⟨z, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

/-- **The surface is a singular HS-surface.** -/
theorem isSingularHSSurface_surf : IsSingularHSSurface (Tor ζ) (surf ζ) := by
  refine ⟨isTopologicalSurface_tor ζ, (finite_sing ζ).isDiscrete.to_subtype, ?_⟩
  rintro x ⟨b, rfl⟩
  obtain ⟨L, _, C, Δ, φ, h1, h2, -⟩ := exists_link_tac ζ b
  exact ⟨L, inferInstance, C, Δ, φ, h1, h2⟩

theorem degree_tac (b : Bool) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (h : (surf ζ).IsApexLink (tac ζ b) C) :
    C.linkType.degree = 2 ∧ C.linkType ≠ .trivialHolonomy 2 ∧ ¬ C.linkType.IsHighDegree := by
  rcases (link_tac ζ b h).2.2 with h | h <;> rw [GammaLinkCircle.hasType_iff.1 h] <;>
    exact ⟨rfl, by simp, by simp [LinkType.IsHighDegree]⟩

theorem tac_mem_sTwo (b : Bool) : tac ζ b ∈ LeafExtended.sTwo (surf ζ) := by
  obtain ⟨L, _, C, h⟩ := exists_link_tac ζ b
  exact ⟨L, inferInstance, C, h, (link_tac ζ b h).1, (degree_tac ζ b h).1⟩

theorem hasHolonomyAt_tac (b : Bool) : CycleReturn.HasHolonomyAt (surf ζ) (tac ζ b) := by
  obtain ⟨L, _, C, h⟩ := exists_link_tac ζ b
  exact ⟨L, inferInstance, C, h, (degree_tac ζ b h).2.1⟩

theorem no_highDegree : ∀ x ∈ (surf ζ).sing, ¬ (surf ζ).HasHighDegreeAt x := by
  rintro x ⟨b, rfl⟩ ⟨L, _, C, h, h'⟩
  exact (degree_tac ζ b h).2.2 h'

/-- **Every singular point is positive in the literal reading**, … -/
theorem isPositive_surf : (surf ζ).IsPositive := by
  rintro x ⟨b, rfl⟩
  obtain ⟨L, _, C, h1, h2⟩ := (datum_sign ζ b).1
  exact ⟨L, inferInstance, C, (isApexLink_iff ζ b C).2 h1, h2⟩

/-- … **and none in the convention of record.** -/
theorem tac_no_isPositiveGlueAt (b : Bool) : ¬ (surf ζ).IsPositiveGlueAt (tac ζ b) := by
  rintro ⟨L, _, C, h1, h2⟩
  exact (datum_sign ζ b).2 ⟨L, inferInstance, C, (isApexLink_iff ζ b C).1 h1, h2⟩

end Surface

/-! ## 13. The time function -/

section Time

/-- The algebra of a causal pair of a sheet. -/
theorem sheet_alg {k k' s s' α β α' β' : ℝ} (k0 : 0 < k) (k0' : 0 < k') (hk : 0 < 2 * s ^ 2 - 1)
    (k2 : k ^ 2 * (2 * s ^ 2 - 1) = 1) (k2' : k' ^ 2 * (2 * s' ^ 2 - 1) = 1) (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (h1 : 0 ≤ α' - α) (h2 : 0 ≤ β' - β) (h3 : (k' * s' - k * s) ^ 2 ≤ (α' - α) * (β' - β))
    (αβ : α * β = (k * s) ^ 2 - 1) (αβ' : α' * β' = (k' * s') ^ 2 - 1) : s' ^ 2 ≤ s ^ 2 ∧ 0 < s * s' := by
  have h4 : α * β ≤ α' * β' := mul_le_mul (by linarith) (by linarith) β0 (by linarith)
  have p1 : 0 ≤ α' * β := mul_nonneg (by linarith) β0
  have p2 : 0 ≤ α * β' := mul_nonneg α0 (by linarith)
  have h5 : 0 < (k * s) * (k' * s') := by
    have e1 : (k' * s' - k * s) ^ 2 = (k' * s') ^ 2 - 2 * ((k * s) * (k' * s')) + (k * s) ^ 2 := by ring
    have e2 : (α' - α) * (β' - β) = α' * β' - α' * β - α * β' + α * β := by ring
    rw [e1, e2] at h3
    linarith
  constructor
  · have h8 : (k * s) ^ 2 ≤ (k' * s') ^ 2 := by linarith
    have a1 : 2 * (k * s) ^ 2 - k ^ 2 = 1 := by linear_combination k2
    have a2 : 2 * (k' * s') ^ 2 - k' ^ 2 = 1 := by linear_combination k2'
    have a3 : k ^ 2 ≤ k' ^ 2 := by linarith
    by_contra hn
    push Not at hn
    have t1 : k' ^ 2 * (2 * s ^ 2 - 1) < k' ^ 2 * (2 * s' ^ 2 - 1) := mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos k0')
    have t2 : k ^ 2 * (2 * s ^ 2 - 1) ≤ k' ^ 2 * (2 * s ^ 2 - 1) := mul_le_mul_of_nonneg_right a3 hk.le
    linarith
  · have : (k * s) * (k' * s') = (k * k') * (s * s') := by ring
    rw [this] at h5; exact (mul_pos_iff_of_pos_left (mul_pos k0 k0')).1 h5

/-- **Two points of a sheet in causal relation.** -/
theorem sheet {p p' : ℝ × ℝ} (h : DSLe (dev p) (dev p')) (hs : |p.2| ≤ 1) (hs' : |p'.2| ≤ 1) :
    |p'.2| ≤ |p.2| ∧ 0 < p.2 * p'.2 ∧ (p.2 = p'.2 → (|p.2| < 1 → p = p') ∧ (p.2 = 1 → p.1 ≤ p'.1)) := by
  have hQ : ∀ {p : ℝ × ℝ}, dev p ∈ HS.piece 2 .deSitter → 0 < 2 * p.2 ^ 2 - 1 := fun {p} h => by
    rw [← minkQ_vec]; exact (ray_mem_deSitter (vec_ne p)).1 h
  have hk := hQ h.1
  have hk' := hQ h.2.1
  obtain ⟨a, s⟩ := p
  obtain ⟨a', s'⟩ := p'
  simp only at hs hs' hk hk' ⊢
  set k := (Real.sqrt (2 * s ^ 2 - 1))⁻¹ with hkd
  set k' := (Real.sqrt (2 * s' ^ 2 - 1))⁻¹ with hkd'
  have k0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hk)
  have k0' : 0 < k' := inv_pos.2 (Real.sqrt_pos.2 hk')
  have k2 : k ^ 2 * (2 * s ^ 2 - 1) = 1 := by
    rw [hkd, inv_pow, Real.sq_sqrt hk.le, inv_mul_cancel₀ hk.ne']
  have k2' : k' ^ 2 * (2 * s' ^ 2 - 1) = 1 := by
    rw [hkd', inv_pow, Real.sq_sqrt hk'.le, inv_mul_cancel₀ hk'.ne']
  have e1 : dev (a, s) = ray (k • vec (a, s)) := (ray_smul (vec_ne _) k0).symm
  have e2 : dev (a', s') = ray (k' • vec (a', s')) := (ray_smul (vec_ne _) k0').symm
  rw [e1, e2, dsLe_ray (by rw [Causal.Flat.minkQ_smul, minkQ_vec]; exact k2) (by rw [Causal.Flat.minkQ_smul, minkQ_vec]; exact k2'),
    isFutureCausal_nul] at h
  simp only [al_sub, be_sub, xx_sub, al_smul, be_smul, xx_smul, al_vec, be_vec, xx_vec] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hE := Real.exp_pos a
  have hE' := Real.exp_pos a'
  have m1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have m1' : Real.exp a' * Real.exp (-a') = 1 := by rw [← Real.exp_add]; simp
  have hF := Real.exp_pos (-a)
  have hF' := Real.exp_pos (-a')
  rw [abs_le] at hs hs'
  set α := k * (Real.exp a * (1 + s)) with hα
  set β := k * (Real.exp (-a) * (1 - s)) with hβ
  set α' := k' * (Real.exp a' * (1 + s')) with hα'
  set β' := k' * (Real.exp (-a') * (1 - s')) with hβ'
  have α0 : 0 ≤ α := by have : 0 ≤ 1 + s := by linarith
                        positivity
  have β0 : 0 ≤ β := by have : 0 ≤ 1 - s := by linarith
                        positivity
  have αβ : α * β = (k * s) ^ 2 - 1 := by
    rw [hα, hβ]; linear_combination k ^ 2 * (1 - s ^ 2) * m1 - k2
  have αβ' : α' * β' = (k' * s') ^ 2 - 1 := by
    rw [hα', hβ']; linear_combination k' ^ 2 * (1 - s' ^ 2) * m1' - k2'
  obtain ⟨h7, h6⟩ := sheet_alg k0 k0' hk k2 k2' α0 β0 h1 h2 h3 αβ αβ'
  refine ⟨sq_le_sq.1 h7, h6, fun hss => ?_⟩
  subst hss
  have hkk : k = k' := rfl
  rw [← hkk] at αβ' hα' hβ'
  constructor
  · intro hlt
    rw [abs_lt] at hlt
    have p1 : 0 < 1 + s := by linarith
    have p2 : 0 < 1 - s := by linarith
    have α1 : 0 < α := by positivity
    have β1 : 0 < β := by positivity
    have h9 : α' * β' = α * β := by rw [αβ, αβ']
    have h10 : α' = α := le_antisymm (le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (by linarith : β ≤ β') (by linarith : 0 ≤ α')).trans h9.le) β1) (by linarith)
    have h11 : Real.exp a' = Real.exp a := by
      rw [hα, hα'] at h10
      have := mul_left_cancel₀ k0.ne' h10
      exact mul_right_cancel₀ p1.ne' this
    rw [Real.exp_injective h11]
  · intro h1s
    rw [h1s] at hα hα'
    have h10 : k * (Real.exp a * (1 + 1)) ≤ k * (Real.exp a' * (1 + 1)) := by linarith
    have h11 := le_of_mul_le_mul_left h10 k0
    exact Real.exp_le_exp.1 (by linarith)

/-- `cos (π s / 2)` on `[0, 2]` is strictly decreasing. -/
def cs (s : ℝ) : ℝ := Real.cos (Real.pi / 2 * s)

theorem cs_strictAnti : StrictAntiOn cs (Icc 0 2) := by
  intro x hx y hy h
  have hp := Real.pi_pos
  exact Real.strictAntiOn_cos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ (by nlinarith)

theorem cs_abs (s : ℝ) : cs |s| = cs s := by
  unfold cs
  rw [← Real.cos_abs (Real.pi / 2 * s), abs_mul, abs_of_pos (by have := Real.pi_pos; linarith : (0 : ℝ) < Real.pi / 2)]

theorem cs_sub_two (s : ℝ) : cs (s - 2) = -cs s := by
  unfold cs; rw [show Real.pi / 2 * (s - 2) = Real.pi / 2 * s - Real.pi by ring, Real.cos_sub_pi]

theorem cs_add_two (s : ℝ) : cs (s + 2) = -cs s := by
  unfold cs; rw [show Real.pi / 2 * (s + 2) = Real.pi / 2 * s + Real.pi by ring, Real.cos_add_pi]

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

theorem sheet_Lf {y y' : ℝ × ℝ} (h : DSLe (Lf ζ y) (Lf ζ y')) (hs : |y.2| ≤ 1) (hs' : |y'.2| ≤ 1) :
    |y'.2| ≤ |y.2| ∧ 0 < y.2 * y'.2 ∧ (y.2 = y'.2 → (|y.2| < 1 → y = y') ∧ (y.2 = 1 → y.1 ≤ y'.1)) := by
  obtain ⟨h1, h2, h3⟩ := sheet (p := Phi ζ y) (p' := Phi ζ y') h hs hs'
  refine ⟨h1, h2, fun hss => ⟨fun hl => (Phi ζ).injective ((h3 hss).1 hl), fun h1 => ?_⟩⟩
  have h4 := (h3 hss).2 h1
  have e : y = (y.1, 1) := Prod.ext rfl h1
  have e' : y' = (y'.1, 1) := Prod.ext rfl (hss ▸ h1)
  rw [e, e', Phi_one, Phi_one] at h4
  exact (strictMono_psi ζ).le_iff_le.1 h4

/-- **The local statement** in the cover: `cos (π s/2)` does not decrease along a causal pair, and when it is constant the two
points are equal, or on the seam in the order of the first coordinate. -/
theorem core {z : ℝ × ℝ} (hz : z ∈ dom ζ) : ∃ N ∈ 𝓝 z, ∀ y ∈ N, ∀ y' ∈ N, DSLe (E0 ζ y) (E0 ζ y') →
    cs y.2 ≤ cs y'.2 ∧ (cs y.2 = cs y'.2 → y = y' ∨ (z.2 = 1 ∧ y.2 = 1 ∧ y'.2 = 1 ∧ y.1 ≤ y'.1)) := by
  -- two points of the lower sheet
  have low : ∀ y y' : ℝ × ℝ, DSLe (Lf ζ y) (Lf ζ y') → -1 < y.2 → y.2 ≤ 1 → -1 < y'.2 → y'.2 ≤ 1 →
      cs y.2 ≤ cs y'.2 ∧ (cs y.2 = cs y'.2 → y = y' ∨ (y.2 = 1 ∧ y'.2 = 1 ∧ y.1 ≤ y'.1)) := by
    intro y y' h a1 a2 a3 a4
    have b1 : |y.2| ≤ 1 := abs_le.2 ⟨a1.le, a2⟩
    have b2 : |y'.2| ≤ 1 := abs_le.2 ⟨a3.le, a4⟩
    obtain ⟨h1, h2, h3⟩ := sheet_Lf ζ h b1 b2
    have m1 : |y.2| ∈ Icc (0 : ℝ) 2 := ⟨abs_nonneg _, by linarith⟩
    have m2 : |y'.2| ∈ Icc (0 : ℝ) 2 := ⟨abs_nonneg _, by linarith⟩
    rw [← cs_abs y.2, ← cs_abs y'.2]
    refine ⟨cs_strictAnti.antitoneOn m2 m1 h1, fun he => ?_⟩
    have h4 := cs_strictAnti.injOn m1 m2 he
    have h5 : y.2 = y'.2 := by
      rcases abs_eq_abs.1 h4 with h5 | h5
      · exact h5
      · rw [h5] at h2; nlinarith [sq_nonneg y'.2]
    rcases a2.lt_or_eq with h6 | h6
    · exact Or.inl ((h3 h5).1 (abs_lt.2 ⟨a1, h6⟩))
    · exact Or.inr ⟨h6, h5 ▸ h6, (h3 h5).2 h6⟩
  rcases hz.2.2.2.lt_or_eq with h | h
  · refine ⟨{y | -1 < y.2 ∧ y.2 < 1}, ?_, fun y hy y' hy' hd => ?_⟩
    · exact ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hz.2.2.1, h⟩
    · rw [E0, if_pos hy.2.le, E0, if_pos hy'.2.le] at hd
      obtain ⟨h1, h2⟩ := low y y' hd hy.1 hy.2.le hy'.1 hy'.2.le
      exact ⟨h1, fun he => (h2 he).imp id fun h' => absurd h'.1 hy.2.ne⟩
  · refine ⟨{y | 0 < y.2 ∧ y.2 < 2}, ?_, fun y hy y' hy' hd => ?_⟩
    · exact ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
        (by show 0 < z.2 ∧ z.2 < 2; rw [h]; norm_num)
    · have m1 : y.2 ∈ Icc (0 : ℝ) 2 := ⟨hy.1.le, hy.2.le⟩
      have m2 : y'.2 ∈ Icc (0 : ℝ) 2 := ⟨hy'.1.le, hy'.2.le⟩
      rcases le_or_gt y.2 1 with a1 | a1 <;> rcases le_or_gt y'.2 1 with a2 | a2
      · rw [E0, if_pos a1, E0, if_pos a2] at hd
        obtain ⟨h1, h2⟩ := low y y' hd (by linarith [hy.1]) a1 (by linarith [hy'.1]) a2
        exact ⟨h1, fun he => (h2 he).imp id fun h' => ⟨h, h'⟩⟩
      · exfalso
        rw [E0, if_pos a1, E0, if_neg (not_le.2 a2)] at hd
        obtain ⟨d1, d2, d3⟩ := hd
        have h3 := ((isFutureCausal_nul _).1 d3).2.1
        obtain ⟨c, hc, h4⟩ := be_Lf ζ y
        obtain ⟨c', hc', h5⟩ := be_Rf ζ y'
        have h6 : 0 < (Real.sqrt (𝖰 (Lf ζ y : 𝕄)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 d1)
        have h7 : 0 < (Real.sqrt (𝖰 (Rf ζ y' : 𝕄)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 d2)
        rw [be_sub, dsHat, dsHat, be_smul, be_smul, h4, h5] at h3
        have h8 := mul_pos h7 (mul_pos hc' (sub_pos.2 a2))
        have h9 := mul_nonneg h6.le (mul_nonneg hc.le (sub_nonneg.2 a1))
        nlinarith
      · have h1 := cs_strictAnti m2 m1 (by linarith)
        exact ⟨h1.le, fun he => absurd he h1.ne⟩
      · have b1 : y.2 < 2 := hy.2
        have b2 : y'.2 < 2 := hy'.2
        rw [E0, if_neg (not_le.2 a1), E0, if_neg (not_le.2 a2), Rf, Rf, dsLe_smul_iff, dsLe_tH] at hd
        obtain ⟨h1, h2⟩ := low _ _ hd (by show -1 < y'.2 - 2; linarith) (by show y'.2 - 2 ≤ 1; linarith)
          (by show -1 < y.2 - 2; linarith) (by show y.2 - 2 ≤ 1; linarith)
        simp only [cs_sub_two] at h1 h2
        refine ⟨by linarith, fun he => Or.inl ?_⟩
        rcases h2 (by rw [he]) with h' | ⟨h', -, -⟩
        · have e1 := congrArg Prod.fst h'
          have e2 := congrArg Prod.snd h'
          exact Prod.ext e1.symm (by simp only at e2; linarith)
        · linarith [hy'.2]

end Time

/-! ## 14. No closed causal curve in the regular part -/

section NoCCC

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- The first coordinate of the torus in `[0, ζ[`. -/
def co (x : Tor ζ) : ℝ := (AddCircle.equivIco ζ 0 x.1 : ℝ)

theorem co_pt {b : Bool} {y : ℝ × ℝ} (h0 : 0 ≤ y.1) (h1 : y.1 < ζ) : co ζ (pt ζ b y) = y.1 := by
  show ((AddCircle.equivIco ζ 0 (y.1 : AddCircle ζ) : ℝ)) = y.1
  rw [AddCircle.equivIco_coe_eq ⟨h0, by rwa [zero_add]⟩]

omit hζ in
theorem cs_periodic : Function.Periodic cs 4 := fun s => by
  rw [show s + 4 = s + 2 + 2 by ring, cs_add_two, cs_add_two, neg_neg]

/-- **The time function**: `cos (π h/2)` of the height `h`. -/
def tau (x : Tor ζ) : ℝ := cs_periodic.lift x.2

/-- The sign of the sheet. -/
def sg : Bool → ℝ
  | false => 1
  | true => -1

omit hζ in
theorem tau_pt (b : Bool) (y : ℝ × ℝ) : tau ζ (pt ζ b y) = sg b * cs y.2 := by
  show cs_periodic.lift ((y.2 + ht b : ℝ) : AddCircle (4 : ℝ)) = _
  rw [Function.Periodic.lift_coe]
  cases b
  · simp [ht, sg]
  · simp only [ht, sg]; rw [cs_add_two]; ring

/-- The point of the seam: the first coordinate, with the sign of the seam. -/
def eta (x : Tor ζ) : ℝ := co ζ x * cs_periodic.lift ((x.2 : AddCircle (4 : ℝ)) - ((1 : ℝ) : AddCircle (4 : ℝ)))

theorem eta_pt {b : Bool} {a : ℝ} (h0 : 0 ≤ a) (h1 : a < ζ) : eta ζ (pt ζ b (a, 1)) = sg b * a := by
  have : cs_periodic.lift (((1 + ht b : ℝ) : AddCircle (4 : ℝ)) - ((1 : ℝ) : AddCircle (4 : ℝ))) = sg b := by
    rw [← AddCircle.coe_sub, Function.Periodic.lift_coe]
    cases b
    · simp [ht, sg, cs]
    · simp only [ht, sg]; rw [show (1 : ℝ) + 2 - 1 = 0 + 2 by ring, cs_add_two]; simp [cs]
  show co ζ (pt ζ b (a, 1)) * cs_periodic.lift (((1 + ht b : ℝ) : AddCircle (4 : ℝ)) - ((1 : ℝ) : AddCircle (4 : ℝ))) = _
  rw [this, co_pt ζ h0 h1, mul_comm]

omit hζ in
theorem dsLe_tk (b : Bool) {σ σ' : HS 2} (h : DSLe (tk b σ) (tk b σ')) : cond b (DSLe σ' σ) (DSLe σ σ') := by
  cases b
  · exact h
  · exact dsLe_tH.1 h

/-- **The local statement**, in every chart: near a point `x`, along a causal pair the time does not decrease, and if it is
constant the two points are equal or on a seam, in its order. -/
theorem local_time {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {x : Tor ζ} (hx : x ∈ e.source) :
    ∃ N ∈ 𝓝 x, ∀ p ∈ N, ∀ p' ∈ N, DSLe (e p) (e p') → tau ζ p ≤ tau ζ p' ∧
      (tau ζ p = tau ζ p' → eta ζ p ≤ eta ζ p' ∧ (eta ζ p = eta ζ p' → p = p')) := by
  obtain ⟨b, z, hz, rfl⟩ := exists_rep ζ x
  obtain ⟨hne, g, hg⟩ := he b z hz hx
  obtain ⟨N, hN, hcore⟩ := core ζ hz
  have hpos : z.2 = 1 → 0 < z.1 := fun h => hz.1.lt_of_ne fun h' => hne (Prod.ext h'.symm h)
  have hw : ∀ᶠ y in 𝓝 z, z.2 = 1 → 0 < y.1 ∧ y.1 < ζ := by
    by_cases h : z.2 = 1
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hpos h)),
        continuous_fst.continuousAt.eventually (gt_mem_nhds hz.2.1)] with y a1 a2 _
      exact ⟨a1, a2⟩
    · exact Eventually.of_forall fun y h' => absurd h' h
  refine ⟨pt ζ b '' (N ∩ {y | e (pt ζ b y) = g • tk b (E0 ζ y) ∧ (z.2 = 1 → 0 < y.1 ∧ y.1 < ζ)}), ?_, ?_⟩
  · rw [← map_nhds_pt]
    exact image_mem_map (inter_mem hN (hg.and hw))
  · rintro _ ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩ _ ⟨y', ⟨hy1', hy2', hy3'⟩, rfl⟩ hd
    rw [hy2, hy2', dsLe_smul_iff] at hd
    replace hd := dsLe_tk b hd
    rw [tau_pt, tau_pt]
    cases b
    · obtain ⟨h1, h2⟩ := hcore y hy1 y' hy1' hd
      simp only [sg, one_mul]
      refine ⟨h1, fun h => ?_⟩
      rcases h2 h with rfl | ⟨h3, h4, h5, h6⟩
      · exact ⟨le_rfl, fun _ => rfl⟩
      · rw [show y = (y.1, 1) from Prod.ext rfl h4, show y' = (y'.1, 1) from Prod.ext rfl h5,
          eta_pt ζ (hy3 h3).1.le (hy3 h3).2, eta_pt ζ (hy3' h3).1.le (hy3' h3).2]
        simp only [sg, one_mul]
        exact ⟨h6, fun h => by rw [h]⟩
    · obtain ⟨h1, h2⟩ := hcore y' hy1' y hy1 hd
      simp only [sg]
      refine ⟨by linarith, fun h => ?_⟩
      rcases h2 (by linarith) with rfl | ⟨h3, h4, h5, h6⟩
      · exact ⟨le_rfl, fun _ => rfl⟩
      · rw [show y = (y.1, 1) from Prod.ext rfl h5, show y' = (y'.1, 1) from Prod.ext rfl h4,
          eta_pt ζ (hy3 h3).1.le (hy3 h3).2, eta_pt ζ (hy3' h3).1.le (hy3' h3).2]
        simp only [sg]
        exact ⟨by linarith, fun h => by rw [show y.1 = y'.1 by linarith]⟩

/-- A non-decreasing periodic function is constant. -/
theorem const_of_periodic {f : ℝ → ℝ} (hm : Monotone f) (hp : Function.Periodic f 1) (s : ℝ) : f s = f 0 := by
  have h1 : f (s - ⌊s⌋) = f s := by
    have := hp.sub_int_mul_eq ⌊s⌋ (x := s)
    simpa using this
  have h0 : f 0 ≤ f (s - ⌊s⌋) := hm (by linarith [Int.floor_le s])
  have h2 : f (s - ⌊s⌋) ≤ f 1 := hm (by linarith [Int.lt_floor_add_one s])
  have h3 : f 1 = f 0 := by
    have := hp 0; simpa using this
  linarith

/-- **No closed causal curve in the regular part.** -/
theorem no_ccc : ¬ (surf ζ).HasCCC := by
  rintro ⟨γ, ⟨hγc, hγ⟩, hper, s₁, s₂, hne⟩
  have hloc : ∀ s, ∃ ε > 0, ∀ a ∈ Ioo (s - ε) (s + ε), ∀ b ∈ Ioo (s - ε) (s + ε), a ≤ b → tau ζ (γ a) ≤ tau ζ (γ b) ∧
      (tau ζ (γ a) = tau ζ (γ b) → eta ζ (γ a) ≤ eta ζ (γ b) ∧ (eta ζ (γ a) = eta ζ (γ b) → γ a = γ b)) := fun s => by
    obtain ⟨e, he, ε, hε, h⟩ := hγ s
    have hs : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨N, hN, hl⟩ := local_time ζ he (h s hs).1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hγc.continuousAt.preimage_mem_nhds hN)
    have hin : ∀ a ∈ Ioo (s - min ε δ) (s + min ε δ), a ∈ Ioo (s - ε) (s + ε) ∧ γ a ∈ N := fun a ha => by
      have m1 := min_le_left ε δ
      have m2 := min_le_right ε δ
      refine ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    refine ⟨min ε δ, lt_min hε hδ, fun a ha b hb hab => ?_⟩
    exact hl _ (hin a ha).2 _ (hin b hb).2 ((h a (hin a ha).1).2 b (hin b hb).1 hab)
  have h1 : ∀ s, tau ζ (γ s) = tau ζ (γ 0) := const_of_periodic (f := fun s => tau ζ (γ s))
    (monotone_of_local fun s => by
      obtain ⟨ε, hε, h⟩ := hloc s
      exact ⟨ε, hε, fun a ha b hb hab => (h a ha b hb hab).1⟩) fun s => by simp only [hper s]
  have h1' : ∀ s s', tau ζ (γ s) = tau ζ (γ s') := fun s s' => (h1 s).trans (h1 s').symm
  have h2 : ∀ s, eta ζ (γ s) = eta ζ (γ 0) := const_of_periodic (f := fun s => eta ζ (γ s))
    (monotone_of_local fun s => by
      obtain ⟨ε, hε, h⟩ := hloc s
      exact ⟨ε, hε, fun a ha b hb hab => ((h a ha b hb hab).2 (h1' a b)).1⟩) fun s => by simp only [hper s]
  have h2' : ∀ s s', eta ζ (γ s) = eta ζ (γ s') := fun s s' => (h2 s).trans (h2 s').symm
  have hlc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun s => ?_
    obtain ⟨ε, hε, h⟩ := hloc s
    have hs : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
    rcases le_total a s with has | has
    · exact ((h a ha s hs has).2 (h1' a s)).2 (h2' a s)
    · exact (((h s hs a ha has).2 (h1' s a)).2 (h2' s a)).symm
  exact hne (hlc.apply_eq_of_preconnectedSpace s₁ s₂)

/-- **A closed connected causal singular HS-surface.** -/
theorem isClosedCausal_surf : HyphypNonPositive.IsClosedCausalHSSurface (surf ζ) :=
  ⟨isSingularHSSurface_surf ζ, inferInstance, inferInstance, no_highDegree ζ, no_ccc ζ⟩

end NoCCC

/-! ## 15. The closed leaf -/

section Leaves

open GX.SingularHSStructure GX.LeafExtended GX.LeafEndsRegular

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- `[v + s n]` is on the `1`-leaf of `[v]`, `n` the future null direction with `det (v, n, e_t) > 0`. -/
theorem mem_isoLeaf_ray {v n : 𝕄} (hv : 0 < 𝖰 v) (hn : IsIsoNull v n) (hn1 : n.1 = 1) (hd : 0 < vol3 v n (mink3 1 0 0)) (s : ℝ) :
    ray (v + s • n) ∈ isoLeaf 1 (ray v) := by
  have hv0 : v ≠ 0 := fun h => by rw [h, Causal.Flat.minkQ_zero] at hv; exact lt_irrefl _ hv
  obtain ⟨c, hc, h1⟩ := (isIsoNull_and_pos_iff (one_pow 2) hv isFutureTimelike_et).1 ⟨hn, by rwa [one_mul]⟩
  have hc1 : c = 1 := by
    have := congrArg Prod.fst h1
    rw [Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one, hn1] at this
    exact this.symm
  rw [hc1, one_smul] at h1
  have hk := inv_pos.2 (norm_pos_iff.2 hv0)
  have hw : v + s • n ≠ 0 := fun h => by
    have := minkQ_add_smul_of_isIsoNull hn s
    rw [h, Causal.Flat.minkQ_zero] at this; linarith
  refine ⟨‖v‖⁻¹ * s, ?_⟩
  show rayNormalize (ray v) ((ray v : 𝕄) + (‖v‖⁻¹ * s) • isoDir 1 (ray v : 𝕄)) = _
  rw [coe_ray hv0, isoDir_smul hk, ← h1, mul_smul, ← smul_add, rayNormalize_eq_ray _ (smul_ne_zero hk.ne' hw), ray_smul hw hk]

theorem lv_mem_isoLeaf (r r' : ℝ) : ray (lv r') ∈ isoLeaf 1 (ray (lv r)) := by
  have h : lv r' = lv r + ((r' - r) / 2) • nul 2 0 0 := by
    apply ext_nul <;> simp [lv]
  rw [h]
  refine mem_isoLeaf_ray (by rw [minkQ_lv]; norm_num) ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ _
  · rw [isFutureCausal_nul]; simp
  · rw [minkQ_nul]; simp
  · intro h; have := congrArg al h; simp [al] at this; simp [nul] at this
  · rw [minkB_nul]; simp [lv]
  · simp [nul]
  · rw [vol3_eq]; simp [lv, nul]

/-- A point of the closed leaf: the `1`-leaf of `[(r, 0, 1)]` is `{β = 0}`. -/
theorem be_of_mem_isoLeaf {r : ℝ} {σ : HS 2} (h : σ ∈ isoLeaf 1 (ray (lv r))) : be (σ : 𝕄) = 0 := by
  have hd : ray (lv r) ∈ HS.piece 2 .deSitter := (ray_mem_deSitter (lv_ne r)).2 (by rw [minkQ_lv]; norm_num)
  have h1 : ∀ r', ray (lv r') ∈ isoLeaf 1 (ray (lv r)) := lv_mem_isoLeaf r
  have h2 : isoDir 1 (ray (lv r) : 𝕄) = nul 2 0 0 := by
    have hn : IsIsoNull (lv r) (nul 2 0 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isFutureCausal_nul]; simp
      · rw [minkQ_nul]; simp
      · intro h; have := congrArg al h; simp [al] at this; simp [nul] at this
      · rw [minkB_nul]; simp [lv]
    obtain ⟨c, hc, h1⟩ := (isIsoNull_and_pos_iff (one_pow 2) (by rw [minkQ_lv]; norm_num) isFutureTimelike_et).1
      ⟨hn, by rw [one_mul, vol3_eq]; simp [lv, nul]⟩
    have hc1 : c = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one] at this
      rw [← this]; simp [nul]
    rw [hc1, one_smul] at h1
    rw [coe_ray (lv_ne r), isoDir_smul (inv_pos.2 (norm_pos_iff.2 (lv_ne r))), h1]
  obtain ⟨s, rfl⟩ := h
  have h3 : (ray (lv r) : 𝕄) + s • isoDir 1 (ray (lv r) : 𝕄) ≠ 0 := LeafNotTrapped.add_smul_isoDir_ne_zero (one_pow 2) hd s
  show be ((rayNormalize (ray (lv r)) ((ray (lv r) : 𝕄) + s • isoDir 1 (ray (lv r) : 𝕄)) : HS 2) : 𝕄) = 0
  rw [coe_rayNormalize _ h3, h2, coe_ray (lv_ne r)]
  simp [lv]

/-- The reading of a chart at any point of the lower side. -/
theorem read_low {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {b : Bool} {z : ℝ × ℝ}
    (h3 : -1 < z.2) (h4 : z.2 ≤ 1) (hx : pt ζ b z ∈ e.source) :
    ∃ g : lorentz 2, ∀ᶠ y in 𝓝 z, y.2 ≤ 1 → e (pt ζ b y) = g • tk b (Lf ζ y) := by
  have h0 := hζ.out
  set m : ℤ := -⌊z.1 / ζ⌋ with hm
  have h5 : 0 ≤ z.1 + m * ζ := by
    have := Int.floor_le (z.1 / ζ)
    rw [le_div_iff₀ h0] at this
    rw [hm]; push_cast; linarith
  have h6 : z.1 + m * ζ < ζ := by
    have := Int.lt_floor_add_one (z.1 / ζ)
    rw [div_lt_iff₀ h0] at this
    rw [hm]; push_cast; linarith
  obtain ⟨-, g, hg⟩ := good_at ζ he (b := b) (b' := b) (τ := fun y => (y.1 + m * ζ, y.2)) (by fun_prop)
    (fun y => (pt_eq_iff ζ).2 ⟨m, 0, rfl, by simp⟩) ⟨h5, h6, h3, h4⟩ hx
  refine ⟨g * bo (m * ζ), ?_⟩
  filter_upwards [hg] with y hy hy1
  rw [hy, E0, if_pos hy1, Lf_add, tk_smul, ck_bo, mul_smul]

/-- **A path of the lower sheet along a leaf is a path along a leaf of the surface.** -/
theorem leaf_of_path {y : ℝ → ℝ × ℝ} {u v : ℝ} (huv : u ≤ v) (hc : ContinuousOn y (Icc u v))
    (hs : ∀ t ∈ Icc u v, -1 < (y t).2 ∧ (y t).2 ≤ 1 ∧ pt ζ false (y t) ∉ (surf ζ).sing)
    (hl : ∀ t ∈ Icc u v, ∀ t' ∈ Icc u v, t ≤ t' → DSLe (Lf ζ (y t)) (Lf ζ (y t')) ∧ Lf ζ (y t') ∈ isoLeaf 1 (Lf ζ (y t))) :
    (surf ζ).IsoFutLeafRel 1 (pt ζ false (y u)) (pt ζ false (y v)) := by
  refine rel_of_local_Icc (R := (surf ζ).IsoFutLeafRel 1) isoFutLeafRel_trans (f := fun t => pt ζ false (y t)) huv fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := hs t ht
  obtain ⟨e, he, hxe⟩ := (surf ζ).exists_chart h3
  obtain ⟨g, hg⟩ := read_low ζ he h1 h2 hxe
  have hev : ∀ᶠ z in 𝓝 (y t), pt ζ false z ∈ e.source ∧ (z.2 ≤ 1 → e (pt ζ false z) = g • Lf ζ z) :=
    (show ∀ᶠ z in 𝓝 (y t), pt ζ false z ∈ e.source from
      (continuous_pt ζ false).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)).and hg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t ht).preimage_mem_nhdsWithin hev)
  refine ⟨δ, hδ, fun a ha b hb had hbd hab => ?_⟩
  have key : ∀ s ∈ Icc a b, s ∈ Icc u v ∧ pt ζ false (y s) ∈ e.source ∧ e (pt ζ false (y s)) = g • Lf ζ (y s) := fun s hs' => by
    have h4 : s ∈ Icc u v := ⟨ha.1.trans hs'.1, hs'.2.trans hb.2⟩
    have h5 : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_lt] at had hbd ⊢
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨h6, h7⟩ := hball ⟨h5, h4⟩
    exact ⟨h4, h6, h7 (hs s h4).2.1⟩
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hd : Lf ζ (y a) ∈ HS.piece 2 .deSitter := (hl a ha a ha le_rfl).1.1
  refine .single ⟨e, he, ?_, fun s => pt ζ false (y s), a, b, hab, ?_, rfl, rfl, fun s hs' => ⟨(key s hs').2.1, ?_⟩, fun s hs' s' hs'' hss => ?_⟩
  · rw [(key a ma).2.2]; exact (HS.smul_mem_piece_iff g).2 hd
  · exact (continuous_pt ζ false).comp_continuousOn (hc.mono (Icc_subset_Icc ha.1 hb.2))
  · rw [(key a ma).2.2, (key s hs').2.2, ← smul_isoLeaf (one_pow 2) g hd]
    exact smul_mem_smul_set (hl a ha s (key s hs').1 hs'.1).2
  · show DSLe (e (pt ζ false (y s))) (e (pt ζ false (y s')))
    rw [(key s hs').2.2, (key s' hs'').2.2, dsLe_smul_iff]
    exact (hl s (key s hs').1 s' (key s' hs'').1 hss).1

/-- **The open arc of the closed leaf**: the seam of the sheet `false` without its tachyon. -/
def Arc : Set (Tor ζ) := {x | ∃ a, 0 < a ∧ a < ζ ∧ x = pt ζ false (a, 1)}

/-- The open band above it. -/
def Band : Set (Tor ζ) := {x | ∃ z : ℝ × ℝ, 0 < z.2 ∧ z.2 < 1 ∧ x = pt ζ false z}

theorem notMem_sing {z : ℝ × ℝ} (h1 : 0 < z.2) (h2 : z.2 ≤ 1) (h : z.2 = 1 → 0 < z.1 ∧ z.1 < ζ) : pt ζ false z ∉ (surf ζ).sing := by
  rintro ⟨b, hb⟩
  obtain ⟨-, e2, m, e3⟩ := pt_eq_height ζ hb (by show z.2 - 2 < 1; linarith) (by show 1 < z.2 + 2; linarith)
  obtain ⟨h3, h4⟩ := h e2.symm
  have e3' : 0 = z.1 + m * ζ := e3
  obtain rfl := int_eq_zero_of_period ζ (m := m) (by linarith) (by linarith)
  simp only [Int.cast_zero, zero_mul, add_zero] at e3'
  linarith

theorem Lf_mem_deSitter (a : ℝ) : Lf ζ (a, 1) ∈ HS.piece 2 .deSitter := by
  rw [Lf_one]; exact (ray_mem_deSitter (lv_ne _)).2 (by rw [minkQ_lv]; norm_num)

/-- **Along the arc.** -/
theorem arc_rel {a a' : ℝ} (h1 : 0 < a) (h2 : a ≤ a') (h3 : a' < ζ) :
    (surf ζ).IsoFutLeafRel 1 (pt ζ false (a, 1)) (pt ζ false (a', 1)) := by
  refine leaf_of_path ζ (y := fun t => (t, 1)) h2 (by fun_prop) (fun t ht => ⟨by norm_num, le_rfl, ?_⟩) fun t _ t' _ htt => ?_
  · exact notMem_sing ζ one_pos le_rfl fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [Lf_one]
    refine ⟨dsLe_lv.2 ?_, lv_mem_isoLeaf _ _⟩
    have := Real.exp_le_exp.2 ((strictMono_psi ζ).monotone htt)
    linarith

omit hζ in
theorem tau_arc {x : Tor ζ} (h : x ∈ Arc ζ) : tau ζ x = 0 := by
  obtain ⟨a, -, -, rfl⟩ := h
  rw [tau_pt]; simp [cs]

omit hζ in
theorem tau_band {x : Tor ζ} (h : x ∈ Band ζ) : 0 < tau ζ x := by
  obtain ⟨z, h1, h2, rfl⟩ := h
  rw [tau_pt]
  have := cs_strictAnti (a := z.2) (b := 1) ⟨h1.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ h2
  have h3 : cs 1 = 0 := by simp [cs]
  rw [h3] at this; simpa [sg] using this

theorem eta_arc {a : ℝ} (h1 : 0 < a) (h2 : a < ζ) : eta ζ (pt ζ false (a, 1)) = a := by
  rw [eta_pt ζ h1.le h2]; simp [sg]

omit hζ in
theorem isOpen_Band : IsOpen (Band ζ) := by
  have : Band ζ = pt ζ false '' {z | 0 < z.2 ∧ z.2 < 1} := by
    ext x; constructor
    · rintro ⟨z, h1, h2, rfl⟩; exact ⟨z, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨z, h1, h2, rfl⟩
  rw [this]
  exact isOpenMap_pt ζ false _ ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

/-- The closed seam. -/
def Seam : Set (Tor ζ) := pt ζ false '' (Icc 0 ζ ×ˢ {1})

/-- The closed band. -/
def CBand : Set (Tor ζ) := pt ζ false '' (Icc 0 ζ ×ˢ Icc 0 1)

omit hζ in
theorem isClosed_Seam [Fact (0 < ζ)] : IsClosed (Seam ζ) :=
  ((isCompact_Icc.prod isCompact_singleton).image (continuous_pt ζ false)).isClosed

omit hζ in
theorem isClosed_CBand [Fact (0 < ζ)] : IsClosed (CBand ζ) :=
  ((isCompact_Icc.prod isCompact_Icc).image (continuous_pt ζ false)).isClosed

omit hζ in
theorem pt_zeta (b : Bool) (s : ℝ) : pt ζ b (ζ, s) = pt ζ b (0, s) := (pt_eq_iff ζ).2 ⟨-1, 0, by simp, by simp⟩

/-- The seam is the arc and its tachyon. -/
theorem Seam_eq : Seam ζ = insert (tac ζ false) (Arc ζ) := by
  ext x; constructor
  · rintro ⟨⟨a, s⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    obtain rfl : s = 1 := h3
    rcases h1.eq_or_lt with h | h
    · exact Or.inl (by rw [show a = 0 from h.symm]; rfl)
    · rcases h2.eq_or_lt with h' | h'
      · exact Or.inl (by rw [show a = ζ from h', pt_zeta]; rfl)
      · exact Or.inr ⟨a, h, h', rfl⟩
  · rintro (rfl | ⟨a, h1, h2, rfl⟩)
    · exact ⟨(0, 1), ⟨⟨le_rfl, hζ.out.le⟩, rfl⟩, rfl⟩
    · exact ⟨(a, 1), ⟨⟨h1.le, h2.le⟩, rfl⟩, rfl⟩

theorem Arc_subset_reg {x : Tor ζ} (h : x ∈ Arc ζ) : x ∈ (surf ζ).regDeSitter := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  exact (isoLeafRel_regDeSitter (one_pow 2) (arc_rel ζ h1 le_rfl h2).isoLeafRel).1

/-- **Near a point of the arc the leaf is the seam.** -/
theorem arc_local {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {x : Tor ζ} (hx : x ∈ Arc ζ) (hxe : x ∈ e.source) :
    ∀ᶠ p in 𝓝 x, e p ∈ isoLeaf 1 (e x) → p ∈ Arc ζ := by
  obtain ⟨a, h1, h2, rfl⟩ := hx
  obtain ⟨-, g, hg⟩ := he false (a, 1) ⟨h1.le, h2, by norm_num, le_rfl⟩ hxe
  rw [eventually_pt]
  filter_upwards [hg, continuous_fst.continuousAt.eventually (lt_mem_nhds h1), continuous_fst.continuousAt.eventually (gt_mem_nhds h2)]
    with y hy a1 a2 hl
  have hx1 : e (pt ζ false (a, 1)) = g • Lf ζ (a, 1) := by
    have := hg.self_of_nhds
    rwa [E0, if_pos (le_refl (1 : ℝ))] at this
  rw [hy, hx1, ← smul_isoLeaf (one_pow 2) g (Lf_mem_deSitter ζ a)] at hl
  have hl' : E0 ζ y ∈ isoLeaf 1 (Lf ζ (a, 1)) := (smul_mem_smul_set_iff).1 hl
  rw [Lf_one] at hl'
  have h3 := be_of_mem_isoLeaf hl'
  have h4 : y.2 = 1 := by
    have h5 : ∃ c : ℝ, 0 < c ∧ be (E0 ζ y : 𝕄) = c * (1 - y.2) := by
      unfold E0; split_ifs
      · exact be_Lf ζ y
      · exact be_Rf ζ y
    obtain ⟨c, hc, h6⟩ := h5
    rw [h6] at h3
    rcases mul_eq_zero.1 h3 with h7 | h7
    · exact absurd h7 hc.ne'
    · linarith
  exact ⟨y.1, a1, a2, by rw [show y = (y.1, 1) from Prod.ext rfl h4]⟩

/-- The data of a future arc. -/
theorem arc_data {x y : Tor ζ} (h : (surf ζ).IsoFutArc 1 x y) : ∃ e, Good ζ e ∧ ∃ (c : ℝ → Tor ζ) (u v : ℝ), u ≤ v ∧
    ContinuousOn c (Icc u v) ∧ c u = x ∧ c v = y ∧ (∀ t ∈ Icc u v, c t ∈ e.source ∧ e (c t) ∈ HS.piece 2 .deSitter ∧
      ∀ t' ∈ Icc u v, e (c t') ∈ isoLeaf 1 (e (c t))) ∧ ∀ t ∈ Icc u v, ∀ t' ∈ Icc u v, t ≤ t' → DSLe (e (c t)) (e (c t')) := by
  obtain ⟨e, he, hd, c, u, v, huv, hc, h1, h2, h3, h4⟩ := h
  refine ⟨e, he, c, u, v, huv, hc, h1, h2, fun t ht => ⟨(h3 t ht).1, isoLeaf_subset_deSitter (one_pow 2) hd (h3 t ht).2, fun t' ht' => ?_⟩, h4⟩
  rw [isoLeaf_eq_of_mem (one_pow 2) hd (h3 t ht).2]; exact (h3 t' ht').2

theorem notMem_sing_of_source {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {x : Tor ζ} (hx : x ∈ e.source) :
    x ∉ (surf ζ).sing := by
  have : x ∈ support (surf ζ).atlas := mem_support.2 ⟨e, he, hx⟩
  rwa [(surf ζ).support_eq] at this

/-- **An arc of a leaf that meets the arc stays on it.** -/
theorem arc_stays {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {c : ℝ → Tor ζ} {u v : ℝ}
    (hc : ContinuousOn c (Icc u v)) (h3 : ∀ t ∈ Icc u v, c t ∈ e.source ∧ ∀ t' ∈ Icc u v, e (c t') ∈ isoLeaf 1 (e (c t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc u v) (h0 : c t₀ ∈ Arc ζ) : ∀ t ∈ Icc u v, c t ∈ Arc ζ := by
  haveI : PreconnectedSpace (Icc u v) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let f : Icc u v → Tor ζ := fun t => c t
  have hf : Continuous f := continuousOn_iff_continuous_restrict.1 hc
  have hcl : IsClosed (f ⁻¹' Arc ζ) := by
    have : f ⁻¹' Arc ζ = f ⁻¹' Seam ζ := by
      ext t
      show f t ∈ Arc ζ ↔ f t ∈ Seam ζ
      rw [Seam_eq]
      refine ⟨Or.inr, fun h => h.resolve_left fun h' => ?_⟩
      exact notMem_sing_of_source ζ he (h3 t t.2).1 ⟨false, h'⟩
    rw [this]; exact (isClosed_Seam ζ).preimage hf
  have hop : IsOpen (f ⁻¹' Arc ζ) := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have h4 := arc_local ζ he ht (h3 t t.2).1
    filter_upwards [hf.continuousAt.eventually h4] with t' ht'
    exact ht' ((h3 t t.2).2 t' t'.2)
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have h5 : (⟨t, ht⟩ : Icc u v) ∈ f ⁻¹' Arc ζ := by rw [this]; trivial
  exact h5

/-- **An arc of a leaf that meets the band stays in it.** -/
theorem band_stays {e : OpenPartialHomeomorph (Tor ζ) (HS 2)} (he : Good ζ e) {c : ℝ → Tor ζ} {u v : ℝ}
    (hc : ContinuousOn c (Icc u v)) (h3 : ∀ t ∈ Icc u v, c t ∈ e.source ∧ e (c t) ∈ HS.piece 2 .deSitter ∧ ∀ t' ∈ Icc u v, e (c t') ∈ isoLeaf 1 (e (c t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc u v) (h0 : c t₀ ∈ Band ζ) : ∀ t ∈ Icc u v, c t ∈ Band ζ := by
  haveI : PreconnectedSpace (Icc u v) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let f : Icc u v → Tor ζ := fun t => c t
  have hf : Continuous f := continuousOn_iff_continuous_restrict.1 hc
  have hno : ∀ t ∈ Icc u v, c t ∉ Arc ζ := fun t ht h => by
    have h4 := arc_stays ζ he hc (fun t ht => ⟨(h3 t ht).1, (h3 t ht).2.2⟩) ht h t₀ ht₀
    have h5 := tau_band ζ h0
    rw [tau_arc ζ h4] at h5; exact lt_irrefl _ h5
  have hcl : IsClosed (f ⁻¹' Band ζ) := by
    have : f ⁻¹' Band ζ = f ⁻¹' CBand ζ := by
      ext t
      show f t ∈ Band ζ ↔ f t ∈ CBand ζ
      constructor
      · rintro ⟨z, h4, h5, h6⟩
        obtain ⟨b, z', hz', h7⟩ := exists_rep ζ (f t)
        rw [h6] at h7 ⊢
        obtain ⟨rfl, e2, -⟩ := pt_eq_height ζ h7 (by linarith [hz'.2.2.1, hz'.2.2.2]) (by linarith [hz'.2.2.1, hz'.2.2.2])
        rw [← h7]
        exact ⟨z', ⟨⟨hz'.1, hz'.2.1.le⟩, by rw [← e2]; exact ⟨h4.le, h5.le⟩⟩, rfl⟩
      · rintro ⟨⟨a, s⟩, ⟨⟨h4, h5⟩, h6, h7⟩, h8⟩
        have h9 : pt ζ false (a, s) = c t := h8
        rcases h7.eq_or_lt with h10 | h10
        · exfalso
          have h11 : c t ∈ Seam ζ := by rw [← h9]; exact ⟨(a, s), ⟨⟨h4, h5⟩, h10⟩, rfl⟩
          rw [Seam_eq] at h11
          rcases h11 with h11 | h11
          · exact notMem_sing_of_source ζ he (h3 t t.2).1 ⟨false, h11⟩
          · exact hno t t.2 h11
        · rcases h6.eq_or_lt with h11 | h11
          · exfalso
            simp only at h11
            obtain ⟨h12, h13, -⟩ := h3 t t.2
            rw [← h9] at h12 h13
            obtain ⟨g, hg⟩ := read_low ζ he (z := (a, s)) (by show -1 < s; linarith) h7 h12
            rw [hg.self_of_nhds h7, HS.smul_mem_piece_iff] at h13
            have h14 := (ray_mem_deSitter (vec_ne _)).1 (show ray (vec (Phi ζ (a, s))) ∈ _ from h13)
            rw [minkQ_vec, Phi_apply] at h14
            simp only [← h11] at h14
            norm_num at h14
          · exact ⟨(a, s), h11, h10, h8.symm⟩
    rw [this]; exact (isClosed_CBand ζ).preimage hf
  have := IsClopen.eq_univ ⟨hcl, (isOpen_Band ζ).preimage hf⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have h5 : (⟨t, ht⟩ : Icc u v) ∈ f ⁻¹' Band ζ := by rw [this]; trivial
  exact h5

/-- The time does not decrease along a leaf. -/
theorem tau_mono {x y : Tor ζ} (h : (surf ζ).IsoFutLeafRel 1 x y) : tau ζ x ≤ tau ζ y := by
  have step : ∀ {x y}, (surf ζ).IsoFutArc 1 x y → tau ζ x ≤ tau ζ y := fun {x y} h => by
    obtain ⟨e, he, c, u, v, huv, hc, rfl, rfl, h3, h4⟩ := arc_data ζ h
    refine rel_of_local_Icc (R := fun p q => tau ζ p ≤ tau ζ q) le_trans huv fun t ht => ?_
    obtain ⟨N, hN, hl⟩ := local_time ζ he (h3 t ht).1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t ht).preimage_mem_nhdsWithin hN)
    exact ⟨δ, hδ, fun a ha b hb had hbd hab => (hl _ (hball ⟨had, ha⟩) _ (hball ⟨hbd, hb⟩) (h4 a ha b hb hab)).1⟩
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ih.trans (step h)

theorem arc_iff {x y : Tor ζ} (h : (surf ζ).IsoFutLeafRel 1 x y) : x ∈ Arc ζ ↔ y ∈ Arc ζ := by
  have step : ∀ {x y}, (surf ζ).IsoFutArc 1 x y → (x ∈ Arc ζ ↔ y ∈ Arc ζ) := fun {x y} h => by
    obtain ⟨e, he, c, u, v, huv, hc, rfl, rfl, h3, -⟩ := arc_data ζ h
    have h3' := fun t ht => And.intro (h3 t ht).1 (h3 t ht).2.2
    exact ⟨fun h => arc_stays ζ he hc h3' ⟨le_rfl, huv⟩ h v ⟨huv, le_rfl⟩, fun h => arc_stays ζ he hc h3' ⟨huv, le_rfl⟩ h u ⟨le_rfl, huv⟩⟩
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ih.trans (step h)

theorem band_iff {x y : Tor ζ} (h : (surf ζ).IsoFutLeafRel 1 x y) : x ∈ Band ζ ↔ y ∈ Band ζ := by
  have step : ∀ {x y}, (surf ζ).IsoFutArc 1 x y → (x ∈ Band ζ ↔ y ∈ Band ζ) := fun {x y} h => by
    obtain ⟨e, he, c, u, v, huv, hc, rfl, rfl, h3, -⟩ := arc_data ζ h
    exact ⟨fun h => band_stays ζ he hc h3 ⟨le_rfl, huv⟩ h v ⟨huv, le_rfl⟩, fun h => band_stays ζ he hc h3 ⟨huv, le_rfl⟩ h u ⟨le_rfl, huv⟩⟩
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ih.trans (step h)

/-- On the arc, the order of the leaf is that of the coordinate. -/
theorem eta_mono {x y : Tor ζ} (h : (surf ζ).IsoFutLeafRel 1 x y) (hx : x ∈ Arc ζ) : eta ζ x ≤ eta ζ y := by
  have step : ∀ {x y}, (surf ζ).IsoFutArc 1 x y → x ∈ Arc ζ → eta ζ x ≤ eta ζ y := fun {x y} h hx => by
    obtain ⟨e, he, c, u, v, huv, hc, rfl, rfl, h3, h4⟩ := arc_data ζ h
    have h5 := arc_stays ζ he hc (fun t ht => And.intro (h3 t ht).1 (h3 t ht).2.2) ⟨le_rfl, huv⟩ hx
    refine rel_of_local_Icc (R := fun p q => eta ζ p ≤ eta ζ q) le_trans huv fun t ht => ?_
    obtain ⟨N, hN, hl⟩ := local_time ζ he (h3 t ht).1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t ht).preimage_mem_nhdsWithin hN)
    exact ⟨δ, hδ, fun a ha b hb had hbd hab => ((hl _ (hball ⟨had, ha⟩) _ (hball ⟨hbd, hb⟩) (h4 a ha b hb hab)).2
      (by rw [tau_arc ζ (h5 a ha), tau_arc ζ (h5 b hb)])).1⟩
  induction h with
  | single h => exact step h hx
  | tail h' h ih => exact ih.trans (step h ((arc_iff ζ h').1 hx))

theorem arc_rel_iff {a a' : ℝ} (h1 : 0 < a) (h2 : a < ζ) (h1' : 0 < a') (h2' : a' < ζ) :
    (surf ζ).IsoFutLeafRel 1 (pt ζ false (a, 1)) (pt ζ false (a', 1)) ↔ a ≤ a' := by
  refine ⟨fun h => ?_, fun h => arc_rel ζ h1 h h2'⟩
  have := eta_mono ζ h ⟨a, h1, h2, rfl⟩
  rwa [eta_arc ζ h1 h2, eta_arc ζ h1' h2'] at this

/-- **The future half-leaf of a point of the arc ends at the tachyon.** -/
theorem futureEnd_arc {x : Tor ζ} (hx : x ∈ Arc ζ) : FutureEnd (surf ζ) 1 x (tac ζ false) := by
  obtain ⟨a, h1, h2, rfl⟩ := hx
  have hpar : ∀ s, 0 ≤ s → 0 < ζ - (ζ - a) * Real.exp (-s) ∧ ζ - (ζ - a) * Real.exp (-s) < ζ := fun s hs => by
    have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := Real.exp_pos (-s)
    constructor <;> nlinarith
  refine ⟨fun s => pt ζ false (ζ - (ζ - a) * Real.exp (-s), 1), ?_, by simp, fun s hs s' hs' => ?_, ?_, ?_⟩
  · exact ((continuous_pt ζ false).comp (by fun_prop)).continuousOn
  · rw [arc_rel_iff ζ (hpar s hs).1 (hpar s hs).2 (hpar s' hs').1 (hpar s' hs').2]
    constructor
    · intro h
      have : Real.exp (-s') ≤ Real.exp (-s) := by
        by_contra hn; push Not at hn
        nlinarith [mul_lt_mul_of_pos_left hn (sub_pos.2 h2)]
      linarith [Real.exp_le_exp.1 this]
    · intro h
      have : Real.exp (-s') ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this (sub_pos.2 h2).le]
  · ext w; constructor
    · rintro ⟨s, hs, rfl⟩
      refine arc_rel ζ h1 ?_ (hpar s hs).2
      have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ s from hs])
      nlinarith
    · intro hw
      obtain ⟨a', h3, h4, rfl⟩ := (arc_iff ζ hw).1 ⟨a, h1, h2, rfl⟩
      have h5 := (arc_rel_iff ζ h1 h2 h3 h4).1 hw
      have h6 : 0 < (ζ - a) / (ζ - a') := div_pos (by linarith) (by linarith)
      refine ⟨Real.log ((ζ - a) / (ζ - a')), Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith)), ?_⟩
      show pt ζ false (ζ - (ζ - a) * Real.exp (-Real.log ((ζ - a) / (ζ - a'))), 1) = _
      rw [Real.exp_neg, Real.exp_log h6]
      congr 2
      have h7 : ζ - a ≠ 0 := by linarith
      have h8 : ζ - a' ≠ 0 := by linarith
      field_simp; ring
  · have h3 : Tendsto (fun s : ℝ => (ζ - (ζ - a) * Real.exp (-s), (1 : ℝ))) atTop (𝓝 (ζ - (ζ - a) * 0, 1)) :=
      (tendsto_const_nhds.sub ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _)).prodMk_nhds tendsto_const_nhds
    have h4 := ((continuous_pt ζ false).tendsto _).comp h3
    rw [mul_zero, sub_zero, pt_zeta] at h4
    exact h4

/-- **The past half-leaf of a point of the arc comes from the tachyon.** -/
theorem pastEnd_arc {x : Tor ζ} (hx : x ∈ Arc ζ) : PastEnd (surf ζ) 1 x (tac ζ false) := by
  obtain ⟨a, h1, h2, rfl⟩ := hx
  have hpar : ∀ s, 0 ≤ s → 0 < a * Real.exp (-s) ∧ a * Real.exp (-s) < ζ := fun s hs => by
    have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := Real.exp_pos (-s)
    constructor
    · positivity
    · nlinarith
  refine ⟨fun s => pt ζ false (a * Real.exp (-s), 1), ?_, by simp, fun s hs s' hs' => ?_, ?_, ?_⟩
  · exact ((continuous_pt ζ false).comp (by fun_prop)).continuousOn
  · show (surf ζ).IsoFutLeafRel 1 (pt ζ false (a * Real.exp (-s'), 1)) (pt ζ false (a * Real.exp (-s), 1)) ↔ s ≤ s'
    rw [arc_rel_iff ζ (hpar s' hs').1 (hpar s' hs').2 (hpar s hs).1 (hpar s hs).2]
    constructor
    · intro h
      linarith [Real.exp_le_exp.1 (le_of_mul_le_mul_left h h1)]
    · intro h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h1.le
  · ext w; constructor
    · rintro ⟨s, hs, rfl⟩
      refine arc_rel ζ (hpar s hs).1 ?_ h2
      have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ s from hs])
      nlinarith
    · intro hw
      obtain ⟨a', h3, h4, rfl⟩ := (arc_iff ζ hw).2 ⟨a, h1, h2, rfl⟩
      have h5 := (arc_rel_iff ζ h3 h4 h1 h2).1 hw
      refine ⟨Real.log (a / a'), Real.log_nonneg ((one_le_div h3).2 h5), ?_⟩
      show pt ζ false (a * Real.exp (-Real.log (a / a')), 1) = _
      rw [Real.exp_neg, Real.exp_log (div_pos h1 h3)]
      congr 2
      field_simp
  · have h3 : Tendsto (fun s : ℝ => (a * Real.exp (-s), (1 : ℝ))) atTop (𝓝 (a * 0, 1)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _).prodMk_nhds tendsto_const_nhds
    have h4 := ((continuous_pt ζ false).tendsto _).comp h3
    rw [mul_zero] at h4
    exact h4

/-- **The closed leaf**: every point of the arc is joined to itself through the tachyon. -/
theorem closed_leaf {x : Tor ζ} (hx : x ∈ Arc ζ) : ExtRel (surf ζ) 1 x (tac ζ false) ∧ ExtRel (surf ζ) 1 (tac ζ false) x :=
  ⟨.single (.enter (tac_mem_sTwo ζ false) (futureEnd_arc ζ hx)), .single (.leave (tac_mem_sTwo ζ false) (pastEnd_arc ζ hx))⟩

end Leaves

/-! ## 16. A leaf that spirals to the closed leaf -/

section Spiral

open GX.SingularHSStructure GX.LeafExtended GX.LeafEndsRegular

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- The vector of the parameter `r` on the spiralling leaf. -/
def sv (r : ℝ) : 𝕄 := nul r (2 + r) (1 + r)

theorem minkQ_sv (r : ℝ) : 𝖰 (sv r) = 1 := by rw [minkQ_nul]; simp only [sv, al_nul, be_nul, xx_nul]; ring

theorem sv_ne (r : ℝ) : sv r ≠ 0 := fun h => by
  have := minkQ_sv r
  rw [h, Causal.Flat.minkQ_zero] at this; norm_num at this

theorem sv_mem_isoLeaf (r r' : ℝ) : ray (sv r') ∈ isoLeaf 1 (ray (sv r)) := by
  have h : sv r' = sv r + (r' - r) • nul 1 1 1 := by
    apply ext_nul <;> simp [sv]
  rw [h]
  refine mem_isoLeaf_ray (by rw [minkQ_sv]; norm_num) ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ _
  · rw [isFutureCausal_nul]; simp
  · rw [minkQ_nul]; simp
  · intro h; have := congrArg al h; simp [al] at this; simp [nul] at this
  · rw [minkB_nul]; simp [sv]; ring
  · simp [nul]
  · rw [vol3_eq]; simp [sv, nul]

theorem dsLe_sv {r r' : ℝ} (h : r ≤ r') : DSLe (ray (sv r)) (ray (sv r')) := by
  rw [dsLe_ray (minkQ_sv _) (minkQ_sv _), isFutureCausal_nul]
  simp only [sv, al_sub, be_sub, xx_sub, al_nul, be_nul, xx_nul]
  exact ⟨by linarith, by linarith, by nlinarith⟩

theorem lam_sv {r : ℝ} (h : 0 < r) : 1 + r < lam (sv r) ∧ lam (sv r) ^ 2 = 2 * (1 + r) ^ 2 - 1 := by
  have e : xx (sv r) ^ 2 + al (sv r) * be (sv r) = 2 * (1 + r) ^ 2 - 1 := by
    simp only [sv, al_nul, be_nul, xx_nul]; ring
  have h2 : 0 < 2 * (1 + r) ^ 2 - 1 := by nlinarith
  constructor
  · rw [lam, e]; exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [lam, e]; exact Real.sq_sqrt h2.le

theorem sv_mem_tgt {r : ℝ} (h : 0 < r) : ray (sv r) ∈ tgt := by
  have hc := inv_pos.2 (norm_pos_iff.2 (sv_ne r))
  obtain ⟨h1, h2⟩ := lam_sv h
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_ray (sv_ne r), al_smul]; exact mul_pos hc (by simpa [sv] using h)
  · rw [coe_ray (sv_ne r), al_smul, be_smul, xx_smul]
    set c := ‖sv r‖⁻¹
    have : (c * xx (sv r)) ^ 2 + c * al (sv r) * (c * be (sv r)) = c ^ 2 * ((1 + r) ^ 2 + r * (2 + r)) := by
      simp only [sv, al_nul, be_nul, xx_nul]; ring
    rw [this]; positivity
  · rw [coe_ray (sv_ne r), lam_smul hc, xx_smul, ← mul_add]
    refine mul_pos hc ?_
    have : xx (sv r) = 1 + r := by simp [sv]
    rw [this]; linarith

/-- The path of the spiralling leaf in the cover. -/
def sp (r : ℝ) : ℝ × ℝ := (Phi ζ).symm (devInv (ray (sv r)))

theorem Lf_sp {r : ℝ} (h : 0 < r) : Lf ζ (sp ζ r) = ray (sv r) := by
  rw [Lf, sp, Homeomorph.apply_symm_apply]; exact (dev_devInv (sv_mem_tgt h)).1

theorem Phi_sp {r : ℝ} (h : 0 < r) : Phi ζ (sp ζ r) = (Real.log (r / (lam (sv r) + (1 + r))), (1 + r) / lam (sv r)) := by
  have hc := inv_pos.2 (norm_pos_iff.2 (sv_ne r))
  obtain ⟨h1, -⟩ := lam_sv h
  have h2 : 0 < lam (sv r) := by linarith
  have e1 : al (sv r) = r := by simp [sv]
  have e2 : xx (sv r) = 1 + r := by simp [sv]
  rw [sp, Homeomorph.apply_symm_apply, devInv, coe_ray (sv_ne r), lam_smul hc, al_smul, xx_smul, e1, e2, ← mul_add,
    mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']

theorem sp_snd {r : ℝ} (h : 0 < r) : (sp ζ r).2 = (1 + r) / lam (sv r) := by
  have := congrArg Prod.snd (Phi_sp ζ h)
  exact this

theorem sp_bounds {r : ℝ} (h : 0 < r) : 0 < (sp ζ r).2 ∧ (sp ζ r).2 < 1 := by
  obtain ⟨h1, -⟩ := lam_sv h
  rw [sp_snd ζ h]
  have h2 : 0 < lam (sv r) := by linarith
  exact ⟨by positivity, (div_lt_one h2).2 h1⟩

theorem continuousOn_sp : ContinuousOn (sp ζ) (Ioi 0) := by
  have hsv : Continuous sv := by
    have : Continuous fun r : ℝ => (r, 2 + r, 1 + r) := by fun_prop
    exact continuous_nul.comp this
  refine (Phi ζ).symm.continuous.comp_continuousOn (continuousOn_devInv.comp ?_ fun r hr => sv_mem_tgt hr)
  exact fun r _ => (ContinuousAt.comp (g := ray) (continuousAt_ray (sv_ne r)) hsv.continuousAt).continuousWithinAt

/-- The points of the spiralling leaf. -/
def cp (r : ℝ) : Tor ζ := pt ζ false (sp ζ r)

theorem cp_mem {r : ℝ} (h : 0 < r) : cp ζ r ∈ Band ζ := ⟨_, (sp_bounds ζ h).1, (sp_bounds ζ h).2, rfl⟩

theorem cp_rel {r r' : ℝ} (h : 0 < r) (h' : r ≤ r') : (surf ζ).IsoFutLeafRel 1 (cp ζ r) (cp ζ r') := by
  have hp : ∀ t ∈ Icc r r', 0 < t := fun t ht => h.trans_le ht.1
  refine leaf_of_path ζ (y := sp ζ) h' ((continuousOn_sp ζ).mono fun t ht => hp t ht) (fun t ht => ?_) fun t ht t' ht' htt => ?_
  · obtain ⟨h1, h2⟩ := sp_bounds ζ (hp t ht)
    exact ⟨by linarith, h2.le, notMem_sing ζ h1 h2.le fun h3 => absurd h3 h2.ne⟩
  · rw [Lf_sp ζ (hp t ht), Lf_sp ζ (hp t' ht')]
    exact ⟨dsLe_sv htt, sv_mem_isoLeaf _ _⟩

theorem cp_reg {r : ℝ} (h : 0 < r) : cp ζ r ∈ (surf ζ).regDeSitter :=
  (isoLeafRel_regDeSitter (one_pow 2) (cp_rel ζ h le_rfl).isoLeafRel).1

theorem tendsto_sp_snd : Tendsto (fun r => (sp ζ r).2) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Continuous fun r : ℝ => (1 + r) / Real.sqrt (max 1 (2 * (1 + r) ^ 2 - 1)) :=
    (by fun_prop : Continuous fun r : ℝ => 1 + r).div (by fun_prop) fun r =>
      (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))).ne'
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h3 : (1 + (0 : ℝ)) / Real.sqrt (max 1 (2 * (1 + 0) ^ 2 - 1)) = 1 := by norm_num
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [sp_snd ζ hr', max_eq_right (by nlinarith), ← (lam_sv hr').2, Real.sqrt_sq (show 0 ≤ lam (sv r) from Real.sqrt_nonneg _)]

/-- The first coordinate goes to `−∞`. -/
theorem tendsto_sp_fst : Tendsto (fun r => (sp ζ r).1) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun r : ℝ => Real.log r + ζ) (𝓝[>] 0) atBot := tendsto_atBot_add_const_right _ _ Real.tendsto_log_nhdsGT_zero
  refine tendsto_atBot_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  obtain ⟨h2, -⟩ := lam_sv hr'
  have h3 := congrArg Prod.fst (Phi_sp ζ hr')
  rw [Phi_apply] at h3
  have h4 := (abs_le.1 (abs_tw_sub_le ζ (sp ζ r).1 (sp ζ r).2)).1
  have h5 : Real.log (r / (lam (sv r) + (1 + r))) ≤ Real.log r :=
    Real.log_le_log (div_pos hr' (by linarith)) (div_le_self hr'.le (by linarith))
  simp only at h3
  rw [h3] at h4
  linarith

/-- **The leaf accumulates at every point of the seam.** -/
theorem cp_accumulates {x : Tor ζ} (hx : x ∈ Seam ζ) {V : Set (Tor ζ)} (hV : V ∈ 𝓝 x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r < δ ∧ cp ζ r ∈ V := by
  obtain ⟨⟨a, s⟩, ⟨-, hs⟩, rfl⟩ := hx
  obtain rfl : s = 1 := hs
  have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), pt ζ false (a, s) ∈ V :=
    ((continuous_pt ζ false).comp (by fun_prop : Continuous fun s : ℝ => (a, s))).continuousAt.preimage_mem_nhds hV
  have h2 := (tendsto_sp_snd ζ).eventually h1
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set ρ := min (η / 2) (δ / 2) with hρ
  have ρ0 : 0 < ρ := lt_min (half_pos hη) (half_pos hδ)
  -- the first coordinate takes the value `a` modulo `ζ` on `]0, ρ]`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, a - n * ζ < (sp ζ ρ).1 := by
    obtain ⟨n, hn⟩ := exists_int_gt ((a - (sp ζ ρ).1) / ζ)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hζ.out] at hn; linarith
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (sp ζ r).1 < a - n * ζ ∧ r < ρ :=
    ((tendsto_sp_fst ζ).eventually (eventually_lt_atBot _)).and (nhdsWithin_le_nhds (gt_mem_nhds ρ0))
  obtain ⟨r₁, ⟨h4, h5⟩, h6⟩ := (h3.and self_mem_nhdsWithin).exists
  have h6' : 0 < r₁ := h6
  have hc : ContinuousOn (fun r => (sp ζ r).1) (Icc r₁ ρ) :=
    continuous_fst.comp_continuousOn ((continuousOn_sp ζ).mono fun t ht => h6'.trans_le ht.1)
  obtain ⟨r, hr, hr2⟩ := intermediate_value_Icc h5.le hc ⟨h4.le, hn.le⟩
  have hr0 : 0 < r := h6'.trans_le hr.1
  have hrρ : r ≤ ρ := hr.2
  refine ⟨r, hr0, by linarith [min_le_right (η / 2) (δ / 2)], ?_⟩
  have h7 : cp ζ r = pt ζ false (a, (sp ζ r).2) := by
    refine (pt_eq_iff ζ).2 ⟨n, 0, ?_, by simp⟩
    simp only at hr2
    rw [hr2]; ring
  rw [h7]
  refine hball ⟨?_, hr0⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
  linarith [min_le_left (η / 2) (δ / 2)]

theorem half_mem_Arc : pt ζ false (ζ / 2, 1) ∈ Arc ζ := by
  have := hζ.out
  exact ⟨ζ / 2, by linarith, by linarith, rfl⟩

theorem tendsto_tau_cp {c : ℝ} (hc : 0 < c) : ∃ δ > 0, ∀ r, 0 < r → r < δ → tau ζ (cp ζ r) < c := by
  have h1 : Continuous cs := by unfold cs; fun_prop
  have h2 : Tendsto (fun r => cs (sp ζ r).2) (𝓝[>] 0) (𝓝 (cs 1)) := (h1.tendsto 1).comp (tendsto_sp_snd ζ)
  have h3 : cs 1 = 0 := by simp [cs]
  rw [h3] at h2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h2.eventually (gt_mem_nhds hc))
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ, hr⟩
  rw [cp, tau_pt]; simpa [sg] using this

/-- **The past of a point of the spiralling leaf is on the leaf, far enough.** -/
theorem exists_before {r₀ : ℝ} (h0 : 0 < r₀) {q : Tor ζ} (h : (surf ζ).IsoFutLeafRel 1 q (cp ζ r₀)) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ → (surf ζ).IsoFutLeafRel 1 (cp ζ r) q := by
  have hq : q ∈ Band ζ := (band_iff ζ h).2 (cp_mem ζ h0)
  obtain ⟨δ, hδ, h1⟩ := tendsto_tau_cp ζ (tau_band ζ hq)
  refine ⟨min δ r₀, lt_min hδ h0, fun r hr hrδ => ?_⟩
  have hr1 : r < δ := hrδ.trans_le (min_le_left _ _)
  have hr2 : r < r₀ := hrδ.trans_le (min_le_right _ _)
  have hx : (surf ζ).IsoLeafRel 1 (cp ζ r₀) (cp ζ r) := isoLeafRel_symm (one_pow 2) (cp_rel ζ hr hr2.le).isoLeafRel
  have hy : (surf ζ).IsoLeafRel 1 (cp ζ r₀) q := isoLeafRel_symm (one_pow 2) h.isoLeafRel
  rcases isoFutLeafRel_total (one_pow 2) hx hy with h2 | h2
  · exact h2
  · exact absurd (tau_mono ζ h2) (not_le.2 (h1 r hr hr1))

omit hζ in
/-- An extended leaf that ends at a regular point: a leaf, or its last passage. -/
theorem extRel_last {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} (hε : ε ^ 2 = 1) {q p : M} (h : ExtRel A ε q p)
    (hS : ∀ x ∈ sTwo A, x ∉ A.regDeSitter) (hp : p ∈ A.regDeSitter) :
    A.IsoFutLeafRel ε q p ∨ ∃ x ∈ sTwo A, ∃ r, PastEnd A ε r x ∧ A.IsoFutLeafRel ε r p := by
  have key : ∀ {p}, ExtRel A ε q p → p ∈ A.regDeSitter → A.IsoFutLeafRel ε q p ∨ ∃ x ∈ sTwo A, ∃ r, PastEnd A ε r x ∧ A.IsoFutLeafRel ε r p := by
    intro p h
    induction h with
    | single h =>
      intro hp
      cases h with
      | leaf h => exact Or.inl h
      | enter hx h => exact absurd hp (hS _ hx)
      | leave hx h => exact Or.inr ⟨_, hx, _, h, isoFutLeafRel_refl hp⟩
    | tail h' h ih =>
      intro hp
      cases h with
      | leaf h =>
        rcases ih (isoLeafRel_regDeSitter hε h.isoLeafRel).1 with h1 | ⟨x, hx, r, h1, h2⟩
        · exact Or.inl (isoFutLeafRel_trans h1 h)
        · exact Or.inr ⟨x, hx, r, h1, isoFutLeafRel_trans h2 h⟩
      | enter hx h => exact absurd hp (hS _ hx)
      | leave hx h => exact Or.inr ⟨_, hx, _, h, isoFutLeafRel_refl hp⟩
  exact key h hp

/-- **The past of a point of the spiralling leaf, continued through the tachyons, is a leaf of the regular part.** -/
theorem ext_past {r₀ : ℝ} (h0 : 0 < r₀) {q : Tor ζ} (h : ExtRel (surf ζ) 1 q (cp ζ r₀)) : (surf ζ).IsoFutLeafRel 1 q (cp ζ r₀) := by
  have hS : ∀ x ∈ sTwo (surf ζ), x ∉ (surf ζ).regDeSitter := fun x ⟨_, _, _, hx, _⟩ hr =>
    ((surf ζ).mem_regDeSitter_iff.1 hr).1 hx.mem_sing
  rcases extRel_last (one_pow 2) h hS (cp_reg ζ h0) with h1 | ⟨x, -, r, h1, h2⟩
  · exact h1
  · exfalso
    obtain ⟨δ, hδ, h3⟩ := exists_before ζ h0 h2
    have h4 := h1.closure_eq
    have hz := hζ.out
    -- every point of the seam is in the closure of the past of `r`
    have h5 : ∀ u ∈ Arc ζ, u = x := fun u hu => by
      have h6 : u ∈ closure {w | (surf ζ).IsoFutLeafRel 1 w r} := by
        refine mem_closure_iff_nhds.2 fun V hV => ?_
        obtain ⟨t, ht, htδ, htV⟩ := cp_accumulates ζ (by rw [Seam_eq]; exact Or.inr hu) hV hδ
        exact ⟨_, htV, h3 t ht htδ⟩
      rw [h4] at h6
      rcases h6 with h6 | h6
      · exact h6
      · exfalso
        have h7 : r ∈ Arc ζ := (arc_iff ζ h6).1 hu
        have h8 : r ∈ Band ζ := (band_iff ζ h2).2 (cp_mem ζ h0)
        have h9 := tau_band ζ h8
        rw [tau_arc ζ h7] at h9; exact lt_irrefl _ h9
    have a1 : pt ζ false (ζ / 2, 1) ∈ Arc ζ := half_mem_Arc ζ
    have a2 : pt ζ false (ζ / 3, 1) ∈ Arc ζ := ⟨ζ / 3, by linarith, by linarith, rfl⟩
    have a3 := congrArg (eta ζ) ((h5 _ a1).trans (h5 _ a2).symm)
    rw [eta_arc ζ (by linarith) (by linarith), eta_arc ζ (by linarith) (by linarith)] at a3
    linarith

/-- **The leaf spirals to the closed leaf**: its limit set in the past contains the whole seam. -/
theorem seam_subset_limitSet {r₀ : ℝ} (h0 : 0 < r₀) : Seam ζ ⊆ limitSet (fun x y => ExtRel (surf ζ) 1 y x) (cp ζ r₀) := by
  intro u hu V hV q hq
  obtain ⟨δ, hδ, h1⟩ := exists_before ζ h0 (ext_past ζ h0 hq)
  obtain ⟨r, hr, hrδ, hrV⟩ := cp_accumulates ζ hu hV hδ
  exact ⟨_, hrV, .of_leaf (h1 r hr hrδ)⟩

/-- The arc is in the de Sitter region of the spiralling leaf. -/
theorem arc_mem_region {r₀ : ℝ} (h0 : 0 < r₀) {x : Tor ζ} (hx : x ∈ Seam ζ) :
    x ∈ connectedComponentIn (surf ζ).dsPart (cp ζ r₀) := by
  have h1 : IsPreconnected (cp ζ '' Ioi 0) :=
    isPreconnected_Ioi.image _ ((continuous_pt ζ false).comp_continuousOn (continuousOn_sp ζ))
  have h2 : x ∈ closure (cp ζ '' Ioi 0) := mem_closure_iff_nhds.2 fun V hV => by
    obtain ⟨r, hr, -, hrV⟩ := cp_accumulates ζ hx hV one_pos
    exact ⟨_, hrV, mem_image_of_mem _ hr⟩
  have h3 : IsPreconnected (insert x (cp ζ '' Ioi 0)) :=
    h1.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure)
  refine h3.subset_connectedComponentIn (mem_insert_of_mem _ (mem_image_of_mem _ h0)) ?_ (mem_insert _ _)
  refine insert_subset ?_ ?_
  · rw [Seam_eq] at hx
    rcases hx with rfl | hx
    · obtain ⟨L, _, C, h4, h5, -⟩ := tac_mem_sTwo ζ false
      exact Or.inr ⟨L, inferInstance, C, h4, h5⟩
    · exact Or.inl (Arc_subset_reg ζ hx)
  · rintro _ ⟨r, hr, rfl⟩; exact Or.inl (cp_reg ζ hr)

end Spiral

/-! ## 17. The theorems -/

section Main

open GX.SingularHSStructure GX.LeafExtended GX.LeafEndsRegular GX.Thierry GX.HyphypNonPositive

variable (ζ : ℝ) [hζ : Fact (0 < ζ)]

/-- The coordinates of the closed band. -/
theorem mem_CBand_of_mem_closure {u : Tor ζ} (h : u ∈ closure (Band ζ)) : u ∈ CBand ζ := by
  refine closure_minimal ?_ (isClosed_CBand ζ) h
  rintro _ ⟨z, h4, h5, rfl⟩
  obtain ⟨b, z', hz', h7⟩ := exists_rep ζ (pt ζ false z)
  obtain ⟨rfl, e2, -⟩ := pt_eq_height ζ h7 (by linarith [hz'.2.2.1, hz'.2.2.2]) (by linarith [hz'.2.2.1, hz'.2.2.2])
  rw [← h7]
  exact ⟨z', ⟨⟨hz'.1, hz'.2.1.le⟩, by rw [← e2]; exact ⟨h4.le, h5.le⟩⟩, rfl⟩

omit hζ in
theorem continuous_tau : Continuous (tau ζ) := by
  have h1 : Continuous cs := by unfold cs; fun_prop
  have h2 : Continuous (cs_periodic.lift : AddCircle (4 : ℝ) → ℝ) := h1.quotient_lift _
  exact h2.comp continuous_snd

/-- **The limit set in the past of the spiralling leaf is the closed leaf.** -/
theorem limitSet_cp {r₀ : ℝ} (h0 : 0 < r₀) : limitSet (fun x y => ExtRel (surf ζ) 1 y x) (cp ζ r₀) = Seam ζ := by
  refine Subset.antisymm (fun u hu => ?_) (seam_subset_limitSet ζ h0)
  -- the points of the past of `cp r`, for every small `r`
  have key : ∀ r, 0 < r → r ≤ r₀ → ∀ V ∈ 𝓝 u, ∃ w ∈ V, w ∈ Band ζ ∧ tau ζ w ≤ tau ζ (cp ζ r) := fun r hr hrr V hV => by
    obtain ⟨w, hwV, hw⟩ := hu V hV (cp ζ r) (.of_leaf (cp_rel ζ hr hrr))
    have h1 := ext_past ζ hr hw
    exact ⟨w, hwV, (band_iff ζ h1).2 (cp_mem ζ hr), tau_mono ζ h1⟩
  have h1 : u ∈ CBand ζ := mem_CBand_of_mem_closure ζ (mem_closure_iff_nhds.2 fun V hV => by
    obtain ⟨w, h1, h2, -⟩ := key r₀ h0 le_rfl V hV
    exact ⟨w, h1, h2⟩)
  have h2 : tau ζ u ≤ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨δ, hδ, h3⟩ := tendsto_tau_cp ζ (half_pos hn)
    set r := min (δ / 2) r₀
    have hr : 0 < r := lt_min (half_pos hδ) h0
    obtain ⟨w, h4, -, h5⟩ := key r hr (min_le_right _ _) _
      ((continuous_tau ζ).continuousAt.eventually (lt_mem_nhds (half_lt_self hn)))
    have h6 := h3 r hr (by linarith [min_le_left (δ / 2) r₀])
    have h7 : tau ζ u / 2 < tau ζ w := h4
    linarith
  obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ := h1
  have hs1 : 0 ≤ s := hs.1
  have hs2 : s ≤ 1 := hs.2
  rcases hs2.eq_or_lt with h | h
  · exact ⟨(a, s), ⟨ha, h⟩, rfl⟩
  · exfalso
    have h3 := cs_strictAnti (a := s) (b := 1) ⟨hs1, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
    have h4 : cs 1 = 0 := by simp [cs]
    rw [tau_pt] at h2
    simp only [sg, one_mul] at h2
    linarith

/-- **The closed leaf is a circle.** -/
theorem seam_circle : Nonempty (Seam ζ ≃ₜ Circle) := by
  let f : AddCircle ζ → Tor ζ := fun x => (x, ((1 : ℝ) : AddCircle (4 : ℝ)))
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hi : Function.Injective f := fun x y h => congrArg Prod.fst h
  have hr : range f = Seam ζ := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, ha, rfl⟩ := AddCircle.coe_image_Ico_eq ζ 0 ▸ mem_univ y
      rw [zero_add] at ha
      exact ⟨(a, 1), ⟨⟨ha.1, ha.2.le⟩, rfl⟩, by simp [pt, ht, f]⟩
    · rintro ⟨⟨a, s⟩, ⟨-, hs⟩, rfl⟩
      obtain rfl : s = 1 := hs
      exact ⟨(a : AddCircle ζ), by simp [pt, ht, f]⟩
  have he : Topology.IsEmbedding f := (hf.isClosedEmbedding hi).isEmbedding
  exact ⟨((Homeomorph.setCongr hr.symm).trans he.toHomeomorph.symm).trans (AddCircle.homeomorphCircle hζ.out.ne')⟩

/-- **The surface.** The torus `ℝ/ζ × ℝ/4` with the structure `surf ζ` is a closed connected singular HS-surface, causal in the
sense of record (no singular point of degree `≥ 4`, no closed causal curve of the regular part). It has two singular points, both
space-like of degree `2` with non-trivial holonomy; both are positive in the literal reading of l.906–921 and neither is in the
convention of record. -/
theorem surface : IsClosedCausalHSSurface (surf ζ) ∧ (surf ζ).sing.ncard = 2 ∧
    (∀ x ∈ (surf ζ).sing, x ∈ sTwo (surf ζ) ∧ CycleReturn.HasHolonomyAt (surf ζ) x) ∧
    (surf ζ).IsPositive ∧ ∀ x ∈ (surf ζ).sing, ¬ (surf ζ).IsPositiveGlueAt x := by
  refine ⟨isClosedCausal_surf ζ, ncard_sing ζ, ?_, isPositive_surf ζ, ?_⟩
  · rintro x ⟨b, rfl⟩; exact ⟨tac_mem_sTwo ζ b, hasHolonomyAt_tac ζ b⟩
  · rintro x ⟨b, rfl⟩; exact tac_no_isPositiveGlueAt ζ b

/-- A set that contains the seam is not one point. -/
theorem seam_ne_singleton (z : Tor ζ) {S : Set (Tor ζ)} (hS : Seam ζ ⊆ S) : S ≠ {z} := by
  have hz := hζ.out
  intro h
  have a1 : pt ζ false (ζ / 2, 1) ∈ Arc ζ := half_mem_Arc ζ
  have a2 : pt ζ false (ζ / 3, 1) ∈ Arc ζ := ⟨ζ / 3, by linarith, by linarith, rfl⟩
  have b1 : pt ζ false (ζ / 2, 1) = z := by
    have := hS (by rw [Seam_eq]; exact Or.inr a1); rwa [h] at this
  have b2 : pt ζ false (ζ / 3, 1) = z := by
    have := hS (by rw [Seam_eq]; exact Or.inr a2); rwa [h] at this
  have a3 := congrArg (eta ζ) (b1.trans b2.symm)
  rw [eta_arc ζ (by linarith) (by linarith), eta_arc ζ (by linarith) (by linarith)] at a3
  linarith

/-- **The conclusion of `bbscor:Lclosed` fails on the surface.** There are a de Sitter region `T`, a circle `K ⊆ T` which is a closed
leaf of `𝓕₁` continued through one tachyon `t ∈ K` (every other point `y` of `K` is regular, with `y ⇝ t ⇝ y`), and a regular point
`p ∈ T ∖ K`, on no BTZ-like point, whose leaf has for `α`-limit set exactly `K`: neither of the printed cases. -/
theorem lclosed_fails : ∃ T ∈ (surf ζ).dsRegions, ∃ K ⊆ T, Nonempty (K ≃ₜ Circle) ∧
    (∃ t ∈ K, t ∈ sTwo (surf ζ) ∧ CycleReturn.HasHolonomyAt (surf ζ) t ∧
      ∀ y ∈ K, y ≠ t → y ∈ (surf ζ).regDeSitter ∧ ExtRel (surf ζ) 1 y t ∧ ExtRel (surf ζ) 1 t y) ∧
    HasClosedExtLeafIn (surf ζ) 1 T ∧
    ∃ p ∈ T, p ∈ (surf ζ).regDeSitter ∧ p ∉ K ∧ ¬ (surf ζ).IsBTZLikeAt p ∧
      limitSet (fun x y => ExtRel (surf ζ) 1 y x) p = K ∧
      ¬ LimitPrinted (surf ζ) T false (limitSet (fun x y => ExtRel (surf ζ) 1 y x) p) := by
  have hp := cp_reg ζ one_pos
  have hsub : Seam ζ ⊆ connectedComponentIn (surf ζ).dsPart (cp ζ 1) := fun x hx => arc_mem_region ζ one_pos hx
  have harc := half_mem_Arc ζ
  have hns : ∀ x, x ∈ (surf ζ).regDeSitter → x ∉ (surf ζ).sing := fun x hx => ((surf ζ).mem_regDeSitter_iff.1 hx).1
  refine ⟨_, ⟨cp ζ 1, Or.inl hp, rfl⟩, Seam ζ, hsub, seam_circle ζ, ⟨tac ζ false, ?_, tac_mem_sTwo ζ false, hasHolonomyAt_tac ζ false,
    fun y hy hne => ?_⟩, ⟨_, hsub (by rw [Seam_eq]; exact Or.inr harc), Arc_subset_reg ζ harc, _, tac_mem_sTwo ζ false, closed_leaf ζ harc⟩,
    cp ζ 1, mem_connectedComponentIn (Or.inl hp), hp, fun h => ?_, ?_, limitSet_cp ζ one_pos, ?_⟩
  · rw [Seam_eq]; exact Or.inl rfl
  · rw [Seam_eq] at hy
    have hy' := hy.resolve_left hne
    exact ⟨Arc_subset_reg ζ hy', closed_leaf ζ hy'⟩
  · rw [Seam_eq] at h
    rcases h with h | h
    · exact hns _ hp ⟨false, h⟩
    · have := tau_band ζ (cp_mem ζ one_pos)
      rw [tau_arc ζ h] at this; exact lt_irrefl _ this
  · rintro ⟨L, _, C, h, -⟩; exact hns _ hp h.mem_sing
  · rw [limitSet_cp ζ one_pos]
    rintro (⟨z, -, h, -⟩ | ⟨-, z, -, h, -⟩)
    · exact seam_ne_singleton ζ z Subset.rfl h
    · exact seam_ne_singleton ζ z Subset.rfl h

/-- **`bbslem:CTC`, with the curves of the regular part in `Σ` but not in `e(Σ)`, fails on the surface**: for every lifted structure `B`
over it (there is one), `e(Σ)` contains a closed causal curve, `Σ` has one in the sense of record for the lemma (`HasExtCCC κ`, `κ ≤ 0`), and the regular part of `Σ`
contains none. -/
theorem ctc_fails : (∃ B : LiftedSingularHSStructure (Tor ζ), B.toSingular = surf ζ ∧ IsLiftedSingularHSSurface (Tor ζ) B) ∧
    ¬ (surf ζ).HasCCC ∧
    ∀ B : LiftedSingularHSStructure (Tor ζ), B.toSingular = surf ζ → IsLiftedSingularHSSurface (Tor ζ) B →
      (∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ∧ (∀ κ ≤ (0 : ℝ), B.HasExtCCC κ) ∧
      ¬ ((∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ↔ (surf ζ).HasCCC) := by
  have hA := isSingularHSSurface_surf ζ
  have h0 := no_ccc ζ
  obtain ⟨T, hT, -, -, -, -, hl, -⟩ := lclosed_fails ζ
  refine ⟨hA.exists_lifted, h0, fun B hB hB' => ?_⟩
  have h1 : ∀ κ ≤ (0 : ℝ), B.HasExtCCC κ := fun κ hκ =>
    ExtLeafCCC.hasExtCCC_of_hasClosedExtLeafIn hB' hκ (one_pow 2) (hB ▸ hl)
  have h2 : ∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ := by
    obtain ⟨σ, hσ⟩ := h1 (-1) (by norm_num)
    exact ((hA.bbslem_CTC.2 B hB hB').1).2 ⟨σ, hσ, fun s hs => hB ▸ hσ.mem_dsPart hB' s hs⟩
  exact ⟨h2, h1, fun h => h0 (h.1 h2)⟩

/-- **`bbscor:Lclosed`, with « CCC » the closed causal curves of the regular part, is false, with the literal sign too**: not every
closed connected causal singular HS-surface that is positive in the literal reading satisfies its conclusion. -/
theorem lclosed_regular_reading_false :
    ¬ ∀ (M : Type) [TopologicalSpace M] (A : SingularHSStructure M), IsClosedCausalHSSurface A → A.IsPositive →
      ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
        LimitPrinted A T true (limitSet (ExtRel A ε) p) ∧ LimitPrinted A T false (limitSet (fun x y => ExtRel A ε y x) p) := by
  intro h
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨h1, -, -, h2, -⟩ := surface 1
  obtain ⟨T, hT, -, -, -, -, -, p, hp, -, -, h3, -, h4⟩ := lclosed_fails 1
  exact h4 (h (Tor 1) (surf 1) h1 h2 T hT 1 (one_pow 2) p hp h3).2

/-- **`bbslem:CTC`, with « CCC » in `Σ` the closed causal curves of the regular part and in `e(Σ)` those of record, is false**, for closed
connected surfaces that are causal of record and positive in the literal reading. -/
theorem ctc_mixed_reading_false :
    ¬ ∀ (M : Type) [TopologicalSpace M] (B : LiftedSingularHSStructure M), IsLiftedSingularHSSurface M B →
      IsClosedCausalHSSurface B.toSingular → B.toSingular.IsPositive →
        ((∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ↔ B.toSingular.HasCCC) := by
  intro h
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨h1, -, -, h2, -⟩ := surface 1
  obtain ⟨⟨B, hB, hB'⟩, -, h3⟩ := ctc_fails 1
  have h4 := h (Tor 1) B hB' (hB ▸ h1) (hB ▸ h2)
  rw [hB] at h4
  exact (h3 B hB hB').2.2 h4

end Main

end LclosedCycle

end GX
