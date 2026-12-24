import GX.Lorentz.SlicePushOff
import GX.Lorentz.LocalCylinder

/-!
# BBS § 7.2, research: the cylindrical neighbourhoods of a point of a slice form a fundamental family, for given slices S± without compactness, and for the push-offs of a compact Cauchy surface

Target `T-bbs-s7-cylindrical-caps` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N68 § 4, « The caps », refined by the audit of T-bbs-s7-slice-pushoff;
DEC-292). No ledger label is marked: this is the first bullet of
`bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex` l.3035–3036) for a compact slice.
**0 `sorry`**, standard axioms only.

> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family of
> neighborhoods. (`colI_v1.tex` l.3035–3036)

## Main declarations

* **`GX.CylindricalCaps.nhds_hasBasis_isCylindrical`**: `S₀` a compact Cauchy surface of record
  homeomorphic to `T`, `p ∈ S₀`, regular or on a particle: `(𝓝 p).HasBasis (A.IsCylindrical C T p) id`.
* **`GX.CylindricalCaps.exists_isCylindrical_pushOff`**, the same with its data: the static chart, the
  tube `U = {d(y, a) < r, |t − f(y)| < ε}`, the slices `S±` in any given open `O ⊇ S₀`, and
  `I^±(p) ∩ S± = ∂U ∩ I^±(p)` equal to the caps of the static chart (`chartCap`, `chartCapPast`).
* **For given surfaces**, any κ, no compactness, no Cauchy surface: `isCylindrical_chartTube` (one
  tube) and `nhds_hasBasis_isCylindrical_of_slicePairs`. The surfaces are given by `IsSlicePair`: their
  sides (`GX.SlicePushOff.IsSided`) and their graphs `f ± ε` near `p` in one chart.
* `nhds_hasBasis_isCylindrical_of_pushOffs`: for a particle structure at κ = −1, what push-offs must
  give for the conclusion, compact or not; `exists_pushBox_isPolarAt`: the push box to start from.
* `mem_chart_of_le`: what is causally after `p` and on or below `S₊` is in the chart, over the open ball
  of radius `r`, and related to `p` in the chart. `future_cap`: the future cap. The past one is
  `future_cap` for `C.dual` in the chart with its time reversed (`chartIso_flipChart`).
* `IsPolarAt a`: polar coordinates about `a`; true at the apex of `SphHemiCone α` (`isPolarAt_apex`), at
  every point of `AdSHemi 2` (`isPolarAt_adsHemi`), at the apex of `HypPlaneCone α`.
  `nonempty_baseCap_homeomorph`: the star-shaped cap `{d(y, a) < f(y) − f(a) + ε}` is a disc.
* **Instances**: `nhds_hasBasis_isCylindrical_instance` (compact: the hyperbolic cone sphere with three
  cone points of angle `π/2`, a point on a particle and a regular one);
  `nhds_hasBasis_isCylindrical_of_slicePairs_instance` (not compact: `ℝ × HypPlaneCone θ`).

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓ `T2Space M`, `A.IsParticleStructure`; ⚠ weakened for given surfaces: any `SingularKStructure κ M` |
| `C` its Causality of record | ✓ a clause of `IsCauchySurfaceFor`; ⚠ weakened for given surfaces: `C` causally arc-connected and static in the chart |
| `S₀` a compact Cauchy surface of record | ✓ `IsCauchySurfaceFor`, `IsCompact`; ⚠ weakened for given surfaces: `S ∋ p` with two sides, a strict graph near `p` |
| `S₀` homeomorphic to `T` | ✓ `Nonempty (S₀ ≃ₜ T)`; for given surfaces `S± ≃ₜ T` |
| `p ∈ S₀`, regular or on a particle | ✓ both, one statement |
| `S±` the push-offs of `S₀` | ✓ of `GX.SlicePushOff.exists_isPushOff`, from a box in the chart of polar coordinates |
| the caps are those of the static chart | ✓ equalities of sets, the futures and pasts being those of the whole of `M` |
| strong causality | not used |
| the slab between `S₋` and `S₊` | not used, so not a hypothesis: the sides are enough |

## SCOPE (disclosed)

* **(a) `S₀` compact** in the two theorems on Cauchy surfaces: the printed remark has no compactness. For
  countably many components, compact or not, see `GX/Lorentz/CylindricalBasis.lean`
  (`nhds_hasBasis_isCylindrical_of_countable_components`), by the theorems for given surfaces.
* **(b) The second bullet** of the remark (l.3037–3038, the retract) is not here. `IsSlicePair`, and so
  `exists_isCylindrical_pushOff`, keeps neither the slab nor `S₋ ⊆ I⁻(S₀)`, `S₀ ⊆ I⁻(S₊)`: with them, for
  the same `S±`, see `exists_isCylindrical_slab` in `GX/Lorentz/CylindricalBasis.lean`; for the retraction,
  `GX/Lorentz/CylindricalRetract.lean`.
* **(c) `S₋` and `S₊`** are space-like surfaces of record, as `IsCylindrical` asks; that they are Cauchy
  surfaces is not claimed.
* **(d) Polar coordinates** are a hypothesis for given surfaces. A static chart whose base is known only
  as a geodesic space, as in `GX.SlicePushOff.exists_slicePushOff`, does not give them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.CylindricalCaps

/-! ## 1. Polar coordinates about a point, and the star-shaped cap -/

section Polar

variable {X : Type*} [MetricSpace X]

/-- **Polar coordinates about `a`**: a homeomorphism `H : X ≃ₜ ℂ` with `H a = 0`, such that the
distance is additive along each ray `s ↦ H⁻¹(s v)`, `s ≥ 0`, from `a`. -/
def IsPolarAt (a : X) : Prop :=
  ∃ H : X ≃ₜ ℂ, H a = 0 ∧ ∀ (v : ℂ) (s s' : ℝ), 0 ≤ s → s ≤ s' →
    dist a (H.symm (s' • v)) =
      dist a (H.symm (s • v)) + dist (H.symm (s • v)) (H.symm (s' • v))

/-- **`f` is strictly 1-Lipschitz on `ball a ρ`** (the last clause of `GX.SlicePush.IsGraphAt`). -/
def IsStrictOn (f : X → ℝ) (a : X) (ρ : ℝ) : Prop :=
  ∀ y ∈ ball a ρ, ∀ y' ∈ ball a ρ, y ≠ y' → |f y - f y'| < dist y y'

theorem IsStrictOn.neg {f : X → ℝ} {a : X} {ρ : ℝ} (h : IsStrictOn f a ρ) :
    IsStrictOn (fun y => -f y) a ρ := fun y hy y' hy' hne => by
  have := h y hy y' hy' hne
  rwa [show -f y - -f y' = -(f y - f y') by ring, abs_neg]

theorem IsStrictOn.continuousOn {f : X → ℝ} {a : X} {ρ : ℝ} (h : IsStrictOn f a ρ) :
    ContinuousOn f (ball a ρ) := by
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.mk_one fun y hy y' hy' => ?_)
  by_cases e : y = y'
  · subst e; simp
  · rw [Real.dist_eq]; exact (h y hy y' hy' e).le

/-- **The size `(r, ε)` of a tube** about the graph of `f` over `ball a r`: room in `ball a ρ`, a
compact base, and `ε` less than what a causal curve needs to go from the centre to the wall. -/
structure IsTubeSize (f : X → ℝ) (a : X) (ρ r ε : ℝ) : Prop where
  pos : 0 < r
  pos' : 0 < ε
  room : r + 2 * ε < ρ
  compact : ∃ R > r, IsCompact (closedBall a R)
  wall : ∀ y, dist y a = r → ε < dist y a - |f y - f a|

theorem IsTubeSize.isCompact {f : X → ℝ} {a : X} {ρ r ε : ℝ} (h : IsTubeSize f a ρ r ε) :
    IsCompact (closedBall a r) := by
  obtain ⟨R, hR, hK⟩ := h.compact
  exact hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hR.le)

theorem IsTubeSize.neg {f : X → ℝ} {a : X} {ρ r ε : ℝ} (h : IsTubeSize f a ρ r ε) :
    IsTubeSize (fun y => -f y) a ρ r ε :=
  ⟨h.pos, h.pos', h.room, h.compact, fun y hy => by
    rw [show -f y - -f a = -(f y - f a) by ring, abs_neg]; exact h.wall y hy⟩

/-- **The base of the future cap**: what the future cone of `(f a, a)` cuts on the graph of `f + ε`. -/
def baseCap (f : X → ℝ) (a : X) (r ε : ℝ) : Set X :=
  {y | dist y a < r ∧ dist y a < f y - f a + ε}

/-- **The star-shaped cap is a disc**: along each ray from `a` the function
`φ(y) = d(a, y) − (f y − f a)` increases strictly from `0` to more than `ε`, and
`y ↦ φ(y) H(y)/|H(y)|` is a homeomorphism of the cap onto the Euclidean disc of radius `ε`. -/
theorem nonempty_baseCap_homeomorph {f : X → ℝ} {a : X} {ρ r ε : ℝ} (ha : IsPolarAt a)
    (hf : IsStrictOn f a ρ) (hs : IsTubeSize f a ρ r ε) : Nonempty (baseCap f a r ε ≃ₜ ℂ) := by
  obtain ⟨H, H0, hadd⟩ := ha
  have hK := hs.isCompact
  obtain ⟨hr, hε, hroom, -, hwall⟩ := hs
  have hrρ : r < ρ := by linarith
  have haρ : a ∈ ball a ρ := mem_ball_self (hr.trans hrρ)
  have hsub : closedBall a r ⊆ ball a ρ := closedBall_subset_ball hrρ
  have hH0 : H.symm 0 = a := by rw [← H0, H.symm_apply_apply]
  have hHne : ∀ y, y ≠ a → H y ≠ 0 := fun y hy h => hy (H.injective (h.trans H0.symm))
  set φ : X → ℝ := fun y => dist a y - (f y - f a) with hφ
  have hφa : φ a = 0 := by simp [hφ]
  have hφpos : ∀ y ∈ ball a ρ, y ≠ a → 0 < φ y := fun y hy hne => by
    have h := hf y hy a haρ hne
    rw [dist_comm] at h
    simp only [hφ]; linarith [le_abs_self (f y - f a)]
  have hφ0 : ∀ y ∈ ball a ρ, 0 ≤ φ y := fun y hy => by
    by_cases h : y = a
    · rw [h, hφa]
    · exact (hφpos y hy h).le
  have hφc : ContinuousOn φ (ball a ρ) := by
    have := hf.continuousOn
    exact (continuous_const.dist continuous_id).continuousOn.sub (this.sub continuousOn_const)
  -- strict growth along a ray
  have hmono : ∀ v : ℂ, v ≠ 0 → ∀ s s' : ℝ, 0 ≤ s → s < s' → H.symm (s • v) ∈ ball a ρ →
      H.symm (s' • v) ∈ ball a ρ → φ (H.symm (s • v)) < φ (H.symm (s' • v)) := by
    intro v hv s s' h0 h1 m m'
    have hne : H.symm (s • v) ≠ H.symm (s' • v) := fun h =>
      h1.ne (smul_left_injective ℝ hv (H.symm.injective h))
    have h2 := hf _ m _ m' hne
    have h3 := hadd v s s' h0 h1.le
    simp only [hφ]
    linarith [neg_abs_le (f (H.symm (s • v)) - f (H.symm (s' • v)))]
  set Ψ : X → ℂ := fun y => (φ y / ‖H y‖) • H y with hΨ
  have hΨa : Ψ a = 0 := by simp [hΨ, H0]
  have hΨn : ∀ y ∈ ball a ρ, ‖Ψ y‖ = φ y := fun y hy => by
    by_cases h : y = a
    · rw [h, hΨa, hφa, norm_zero]
    · have hn : 0 < ‖H y‖ := norm_pos_iff.2 (hHne y h)
      rw [hΨ]
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ0 y hy) hn.le),
        div_mul_cancel₀ _ hn.ne']
  have hΨc : ContinuousOn Ψ (closedBall a r) := by
    intro y hy
    have hyρ := isOpen_ball.mem_nhds (hsub hy)
    have hφy : ContinuousAt φ y := hφc.continuousAt hyρ
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : y = a
    · subst h
      rw [ContinuousAt, hΨa, tendsto_zero_iff_norm_tendsto_zero]
      rw [ContinuousAt, hφa] at hφy
      refine hφy.congr' ?_
      filter_upwards [hyρ] with z hz
      exact (hΨn z hz).symm
    · exact (hφy.div H.continuous.norm.continuousAt (norm_ne_zero_iff.2 (hHne y h))).smul
        H.continuous.continuousAt
  have hinj : InjOn Ψ (closedBall a r) := by
    intro y hy y' hy' he
    have m := hsub hy
    have m' := hsub hy'
    have hee : φ y = φ y' := by rw [← hΨn y m, ← hΨn y' m', he]
    by_cases h : y = a
    · subst h
      by_contra hne
      have := hφpos y' m' (Ne.symm hne)
      rw [← hee, hφa] at this
      exact lt_irrefl _ this
    have hp := hφpos y m h
    have h' : y' ≠ a := by
      rintro rfl
      rw [hee, hφa] at hp
      exact lt_irrefl _ hp
    have hn : 0 < ‖H y‖ := norm_pos_iff.2 (hHne y h)
    have hn' : 0 < ‖H y'‖ := norm_pos_iff.2 (hHne y' h')
    set c := ‖H y'‖ / ‖H y‖ with hc
    have hc0 : 0 < c := div_pos hn' hn
    have hHy : H y' = c • H y := by
      have he' : (φ y / ‖H y‖) • H y = (φ y' / ‖H y'‖) • H y' := he
      rw [← hee] at he'
      have h1 : H y' = (‖H y'‖ / φ y) • ((φ y / ‖H y'‖) • H y') := by
        rw [smul_smul, div_mul_div_comm, mul_comm, div_self (mul_pos hp hn').ne', one_smul]
      rw [h1, ← he', smul_smul, hc]
      congr 1
      field_simp
    have e1 : y = H.symm ((1 : ℝ) • H y) := by rw [one_smul, H.symm_apply_apply]
    have e2 : y' = H.symm (c • H y) := by rw [← hHy, H.symm_apply_apply]
    rcases lt_trichotomy c 1 with hlt | heq | hlt
    · have := hmono (H y) (hHne y h) c 1 hc0.le hlt (e2 ▸ m') (e1 ▸ m)
      rw [← e1, ← e2, hee] at this
      exact absurd this (lt_irrefl _)
    · rw [e2, heq]; exact e1
    · have := hmono (H y) (hHne y h) 1 c zero_le_one hlt (e1 ▸ m) (e2 ▸ m')
      rw [← e1, ← e2, hee] at this
      exact absurd this (lt_irrefl _)
  have hcapsub : baseCap f a r ε ⊆ closedBall a r := fun y hy => hy.1.le
  have hcap : ∀ y, y ∈ baseCap f a r ε ↔ dist y a < r ∧ φ y < ε := fun y => by
    simp only [baseCap, mem_setOf_eq, hφ, dist_comm a y]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have himg : Ψ '' baseCap f a r ε = ball 0 ε := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff, hΨn y (hsub (hcapsub hy))]
      exact ((hcap y).1 hy).2
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      by_cases hz0 : z = 0
      · refine ⟨a, (hcap a).2 ⟨by rwa [dist_self], by rwa [hφa]⟩, by rw [hΨa, hz0]⟩
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      set g : ℝ → X := fun s => H.symm (s • z) with hg
      have hgc : Continuous g := H.symm.continuous.comp (by fun_prop)
      have hg0 : g 0 = a := by simp only [hg, zero_smul, hH0]
      have hgm : ∀ s s', 0 ≤ s → s ≤ s' → dist a (g s) ≤ dist a (g s') := fun s s' h0 h1 => by
        have := hadd z s s' h0 h1
        simp only [hg]; rw [this]; linarith [dist_nonneg (x := H.symm (s • z)) (y := H.symm (s' • z))]
      -- the ray leaves the compact ball
      obtain ⟨B, hB⟩ := (hK.image H.continuous).isBounded.exists_norm_le
      obtain ⟨s₀, hs₀, hs₀r⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ r ≤ dist a (g s₀) := by
        refine ⟨(|B| + 1) / ‖z‖, by positivity, ?_⟩
        by_contra hlt
        have hin : g ((|B| + 1) / ‖z‖) ∈ closedBall a r := by
          rw [mem_closedBall, dist_comm]; exact (not_le.1 hlt).le
        have := hB _ ⟨_, hin, rfl⟩
        simp only [hg, H.apply_symm_apply, norm_smul, Real.norm_eq_abs] at this
        rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne'] at this
        linarith [le_abs_self B]
      obtain ⟨s₁, hs₁, hs₁r⟩ := intermediate_value_Icc hs₀
        (continuous_const.dist hgc : Continuous fun s => dist a (g s)).continuousOn
        (show r ∈ Icc (dist a (g 0)) (dist a (g s₀)) from ⟨by rw [hg0, dist_self]; exact hr.le, hs₀r⟩)
      have hin : ∀ s ∈ Icc 0 s₁, g s ∈ closedBall a r := fun s hs => by
        rw [mem_closedBall, dist_comm, ← hs₁r]; exact hgm s s₁ hs.1 hs.2
      have hφ1 : ε < φ (g s₁) := by
        have h1 := hwall (g s₁) (by rw [dist_comm]; exact hs₁r)
        rw [dist_comm] at h1
        simp only [hφ]; linarith [le_abs_self (f (g s₁) - f a)]
      obtain ⟨s₂, hs₂, hs₂z⟩ := intermediate_value_Icc hs₁.1
        (hφc.comp hgc.continuousOn fun s hs => hsub (hin s hs))
        (show ‖z‖ ∈ Icc (φ (g 0)) (φ (g s₁)) from ⟨by rw [hg0, hφa]; exact hzn.le, (hz.trans hφ1).le⟩)
      have hs₂z' : φ (g s₂) = ‖z‖ := hs₂z
      have hs₂0 : 0 < s₂ := hs₂.1.lt_of_ne fun h => by
        rw [← h, hg0, hφa] at hs₂z'; exact hzn.ne hs₂z'
      refine ⟨g s₂, (hcap _).2 ⟨?_, by rw [hs₂z']; exact hz⟩, ?_⟩
      · refine lt_of_le_of_ne (hin s₂ hs₂) fun h => ?_
        have h1 := hwall _ h
        have h2 : φ (g s₂) = dist (g s₂) a - (f (g s₂) - f a) := by simp only [hφ, dist_comm a]
        linarith [le_abs_self (f (g s₂) - f a)]
      · show (φ (g s₂) / ‖H (g s₂)‖) • H (g s₂) = z
        have h1 : H (g s₂) = s₂ • z := H.apply_symm_apply _
        rw [hs₂z', h1, norm_smul, Real.norm_eq_abs, abs_of_pos hs₂0, smul_smul]
        rw [show ‖z‖ / (s₂ * ‖z‖) * s₂ = 1 by field_simp, one_smul]
  haveI : CompactSpace (closedBall a r) := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding fun y : closedBall a r => Ψ y :=
    (continuousOn_iff_continuous_restrict.1 hΨc).isClosedEmbedding fun y y' h =>
      Subtype.ext (hinj y.2 y'.2 h)
  have hemb' : IsEmbedding fun y : baseCap f a r ε => Ψ y :=
    hemb.isEmbedding.comp (IsEmbedding.inclusion hcapsub)
  have hrange : range (fun y : baseCap f a r ε => Ψ y) = ball 0 ε := by
    rw [← himg, image_eq_range]
  exact ⟨(hemb'.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
    (HypPlaneCone.ballZeroHomeoComplex hε)⟩

/-- A space with polar coordinates about a point is locally compact. -/
theorem IsPolarAt.locallyCompactSpace {a : X} (ha : IsPolarAt a) : LocallyCompactSpace X := by
  obtain ⟨H, -⟩ := ha
  exact H.isClosedEmbedding.locallyCompactSpace

/-- **A ball inside a larger compact one is a disc**, in polar coordinates: the case `f = 0` of the
cap. -/
theorem nonempty_ball_homeomorph_of_polar {a : X} (ha : IsPolarAt a) {r : ℝ}
    (hr : 0 < r) (hK : ∃ R > r, IsCompact (closedBall a R)) : Nonempty (ball a r ≃ₜ ℂ) := by
  obtain ⟨R, hR, hK⟩ := hK
  have hf : IsStrictOn (fun _ : X => (0 : ℝ)) a (4 * R) := fun y _ y' _ hne => by
    simpa using hne
  have hs : IsTubeSize (fun _ : X => (0 : ℝ)) a (4 * R) ((r + R) / 2) r :=
    ⟨by linarith, hr, by linarith, ⟨R, by linarith, hK⟩, fun y hy => by
      rw [hy, sub_self, abs_zero]; linarith⟩
  have he : baseCap (fun _ : X => (0 : ℝ)) a ((r + R) / 2) r = ball a r := by
    ext y
    simp only [baseCap, mem_setOf_eq, sub_self, zero_add, mem_ball]
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  exact he ▸ nonempty_baseCap_homeomorph ha hf hs

/-- **The size exists**: `r` as small as wanted, then every small `ε`. -/
theorem exists_isTubeSize [LocallyCompactSpace X] {f : X → ℝ} {a : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IsStrictOn f a ρ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧ ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → IsTubeSize f a ρ r ε := by
  obtain ⟨r₁, hr₁, hK₁⟩ := exists_isCompact_closedBall a
  set r := min (min r₀ (r₁ / 2)) (ρ / 2) with hr
  have hr0 : 0 < r := lt_min (lt_min hr₀ (by linarith)) (by linarith)
  have hrρ : r ≤ ρ / 2 := min_le_right _ _
  have hrr₁ : r < r₁ := by
    have h : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hK : IsCompact (closedBall a r) := hK₁.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall hrr₁.le)
  have hKs : IsCompact (sphere a r) := hK.of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  have haρ : a ∈ ball a ρ := mem_ball_self hρ
  have hsρ : sphere a r ⊆ ball a ρ := fun y hy => by
    rw [mem_ball, mem_sphere.1 hy]; linarith
  have hc : ContinuousOn (fun y => dist y a - |f y - f a|) (sphere a r) :=
    (continuous_id.dist continuous_const).continuousOn.sub
      ((hf.continuousOn.mono hsρ).sub continuousOn_const).abs
  have hpos : ∀ y ∈ sphere a r, 0 < dist y a - |f y - f a| := fun y hy => by
    have hne : y ≠ a := fun h => by rw [mem_sphere, h, dist_self] at hy; exact hr0.ne hy
    linarith [hf y (hsρ hy) a haρ hne]
  obtain ⟨m, hm, hmy⟩ : ∃ m > 0, ∀ y ∈ sphere a r, m ≤ dist y a - |f y - f a| := by
    rcases (sphere a r).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => by rw [h] at hy; exact hy.elim⟩
    · obtain ⟨y, hy, hmin⟩ := hKs.exists_isMinOn h hc
      exact ⟨_, hpos y hy, fun z hz => hmin hz⟩
  refine ⟨r, hr0, (min_le_left _ _).trans (min_le_left _ _), min (m / 2) (ρ / 8),
    lt_min (by linarith) (by linarith), fun ε hε hεle => ⟨hr0, hε, ?_, ⟨r₁, hrr₁, hK₁⟩, fun y hy => ?_⟩⟩
  · linarith [hεle.trans (min_le_right _ _)]
  · linarith [hmy y hy, hεle.trans (min_le_left _ _)]

end Polar

/-! ## 2. The two bases have polar coordinates -/

/-- **The spherical cone has polar coordinates about its apex.** -/
theorem isPolarAt_apex {α : ℝ} [Fact (0 < α)] : IsPolarAt (SphHemiCone.apex : SphHemiCone α) := by
  refine ⟨SphHemiCone.polarHomeo, SphHemiCone.polarHomeo_apex, fun v s s' h0 h1 => ?_⟩
  have hsymm0 : (SphHemiCone.polarHomeo (α := α)).symm 0 = SphHemiCone.apex := by
    rw [← SphHemiCone.polarHomeo_apex (α := α), Homeomorph.symm_apply_apply]
  rcases h0.eq_or_lt with rfl | h0
  · rw [zero_smul, hsymm0, dist_self, zero_add]
  by_cases hv : v = 0
  · subst hv
    rw [smul_zero, smul_zero, hsymm0, dist_self, add_zero]
  obtain ⟨p, hp⟩ := SphHemiCone.mk_surjective ((SphHemiCone.polarHomeo (α := α)).symm v)
  have hpv : SphHemiCone.polarMap (SphHemiCone.mk p) = v := by
    rw [hp, ← SphHemiCone.polarHomeo_apply, Homeomorph.apply_symm_apply]
  have hσ : 0 < p.σ := p.σ_nonneg.lt_of_ne fun h => hv (by
    rw [← hpv, SphHemiCone.mk_eq_apex h.symm, SphHemiCone.polarMap_apex])
  have htan : 0 < Real.tan p.σ := Real.tan_pos_of_pos_of_lt_pi_div_two hσ p.σ_lt
  rw [SphHemiCone.polarMap_mk hσ] at hpv
  have hray : ∀ u : ℝ, 0 < u → ∃ q : SphHemiConePoint α, q.σ = Real.arctan (u * Real.tan p.σ) ∧
      q.θ = p.θ ∧ (SphHemiCone.polarHomeo (α := α)).symm (u • v) = SphHemiCone.mk q := by
    intro u hu
    have hpos : 0 < Real.arctan (u * Real.tan p.σ) := Real.arctan_pos.2 (mul_pos hu htan)
    refine ⟨⟨Real.arctan (u * Real.tan p.σ), p.θ, hpos.le, Real.arctan_lt_pi_div_two _⟩, rfl, rfl, ?_⟩
    rw [Homeomorph.symm_apply_eq, SphHemiCone.polarHomeo_apply, SphHemiCone.polarMap_mk hpos,
      ← hpv]
    simp only [Real.tan_arctan, Complex.real_smul, Complex.ofReal_mul]
    ring
  obtain ⟨q, hq1, hq2, hq3⟩ := hray s h0
  obtain ⟨q', hq1', hq2', hq3'⟩ := hray s' (h0.trans_le h1)
  have hle : q.σ ≤ q'.σ := by
    rw [hq1, hq1']; exact Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_right h1 htan.le)
  rw [hq3, hq3']
  have e1 : dist SphHemiCone.apex (SphHemiCone.mk q) = q.σ := SphHemiCone.rad_mk q
  have e2 : dist SphHemiCone.apex (SphHemiCone.mk q') = q'.σ := SphHemiCone.rad_mk q'
  rw [e1, e2, SphHemiCone.dist_mk, SphHemiConePoint.dist_same_dir (hq2.trans hq2'.symm), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hle)]
  ring

/-- **The hemisphere has polar coordinates about each of its points**: the rays are the half-lines
from the gnomonic coordinate of the point. -/
theorem isPolarAt_adsHemi (a : AdSHemi 2) : IsPolarAt a := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Complex.finrank_real_complex])
  let H : AdSHemi 2 ≃ₜ ℂ :=
    (AdSHemi.coordHomeo.trans (Homeomorph.addRight (-a.coord))).trans L.toHomeomorph
  have hH : ∀ y, H y = L (y.coord + -a.coord) := fun _ => rfl
  have hs : ∀ (v : ℂ) (s : ℝ), H.symm (s • v) =
      AdSHemi.of (a.coord + s • ((a.coord + L.symm v) - a.coord)) := fun v s => by
    rw [Homeomorph.symm_apply_eq, hH]
    simp
  refine ⟨H, by rw [hH]; simp, fun v s s' h0 h1 => ?_⟩
  rw [hs, hs]
  exact AdSHemi.adsSphDist_seg_add a.coord (a.coord + L.symm v) h0 h1

/-! ## 3. The tube about a graph -/

section Tube

variable {X : Type*} [MetricSpace X] {f : X → ℝ} {a : X} {ρ r η : ℝ}

/-- **The open tube** `{(t, y) | d(y, a) < r, |t − f y| < η}` about the graph of `f`. -/
def tube (f : X → ℝ) (a : X) (r η : ℝ) : Set (ℝ × X) := {q | dist q.2 a < r ∧ |q.1 - f q.2| < η}

/-- The closed tube. -/
def closedTube (f : X → ℝ) (a : X) (r η : ℝ) : Set (ℝ × X) :=
  {q | dist q.2 a ≤ r ∧ |q.1 - f q.2| ≤ η}

theorem tube_subset_closedTube : tube f a r η ⊆ closedTube f a r η := fun _ hq => ⟨hq.1.le, hq.2.le⟩

/-- The closed tube is in the ball. -/
theorem closedTube_subset_ball (hf : IsStrictOn f a ρ) (hr : 0 < r) (hη : 0 ≤ η) (h : r + η < ρ) :
    closedTube f a r η ⊆ ball (f a, a) ρ := by
  rintro ⟨t, y⟩ ⟨h1, h2⟩
  simp only at h1 h2
  have hrρ : r < ρ := by linarith
  rw [mem_ball, Prod.dist_eq, Real.dist_eq]
  refine max_lt ?_ (h1.trans_lt hrρ)
  have h3 : |f y - f a| ≤ r := by
    by_cases e : y = a
    · rw [e, sub_self, abs_zero]; exact hr.le
    · exact (hf y (h1.trans_lt hrρ) a (mem_ball_self (hr.trans hrρ)) e).le.trans h1
  calc |t - f a| ≤ |t - f y| + |f y - f a| := abs_sub_le _ _ _
    _ < ρ := by linarith

theorem isOpen_tube (hf : IsStrictOn f a ρ) (h : r ≤ ρ) : IsOpen (tube f a r η) := by
  have hB : IsOpen {q : ℝ × X | dist q.2 a < r} :=
    isOpen_lt (continuous_snd.dist continuous_const) continuous_const
  have hc : ContinuousOn (fun q : ℝ × X => |q.1 - f q.2|) {q : ℝ × X | dist q.2 a < r} :=
    (continuous_fst.continuousOn.sub (hf.continuousOn.comp continuous_snd.continuousOn
      fun q hq => lt_of_lt_of_le hq h)).abs
  exact hc.isOpen_inter_preimage hB isOpen_Iio

theorem isCompact_closedTube (hf : IsStrictOn f a ρ) (h : r < ρ) (hK : IsCompact (closedBall a r)) :
    IsCompact (closedTube f a r η) := by
  have hc : ContinuousOn (fun q : ℝ × X => (q.1 + f q.2, q.2)) (Icc (-η) η ×ˢ closedBall a r) :=
    (continuous_fst.continuousOn.add (hf.continuousOn.comp continuous_snd.continuousOn
      fun q hq => closedBall_subset_ball h hq.2)).prodMk continuous_snd.continuousOn
  convert (isCompact_Icc.prod hK).image_of_continuousOn hc using 1
  ext ⟨t, y⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(t - f y, y), ⟨abs_le.1 h2, h1⟩, by simp⟩
  · rintro ⟨⟨s, y'⟩, ⟨h1, h2⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨h2, by simpa using abs_le.2 h1⟩

/-- **The tube over a disc is a 3-ball.** -/
theorem nonempty_tube_homeomorph (hf : IsStrictOn f a ρ) (h : r ≤ ρ) (hη : 0 < η)
    (hB : Nonempty (ball a r ≃ₜ ℂ)) : Nonempty (tube f a r η ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨b⟩ := hB
  have hfc : Continuous fun y : ball a r => f y :=
    (hf.continuousOn.mono (ball_subset_ball h)).comp_continuous continuous_subtype_val fun y => y.2
  let E : tube f a r η ≃ₜ Ioo (-η) η × ball a r :=
    { toFun := fun q => (⟨q.1.1 - f q.1.2, abs_lt.1 q.2.2⟩, ⟨q.1.2, q.2.1⟩)
      invFun := fun q => ⟨(q.1.1 + f q.2, q.2), q.2.2, by
        simpa using abs_lt.2 (show -η < (q.1 : ℝ) ∧ (q.1 : ℝ) < η from q.1.2)⟩
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      continuous_toFun := by
        have h2 : Continuous fun q : tube f a r η => (⟨q.1.2, q.2.1⟩ : ball a r) :=
          (continuous_snd.comp continuous_subtype_val).subtype_mk _
        have h1 : Continuous fun q : tube f a r η => q.1.1 - f q.1.2 :=
          (continuous_fst.comp continuous_subtype_val).sub (hfc.comp h2)
        exact (h1.subtype_mk _).prodMk h2
      continuous_invFun := by
        have h1 : Continuous fun q : Ioo (-η) η × ball a r => (q.1 : ℝ) + f q.2 :=
          (continuous_subtype_val.comp continuous_fst).add (hfc.comp continuous_snd)
        exact (h1.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  exact ⟨(E.trans ((iooHomeomorphReal (by linarith : -η < η)).prodCongr b)).trans
    realProdComplexHomeoR3⟩

end Tube

/-! ## 4. What is causally between `p` and `S₊` near `p` -/

section Future

open GX.SlicePush GX.SlicePushOff

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {X : Type} [MetricSpace X]
  [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {p : M} {f : X → ℝ} {ρ r ε : ℝ}
  {S P F Sp Pp Fp : Set M}

/-- **The tube in `M`**: the open neighbourhood of `p` read in the chart `e`. -/
def chartTube (e : OpenPartialHomeomorph M (ℝ × X)) (f : X → ℝ) (a : X) (r η : ℝ) : Set M :=
  e.source ∩ e ⁻¹' tube f a r η

omit [Causal.GeodesicSpace X] in
theorem isStrictOn_of_isGraphAt (hg : IsGraphAt e S p f ρ) : IsStrictOn f (e p).2 ρ := hg.2.2.2

omit [Causal.GeodesicSpace X] in
theorem fst_eq (hg : IsGraphAt e S p f ρ) (hpe : p ∈ e.source) (hpS : p ∈ S) :
    (e p).1 = f (e p).2 := (hg.2.2.1 _ (mem_ball_self hg.1)).1 (by rwa [e.left_inv hpe])

omit [Causal.GeodesicSpace X] in
theorem closedTube_subset_ball' (hg : IsGraphAt e S p f ρ) (hpe : p ∈ e.source) (hpS : p ∈ S)
    {η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (h : r + η < ρ) :
    closedTube f (e p).2 r η ⊆ ball (e p) ρ := by
  have := closedTube_subset_ball (isStrictOn_of_isGraphAt hg) hr hη h
  rwa [← fst_eq hg hpe hpS] at this

omit [Causal.GeodesicSpace X] in
theorem closure_chartTube_subset [T2Space M] (hg : IsGraphAt e S p f ρ) (hpe : p ∈ e.source)
    (hpS : p ∈ S) {η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (h : r + η < ρ)
    (hK : IsCompact (closedBall (e p).2 r)) :
    closure (chartTube e f (e p).2 r η) ⊆ e.symm '' closedTube f (e p).2 r η := by
  have hsub := (closedTube_subset_ball' hg hpe hpS hr hη h).trans hg.2.1
  have hc : IsCompact (e.symm '' closedTube f (e p).2 r η) :=
    (isCompact_closedTube (isStrictOn_of_isGraphAt hg) (by linarith) hK).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)
  refine closure_minimal ?_ hc.isClosed
  rintro z ⟨hz, hzt⟩
  exact ⟨e z, tube_subset_closedTube hzt, e.left_inv hz⟩

/-- **A vertical segment of the chart goes to the chronological future**, for any Causality that is
the static one in the chart. -/
theorem lt_vertical (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (y : X) {t₀ t₁ : ℝ}
    (h : t₀ < t₁) (hs : ∀ τ ∈ Icc t₀ t₁, (τ, y) ∈ e.target) :
    C.lt ⊤ (e.symm (t₀, y)) (e.symm (t₁, y)) := by
  have m0 := hs t₀ ⟨le_rfl, h.le⟩
  have m1 := hs t₁ ⟨h.le, le_rfl⟩
  refine C.lt_mono le_top ((hiso _ le_rfl _ (e.map_target m0) _ (e.map_target m1)).2.2 ?_)
  rw [e.right_inv m0, e.right_inv m1, Causal.staticCausality.lt_iff]
  refine ⟨h, 0, one_pos, fun _ => y, rfl, rfl, ⟨fun _ _ _ _ => by simp, fun τ hτ => ?_⟩⟩
  exact ⟨e.symm (τ, y), ⟨e.map_target (hs τ hτ), e.map_target (hs τ hτ)⟩, e.right_inv (hs τ hτ)⟩

/-- **The region between `S` and `S₊` read in the chart**: a point of the closed tube of height `2ε`
that is on or above `S` and on or below `S₊` has `f ≤ t ≤ f + ε`. -/
theorem between_of_mem (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpS : p ∈ S) (hg : IsGraphAt e S p f ρ) (hs : IsSided C S P F) (hs' : IsSided C Sp Pp Fp)
    (hgp : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sp ↔ q.1 = f q.2 + ε)
    (hr : 0 < r) (hε : 0 < ε) (hroom : r + 2 * ε < ρ) {q : ℝ × X}
    (hq : q ∈ closedTube f (e p).2 r (2 * ε)) (h1 : e.symm q ∈ S ∪ F) (h2 : e.symm q ∈ Sp ∪ Pp) :
    f q.2 ≤ q.1 ∧ q.1 ≤ f q.2 + ε := by
  have hsub := closedTube_subset_ball' hg hpe hpS hr (by linarith : (0 : ℝ) ≤ 2 * ε) hroom
  have m0 : (f q.2, q.2) ∈ ball (e p) ρ := hsub ⟨hq.1, by simp only [sub_self, abs_zero]; linarith⟩
  have m1 : (f q.2 + ε, q.2) ∈ ball (e p) ρ :=
    hsub ⟨hq.1, by simp only [add_sub_cancel_left, abs_of_pos hε]; linarith⟩
  have hqb := hsub hq
  constructor <;> by_contra hlt <;> rw [not_le] at hlt
  · have := lt_vertical hiso q.2 hlt fun τ hτ => hg.2.1 (mem_ball_of_between hqb m0 hτ)
    exact disjoint_left.1 hs.disjoint_future ((hg.2.2.1 _ m0).2 rfl) (hs.mem_future_of_lt this h1)
  · have := lt_vertical hiso q.2 hlt fun τ hτ => hg.2.1 (mem_ball_of_between m1 hqb hτ)
    exact disjoint_left.1 hs'.disjoint_past (hs'.mem_past_of_lt this h2) ((hgp _ m1).2 rfl)

/-- **A causal curve from `p` that stays below `S₊` stays in the tube**: it would need more than the
height `ε` to reach the wall `d(y, a) = r`. So what is causally after `p` and on or below `S₊` is in the
chart, over the open ball of radius `r`, between the two graphs, and related to `p` in the chart. No
strong causality and no global hypothesis on `S`, `S₊` but their sides. -/
theorem mem_chart_of_le [T2Space M] (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpS : p ∈ S) (hg : IsGraphAt e S p f ρ) (hs : IsSided C S P F) (hs' : IsSided C Sp Pp Fp)
    (hgp : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sp ↔ q.1 = f q.2 + ε)
    (hsz : IsTubeSize f (e p).2 ρ r ε) {z : M} (hpz : C.le ⊤ p z) (hz : z ∈ Sp ∪ Pp) :
    z ∈ e.source ∧ dist (e z).2 (e p).2 < r ∧ f (e z).2 ≤ (e z).1 ∧ (e z).1 ≤ f (e z).2 + ε ∧
      (C.lt ⊤ p z → C.lt (Causal.chartSource e) p z) := by
  have hK := hsz.isCompact
  obtain ⟨hr, hε, hroom, -, hwall⟩ := hsz
  have hfa := fst_eq hg hpe hpS
  have hstr := isStrictOn_of_isGraphAt hg
  set a := (e p).2 with ha
  set N : Set M := chartTube e f a r (2 * ε) with hN
  have hNo : IsOpen N := e.isOpen_inter_preimage (isOpen_tube hstr (by linarith))
  have hsub := closedTube_subset_ball' hg hpe hpS hr (by linarith : (0 : ℝ) ≤ 2 * ε) hroom
  -- one curve
  have key : ∀ c : ℝ → M, C.CausalCurveOn ⊤ c 0 1 → c 0 = p → c 1 = z → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ N := by
    intro c hc h0 h1
    have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
    by_contra hno
    push Not at hno
    have hBc : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' Nᶜ) :=
      isCompact_Icc.of_isClosed_subset (hcc.preimage_isClosed_of_isClosed isClosed_Icc hNo.isClosed_compl)
        inter_subset_left
    obtain ⟨t, ⟨ht, htN⟩, hmin⟩ := hBc.exists_isLeast hno
    have hbef : ∀ s ∈ Ico 0 t, c s ∈ N := fun s hs => by
      by_contra hn
      exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hn⟩) (not_le.2 hs.2)
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => htN (by
      rw [← h, h0]
      refine ⟨hpe, by rw [dist_self]; exact hr, ?_⟩
      rw [← ha, hfa, sub_self, abs_zero]; linarith)
    have hcl : c t ∈ closure N := by
      have hcw : ContinuousWithinAt c (Ico 0 t) t :=
        (hcc t ht).mono fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
      refine hcw.mem_closure ?_ hbef
      rw [closure_Ico ht0.ne]; exact ⟨ht0.le, le_rfl⟩
    obtain ⟨q, hq, hqt⟩ := closure_chartTube_subset hg hpe hpS hr (by linarith) hroom hK hcl
    have hqtar : q ∈ e.target := hg.2.1 (hsub hq)
    have hts : c t ∈ e.source := hqt ▸ e.map_target hqtar
    have hect : e (c t) = q := by rw [← hqt, e.right_inv hqtar]
    have hle : C.le (Causal.chartSource e) p (c t) := by
      have hmem : ∀ s ∈ Icc 0 t, c s ∈ Causal.chartSource e := fun s hs => by
        rcases hs.2.eq_or_lt with h | h
        · rw [h]; exact hts
        · exact (hbef s ⟨hs.1, h⟩).1
      have hcr : C.CausalCurveOn (Causal.chartSource e) c 0 t :=
        Causal.CurveOn.restrict hc le_rfl ht.2 le_top hmem
      have := hcr.le_of_le le_rfl ht0.le le_rfl
      rwa [h0] at this
    have hd : dist (e p).2 (e (c t)).2 ≤ (e (c t)).1 - (e p).1 :=
      Causal.staticLe.dist_le ((hiso _ le_rfl _ hpe _ hts).1.1 hle)
    have hbt := between_of_mem hiso hpe hpS hg hs hs' hgp hr hε hroom hq
      (by rw [hqt]; exact hs.le_mem (C.le_mono le_top hle) (Or.inl hpS))
      (by
        rw [hqt]
        have := hc.le_of_le ht.1 ht.2 le_rfl
        rw [h1] at this
        exact hs'.le_mem_past this hz)
    rw [hect, hfa, dist_comm] at hd
    have hlt : dist q.2 a < r := lt_of_le_of_ne hq.1 fun h => by
      have := hwall _ h
      linarith [le_abs_self (f q.2 - f a), hbt.2]
    refine htN ⟨hts, ?_⟩
    show e (c t) ∈ tube f a r (2 * ε)
    rw [hect]
    exact ⟨hlt, abs_lt.2 ⟨by linarith [hbt.1], by linarith [hbt.2]⟩⟩
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl p z).1.1 hpz
  have hzN : z ∈ N := h1 ▸ key c hc h0 h1 1 ⟨zero_le_one, le_rfl⟩
  have hbt := between_of_mem hiso hpe hpS hg hs hs' hgp hr hε hroom (tube_subset_closedTube hzN.2)
    (by rw [e.left_inv hzN.1]; exact hs.le_mem hpz (Or.inl hpS)) (by rw [e.left_inv hzN.1]; exact hz)
  refine ⟨hzN.1, hzN.2.1, hbt.1, hbt.2, fun hlt => ?_⟩
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl p z).2.1 hlt
  have hcr : C.ChronalCurveOn (Causal.chartSource e) c 0 1 :=
    Causal.CurveOn.restrict hc le_rfl le_rfl le_top fun s hs => (key c hc.causalCurveOn h0 h1 s hs).1
  have := hcr.lt_of_lt le_rfl one_pos le_rfl
  rwa [h0, h1] at this

/-- **The future cap in `M`, read in the chart**: `{t = f(y) + ε, d(y, a) < r, d(y, a) < t − f(a)}`. -/
def chartCap (e : OpenPartialHomeomorph M (ℝ × X)) (f : X → ℝ) (a : X) (r ε : ℝ) : Set M :=
  e.source ∩ e ⁻¹' {q | dist q.2 a < r ∧ q.1 = f q.2 + ε ∧ dist q.2 a < q.1 - f a}

/-- **The future cap.** `I⁺(p) ∩ S₊ = ∂U ∩ I⁺(p)` is the cap of the static chart, a disc as soon as its
base is one, `U` being the tube. The future `I⁺(p)` is that of the whole of `M`. -/
theorem future_cap [T2Space M] (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpS : p ∈ S) (hg : IsGraphAt e S p f ρ) (hs : IsSided C S P F) (hs' : IsSided C Sp Pp Fp)
    (hgp : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sp ↔ q.1 = f q.2 + ε)
    (hsz : IsTubeSize f (e p).2 ρ r ε) :
    C.Iplus ⊤ {p} ∩ Sp = chartCap e f (e p).2 r ε ∧
      frontier (chartTube e f (e p).2 r ε) ∩ C.Iplus ⊤ {p} = chartCap e f (e p).2 r ε ∧
      Nonempty (chartCap e f (e p).2 r ε ≃ₜ baseCap f (e p).2 r ε) := by
  have hmc := fun z => mem_chart_of_le (z := z) hC hiso hpe hpS hg hs hs' hgp hsz
  have hK := hsz.isCompact
  obtain ⟨hr, hε, hroom, -, hwall⟩ := hsz
  have hfa := fst_eq hg hpe hpS
  have hstr := isStrictOn_of_isGraphAt hg
  set a := (e p).2 with ha
  have hsub1 := closedTube_subset_ball' hg hpe hpS hr hε.le (by linarith : r + ε < ρ)
  have hUo : IsOpen (chartTube e f a r ε) := e.isOpen_inter_preimage (isOpen_tube hstr (by linarith))
  have hdist : ∀ z ∈ e.source, C.lt (Causal.chartSource e) p z → dist (e z).2 a < (e z).1 - f a :=
    fun z hz h => by
      have := Causal.staticLt.dist_lt ((hiso _ le_rfl _ hpe _ hz).2.1 h)
      rwa [hfa, dist_comm] at this
  -- the cap is in the closed tube, on `S₊`, and in the future of `p`
  have hcapT : ∀ z ∈ chartCap e f a r ε, e z ∈ closedTube f a r ε := fun z hz =>
    ⟨hz.2.1.le, by rw [hz.2.2.1, add_sub_cancel_left, abs_of_pos hε]⟩
  have hcapS : ∀ z ∈ chartCap e f a r ε, z ∈ Sp := fun z hz => by
    rw [← e.left_inv hz.1]; exact (hgp _ (hsub1 (hcapT z hz))).2 hz.2.2.1
  have hcapI : ∀ z ∈ chartCap e f a r ε, C.lt ⊤ p z := fun z hz => by
    refine C.lt_mono le_top ((hiso _ le_rfl _ hpe _ hz.1).2.2 ?_)
    have hb := hsub1 (hcapT z hz)
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hb
    refine (staticCausality_lt_iff_of_ball_subset (ρ := ρ) (fun q hq => ?_)
      ((le_abs_self _).trans_lt hb.1)).2 ?_
    · have := hg.2.1 hq
      exact ⟨e.symm q, ⟨e.map_target this, e.map_target this⟩, e.right_inv this⟩
    · rw [hfa, dist_comm]; exact hz.2.2.2
  refine ⟨Subset.antisymm ?_ fun z hz => ⟨Causal.Precausality.mem_Iplus_singleton.2 (hcapI z hz),
    hcapS z hz⟩, Subset.antisymm ?_ fun z hz => ⟨?_,
      Causal.Precausality.mem_Iplus_singleton.2 (hcapI z hz)⟩, ?_⟩
  · rintro z ⟨hz, hzS⟩
    have hz := Causal.Precausality.mem_Iplus_singleton.1 hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmc z (C.le_of_lt hz) (Or.inl hzS)
    refine ⟨h1, h2, ?_, hdist z h1 (h5 hz)⟩
    refine (hgp _ (hsub1 ⟨h2.le, abs_le.2 ⟨by linarith, by linarith⟩⟩)).1 ?_
    rwa [e.left_inv h1]
  · rintro z ⟨hz, hzI⟩
    have hzI := Causal.Precausality.mem_Iplus_singleton.1 hzI
    obtain ⟨q, hq, rfl⟩ := closure_chartTube_subset hg hpe hpS hr hε.le (by linarith) hK
      (frontier_subset_closure hz)
    have hqb := hsub1 hq
    have hqt := hg.2.1 hqb
    have m1 : (f q.2 + ε, q.2) ∈ ball (e p) ρ :=
      hsub1 ⟨hq.1, by simp only [add_sub_cancel_left, abs_of_pos hε]; exact le_rfl⟩
    have hup : e.symm q ∈ Sp ∪ Pp := by
      have hle : q.1 ≤ f q.2 + ε := by linarith [(abs_le.1 hq.2).2]
      rcases hle.eq_or_lt with h | h
      · exact Or.inl ((hgp _ hqb).2 h)
      · exact Or.inr (hs'.mem_past_of_lt (lt_vertical hiso q.2 h fun τ hτ =>
          hg.2.1 (mem_ball_of_between hqb m1 hτ)) (Or.inl ((hgp _ m1).2 rfl)))
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmc _ (C.le_of_lt hzI) hup
    refine ⟨h1, h2, ?_, hdist _ h1 (h5 hzI)⟩
    by_contra hne
    have hlt := lt_of_le_of_ne h4 hne
    exact (hUo.frontier_eq ▸ hz).2 ⟨h1, h2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · -- the cap is in the frontier
    rw [hUo.frontier_eq]
    refine ⟨?_, fun h => ?_⟩
    · have hpt : Tendsto (fun s : ℝ => e.symm (f (e z).2 + s, (e z).2)) (𝓝[<] ε) (𝓝 z) := by
        have h1 : Tendsto (fun s : ℝ => (f (e z).2 + s, (e z).2)) (𝓝[<] ε) (𝓝 (e z)) := by
          have hc : Continuous fun s : ℝ => (f (e z).2 + s, (e z).2) := by fun_prop
          have := hc.tendsto ε
          rw [show (f (e z).2 + ε, (e z).2) = e z from Prod.ext hz.2.2.1.symm rfl] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h2 := e.continuousAt_symm (e.map_source hz.1)
        rw [ContinuousAt, e.left_inv hz.1] at h2
        exact h2.comp h1
      refine mem_closure_of_tendsto hpt ?_
      filter_upwards [Ioo_mem_nhdsLT hε] with s hs
      have hT : (f (e z).2 + s, (e z).2) ∈ tube f a r ε := ⟨hz.2.1, by
        simp only [add_sub_cancel_left]; rw [abs_of_pos hs.1]; exact hs.2⟩
      have ht := hg.2.1 (hsub1 (tube_subset_closedTube hT))
      exact ⟨e.map_target ht, by rw [mem_preimage, e.right_inv ht]; exact hT⟩
    · have := h.2.2
      rw [hz.2.2.1, add_sub_cancel_left, abs_of_pos hε] at this
      exact lt_irrefl _ this
  · -- the projection of the cap on the base
    have hfc : ContinuousOn f (ball a ρ) := hstr.continuousOn
    have hbρ : ∀ y ∈ baseCap f a r ε, y ∈ ball a ρ := fun y hy => by
      have := hy.1; rw [mem_ball]; linarith
    have hT : ∀ y ∈ baseCap f a r ε, (f y + ε, y) ∈ e.target := fun y hy =>
      hg.2.1 (hsub1 ⟨hy.1.le, by simp only [add_sub_cancel_left, abs_of_pos hε]; exact le_rfl⟩)
    refine ⟨{ toFun := fun z => ⟨(e z).2, z.2.2.1, by
                have h1 := z.2.2.2.1
                have h2 := z.2.2.2.2
                linarith⟩
              invFun := fun y => ⟨e.symm (f y + ε, y), e.map_target (hT y y.2), by
                rw [mem_preimage, e.right_inv (hT y y.2)]
                exact ⟨y.2.1, rfl, by have := y.2.2; simp only; linarith⟩⟩
              left_inv := fun z => Subtype.ext (by
                simp only
                rw [show (f (e z).2 + ε, (e z).2) = e z from Prod.ext z.2.2.2.1.symm rfl,
                  e.left_inv z.2.1])
              right_inv := fun y => Subtype.ext (by simp only; rw [e.right_inv (hT y y.2)])
              continuous_toFun := ?_
              continuous_invFun := ?_ }⟩
    · exact (continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val
        fun z => z.2.1)).subtype_mk _
    · refine (e.continuousOn_symm.comp_continuous ?_ fun y : baseCap f a r ε => hT _ y.2).subtype_mk _
      have hfr : Continuous fun y : baseCap f a r ε => f y :=
        hfc.comp_continuous continuous_subtype_val fun y : baseCap f a r ε => hbρ _ y.2
      exact (hfr.add continuous_const).prodMk continuous_subtype_val

end Future

/-! ## 5. Time reversal of a static chart -/

section Flip

open GX.SlicePush

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {X : Type} [MetricSpace X]
  {e : OpenPartialHomeomorph M (ℝ × X)} {p : M} {f : X → ℝ} {ρ r ε : ℝ} {S : Set M}

/-- Time reversal `(t, y) ↦ (−t, y)`, as a homeomorphism. -/
def flipHomeo (X : Type) [MetricSpace X] : ℝ × X ≃ₜ ℝ × X :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl X)

/-- The chart with its time reversed. -/
def flipChart (e : OpenPartialHomeomorph M (ℝ × X)) : OpenPartialHomeomorph M (ℝ × X) :=
  e.trans (flipHomeo X).toOpenPartialHomeomorph

theorem flipChart_source : (flipChart e).source = e.source := by simp [flipChart]

theorem flipChart_apply (z : M) : flipChart e z = (-(e z).1, (e z).2) := rfl

theorem flipChart_symm_apply (q : ℝ × X) : (flipChart e).symm q = e.symm (-q.1, q.2) := rfl

theorem mem_flipChart_target {q : ℝ × X} : q ∈ (flipChart e).target ↔ (-q.1, q.2) ∈ e.target := by
  rw [flipChart, OpenPartialHomeomorph.trans_target]
  simp only [Homeomorph.toOpenPartialHomeomorph_target, univ_inter]
  rfl

/-- **The reversed chart is static for the reversed Causality.** -/
theorem chartIso_flipChart [Causal.GeodesicSpace X]
    (h : Causal.ChartIso C (Causal.staticCausality X) e) :
    Causal.ChartIso C.dual (Causal.staticCausality X) (flipChart e) := by
  intro U hU x hx y hy
  have hU' : U ≤ Causal.chartSource e := fun z hz => by
    have : z ∈ (flipChart e).source := hU hz
    rwa [flipChart_source] at this
  have himg : (Causal.chartImage (flipChart e) U : Set (ℝ × X)) =
      Causal.flipT ⁻¹' (Causal.chartImage e U : Set (ℝ × X)) := by
    ext q
    simp only [Causal.coe_chartImage, flipChart_source, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by simp [flipChart_apply, Causal.flipT]⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, by rw [flipChart_apply, he]; simp [Causal.flipT]⟩
  obtain ⟨h1, h2⟩ := h U hU' y hy x hx
  constructor
  · rw [Causal.staticCausality.le_iff, himg]
    exact h1.trans Causal.staticLe_flip_iff.symm
  · rw [Causal.staticCausality.lt_iff, himg]
    exact h2.trans Causal.staticLt_flip_iff.symm

theorem mem_ball_flip {q : ℝ × X} : q ∈ ball (flipChart e p) ρ ↔ (-q.1, q.2) ∈ ball (e p) ρ := by
  simp only [mem_ball, Prod.dist_eq, flipChart_apply, Real.dist_eq]
  rw [show q.1 - -(e p).1 = -(-q.1 - (e p).1) by ring, abs_neg]

theorem isGraphAt_flip (hg : IsGraphAt e S p f ρ) :
    IsGraphAt (flipChart e) S p (fun y => -f y) ρ :=
  ⟨hg.1, fun q hq => mem_flipChart_target.2 (hg.2.1 (mem_ball_flip.1 hq)), fun q hq => by
    rw [flipChart_symm_apply, hg.2.2.1 _ (mem_ball_flip.1 hq)]
    exact neg_eq_iff_eq_neg, IsStrictOn.neg hg.2.2.2⟩

theorem chartTube_flip (a : X) :
    chartTube (flipChart e) (fun y => -f y) a r ε = chartTube e f a r ε := by
  ext z
  simp only [chartTube, tube, flipChart_source, mem_inter_iff, mem_preimage, mem_setOf_eq,
    flipChart_apply]
  rw [show -(e z).1 - -f (e z).2 = -((e z).1 - f (e z).2) by ring, abs_neg]

end Flip

/-! ## 6. The tube is cylindrical, for given surfaces -/

section Cylinder

open GX.SlicePush GX.SlicePushOff

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
  {C : Causal.Causality M} {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {p : M} {f : X → ℝ} {ρ r ε : ℝ} {S P F Sm Sp : Set M} {T : Type*} [TopologicalSpace T]

/-- **Two slices `S₋`, `S₊` on the two sides of `p` at height `ε`**: disjoint space-like surfaces of
record homeomorphic to `T`, `S₋ ⊆ I⁻(S₊)`, each with a past and a future side (`GX.SlicePushOff.IsSided`),
and near `p` the graphs of `f − ε` and `f + ε` in the chart `e`. Neither is asked to be compact, nor
to be a Cauchy surface. -/
structure IsSlicePair (A : SingularKStructure κ M) (C : Causal.Causality M) (T : Type*)
    [TopologicalSpace T] (e : OpenPartialHomeomorph M (ℝ × X)) (p : M) (f : X → ℝ) (ρ ε : ℝ)
    (Sm Sp : Set M) : Prop where
  spacelike_past : A.IsSpacelikeSurface Sm
  spacelike_future : A.IsSpacelikeSurface Sp
  homeo_past : Nonempty (Sm ≃ₜ T)
  homeo_future : Nonempty (Sp ≃ₜ T)
  disjoint : Disjoint Sm Sp
  past_subset : Sm ⊆ C.Iminus ⊤ Sp
  sided_past : ∃ P F, IsSided C Sm P F
  sided_future : ∃ P F, IsSided C Sp P F
  graph_past : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sm ↔ q.1 = f q.2 - ε
  graph_future : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sp ↔ q.1 = f q.2 + ε

/-- **The past cap in `M`, read in the chart**: `{t = f(y) − ε, d(y, a) < r, d(y, a) < f(a) − t}`. -/
def chartCapPast (e : OpenPartialHomeomorph M (ℝ × X)) (f : X → ℝ) (a : X) (r ε : ℝ) : Set M :=
  e.source ∩ e ⁻¹' {q | dist q.2 a < r ∧ q.1 = f q.2 - ε ∧ dist q.2 a < f a - q.1}

theorem chartCap_flip (a : X) :
    chartCap (flipChart e) (fun y => -f y) a r ε = chartCapPast e f a r ε := by
  ext z
  simp only [chartCap, chartCapPast, flipChart_source, mem_inter_iff, mem_preimage, mem_setOf_eq,
    flipChart_apply]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · constructor <;> intro h <;> linarith
  · rw [show -(e z).1 - -f a = f a - (e z).1 by ring]

variable [Causal.GeodesicSpace X]

/-- **The tube is a cylindrical neighbourhood, for given surfaces** (BBS § 7.2,
`bbsrem:itemize_spacelike_slice_through`, first bullet, without compactness). `M` Hausdorff, `C`
causally arc-connected and static in the chart `e` at `p`, whose base has polar coordinates about
`(e p).2`; `S ∋ p` with two sides, near `p` the graph of `f`; `S₋`, `S₊` as in `IsSlicePair`; `(r, ε)` a
size. Then the tube `U = {d(y, a) < r, |t − f(y)| < ε}` is cylindrical, with `S₋`, `S₊` as slices, and
`I^±(p) ∩ S± = ∂U ∩ I^±(p)` are the caps of the static chart. -/
theorem isCylindrical_chartTube [T2Space M] (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpol : IsPolarAt (e p).2) (hpS : p ∈ S) (hs : IsSided C S P F) (hg : IsGraphAt e S p f ρ)
    (h : IsSlicePair A C T e p f ρ ε Sm Sp) (hsz : IsTubeSize f (e p).2 ρ r ε) :
    A.IsCylindrical C T p (chartTube e f (e p).2 r ε) ∧
      (C.Iplus ⊤ {p} ∩ Sp = chartCap e f (e p).2 r ε ∧
        frontier (chartTube e f (e p).2 r ε) ∩ C.Iplus ⊤ {p} = chartCap e f (e p).2 r ε) ∧
      (C.Iminus ⊤ {p} ∩ Sm = chartCapPast e f (e p).2 r ε ∧
        frontier (chartTube e f (e p).2 r ε) ∩ C.Iminus ⊤ {p} = chartCapPast e f (e p).2 r ε) := by
  obtain ⟨Pp, Fp, hsp⟩ := h.sided_future
  obtain ⟨Pm, Fm, hsm⟩ := h.sided_past
  have hstr := isStrictOn_of_isGraphAt hg
  obtain ⟨a1, a2, ⟨a3⟩⟩ := future_cap hC hiso hpe hpS hg hs hsp h.graph_future hsz
  obtain ⟨b1, b2, ⟨b3⟩⟩ := future_cap (C := C.dual) (e := flipChart e) (f := fun y => -f y)
    (Causal.Causality.dual_causallyArcConnectedOn.2 hC) (chartIso_flipChart hiso)
    (by rwa [flipChart_source]) hpS (isGraphAt_flip hg) hs.dual hsm.dual
    (fun q hq => by
      rw [flipChart_symm_apply, h.graph_past _ (mem_ball_flip.1 hq)]
      constructor <;> intro h <;> linarith) hsz.neg
  have ea : (flipChart e p).2 = (e p).2 := rfl
  rw [ea] at b1 b2 b3
  rw [chartTube_flip] at b2
  rw [chartCap_flip] at b1 b2 b3
  obtain ⟨c1⟩ := nonempty_baseCap_homeomorph hpol hstr hsz
  obtain ⟨c2⟩ := nonempty_baseCap_homeomorph hpol hstr.neg hsz.neg
  have hr := hsz.pos
  have hε := hsz.pos'
  have hroom := hsz.room
  have hball := nonempty_ball_homeomorph_of_polar hpol hr hsz.compact
  have hsubt : tube f (e p).2 r ε ⊆ e.target := (tube_subset_closedTube.trans
    (closedTube_subset_ball' hg hpe hpS hr hε.le (by linarith))).trans hg.2.1
  obtain ⟨d⟩ := nonempty_tube_homeomorph hstr (by linarith : r ≤ ρ) hε hball
  refine ⟨⟨e.isOpen_inter_preimage (isOpen_tube hstr (by linarith)), ⟨hpe, ?_⟩,
    ⟨(sourcePreimageHomeo e hsubt).trans d⟩, ⟨(Homeomorph.setCongr a2).trans (a3.trans c1)⟩,
    ⟨(Homeomorph.setCongr b2).trans (b3.trans c2)⟩, Sm, Sp, h.spacelike_past, h.spacelike_future,
    h.disjoint, h.homeo_past, h.homeo_future, h.past_subset, a1.trans a2.symm, b1.trans b2.symm⟩,
    ⟨a1, a2⟩, ⟨b1, b2⟩⟩
  refine ⟨by rw [dist_self]; exact hr, ?_⟩
  rw [fst_eq hg hpe hpS, sub_self, abs_zero]; exact hε

omit [Causal.GeodesicSpace X] in
/-- **Small tubes are in any neighbourhood of `p`**, and `(r, ε)` is then a size. -/
theorem exists_chartTube_subset [LocallyCompactSpace X] (hpe : p ∈ e.source) (hpS : p ∈ S)
    (hg : IsGraphAt e S p f ρ) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ r > 0, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ →
      IsTubeSize f (e p).2 ρ r ε ∧ chartTube e f (e p).2 r ε ⊆ O := by
  have h1 : e.symm ⁻¹' O ∈ 𝓝 (e p) := by
    have hc := e.continuousAt_symm (e.map_source hpe)
    rw [ContinuousAt, e.left_inv hpe] at hc
    exact hc hO
  obtain ⟨σ, hσ, hσO⟩ := Metric.mem_nhds_iff.1 h1
  have hstr := isStrictOn_of_isGraphAt hg
  obtain ⟨r, hr, hrr, ε₁, hε₁, hall⟩ := exists_isTubeSize hg.1 hstr (r₀ := min (ρ / 2) (σ / 2))
    (lt_min (by linarith [hg.1]) (by linarith))
  refine ⟨r, hr, min ε₁ (σ / 4), lt_min hε₁ (by linarith), fun ε hε hεle =>
    ⟨hall ε hε (hεle.trans (min_le_left _ _)), ?_⟩⟩
  rintro z ⟨hz, hzt⟩
  have h2 : r ≤ σ / 2 := hrr.trans (min_le_right _ _)
  have h3 : ε ≤ σ / 4 := hεle.trans (min_le_right _ _)
  have h4 : r ≤ ρ / 2 := hrr.trans (min_le_left _ _)
  have hstr' : IsStrictOn f (e p).2 (min ρ σ) := fun y hy y' hy' =>
    hstr y (ball_subset_ball (min_le_left _ _) hy) y' (ball_subset_ball (min_le_left _ _) hy')
  have h5 : r + ε < min ρ σ := lt_min
    (by have := (hall ε hε (hεle.trans (min_le_left _ _))).room; linarith) (by linarith)
  have h6 := closedTube_subset_ball hstr' hr hε.le h5 (tube_subset_closedTube hzt)
  rw [← fst_eq hg hpe hpS] at h6
  have h7 := hσO (ball_subset_ball (min_le_right _ _) h6)
  rwa [mem_preimage, e.left_inv hz] at h7

/-- **Cylindrical neighbourhoods form a fundamental family at `p`, for given surfaces.** The
hypotheses of `isCylindrical_chartTube` for `S`, and slices `S₋`, `S₊` (`IsSlicePair`) for arbitrarily
small `ε`, in one chart, with one `f` and one `ρ`. No compactness, no Cauchy surface, any κ. -/
theorem nhds_hasBasis_isCylindrical_of_slicePairs [T2Space M] (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpol : IsPolarAt (e p).2) (hpS : p ∈ S) (hs : IsSided C S P F) (hg : IsGraphAt e S p f ρ)
    (h : ∀ δ > 0, ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ Sm Sp, IsSlicePair A C T e p f ρ ε Sm Sp) :
    (𝓝 p).HasBasis (A.IsCylindrical C T p) id := by
  haveI := hpol.locallyCompactSpace
  refine ⟨fun O => ⟨fun hO => ?_, fun ⟨U, hU, hUO⟩ => mem_of_superset hU.mem_nhds hUO⟩⟩
  obtain ⟨r, -, ε₁, hε₁, hall⟩ := exists_chartTube_subset hpe hpS hg hO
  obtain ⟨ε, hε, hεle, Sm, Sp, hSS⟩ := h ε₁ hε₁
  obtain ⟨hsz, hsub⟩ := hall ε hε hεle
  exact ⟨_, (isCylindrical_chartTube hC hiso hpe hpol hpS hs hg hSS hsz).1, hsub⟩

end Cylinder

/-! ## 7. The push-offs of a compact slice -/

section Compact

open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T]

/-- **A push box at `p` whose chart has polar coordinates**, at every point `p` of a space-like surface
of record, regular or on a line: over `SphHemiCone α`, centred at the apex, on a line, and over
`AdSHemi 2` elsewhere. `GX.SlicePush.exists_isPushBox` hides the base. -/
theorem exists_pushBox_isPolarAt [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsSpacelikeSurface S) (hpS : p ∈ S) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ b : PushBox A O, p ∈ b.V ∧ S ∩ b.K ⊆ b.G ∧ IsPolarAt (b.e p).2 := by
  by_cases hps : p ∈ A.sing
  · obtain ⟨α, hα, e, hxe, hex, hchart, hsing, hconv⟩ := exists_isStaticChart_singular hA hps
    have ha : (e p).2 = SphHemiCone.apex := by rw [hex]
    haveI := SphHemiCone.locallyCompactSpace (α := α)
    obtain ⟨β, K, G, V, δ₀, h, H, hxV, hSK⟩ := exists_isPushBox_of_graph hA hS hO hxe hpS
      (by rw [ha]; exact hchart) fun S' hS' z hz hze hzs =>
        exists_isGraphAt_singular_gen (b := (e z).1) hS' hz hze
          (Prod.ext rfl ((hsing z hze).2 hzs)) hchart hsing hconv
    exact ⟨⟨_, e, _, _, _, β, K, G, V, δ₀, h, H⟩, hxV, hSK,
      show IsPolarAt (e p).2 from ha ▸ isPolarAt_apex⟩
  · obtain ⟨e, ν, w₀, hxe, hchart, hreg⟩ := exists_isStaticChart_regular hps
    obtain ⟨β, K, G, V, δ₀, h, H, hxV, hSK⟩ := exists_isPushBox_of_graph hA hS hO hxe hpS hchart
      fun S' _ z _ hze hzs => absurd hzs (hreg hze)
    exact ⟨⟨_, e, _, _, _, β, K, G, V, δ₀, h, H⟩, hxV, hSK, isPolarAt_adsHemi _⟩

/-- **The consumer of push-offs, compact or not.** `M` Hausdorff, `A` a particle structure at κ = −1,
`C` its Causality of record, `S` a space-like surface of record, acausal and achronal, `p ∈ S`. If in
some open `O ⊇ S` every push box `b₀` of `S` with `p` in its nucleus gives slices `S₋`, `S₊` in the
chart of `b₀` for arbitrarily small `ε`, then cylindrical neighbourhoods form a fundamental family at
`p`. -/
theorem nhds_hasBasis_isCylindrical_of_pushOffs [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {S : Set M} (hS : A.IsSpacelikeSurface S)
    (hac : C.IsAcausal S) (hach : C.IsAchronal S) (hpS : p ∈ S) {O : Set M} (hO : IsOpen O)
    (hSO : S ⊆ O)
    (h : ∀ b₀ : PushBox A O, p ∈ b₀.V → S ∩ b₀.K ⊆ b₀.G → ∃ (f : b₀.X → ℝ) (ρ : ℝ),
      IsGraphAt b₀.e S p f ρ ∧ ∀ δ > 0, ∃ ε, 0 < ε ∧ ε ≤ δ ∧
        ∃ Sm Sp, IsSlicePair A C T b₀.e p f ρ ε Sm Sp) :
    (𝓝 p).HasBasis (A.IsCylindrical C T p) id := by
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hS hpS (hO.mem_nhds (hSO hpS))
  obtain ⟨f, ρ, hg, hall⟩ := h b₀ hpV hSK
  have H := b₀.isPushBox
  exact nhds_hasBasis_isCylindrical_of_slicePairs (causallyArcConnected hC)
    (H.isStaticChart.iso C hC) (H.core_subset (H.nhd_subset hpV).1) hpol hpS
    (isSided_of_isAcausal hA hC hS hac hach) hg hall

/-- **The push-offs of a compact `S` are such slices.** -/
theorem isSlicePair_of_isPushOff [T2Space M] (hC : C.toPrecausality = A.precausality) {S O : Set M}
    (hT : Nonempty (S ≃ₜ T)) {n : ℕ} {b : ℕ → PushBox A O} {r r' : ℕ → ℝ}
    (h : IsPushOff A C S n b r r') {X : Type} [MetricSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {f : X → ℝ} {ρ ε : ℝ}
    (hgr : ∀ q ∈ ball (e p) ρ, (e.symm q ∈ IsPushOff.top S n b r ↔ q.1 = f q.2 + ε) ∧
      (e.symm q ∈ IsPushOff.bot S n b r' ↔ q.1 = f q.2 - ε)) :
    IsSlicePair A C T e p f ρ ε (IsPushOff.bot S n b r') (IsPushOff.top S n b r) := by
  obtain ⟨t⟩ := hT
  refine ⟨h.isSpacelikeSurface_bot, h.isSpacelikeSurface_top,
    ⟨((stack (pushes b (-1)) r' n).image S).symm.trans t⟩,
    ⟨((stack (pushes b 1) r n).image S).symm.trans t⟩, h.disjoint.2.2, ?_,
    ⟨_, _, (h.sided_bot hC).1⟩, ⟨_, _, (h.sided_top hC).1⟩, fun q hq => (hgr q hq).2,
    fun q hq => (hgr q hq).1⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, ⟨z, hz, rfl⟩, C.lt_trans (h.bot_lt hz) (h.lt_top hz)⟩

/-- **The cylindrical neighbourhoods given by the push-offs of a compact Cauchy surface, with their
data.** `M` Hausdorff, `A` a particle structure at κ = −1, `C` its Causality, `S₀` a compact Cauchy
surface of record homeomorphic to `T`, `p ∈ S₀`, regular or on a particle; `O` open, `S₀ ⊆ O`, and `N` a
neighbourhood of `p`. There are a static chart `e` at `p`, a ball of radius `ρ` where `S₀` is the graph
of `f`, `r > 0` and `ε₁ > 0`, such that for every `0 < ε ≤ ε₁` there are slices `S₋`, `S₊` in `O`
(`IsSlicePair`) for which the tube `{d(y, a) < r, |t − f(y)| < ε}` is cylindrical, in `N`, and
`I^±(p) ∩ S± = ∂U ∩ I^±(p)` are the caps of the static chart. -/
theorem exists_isCylindrical_pushOff [T2Space M] (hA : A.IsParticleStructure) {S₀ : Set M}
    (hS : A.IsCauchySurfaceFor C S₀) (hK : IsCompact S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀)
    {O N : Set M} (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (f : X → ℝ) (ρ r ε₁ : ℝ), p ∈ e.source ∧
      Causal.ChartIso C (Causal.staticCausality X) e ∧ IsPolarAt (e p).2 ∧ IsGraphAt e S₀ p f ρ ∧
      0 < r ∧ 0 < ε₁ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → chartTube e f (e p).2 r ε ⊆ N ∧
        A.IsCylindrical C T p (chartTube e f (e p).2 r ε) ∧
        ∃ Sm Sp : Set M, Sm ⊆ O ∧ Sp ⊆ O ∧ IsSlicePair A C T e p f ρ ε Sm Sp ∧
          (C.Iplus ⊤ {p} ∩ Sp = chartCap e f (e p).2 r ε ∧
            frontier (chartTube e f (e p).2 r ε) ∩ C.Iplus ⊤ {p} = chartCap e f (e p).2 r ε) ∧
          (C.Iminus ⊤ {p} ∩ Sm = chartCapPast e f (e p).2 r ε ∧
            frontier (chartTube e f (e p).2 r ε) ∩ C.Iminus ⊤ {p} =
              chartCapPast e f (e p).2 r ε) := by
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S₀ ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hSs hp (hO'o.mem_nhds (hSO' hp))
  obtain ⟨n, b, f, ρ, ε₀, -, -, hε₀, -, hg, hall⟩ := exists_isPushOff hA hC hSs hac hach hK hO'o
    hSO' inter_subset_right b₀ hp hpV hSK
  have H := b₀.isPushBox
  have hpe := H.core_subset (H.nhd_subset hpV).1
  have hiso := H.isStaticChart.iso C hC
  haveI := hpol.locallyCompactSpace
  obtain ⟨r, hr, ε₁, hε₁, hsize⟩ := exists_chartTube_subset hpe hp hg hN
  refine ⟨b₀.X, _, _, b₀.e, f, ρ, r, min ε₀ ε₁, hpe, hiso, hpol, hg, hr, lt_min hε₀ hε₁,
    fun ε hε hεle => ?_⟩
  obtain ⟨hsz, hsub⟩ := hsize ε hε (hεle.trans (min_le_right _ _))
  obtain ⟨s, s', -, -, -, hP, hgr⟩ := hall ε hε (hεle.trans (min_le_left _ _)) 1 one_pos
  have hSS : IsSlicePair A C T b₀.e p f ρ ε (IsPushOff.bot S₀ n b s') (IsPushOff.top S₀ n b s) :=
    isSlicePair_of_isPushOff hC hT hP hgr
  obtain ⟨h1, h2, h3⟩ := isCylindrical_chartTube (causallyArcConnected hC) hiso hpe hpol hp hs hg
    hSS hsz
  exact ⟨hsub, h1, _, _, (hP.bot_subset hSO').trans inter_subset_left,
    (hP.top_subset hSO').trans inter_subset_left, hSS, h2, h3⟩

/-- **Cylindrical neighbourhoods form a fundamental family** at every point `p`, regular or on a
particle, of a compact Cauchy surface of record `S₀ ≃ₜ T` of a Hausdorff particle structure at
κ = −1 (BBS § 7.2, `bbsrem:itemize_spacelike_slice_through`, first bullet, for a compact slice). -/
theorem nhds_hasBasis_isCylindrical [T2Space M] (hA : A.IsParticleStructure) {S₀ : Set M}
    (hS : A.IsCauchySurfaceFor C S₀) (hK : IsCompact S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (A.IsCylindrical C T p) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨U, hU, hUN⟩ => mem_of_superset hU.mem_nhds hUN⟩⟩
  obtain ⟨X, _, _, e, f, ρ, r, ε₁, -, -, -, -, -, hε₁, hall⟩ :=
    exists_isCylindrical_pushOff hA hS hK hT hp isOpen_univ (subset_univ _) hN
  obtain ⟨h1, h2, -⟩ := hall ε₁ hε₁ le_rfl
  exact ⟨_, h2, h1⟩

/-! ## 8. An instance -/

/-- **Instance**: the Fuchsian spacetime `ℝ × S` of the hyperbolic cone sphere `S` with three cone
points of angle `π/2`, its compact Cauchy surface `S₀ = {0} × S`, homeomorphic to `S`, a point `p` of `S₀`
on a particle and a regular point `q` of `S₀`: all the hypotheses of `nhds_hasBasis_isCylindrical` at
once, at both, and its conclusion. -/
theorem nhds_hasBasis_isCylindrical_instance :
    ∃ (S : Type) (_ : TopologicalSpace S) (A : SingularKStructure (-1) (ℝ × S))
      (C : Causal.Causality (ℝ × S)) (S₀ : Set (ℝ × S)) (p q : ℝ × S),
      (T2Space (ℝ × S) ∧ A.IsParticleStructure ∧ A.IsCauchySurfaceFor C S₀ ∧ IsCompact S₀ ∧
        Nonempty (S₀ ≃ₜ S)) ∧
      (p ∈ S₀ ∧ p ∈ A.sing ∧ (𝓝 p).HasBasis (A.IsCylindrical C S p) id) ∧
      (q ∈ S₀ ∧ q ∉ A.sing ∧ (𝓝 q).HasBasis (A.IsCylindrical C S q) id) := by
  obtain ⟨t, -⟩ := exists_hypTriangle (fun _ => Real.pi / 4) (fun _ => by positivity)
    (by linarith [Real.pi_pos])
  obtain ⟨-, -, -, hsing, -, -, -, hC⟩ := t.fuchsK_cauchyClass
  have hrec := t.coneStructure.toPrecausality_staticCausality t.isConeMetric
  have hCS := ((hC _ hrec).2.2.2.1 0).1
  have hhom : Nonempty ({x : ℝ × t.HypDouble | x.1 = 0} ≃ₜ t.HypDouble) := ⟨levelHomeomorph 0⟩
  have hp : ((0 : ℝ), t.vertex 0) ∈ t.coneStructure.fuchsK.sing := by
    rw [hsing]; exact ⟨trivial, 0, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : t.HypDouble, y ∉ range t.vertex := by
    obtain ⟨R₀, hR₀, hB⟩ := t.coneStructure.toUnorientedHypConeStructure.exists_ball_homeomorph_complex
      t.isConeMetric (x := t.vertex 0) hp.2
    obtain ⟨w⟩ := hB R₀ hR₀ le_rfl
    haveI : Infinite (ball (t.vertex 0) R₀) := w.toEquiv.infinite_iff.2 inferInstance
    obtain ⟨y, -, hy⟩ := (infinite_coe_iff.1 this).exists_notMem_finite (finite_range t.vertex)
    exact ⟨y, hy⟩
  refine ⟨t.HypDouble, inferInstance, t.coneStructure.fuchsK, Causal.staticCausality t.HypDouble,
    {x | x.1 = 0}, (0, t.vertex 0), (0, y), ⟨inferInstance, t.fuchsK_isParticleStructure, hCS,
      t.isCompact_level 0, hhom⟩, ⟨rfl, hp, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
  · exact nhds_hasBasis_isCylindrical t.fuchsK_isParticleStructure hCS (t.isCompact_level 0) hhom rfl
  · rw [hsing]; exact fun h => hy h.2
  · exact nhds_hasBasis_isCylindrical t.fuchsK_isParticleStructure hCS (t.isCompact_level 0) hhom rfl

/-- **The hyperbolic cone has polar coordinates about its apex** (for the instance below). -/
theorem isPolarAt_hypApex {α : ℝ} [Fact (0 < α)] :
    IsPolarAt (HypPlaneCone.apex : HypPlaneCone α) := by
  refine ⟨HypPlaneCone.polarHomeo, HypPlaneCone.polarHomeo_apex, fun v s s' h0 h1 => ?_⟩
  have hsymm0 : (HypPlaneCone.polarHomeo (α := α)).symm 0 = HypPlaneCone.apex := by
    rw [← HypPlaneCone.polarHomeo_apex (α := α), Homeomorph.symm_apply_apply]
  rcases h0.eq_or_lt with rfl | h0
  · rw [zero_smul, hsymm0, dist_self, zero_add]
  by_cases hv : v = 0
  · subst hv
    rw [smul_zero, smul_zero, hsymm0, dist_self, add_zero]
  obtain ⟨p, hp⟩ := HypPlaneCone.mk_surjective ((HypPlaneCone.polarHomeo (α := α)).symm v)
  have hpv : HypPlaneCone.polarMap (HypPlaneCone.mk p) = v := by
    rw [hp, ← HypPlaneCone.polarHomeo_apply, Homeomorph.apply_symm_apply]
  have hr : 0 < p.r := p.r_nonneg.lt_of_ne fun h => hv (by
    rw [← hpv, ← norm_eq_zero, HypPlaneCone.norm_polarMap, HypPlaneCone.rad_mk, ← h])
  rw [HypPlaneCone.polarMap_mk hr] at hpv
  have hray : ∀ u : ℝ, 0 < u → ∃ q : HypPlaneConePoint α, q.r = u * p.r ∧
      q.θ = p.θ ∧ (HypPlaneCone.polarHomeo (α := α)).symm (u • v) = HypPlaneCone.mk q := by
    intro u hu
    have hpos : 0 < u * p.r := mul_pos hu hr
    refine ⟨⟨u * p.r, p.θ, hpos.le⟩, rfl, rfl, ?_⟩
    rw [Homeomorph.symm_apply_eq, HypPlaneCone.polarHomeo_apply, HypPlaneCone.polarMap_mk hpos,
      ← hpv]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  obtain ⟨q, hq1, hq2, hq3⟩ := hray s h0
  obtain ⟨q', hq1', hq2', hq3'⟩ := hray s' (h0.trans_le h1)
  have hle : q.r ≤ q'.r := by rw [hq1, hq1']; exact mul_le_mul_of_nonneg_right h1 hr.le
  rw [hq3, hq3']
  have e1 : dist HypPlaneCone.apex (HypPlaneCone.mk q) = q.r := HypPlaneCone.rad_mk q
  have e2 : dist HypPlaneCone.apex (HypPlaneCone.mk q') = q'.r := HypPlaneCone.rad_mk q'
  have e3 : dist (HypPlaneCone.mk q) (HypPlaneCone.mk q') = |q.r - q'.r| := by
    rw [HypPlaneCone.dist_mk, HypPlaneConePoint.dist_def, hq2, hq2', angDist_self, hypLaw_zero]
  rw [e1, e2, e3, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  ring

/-- **Instance without compactness**: the static spacetime `ℝ × HypPlaneCone θ` of the hyperbolic plane
with one cone point of angle `θ`, `S₀ = {t = 0}`, which is not compact, `S± = {t = ±ε}`, the identity
chart, `f = 0`: all the hypotheses of `nhds_hasBasis_isCylindrical_of_slicePairs` at the point
`(0, apex)` of the particle, and its conclusion. -/
theorem nhds_hasBasis_isCylindrical_of_slicePairs_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let e := OpenPartialHomeomorph.refl (ℝ × HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    (C.CausallyArcConnected ∧ Causal.ChartIso C (Causal.staticCausality (HypPlaneCone θ)) e ∧
      IsPolarAt (e p).2 ∧ p ∈ S₀ ∧ p ∈ A.sing ∧ IsSided C S₀ (C.Iminus ⊤ S₀) (C.Iplus ⊤ S₀) ∧
      IsGraphAt e S₀ p (fun _ => 0) 1 ∧ ¬ IsCompact S₀ ∧
      ∀ ε > 0, IsSlicePair A C (HypPlaneCone θ) e p (fun _ => 0) 1 ε {x | x.1 = -ε} {x | x.1 = ε}) ∧
    (𝓝 p).HasBasis (A.IsCylindrical C (HypPlaneCone θ) p) id := by
  intro A C e S₀ p
  have hM := HypPlaneCone.isConeMetric_self θ
  have hA : A.IsParticleStructure := (HypPlaneCone.selfConeStructure θ).fuchsK_isParticleStructure
  have hC : C.toPrecausality = A.precausality :=
    (HypPlaneCone.selfConeStructure θ).toPrecausality_staticCausality hM
  have hsided : ∀ c : ℝ, IsSided C {x : ℝ × HypPlaneCone θ | x.1 = c}
      (C.Iminus ⊤ {x | x.1 = c}) (C.Iplus ⊤ {x | x.1 = c}) := fun c => by
    obtain ⟨-, h1, -, h2, h3, -⟩ :=
      (HypPlaneCone.selfConeStructure θ).isCauchySurfaceFor_level hM hC c
    exact isSided_of_isAcausal hA hC h1 h2 h3
  have hpol : IsPolarAt (e p).2 := isPolarAt_hypApex
  have hg : IsGraphAt e S₀ p (fun _ => 0) 1 := ⟨one_pos, fun _ _ => trivial, fun _ _ => Iff.rfl,
    fun y _ y' _ hne => by simpa using hne⟩
  have hpair : ∀ ε > 0, IsSlicePair A C (HypPlaneCone θ) e p (fun _ => 0) 1 ε
      {x | x.1 = -ε} {x | x.1 = ε} := fun ε hε =>
    { spacelike_past := (HypPlaneCone.selfConeStructure θ).fuchsK_isSpacelikeSurface_level hM _
      spacelike_future := (HypPlaneCone.selfConeStructure θ).fuchsK_isSpacelikeSurface_level hM _
      homeo_past := ⟨levelHomeomorph _⟩
      homeo_future := ⟨levelHomeomorph _⟩
      disjoint := disjoint_left.2 fun x h1 h2 => by
        have h1 : x.1 = -ε := h1
        have h2 : x.1 = ε := h2
        linarith
      past_subset := fun x hx => by
        have hx : x.1 = -ε := hx
        refine ⟨(ε, x.2), rfl, Causal.staticCausality.lt_top_iff.2 ?_⟩
        rw [dist_self, hx]; linarith
      sided_past := ⟨_, _, hsided _⟩
      sided_future := ⟨_, _, hsided _⟩
      graph_past := fun q _ => by
        show q.1 = -ε ↔ q.1 = 0 - ε
        rw [zero_sub]
      graph_future := fun q _ => by
        show q.1 = ε ↔ q.1 = 0 + ε
        rw [zero_add] }
  have hnc : ¬ IsCompact S₀ := fun h => by
    haveI : CompactSpace S₀ := isCompact_iff_compactSpace.1 h
    have E : S₀ ≃ₜ ℂ := (levelHomeomorph (0 : ℝ)).trans HypPlaneCone.polarHomeo
    haveI : CompactSpace ℂ := E.compactSpace
    exact noncompact_univ ℂ isCompact_univ
  have hiso : Causal.ChartIso C (Causal.staticCausality (HypPlaneCone θ)) e := Causal.chartIso_refl C
  have hac : C.CausallyArcConnected := Causal.staticCausality.causallyArcConnected
  exact ⟨⟨hac, hiso, hpol, rfl, ⟨trivial, rfl⟩, hsided 0, hg, hnc, hpair⟩,
    nhds_hasBasis_isCylindrical_of_slicePairs (S := S₀) hac hiso trivial hpol rfl
      (hsided 0) hg
      fun δ hδ => ⟨δ, hδ, le_rfl, _, _, hpair δ hδ⟩⟩

end Compact

end GX.CylindricalCaps
