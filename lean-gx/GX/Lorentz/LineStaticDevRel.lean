import GX.Lorentz.LineStaticCausal
import GX.BBS.FutPastConverseAll
import GX.BBS.FutPastLine
import GX.BBS.LineChronal

/-!
# BBS § 6, the developed relations at a line point of `e(𝔢(L))` in static coordinates (`κ = −1`, `L` time-like): the curves of record of the model are its model curves, two charts differ by an element of `Γ_p`, every developed value of a regular point is a `Γ_p`-translate of its frame value, and on a common window about a line point the developed relations are the static ones

Target `T-bbs-s6-line-static-devrel` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N39 § 1, N38 § 5; DEC-213,
DEC-214). Imports the strict `GX.Lorentz.LineStaticCausal`, `GX.BBS.FutPastConverseAll`,
`GX.BBS.FutPastLine` and `GX.BBS.LineChronal` only. **0 `sorry`**, standard axioms only.

> Step (i) is a packaging lemma, `A.IsCurve R γ ↔ Δ.IsCurve κ R γ` for `A` the model's own
> structure. […] The first lemma of the target is therefore a `Γ_p` refinement of
> `exists_kLin_of_mem_atlas`. The frame value must then be shown to be one developed value up to
> `Γ_p`, through `isIso_regChart`'s construction from `eventually_kChart_lift`. Two line points
> are related by `KLe` (resp. `KLt`) iff `θ₁ ≤ θ₂` (resp. `<`), for `|θ₂ − θ₁| < π`. […] Both
> directions need a neighbourhood `O` of the line point on which every pair satisfies
> `|t − θ| < π/2`, the hypothesis of `kle_lineVal_iff_static`. One choice is the preimage under
> the static chart of `(θ − η, θ + η) × B(apex, η)`, with `η ≤ π/8`, inside the ball.
> (N39 § 1)

## Main declarations

In the model `e(𝔢(L))` of a `(Γ_p, ℓ(p))`-circle `C` with development data `Δ`:

* **(a) The curves of record of the model** —
  `GX.GammaLinkCircle.DevData.isCurve_kSuspStructure_iff`: for every `κ` and every
  `G_κ`-invariant `R`, `(Δ.liftedSusp.kSuspStructure κ).IsCurve R γ ↔ Δ.IsCurve κ R γ`
  (`IsIso.isCurve_model_all` and `isCurve_of_model` at the identity).
* **(b) The `Γ_p` refinement** — `…DevData.liftedAtlas_compatible_gammaP` (two lifted charts
  change their lifts by one `g ∈ Γ_p` near a common point) and
  **`…DevData.exists_gammaP_of_mem_atlas`** (two charts of the lifted atlas differ at a common
  point by `diag(1, g)`, `g ∈ Γ_p`, every `κ`). For a time-like line and angle data
  `A : Δ.PushAngle`, `κ = −1`: `…PushAngle.exists_gammaP_regChart` (in every chart, the value of
  a point of a sector chart is `diag(1, g)` of its frame value `diag(1, F) π(regChart z)`,
  `g ∈ Γ_p`), `…PushAngle.isDevVal_regChart` (every developed value is such a translate) and
  `…PushAngle.exists_isDevVal_regChart` (one is a developed value); `…notMem_sing_of_mem_regChart`,
  `…exists_mem_regChart_source` (every regular point of the ball is in a sector chart).
* **(c) The developed relations at a line point** — model-free in the model:
  `…DevData.devRel_line_left_iff`, `…devRel_line_right_iff` (a line point against a point whose
  developed values are the `Γ_p`-translates of one value `v`: the relation of `lineVal` with
  `v`), `…devRel_line_line_iff`. In static coordinates: `GX.klt_adsCoverMap_axis_iff`,
  `GX.klt_adsCoverMap_to_axis_iff` (the strict forms of `kle_adsCoverMap_axis_iff`),
  `GX.kle_cos_sin_iff` (the causal relation along the time-like geodesic),
  `…PushAngle.klt_lineVal_iff_static` (the `KLt` form of `kle_lineVal_iff_static`), and
  **`…PushAngle.devRel_singLine_reg_iff`**: for a regular `z` of the ball with
  `|t(z) − θ_p(s)| < π/2`, `DevRel (KLe) (singLine s) z ↔ d(apex, x(z)) ≤ t(z) − θ_p(s)`, the
  reverse order with `θ_p(s) − t(z)`, and the `KLt` forms with `<`;
  **`…PushAngle.devRel_singLine_singLine_iff`**: `KLe ↔ θ₁ ≤ θ₂`, `KLt ↔ θ₁ < θ₂` for
  `|θ₂ − θ₁| < π`.
* **(d) The common window** — `…PushAngle.lineWin y η`: the points of the ball whose static
  coordinates lie in `(t(y) − η, t(y) + η) × B(x(y), η)` (for a line point `x(y)` is the apex),
  an open set containing `y`, inside `Susp.ball ε` (an `Opens`; `…mem_lineWin_self`,
  `…lineWin_subset_ball`, `…abs_sub_lt_of_mem_lineWin`); and
  **`…PushAngle.devRel_iff_static_of_mem_lineWin`**: for `η ≤ π/4` and two points of the window
  one of which is on the line, `DevRel (KLe) a b ↔ d(x(a), x(b)) ≤ t(b) − t(a)` and
  `DevRel (KLt) a b ↔ d(x(a), x(b)) < t(b) − t(a)` — the static relations of
  `Causal.staticCausality H_α` at a pair of points (`…PushAngle.devRel_iff_static`, the same on
  every pair of the ball with `|t(b) − t(a)| < π/2`).
* **Instance** — `GX.GammaLinkCircle.DevData.exists_lineStaticDevRel_instance`.

## Hypothesis checklist

| N39 § 1 / the target | here |
|---|---|
| (a) `A.IsCurve R γ ↔ Δ.IsCurve κ R γ`, every invariant `R` | ✓ every `κ` |
| (b) two charts differ by an element of `Γ_p` | ✓ every `κ`, not only near the line |
| (b) the frame value is a developed value up to `Γ_p` | ✓ both directions: every developed value is `g ·` frame, and one is |
| (c) `|t(z) − θ_p(s)| < π/2`, `z` regular in the ball | ✓ carried (the ball needs no smallness beyond the chart's) |
| (c) line–line, `|θ₂ − θ₁| < π` | ✓ carried |
| (d) `η ≤ π/8` | ⚠ weakened to `η ≤ π/4` (every pair of the window has `|t(b) − t(a)| < 2η ≤ π/2`); centred at any point `y` of the ball |
| (d) line points of the window read at `(θ_p(s), apex)` | ⚠ strengthened (dischargeable by `exists_lineStatic_radius'`): under `cos θ_p(s) ≥ 0` on the line points of the ball, the third clause of `exists_lineStatic_radius'` |

## SCOPE (disclosed)

* **(a) Not here**: the two directions of the comparison on the window (T-bbs-s6-line-static-forward,
  T-bbs-s6-line-static-converse) and the assembly `exists_isoNear_line` (T-bbs-s6-line-time).
* **(b) The converse of `isDevVal_regChart`** (every `Γ_p`-translate of the frame value is a
  developed value) is not stated; only one is needed (`exists_isDevVal_regChart`), since
  `DevRel` quantifies over the developed values.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## The local relations along the time-like geodesic and from the axis -/

/-- **The causal relation along the time-like geodesic `a ↦ (cos a, sin a e)`**: for
`|b − a| < π`, `KLe (−1)` holds iff `a ≤ b`. -/
theorem kle_cos_sin_iff {e : 𝕄} (he : 0 < e.1) (hq : Causal.Flat.minkQ e = -1) {a b : ℝ}
    (hab : |b - a| < Real.pi) :
    KLe (-1) ((Real.cos a, Real.sin a • e) : KAmb 2) (Real.cos b, Real.sin b • e) ↔ a ≤ b := by
  have hB : Causal.Flat.minkB e e = -1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hq
  have hmem : ∀ c : ℝ, ((Real.cos c, Real.sin c • e) : KAmb 2) ∈ kModel (-1) 2 := fun c => by
    show kForm (-1) ((Real.cos c, Real.sin c • e) : KAmb 2) = 1
    simp only [kForm, Causal.Flat.minkQ_smul, hq]
    linear_combination Real.sin_sq_add_cos_sq c
  rw [kle_neg_one_iff (hmem a) (hmem b)]
  have hP : kPolar (-1) ((Real.cos a, Real.sin a • e) : KAmb 2) (Real.cos b, Real.sin b • e) =
      Real.cos (b - a) := by
    simp only [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hB,
      Real.cos_sub]
    ring
  have hT : adsTime ((Real.cos a, Real.sin a • e) : KAmb 2) (Real.cos b, Real.sin b • e) =
      Real.sin (b - a) * e.1 := by
    simp only [adsTime, Prod.smul_fst, smul_eq_mul, Real.sin_sub]
    ring
  rw [hP, hT]
  have hb := abs_lt.1 hab
  have hc : -1 < Real.cos (b - a) := by
    have hh : 0 < Real.cos ((b - a) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e2 : Real.cos (b - a) = 2 * Real.cos ((b - a) / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [e2]; nlinarith
  constructor
  · rintro ⟨-, -, h3⟩
    have hs : 0 ≤ Real.sin (b - a) := nonneg_of_mul_nonneg_left h3 he
    by_contra hn
    rw [not_le] at hn
    have := Real.sin_neg_of_neg_of_neg_pi_lt (show b - a < 0 by linarith) (by linarith)
    linarith
  · intro hle
    exact ⟨hc, Real.cos_le_one _, mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) he.le⟩

/-- **The chronological relation from the axis, in static coordinates**: for `|t − θ| < π/2`,
`KLt (−1) (π(θ, 0)) (π(t, tan σ e^{iφ}))` iff `σ < t − θ`. -/
theorem klt_adsCoverMap_axis_iff {θ t σ φ : ℝ} (h : |t - θ| < Real.pi / 2) (h0 : 0 ≤ σ)
    (h1 : σ < Real.pi / 2) :
    KLt (-1) (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2))))
      (adsCoverMap (AdSCover.mk t (polarVec σ φ))) ↔ σ < t - θ := by
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hct : 0 < Real.cos (t - θ) := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩
  rw [klt_neg_one_iff (adsCoverMap_mem _) (adsCoverMap_mem _)]
  have hR0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
  have hpol : kPolar (-1) (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2))))
      (adsCoverMap (AdSCover.mk t (polarVec σ φ))) = Real.cos (t - θ) / Real.cos σ := by
    simp only [kPolar, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Causal.Flat.minkB, inner_zero_left, Real.cos_sub]
    field_simp
    ring
  have hads : adsTime (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2))))
      (adsCoverMap (AdSCover.mk t (polarVec σ φ))) = Real.sin (t - θ) / Real.cos σ := by
    simp only [adsTime, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Real.sin_sub]
    field_simp
  rw [hpol, hads]
  constructor
  · rintro ⟨-, h2, h3⟩
    have hs : 0 < Real.sin (t - θ) := by
      have := mul_pos h3 hc; rwa [div_mul_cancel₀ _ hc.ne'] at this
    have ht0 : 0 ≤ t - θ := by
      by_contra hn
      rw [not_le] at hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [(abs_lt.1 h).1, Real.pi_pos])
      linarith
    have hcos : Real.cos (t - θ) < Real.cos σ := by rwa [div_lt_one hc] at h2
    by_contra hn
    rw [not_lt] at hn
    have := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) hn
    linarith
  · intro hlt
    refine ⟨by have := div_pos hct hc; linarith, ?_, div_pos ?_ hc⟩
    · rw [div_lt_one hc]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [(abs_lt.1 h).2, Real.pi_pos]) hlt
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.1 h).2, Real.pi_pos])

/-- The same, the axis point last: `KLt (−1) (π(t, tan σ e^{iφ})) (π(θ, 0))` iff `σ < θ − t`. -/
theorem klt_adsCoverMap_to_axis_iff {θ t σ φ : ℝ} (h : |t - θ| < Real.pi / 2) (h0 : 0 ≤ σ)
    (h1 : σ < Real.pi / 2) :
    KLt (-1) (adsCoverMap (AdSCover.mk t (polarVec σ φ)))
      (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2)))) ↔ σ < θ - t := by
  have h' : |θ - t| < Real.pi / 2 := by rw [abs_sub_comm]; exact h
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hct : 0 < Real.cos (θ - t) := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h').1, (abs_lt.1 h').2⟩
  rw [klt_neg_one_iff (adsCoverMap_mem _) (adsCoverMap_mem _)]
  have hR0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
  have hpol : kPolar (-1) (adsCoverMap (AdSCover.mk t (polarVec σ φ)))
      (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2)))) =
      Real.cos (θ - t) / Real.cos σ := by
    simp only [kPolar, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Causal.Flat.minkB, inner_zero_right, Real.cos_sub]
    field_simp
    ring
  have hads : adsTime (adsCoverMap (AdSCover.mk t (polarVec σ φ)))
      (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2)))) =
      Real.sin (θ - t) / Real.cos σ := by
    simp only [adsTime, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Real.sin_sub]
    field_simp
  rw [hpol, hads]
  constructor
  · rintro ⟨-, h2, h3⟩
    have hs : 0 < Real.sin (θ - t) := by
      have := mul_pos h3 hc; rwa [div_mul_cancel₀ _ hc.ne'] at this
    have ht0 : 0 ≤ θ - t := by
      by_contra hn
      rw [not_le] at hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [(abs_lt.1 h').1, Real.pi_pos])
      linarith
    have hcos : Real.cos (θ - t) < Real.cos σ := by rwa [div_lt_one hc] at h2
    by_contra hn
    rw [not_lt] at hn
    have := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) hn
    linarith
  · intro hlt
    refine ⟨by have := div_pos hct hc; linarith, ?_, div_pos ?_ hc⟩
    · rw [div_lt_one hc]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [(abs_lt.1 h').2, Real.pi_pos]) hlt
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [(abs_lt.1 h').2, Real.pi_pos])

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-! ## (a) The curves of record of the model -/

/-- **(a) The curves of record of `e(𝔢(L))` are its model curves**: for every `κ` and every
`G_κ`-invariant relation `R`. -/
theorem isCurve_kSuspStructure_iff {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {γ : ℝ → Susp (BiSusp L)} :
    (Δ.liftedSusp.kSuspStructure κ).IsCurve R γ ↔ Δ.IsCurve κ R γ := by
  have hφ := (Δ.liftedSusp.kSuspStructure κ).isIso_refl
  refine ⟨fun hγ => ?_, fun hγ => ?_⟩
  · exact SingularChartStructure.IsIso.isCurve_model_all hφ hR hγ (fun _ _ => trivial)
  · exact SingularChartStructure.isCurve_of_model hφ hR hγ (fun _ _ => trivial)

/-! ## (b) The `Γ_p` refinement -/

/-- **The lifts of `𝔢(L)` change by one element of `Γ_p`** near every common point (the
`Γ_p` form of `liftedAtlas_compatible`). -/
theorem liftedAtlas_compatible_gammaP {a b : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedAtlas)
    (hb : b ∈ Δ.liftedAtlas) {x : BiSusp L} (hx : x ∈ a.chart.source ∩ b.chart.source) :
    ∃ g : GammaP C.pt, ∀ᶠ y in 𝓝 x,
      b.lift y = (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)) (a.lift y) := by
  obtain ⟨c, W, hW, hl, rfl⟩ := ha
  obtain ⟨c', W', hW', hl', rfl⟩ := hb
  obtain ⟨⟨q, hq, rfl⟩, ⟨q', hq', hqq'⟩⟩ := hx
  have hqe : q' = q := BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ ⟨trivial, hq.2⟩ hqq'
  rw [hqe] at hq'
  obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
  obtain ⟨s', hs', A', hA'⟩ := hl' q.1 hq'.1
  obtain ⟨n, hn⟩ := Δ.periodic.fiber s s' (hs.trans hs'.symm)
  set g : GammaP C.pt := A' * Δ.hol ^ n * A⁻¹ with hg
  have hev : ∀ᶠ s'' in 𝓝 s, W' (Δ.E s'') =
      ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s'')) := by
    have hA'' : ∀ᶠ s'' in 𝓝 s, W' (Δ.E (s'' + n)) =
        ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (s'' + n)) := by
      have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
        rw [hn]
        exact (continuous_add_const _).tendsto s
      exact ht.eventually hA'
    filter_upwards [hA, hA''] with s'' h1 h2
    rw [show W' (Δ.E s'') = W' (Δ.E (s'' + n)) by rw [Δ.periodic.add_int], h2,
      Δ.vlift_add_int n s'', h1, hg, gammaP_coe_mul_apply, gammaP_coe_mul_apply,
      gammaP_coe_inv_apply]
  have hevσ : ∀ᶠ σ'' in 𝓝 q.1, W' σ'' = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := by
    rw [← hs]
    exact Δ.eventually_of_eventually_E hev
  refine ⟨g, ?_⟩
  rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
  have hσ' : ∀ᶠ q'' in 𝓝 q, W' q''.1 = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W q''.1) :=
    continuous_fst.continuousAt.eventually hevσ
  filter_upwards [hσ'] with q'' h2
  have hBp : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := g.2
  show arcVec C.pt (W' q''.1) q''.2 =
    ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (W q''.1) q''.2)
  rw [h2]
  simp only [arcVec, map_add, map_smul, hBp]

/-- **(b) Two charts of the lifted atlas differ at a common point by `diag(1, g)`, `g ∈ Γ_p`**
(the `Γ_p` refinement of `exists_kLin_of_mem_atlas`), every `κ`. -/
theorem exists_gammaP_of_mem_atlas {κ : ℝ}
    {e e' : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas)
    (he' : e' ∈ (Δ.liftedSusp.kSuspStructure κ).atlas)
    {y : Susp (BiSusp L)} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ∃ g : GammaP C.pt, (e' y : KAmb 2) =
      kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (e y : KAmb 2) := by
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := he'
  rw [LiftedChart.kConeChart_source] at hy hy'
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨q', hq', hqq'⟩ := hy'
  have hqe : q' = q := Susp.eq_of_mk_eq_of_pos hqq' hq'.2
  rw [hqe] at hq'
  obtain ⟨g, hg⟩ := Δ.liftedAtlas_compatible_gammaP ha hb ⟨hq.1, hq'.1⟩
  have hev := LiftedChart.kConeChart_eventually_eq κ hg hq.2
  refine ⟨g, ?_⟩
  rw [show Susp.mk q = Susp.mk (q.1, q.2) from rfl, hev.self_of_nhds]
  rfl

/-! ## (c) Developed relations at a line point, in the model -/

/-- **A line point against a point whose developed values are the `Γ_p`-translates of `v`**:
the developed relation is `R (lineVal y₁) v`. -/
theorem devRel_line_left_iff {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {y₁ y₂ : Susp (BiSusp L)} (h₁ : y₁ ∈ (Δ.liftedSusp.kSuspStructure κ).sing) {v : KAmb 2}
    (hv : ∀ q, Δ.IsDevVal κ y₂ q → ∃ g : GammaP C.pt,
      q = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) :
    Δ.DevRel κ R y₁ y₂ ↔ R (C.lineVal κ y₁) v := by
  have hl : Δ.IsDevVal κ y₁ (C.lineVal κ y₁) := Or.inr ⟨h₁, rfl⟩
  have hlM : C.lineVal κ y₁ ∈ kModel κ 2 := (IsDevVal.mem Δ hl).1
  have key : ∀ g : GammaP C.pt,
      R (C.lineVal κ y₁) (kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) ↔
        R (C.lineVal κ y₁) v := fun g => by
    have := hR (kLinGroup κ 2 (g : Causal.Flat.lorentz 2)) (C.lineVal κ y₁) v hlM
    rw [← this]
    show _ ↔ R (kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.lineVal κ y₁)) _
    rw [kLin_lineVal κ g]
    exact Iff.rfl
  have hdev : ∀ q, Δ.IsDevVal κ y₁ q → q = C.lineVal κ y₁ := fun q hq => by
    rcases hq with ⟨hn, -⟩ | ⟨-, rfl⟩
    · exact absurd h₁ hn
    · rfl
  obtain ⟨q₀, hq₀⟩ := Δ.exists_isDevVal κ y₂
  constructor
  · intro hrel
    obtain ⟨g, rfl⟩ := hv q₀ hq₀
    exact (key g).1 (hrel _ _ hl hq₀)
  · intro hr q₁ q₂ hq₁ hq₂
    rw [hdev q₁ hq₁]
    obtain ⟨g, rfl⟩ := hv q₂ hq₂
    exact (key g).2 hr

/-- The same, the line point last. -/
theorem devRel_line_right_iff {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {y₁ y₂ : Susp (BiSusp L)} (h₂ : y₂ ∈ (Δ.liftedSusp.kSuspStructure κ).sing) {v : KAmb 2}
    (hvM : v ∈ kModel κ 2)
    (hv : ∀ q, Δ.IsDevVal κ y₁ q → ∃ g : GammaP C.pt,
      q = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) :
    Δ.DevRel κ R y₁ y₂ ↔ R v (C.lineVal κ y₂) := by
  have hl : Δ.IsDevVal κ y₂ (C.lineVal κ y₂) := Or.inr ⟨h₂, rfl⟩
  have key : ∀ g : GammaP C.pt,
      R (kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) (C.lineVal κ y₂) ↔
        R v (C.lineVal κ y₂) := fun g => by
    have := hR (kLinGroup κ 2 (g : Causal.Flat.lorentz 2)) v (C.lineVal κ y₂) hvM
    rw [← this]
    show _ ↔ R _ (kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.lineVal κ y₂))
    rw [kLin_lineVal κ g]
    exact Iff.rfl
  have hdev : ∀ q, Δ.IsDevVal κ y₂ q → q = C.lineVal κ y₂ := fun q hq => by
    rcases hq with ⟨hn, -⟩ | ⟨-, rfl⟩
    · exact absurd h₂ hn
    · rfl
  obtain ⟨q₀, hq₀⟩ := Δ.exists_isDevVal κ y₁
  constructor
  · intro hrel
    obtain ⟨g, rfl⟩ := hv q₀ hq₀
    exact (key g).1 (hrel _ _ hq₀ hl)
  · intro hr q₁ q₂ hq₁ hq₂
    rw [hdev q₂ hq₂]
    obtain ⟨g, rfl⟩ := hv q₁ hq₁
    exact (key g).2 hr

/-- Two line points: the developed relation is that of their developments. -/
theorem devRel_line_line_iff {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {y₁ y₂ : Susp (BiSusp L)}
    (h₁ : y₁ ∈ (Δ.liftedSusp.kSuspStructure κ).sing)
    (h₂ : y₂ ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    Δ.DevRel κ R y₁ y₂ ↔ R (C.lineVal κ y₁) (C.lineVal κ y₂) := by
  have hdev : ∀ y, y ∈ (Δ.liftedSusp.kSuspStructure κ).sing → ∀ q, Δ.IsDevVal κ y q →
      q = C.lineVal κ y := fun y hy q hq => by
    rcases hq with ⟨hn, -⟩ | ⟨-, rfl⟩
    · exact absurd hy hn
    · rfl
  refine ⟨fun hrel => hrel _ _ (Or.inr ⟨h₁, rfl⟩) (Or.inr ⟨h₂, rfl⟩), fun hr q₁ q₂ hq₁ hq₂ => ?_⟩
  rw [hdev _ h₁ q₁ hq₁, hdev _ h₂ q₂ hq₂]
  exact hr

/-- **(c) Two points of a time-like line**: `KLe ↔ θ₁ ≤ θ₂` and `KLt ↔ θ₁ < θ₂`, `θ = θ_p` the
proper time, for `|θ₂ − θ₁| < π`. -/
theorem devRel_singLine_singLine_iff (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s₁ s₂ : ℝ}
    (hθ : |lineTheta (C.pt : 𝕄) s₂ - lineTheta (C.pt : 𝕄) s₁| < Real.pi) :
    haveI := C.nonempty
    (Δ.DevRel (-1) (KLe (-1)) (singLine L s₁) (singLine L s₂) ↔
        lineTheta (C.pt : 𝕄) s₁ ≤ lineTheta (C.pt : 𝕄) s₂) ∧
      (Δ.DevRel (-1) (KLt (-1)) (singLine L s₁) (singLine L s₂) ↔
        lineTheta (C.pt : 𝕄) s₁ < lineTheta (C.pt : 𝕄) s₂) := by
  haveI := C.nonempty
  have hsing : ∀ x : ℝ, singLine L x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun x => by
    rw [Δ.kSuspStructure_sing_eq]; exact mem_range_self x
  have he := isFutureTimelike_lineUnit hQ
  rw [Δ.devRel_line_line_iff (hsing s₁) (hsing s₂), Δ.devRel_line_line_iff (hsing s₁) (hsing s₂),
    C.lineVal_singLine_neg_one hQ, C.lineVal_singLine_neg_one hQ,
    kle_cos_sin_iff he.1.1 he.2 hθ, klt_cos_sin_iff he.1.1 he.2]
  refine ⟨Iff.rfl, ⟨fun hs => ?_, fun hlt => ?_⟩⟩
  · have hb := abs_lt.1 hθ
    by_contra hn
    rw [not_lt] at hn
    rcases hn.lt_or_eq with hn | hn
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (show lineTheta (C.pt : 𝕄) s₂ -
        lineTheta (C.pt : 𝕄) s₁ < 0 by linarith) (by linarith)
      linarith
    · rw [hn, sub_self, Real.sin_zero] at hs; exact lt_irrefl _ hs
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.1 hθ).2])

namespace PushAngle

variable {Δ} (A : Δ.PushAngle)

section Reg

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)

/-- **(b) In every chart, the value of a point of a sector chart is a `Γ_p`-translate of its frame
value** `diag(1, F) π(regChart z)`. -/
theorem exists_gammaP_regChart {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4) (hδ2 : δ ≤ 2 * Real.pi / 4)
    {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source)
    {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel (-1) 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas) (hze : z ∈ e.source) :
    ∃ g : GammaP C.pt, (e z : KAmb 2) = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z))) := by
  set Γ := A.regChart h hT φ₀ δ hδα hδ2 with hΓ
  let X : Γ.source → ℝ × ℝ × ℝ := fun w => A.regCoord h hT φ₀ w.1
  have hX : Continuous X :=
    (A.continuousOn_regCoord h hT φ₀ δ hδα hδ2).restrict
  have hpt : ∀ w : Γ.source, A.pt (X w) = w.1 := fun w => A.pt_regCoord h hT φ₀ δ hδα hδ2 w.2
  obtain ⟨g, hg⟩ := eventually_kChart_lift (Δ := Δ) (κ := -1) he
    (ŝ := fun w => A.s (X w)) (A.continuous_s.comp hX)
    (τ := fun w => ⟨upAngle (A.α (X w)) (A.β (X w)), upAngle_mem _ _⟩)
    (ρ := fun w => Real.toNNReal √(A.α (X w) ^ 2 + A.β (X w) ^ 2)) (x₀ := ⟨z, hz⟩)
    (by show A.pt (X ⟨z, hz⟩) ∈ e.source; rw [hpt]; exact hze)
  refine ⟨g, ?_⟩
  set w : Γ.source := ⟨z, hz⟩ with hwdef
  have hw' : (e (A.pt (X w)) : KAmb 2) = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kStraight (-1) (((Real.toNNReal √(A.α (X w) ^ 2 + A.β (X w) ^ 2) : ℝ≥0) : ℝ) •
        arcVec C.pt (Δ.vlift (A.s (X w))) (upAngle (A.α (X w)) (A.β (X w))))) := hg.self_of_nhds
  rw [hpt] at hw'
  show (e w.1 : KAmb 2) = _
  rw [hw']
  congr 1
  obtain ⟨ht, hσ0, hσ1⟩ := A.regChart_bounds h hT φ₀ δ hδα hδ2 w.2
  have hρ : 0 < (X w).2.1 := Real.tan_pos_of_pos_of_lt_pi_div_two hσ0 hσ1
  have hstat := A.pushGr_M_static (φ := A.regAngle h hT φ₀ w.1) ht hσ0.le hσ1
  have hQ' : -1 ≤ Causal.Flat.minkQ (A.M (X w)) := by
    have hq := A.minkQ_M (x := X w) hρ.le
    have hc : 0 < Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hσ1⟩
    rw [hq]
    show -1 ≤ -(Real.sin (A.lineStaticChart h hT w.1).1 /
      Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2)) ^ 2 +
        Real.tan (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2
    rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, ← sub_nonneg]
    have e : -(Real.sin (A.lineStaticChart h hT w.1).1 ^ 2 /
        Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2) +
        Real.sin (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2 /
        Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2 - -1 =
        Real.cos (A.lineStaticChart h hT w.1).1 ^ 2 /
        Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2 := by
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq (A.lineStaticChart h hT w.1).1,
        Real.sin_sq_add_cos_sq (SphHemiCone.rad (A.lineStaticChart h hT w.1).2)]
    rw [e]; positivity
  rw [smul_arcVec_upAngle _ (A.β_pos hρ), ← A.lam_smul_M, ← kStraightInv_pushGr,
    kStraight_kStraightInv (pushGr_mem_kE hQ'), A.regChart_apply h hT φ₀ δ hδα hδ2 w.2]
  exact hstat

/-- A point of a sector chart is regular. -/
theorem notMem_sing_of_mem_regChart {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4)
    (hδ2 : δ ≤ 2 * Real.pi / 4) {z : Susp (BiSusp L)}
    (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    z ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  intro hs
  have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
  have h1 := (A.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨z, hz'.1⟩).2 hs
  rw [← A.lineStaticChart_apply h hT hz'.1] at h1
  have h2 := hz'.2.1
  rw [h1, ← SphHemiCone.rad_eq_zero.2 rfl] at h2
  exact lt_irrefl _ h2

/-- **(b) Every developed value of a point of a sector chart is a `Γ_p`-translate of its frame
value.** -/
theorem isDevVal_regChart {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4) (hδ2 : δ ≤ 2 * Real.pi / 4)
    {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) {q : KAmb 2}
    (hq : Δ.IsDevVal (-1) z q) :
    ∃ g : GammaP C.pt, q = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z))) := by
  rcases hq with ⟨-, e, he, hze, rfl⟩ | ⟨hs, -⟩
  · exact A.exists_gammaP_regChart h hT hδα hδ2 hz he hze
  · exact absurd hs (A.notMem_sing_of_mem_regChart h hT hδα hδ2 hz)

/-- **(b) The frame value is a developed value up to `Γ_p`**: some `Γ_p`-translate of it is one. -/
theorem exists_isDevVal_regChart {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4)
    (hδ2 : δ ≤ 2 * Real.pi / 4) {z : Susp (BiSusp L)}
    (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    ∃ g : GammaP C.pt, Δ.IsDevVal (-1) z (kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z)))) := by
  have hns := A.notMem_sing_of_mem_regChart h hT hδα hδ2 hz
  obtain ⟨e, he, hze⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hns
  obtain ⟨g, hg⟩ := A.exists_gammaP_regChart h hT hδα hδ2 hz he hze
  exact ⟨g, Or.inl ⟨hns, e, he, hze, hg.symm⟩⟩

/-- Every regular point of the ball lies in some sector chart. -/
theorem exists_mem_regChart_source {z : Susp (BiSusp L)}
    (hz : z ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hzs : z ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    ∃ (φ₀ δ : ℝ) (hδα : δ ≤ C.coneAngle / 4) (hδ2 : δ ≤ 2 * Real.pi / 4),
      z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source := by
  have hα : 0 < C.coneAngle := Fact.out
  set δ : ℝ := min (C.coneAngle / 4) (2 * Real.pi / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδα : δ ≤ C.coneAngle / 4 := min_le_left _ _
  have hδ2 : δ ≤ 2 * Real.pi / 4 := min_le_right _ _
  set φ₀ : ℝ := angRep C.coneAngle (SphHemiCone.dirOf (A.lineStaticChart h hT z).2)
  have hrad : 0 < SphHemiCone.rad (A.lineStaticChart h hT z).2 := by
    rcases (SphHemiCone.rad_nonneg (A.lineStaticChart h hT z).2).eq_or_lt with h0 | h0
    · exfalso
      refine hzs ((A.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨z, hz⟩).1 ?_)
      rw [← A.lineStaticChart_apply h hT hz]
      exact SphHemiCone.rad_eq_zero.1 h0.symm
    · exact h0
  refine ⟨φ₀, δ, hδα, hδ2, (A.mem_regChart_source h hT φ₀ δ hδα hδ2).2 ⟨hz, hrad, ?_⟩⟩
  rw [coe_angRep, sub_self, norm_zero]
  exact hδ0

/-- **The chronological relation from a line point, in the frame** (the `KLt` form of
`kle_lineVal_iff_static`): `KLt (lineVal θ) (frame z) ↔ d(apex, x) < t − θ`, and the reverse order
with `θ − t` (`|t − θ| < π/2`). -/
theorem klt_lineVal_iff_static {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4) (hδ2 : δ ≤ 2 * Real.pi / 4)
    {s : ℝ} {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source)
    (hθ : |(A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s| < Real.pi / 2) :
    haveI := C.nonempty
    (KLt (-1) (C.lineVal (-1) (singLine L s)) (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z))) ↔
      dist SphHemiCone.apex (A.lineStaticChart h hT z).2 <
        (A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s) ∧
    (KLt (-1) (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z))) (C.lineVal (-1) (singLine L s)) ↔
      dist SphHemiCone.apex (A.lineStaticChart h hT z).2 <
        lineTheta (C.pt : 𝕄) s - (A.lineStaticChart h hT z).1) := by
  haveI := C.nonempty
  obtain ⟨-, hσ0, hσ1⟩ := A.regChart_bounds h hT φ₀ δ hδα hδ2 hz
  have hinv := isKInvariant_klt (-1) (kLinGroup (-1) 2 (A.F.A : Causal.Flat.lorentz 2))
  rw [A.lineVal_eq_kLin s, A.regChart_apply h hT φ₀ δ hδα hδ2 hz]
  exact ⟨(hinv _ _ (adsCoverMap_mem _)).trans (klt_adsCoverMap_axis_iff hθ hσ0.le hσ1),
    (hinv _ _ (adsCoverMap_mem _)).trans (klt_adsCoverMap_to_axis_iff hθ hσ0.le hσ1)⟩

/-- **(c) The developed relations of a line point and a regular point, in static coordinates**:
for `z` regular in the ball, `(t, x)` its static coordinates, `|t − θ_p(s)| < π/2`:
`DevRel KLe (singLine s) z ↔ d(apex, x) ≤ t − θ_p(s)`, `DevRel KLe z (singLine s) ↔
d(apex, x) ≤ θ_p(s) − t`, and the `KLt` forms with `<`. -/
theorem devRel_singLine_reg_iff {s : ℝ} {z : Susp (BiSusp L)}
    (hz : z ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hzs : z ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing)
    (hθ : |(A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s| < Real.pi / 2) :
    haveI := C.nonempty
    (Δ.DevRel (-1) (KLe (-1)) (singLine L s) z ↔
        dist SphHemiCone.apex (A.lineStaticChart h hT z).2 ≤
          (A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s) ∧
      (Δ.DevRel (-1) (KLe (-1)) z (singLine L s) ↔
        dist SphHemiCone.apex (A.lineStaticChart h hT z).2 ≤
          lineTheta (C.pt : 𝕄) s - (A.lineStaticChart h hT z).1) ∧
      (Δ.DevRel (-1) (KLt (-1)) (singLine L s) z ↔
        dist SphHemiCone.apex (A.lineStaticChart h hT z).2 <
          (A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s) ∧
      (Δ.DevRel (-1) (KLt (-1)) z (singLine L s) ↔
        dist SphHemiCone.apex (A.lineStaticChart h hT z).2 <
          lineTheta (C.pt : 𝕄) s - (A.lineStaticChart h hT z).1) := by
  haveI := C.nonempty
  obtain ⟨φ₀, δ, hδα, hδ2, hzr⟩ := A.exists_mem_regChart_source h hT hz hzs
  have hsing : singLine L s ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq]; exact mem_range_self s
  have hvM : kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z)) ∈ kModel (-1) 2 :=
    kGroup_mem_kModel (kLinGroup (-1) 2 (A.F.A : Causal.Flat.lorentz 2)).2 (adsCoverMap_mem _)
  have hv := fun q (hq : Δ.IsDevVal (-1) z q) => A.isDevVal_regChart h hT hδα hδ2 hzr hq
  obtain ⟨hle1, hle2⟩ := A.kle_lineVal_iff_static h hT hδα hδ2 hzr hθ
  obtain ⟨hlt1, hlt2⟩ := A.klt_lineVal_iff_static h hT hδα hδ2 hzr hθ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Δ.devRel_line_left_iff (isKInvariant_kle (-1)) hsing hv]; exact hle1
  · rw [Δ.devRel_line_right_iff (isKInvariant_kle (-1)) hsing hvM hv]; exact hle2
  · rw [Δ.devRel_line_left_iff (isKInvariant_klt (-1)) hsing hv]; exact hlt1
  · rw [Δ.devRel_line_right_iff (isKInvariant_klt (-1)) hsing hvM hv]; exact hlt2

/-- **(c)+(d) The developed relations at a pair touching the line are the static ones**: for two
points `a, b` of the ball, one of them on the line, with `|t(b) − t(a)| < π/2`, and the line points
of the ball on the arc `cos θ ≥ 0`: `DevRel KLe a b ↔ d(x(a), x(b)) ≤ t(b) − t(a)` and
`DevRel KLt a b ↔ d(x(a), x(b)) < t(b) − t(a)`. -/
theorem devRel_iff_static
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {a b : Susp (BiSusp L)} (ha : a ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hb : b ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hab : a ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∨
      b ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing)
    (ht : |(A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1| < Real.pi / 2) :
    (Δ.DevRel (-1) (KLe (-1)) a b ↔
        dist (A.lineStaticChart h hT a).2 (A.lineStaticChart h hT b).2 ≤
          (A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1) ∧
      (Δ.DevRel (-1) (KLt (-1)) a b ↔
        dist (A.lineStaticChart h hT a).2 (A.lineStaticChart h hT b).2 <
          (A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1) := by
  haveI := C.nonempty
  have hline : ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
      A.lineStaticChart h hT (singLine L s) = (lineTheta (C.pt : 𝕄) s, SphHemiCone.apex) :=
    fun s hs => by
      rw [A.lineStaticChart_apply h hT hs]
      exact A.lineStaticHomeo_singLine h hT (hcos s hs) hs
  have hsing : ∀ y, y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing → ∃ s, y = singLine L s :=
    fun y hy => by
      rw [Δ.kSuspStructure_sing_eq] at hy
      obtain ⟨s, rfl⟩ := hy
      exact ⟨s, rfl⟩
  have hπ := Real.pi_pos
  by_cases has : a ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · obtain ⟨s₁, rfl⟩ := hsing a has
    rw [hline s₁ ha] at ht ⊢
    simp only at ht ⊢
    by_cases hbs : b ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
    · obtain ⟨s₂, rfl⟩ := hsing b hbs
      rw [hline s₂ hb] at ht ⊢
      simp only at ht ⊢
      obtain ⟨h1, h2⟩ := Δ.devRel_singLine_singLine_iff A.minkQ_pt_neg
        (s₁ := s₁) (s₂ := s₂) (by linarith)
      rw [h1, h2, dist_self]
      exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith⟩
    · obtain ⟨h1, -, h3, -⟩ := A.devRel_singLine_reg_iff h hT hb hbs ht
      exact ⟨h1, h3⟩
  · have hbs : b ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := hab.resolve_left has
    obtain ⟨s₂, rfl⟩ := hsing b hbs
    rw [hline s₂ hb] at ht ⊢
    simp only at ht ⊢
    rw [abs_sub_comm] at ht
    obtain ⟨-, h2, -, h4⟩ := A.devRel_singLine_reg_iff h hT ha has ht
    rw [dist_comm]
    exact ⟨h2, h4⟩

/-! ## (d) The common window -/

/-- **The common window about a point `y` of the ball**: the points of the ball whose static
coordinates lie in `(t(y) − η, t(y) + η) × B(x(y), η)`. -/
def lineWin (y : Susp (BiSusp L)) (η : ℝ) : TopologicalSpace.Opens (Susp (BiSusp L)) :=
  ⟨(A.lineStaticChart h hT).source ∩ (A.lineStaticChart h hT) ⁻¹'
      (Ioo ((A.lineStaticChart h hT y).1 - η) ((A.lineStaticChart h hT y).1 + η) ×ˢ
        Metric.ball (A.lineStaticChart h hT y).2 η),
    (A.lineStaticChart h hT).continuousOn.isOpen_inter_preimage
      (A.lineStaticChart h hT).open_source (isOpen_Ioo.prod Metric.isOpen_ball)⟩

omit [Fact (0 < C.coneAngle)] in
theorem lineWin_subset_ball (y : Susp (BiSusp L)) (η : ℝ) :
    (A.lineWin h hT y η : Set (Susp (BiSusp L))) ⊆ Susp.ball ε :=
  fun _ hz => hz.1

omit [Fact (0 < C.coneAngle)] in
theorem mem_lineWin_self {y : Susp (BiSusp L)} (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    {η : ℝ} (hη : 0 < η) : y ∈ A.lineWin h hT y η := by
  refine ⟨hy, ⟨?_, ?_⟩, Metric.mem_ball_self hη⟩
  · linarith
  · linarith

omit [Fact (0 < C.coneAngle)] in
theorem abs_sub_lt_of_mem_lineWin {y a b : Susp (BiSusp L)} {η : ℝ}
    (ha : a ∈ A.lineWin h hT y η) (hb : b ∈ A.lineWin h hT y η) :
    |(A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1| < 2 * η := by
  obtain ⟨-, ⟨ha1, ha2⟩, -⟩ := ha
  obtain ⟨-, ⟨hb1, hb2⟩, -⟩ := hb
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **(d) On the common window, the developed relations at a pair touching the line are the
static ones** (`η ≤ π/4`). -/
theorem devRel_iff_static_of_mem_lineWin
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {y a b : Susp (BiSusp L)} {η : ℝ} (hη : η ≤ Real.pi / 4)
    (ha : a ∈ A.lineWin h hT y η) (hb : b ∈ A.lineWin h hT y η)
    (hab : a ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∨
      b ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    (Δ.DevRel (-1) (KLe (-1)) a b ↔
        dist (A.lineStaticChart h hT a).2 (A.lineStaticChart h hT b).2 ≤
          (A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1) ∧
      (Δ.DevRel (-1) (KLt (-1)) a b ↔
        dist (A.lineStaticChart h hT a).2 (A.lineStaticChart h hT b).2 <
          (A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1) := by
  have h2 := A.abs_sub_lt_of_mem_lineWin h hT ha hb
  exact A.devRel_iff_static h hT hcos ha.1 hb.1 hab (by linarith)

end Reg

end PushAngle

/-! ## Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (a massive particle), its angle data, a
radius given by `exists_lineStatic_radius'` (so every line point of the ball is on the arc
`cos θ ≥ 0`), the vertex `y` (a line point), the window `lineWin y (π/4)`, and a regular point `b`
of it: the developed relations of `y` and `b` are the static ones. -/
theorem exists_lineStaticDevRel_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)), C.coneAngle = Real.pi ∧
      ∃ ε : ℝ≥0, 0 < ε ∧ ∃ (h : Topology.IsQuotientMap (A.lineCylMap ε))
        (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1),
        (haveI := C.nonempty
         ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
          0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s)) ∧
        ∃ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing,
          ∃ b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing,
            y ∈ A.lineWin h hT y (Real.pi / 4) ∧ b ∈ A.lineWin h hT y (Real.pi / 4) ∧
            (Δ.DevRel (-1) (KLe (-1)) y b ↔
              dist (A.lineStaticChart h hT y).2 (A.lineStaticChart h hT b).2 ≤
                (A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT y).1) ∧
            (Δ.DevRel (-1) (KLt (-1)) y b ↔
              dist (A.lineStaticChart h hT y).2 (A.lineStaticChart h hT b).2 <
                (A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT y).1) := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  obtain ⟨δ, hδ, hdom⟩ := A.exists_mem_lineCylDom hε₀
  set y := A.pt ((0, 0, 0) : ℝ × ℝ × ℝ) with hydef
  have hyb : y ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) :=
    (hdom _ le_rfl (by simp only [abs_zero, add_zero]; exact hδ)).2
  have hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    (A.pt_mem_sing_iff (-1) (x := ((0, 0, 0) : ℝ × ℝ × ℝ)) le_rfl).2 rfl
  have hη : (0 : ℝ) < Real.pi / 4 := by positivity
  have hyW := A.mem_lineWin_self h hT hyb hη
  have hW : ((A.lineWin h hT y (Real.pi / 4) : TopologicalSpace.Opens (Susp (BiSusp L))) :
      Set (Susp (BiSusp L))) ∈ 𝓝 y := (A.lineWin h hT y (Real.pi / 4)).isOpen.mem_nhds hyW
  have hpre : A.pt ⁻¹' (A.lineWin h hT y (Real.pi / 4) : Set (Susp (BiSusp L))) ∈
      𝓝 ((0, 0, 0) : ℝ × ℝ × ℝ) := A.continuous_pt.continuousAt.preimage_mem_nhds hW
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hr : (0 : ℝ) < ρ / 2 := by positivity
  have hbW : A.pt ((0, ρ / 2, 0) : ℝ × ℝ × ℝ) ∈ A.lineWin h hT y (Real.pi / 4) := by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero, abs_of_pos hr]
    repeat' apply max_lt
    all_goals linarith
  have hbs := A.pt_notMem_sing (x := ((0, ρ / 2, 0) : ℝ × ℝ × ℝ)) hr
  exact ⟨L, inferInstance, C, Δ, A, inferInstance, hθ, ε₀, hε₀, h, hT, hcos, y, hys, _, hbs,
    hyW, hbW, A.devRel_iff_static_of_mem_lineWin h hT hcos le_rfl hyW hbW (Or.inl hys)⟩

end GammaLinkCircle.DevData

end GX
