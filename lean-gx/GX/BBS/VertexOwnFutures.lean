import GX.BBS.CTCSingular
import GX.BBS.CauchyPrinted
import GX.BBS.HSPhotonSides
import GX.BBS.HSApexDegreeZero
import GX.BBS.HSRegionFrontier

/-!
# BBS § 3.6: the causal curves of the suspension `e(Σ)` itself, through its vertex and along its singular rays; `I^±` and `J^±` of the vertex; a closed one lies in the suspension of the de Sitter part

Target `T-bbs-vertex-own-futures` (`roadmap/roadmap.toml`, kind `research`; `papers/bbs/NOTES-3+1.md` N67
§ 5; DEC-213, DEC-214, DEC-269 (c), DEC-331). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1032–1042 and
l.1075–1087. No label is marked here. 0 `sorry`, standard axioms only.

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a
> space-like singular line, or to go for a while along a time-like or a light-like singular line.
> (l.1032–1033)
>
> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in
> $e(\Sigma_{x})$ is $e(\HH^-_{x})$. (l.1040–1042)
>
> any future oriented time-like line entering in the future of $\bar{p}$ remains trapped therein and
> cannot escape anymore: such a curve cannot be part of a CCC. [...] every CCC are entirely contained
> in the suspension $e(\dS^2_{\bar{p}})$ of the de Sitter region of $\Sigma$. (l.1077–1087)

## Main declarations

`B` is a lifted singular HS-surface on `S` (`IsLiftedSingularHSSurface S B`), `Σ` for short, `p₀` its vertex.

* **The definition** (§ 1): `GX.LiftedSingularHSStructure.IsOwnCurve B κ R Γ`: `Γ` is continuous on
  `[0, 1]`; at a regular parameter it satisfies FutPast's `RegClause`; at a singular-line point off the
  vertex FutPast's `LineClauseS`; at the vertex `B.VClause`, which reads `p₀` as `kBase`.
  `ownChronFuture`, `ownChronPast` (`R = KLt κ`), `ownCausalFuture`, `ownCausalPast` (`R = KLe κ`),
  `IsClosedOwnCurve`; `causPart b = ℍ²±(Σ) ∪ ∂ℍ²±(Σ)`, `causHull b = {p₀} ∪ e(causPart b)`.
* **(1)** `κ = −1`: `ownChronFuture_vertex`, `ownChronPast_vertex`: `I^±(p₀) = e(ℍ²±(Σ))`, singular
  points included; the inclusions `⊆` for every `κ`: `ownChronFuture_subset`, `ownChronPast_subset`.
* **(2)** `κ = −1`: `ownCausalFuture_vertex`, `ownCausalPast_vertex`: `J^±(p₀) = {p₀} ∪ e(causPart ±)`;
  `⊆` for every `κ`: `ownCausalFuture_subset`, `ownCausalPast_subset`. The curves are the radial ones:
  `isOwnCurve_rayCurve_klt`, `isOwnCurve_rayCurve_kle`.
* **(3)** every `κ`: `IsOwnCurve.mem_causHull_future`, `IsOwnCurve.mem_causHull_past` (trapping);
  `IsClosedOwnCurve.notMem_causHull` (a closed non-constant own causal curve meets neither set, so not
  the vertex); `IsClosedOwnCurve.mem_suspCone_dsPart` (it lies in `e(dS²(Σ))`).
* **(4)** `isVCurve_iff_isOwnCurve` (an `IsVCurve` is an own curve which meets no ray over `𝒮` off the
  vertex); `isOwnCurve_iff_isCurve` (off the vertex the own curves are FutPast's `IsCurve`);
  `IsOwnCurve.isCurveV` (an own curve is an `IsCurveV` when the vertex is not a singular-line point).
* **For the consumers**: `compl_ownChron_vertex` (the complement of `I⁺(p₀) ∪ I⁻(p₀)`),
  `isClosedOwnCurve_iff`, `IsExtClosedCausalCurve.mem_dsPart`, `exists_isClosedOwnCurve_iff`,
  `notMem_ownCausal_of_dsPart`.
* **The argument** (§§ 1–4): one predicate `IsRad` for the developed values of the regular points and
  of the points of the rays; `ReadAt` (`readAt_of_reg`, `readAt_of_ray`), the reading at one parameter,
  which compares `Γ s` with its neighbours only; `IsReadCurve.trap_off` (trapping off the vertex),
  `IsReadCurve.exists_after` with `IsReadCurve.exists_ray` (right after the vertex),
  `IsReadCurve.trap`, `IsReadCurve.valQ_step`, `IsReadCurve.eq_of_closed`; the past is the future of the
  reversed curve (`IsReadCurve.rev`, `isTrap_future`, `isTrap_past`).
* **Instances** (§ 8): `GX.exists_hs2_own`, `GX.exists_timelike_ray_from_vertex` (cone angle `π`, a
  time-like curve along the singular ray), `GX.exists_cuspidal_ray_from_vertex` (a light-like ray),
  `GX.exists_misner_own` (a space-like ray, not reached; closed own curves exist).

## The definition, tested

* A curve from `p₀` along a time-like singular ray is admitted, as a time-like one
  (`exists_timelike_ray_from_vertex`); along a light-like one, as a causal one
  (`exists_cuspidal_ray_from_vertex`).
* A curve from `p₀` inside a space-like ray is excluded (`notMem_ownCausal_of_dsPart`), although `VClause`
  asks nothing of a pair (vertex, ray point): the radius is locally constant on such a ray and is `0` at
  `p₀`. For the same reason the pairs (vertex, ray point) are related a posteriori, `κ = −1`
  (`IsOwnCurve.kle_kBase`).
* A curve may come to `p₀` along one ray, singular or not, light-like or not, and leave it along any other
  one: `VClause` compares no two parameters on the two sides of `p₀`, and own curves concatenate at `p₀`
  with no condition. It may also stay at `p₀` for an interval, as a causal curve. (Compiled in
  `campaign/T-bbs-vertex-own-futures/AUDIT-1.json`, `probe_concat`, `probe_through`; not in this file.)
* A curve of `e(dS²(Σ))` which tends to `p₀` at a finite parameter, for instance by winding infinitely often
  over a closed time-like curve of `Σ` (NOTES-3+1 N13 § 3.2), is excluded by `VClause`, although it is
  continuous, and causal off `p₀`. At an interaction FutPast's `IsCurve` (continuity only) admits it, and
  then l.1040–1041 fails (N13 § 3.3, by hand).
* A curve which passes infinitely often from a ray to its complement near one parameter `s` of the ray is
  neither excluded nor singled out: `LineClauseS` asks the relation of the pairs with one end on the line,
  and `ReadAt` uses those with one end at `s`. No such curve is built here.
* The constant curves are own causal curves, at every point (`isOwnCurve_const`); the constant curve at
  the vertex is not an own time-like curve (`isOwnCurve_klt_const_false`), whereas FutPast's `IsCurve`
  admits it at an interaction (`GX.CauchyPrinted.isCurve_klt_const_iff`).

## Hypothesis checklist

| BBS / target | here |
|---|---|
| `Σ` a singular HS-surface (l.1068) | ⚠ `IsLiftedSingularHSSurface S B`: `B` has a *lifted* local model at each singular point. For `A` a singular HS-surface on a paracompact `S` such a `B` with `B.toSingular = A` exists (`GX.IsSingularHSSurface.exists_lifted`); the theorems are for those `B`, SCOPE (b) |
| « causal curves », through interactions and along singular lines (l.1032–1033) | ⚠ reading: `IsOwnCurve`; the vertex clause of DEC-269 (c) read in `e(Σ)` itself (DEC-331) |
| `κ = −1` | ✓ (1), (2); ✓ every `κ` for (3), (4) and the inclusions `⊆` |
| `ℍ^±_x`, « future (resp. past) time-like elements » (l.1039) | ✓ `B.toSingular.hypPart`, singular points included |
| « link or chart value in `∂ℍ²±` » (target) | ✓ `PhotonSides.bdPart` |
| « CCC » (l.1075–1087) | ✓ closed, not constant (`IsClosedOwnCurve`) |
| « the vertex is not a singular-line point » (target (4)) | ✓ carried by `IsOwnCurve.isCurveV` only |

## SCOPE (disclosed)

* **(a) The vertex.** These are the curves of `e(Σ)` with its own coordinate `p₀`. For a curve of record in
  an arbitrary spacetime the clause at an interaction is read in *some* local model (`IsCurveV`);
  that `IsCurveV` implies `IsOwnCurve` in `e(Σ)` is not proved (T-bbs-vertex-germ-rigidity-general).
* **(b) The lifts.** A `B` with `B.toSingular = A` whose lifts are not those of a lifted local model near a
  singular point is not covered.
* **(c) Not here.** l.1043–1045 (connectedness, light-like boundary); the time `t` of l.1080: what
  replaces it is `Q` of the developed value, which does not increase along a causal curve in the closed
  cone (`IsReadCurve.valQ_step`); the « Moreover » of l.1069–1070 (`GX.BBS.CTCOwn`); `⊇` in (1) and (2) for `κ ≠ −1`.
* **(d) Instances.** In `exists_misner_own` the closed curve avoids the rays over `𝒮`. No closed own
  curve which meets such a ray is built, here or in `GX.BBS.CTCSingular`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The own curves of `e(Σ)` -/

namespace LiftedSingularHSStructure

section Defs

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **An own `R`-curve of `e(Σ)`** on `[0, 1]`: continuous; at a regular parameter FutPast's clause in
a chart; at a parameter off the vertex on a singular line FutPast's clause in some local model
`e(𝔢(L))`; at a parameter at the vertex the vertex clause read in `e(Σ)` itself (`VClause`: `p₀`, its own
coordinate). `R = KLe κ`: future causal; `R = KLt κ`: future time-like. At a singular point off the vertex
which is not a singular-line point nothing but continuity is asked; there is none when `Σ` is a lifted
singular HS-surface (`isSingLinePoint_of_notMem_O`). -/
def IsOwnCurve (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (Γ : ℝ → Susp S) : Prop :=
  ContinuousOn Γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (Γ s ∉ (B.kSuspStructure κ).sing → (B.kSuspStructure κ).RegClause R Γ s) ∧
    (Γ s ∉ (Susp.O : Set (Susp S)) → (B.kSuspStructure κ).IsSingLinePoint (Γ s) →
      (B.kSuspStructure κ).LineClauseS R Γ s) ∧
    (Γ s ∈ (Susp.O : Set (Susp S)) → B.VClause κ R Γ s)

/-- **A choice of directions of the rays over `𝒮`**: `ω σ` is `poleDir (φ σ)` (`± p`, `p` the base
point of the link) in some lifted local model `φ` of `Σ` at `σ`. It exists (`exists_isRayDir`). -/
def IsRayDir (ω : S → 𝕄) : Prop :=
  ∀ σ ∈ B.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
    (φ : OpenPartialHomeomorph S (BiSusp L)), σ ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ ∧
      ω σ = C.poleDir (φ σ)

/-- **A developed direction of `σ ∈ Σ`**: `ω σ` at a singular point, a value of a lifted chart at a
regular one. -/
def IsDir (ω : S → 𝕄) (σ : S) (w : 𝕄) : Prop :=
  (σ ∈ B.sing ∧ w = ω σ) ∨ ∃ a ∈ B.atlas, σ ∈ a.chart.source ∧ w = a.lift σ

/-- **A developed radial value of a point `z` off the vertex** (one predicate for the regular points
and the points of the rays over `𝒮`): `g (r(z) · w)`, `w` a developed direction of `dir z`,
`g ∈ SO₀(1,2)`. -/
def IsRad (ω : S → 𝕄) (z : Susp S) (v : 𝕄) : Prop :=
  0 < z.r ∧ ∃ w, B.IsDir ω z.dir w ∧ ∃ g : Causal.Flat.lorentz 2,
    v = (g : 𝕄 ≃ₗ[ℝ] 𝕄) ((z.r : ℝ) • w)

/-- **The reading at a parameter `s` off the vertex**: for a value `v₀` of `Γ s` and every neighbourhood
`W` of `v₀`, every `Γ u`, `u` near `s`, has a value `v ∈ W`, on a ray over `𝒮` or not, `R`-related to `v₀`
through `Ξ_κ` according to the order of `s` and `u`; and `v = c v₀`, `c > 0`, only if `Γ u` is on the ray of `Γ s`, at
the radius `c r(Γ s)`. Nothing is said of a pair `u₁ < s < u₂`. -/
def ReadAt (κ : ℝ) (ω : S → 𝕄) (R : KAmb 2 → KAmb 2 → Prop) (Γ : ℝ → Susp S) (s : ℝ) : Prop :=
  ∃ v₀, B.IsRad ω (Γ s) v₀ ∧ ∀ W ∈ 𝓝 v₀, ∃ δ > 0, ∀ u ∈ parWin s δ, ∃ v ∈ W, B.IsRad ω (Γ u) v ∧
    (s < u → R (kStraight κ v₀) (kStraight κ v)) ∧ (u < s → R (kStraight κ v) (kStraight κ v₀)) ∧
    ∀ c : ℝ, 0 < c → v = c • v₀ → (Γ u).dir = (Γ s).dir ∧ ((Γ u).r : ℝ) = c * (Γ s).r

end Defs

section Rad

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}

theorem exists_isRayDir (hB : IsLiftedSingularHSSurface S B) : ∃ ω : S → 𝕄, B.IsRayDir ω := by
  classical
  have h : ∀ σ : S, ∃ w : 𝕄, σ ∈ B.sing → ∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)),
      σ ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ ∧ w = C.poleDir (φ σ) := fun σ => by
    by_cases hσ : σ ∈ B.sing
    · obtain ⟨L, tL, C, Δ, φ, h1, h2⟩ := hB.2.2 σ hσ
      exact ⟨_, fun _ => ⟨L, tL, C, Δ, φ, h1, h2, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hσ⟩
  choose ω hω using h
  exact ⟨ω, hω⟩

theorem notMem_sing_of_mem_chart {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S}
    (hσ : σ ∈ a.chart.source) : σ ∉ B.sing := by
  have : σ ∈ support (LiftedChart.chart '' B.atlas) := mem_support.2 ⟨a.chart, ⟨a, ha, rfl⟩, hσ⟩
  rw [B.support_eq] at this
  exact this

theorem exists_atlas_of_notMem_sing {σ : S} (hσ : σ ∉ B.sing) :
    ∃ a ∈ B.atlas, σ ∈ a.chart.source := by
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := mem_support.1
    (show σ ∈ support (LiftedChart.chart '' B.atlas) by rw [B.support_eq]; exact hσ)
  exact ⟨a, ha, h⟩

theorem exists_isDir (σ : S) : ∃ w, B.IsDir ω σ w := by
  by_cases hσ : σ ∈ B.sing
  · exact ⟨_, Or.inl ⟨hσ, rfl⟩⟩
  · obtain ⟨a, ha, h⟩ := exists_atlas_of_notMem_sing hσ
    exact ⟨_, Or.inr ⟨a, ha, h, rfl⟩⟩

theorem IsDir.unique {σ : S} {w w' : 𝕄} (h : B.IsDir ω σ w) (h' : B.IsDir ω σ w') :
    ∃ g : Causal.Flat.lorentz 2, w' = (g : 𝕄 ≃ₗ[ℝ] 𝕄) w := by
  rcases h with ⟨hσ, rfl⟩ | ⟨a, ha, hσ, rfl⟩ <;> rcases h' with ⟨hσ', rfl⟩ | ⟨a', ha', hσ', rfl⟩
  · exact ⟨1, rfl⟩
  · exact absurd hσ (notMem_sing_of_mem_chart ha' hσ')
  · exact absurd hσ' (notMem_sing_of_mem_chart ha hσ)
  · obtain ⟨g, hg⟩ := B.compatible a ha a' ha' σ ⟨hσ, hσ'⟩
    exact ⟨g, hg.self_of_nhds⟩

theorem IsDir.ne_zero (hω : B.IsRayDir ω) {σ : S} {w : 𝕄} (h : B.IsDir ω σ w) : w ≠ 0 := by
  rcases h with ⟨hσ, rfl⟩ | ⟨a, ha, hσ, rfl⟩
  · obtain ⟨L, tL, C, Δ, φ, h1, h2, h3⟩ := hω σ hσ
    rw [h3]; exact C.poleDir_ne_zero ((h2.1 σ h1).2 hσ)
  · exact a.lift_ne σ hσ

theorem exists_isRad {z : Susp S} (hz : 0 < z.r) : ∃ v, B.IsRad ω z v := by
  obtain ⟨w, hw⟩ := exists_isDir (B := B) (ω := ω) z.dir
  exact ⟨_, hz, w, hw, 1, rfl⟩

theorem lorentz_mul_apply' (g h : Causal.Flat.lorentz 2) (v : 𝕄) :
    ((g * h : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = (g : 𝕄 ≃ₗ[ℝ] 𝕄) ((h : 𝕄 ≃ₗ[ℝ] 𝕄) v) := rfl

theorem lorentz_inv_apply' (g : Causal.Flat.lorentz 2) (v : 𝕄) :
    ((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) = v :=
  (g : 𝕄 ≃ₗ[ℝ] 𝕄).symm_apply_apply v

theorem IsRad.unique {z : Susp S} {v v' : 𝕄} (h : B.IsRad ω z v) (h' : B.IsRad ω z v') :
    ∃ g : Causal.Flat.lorentz 2, v' = (g : 𝕄 ≃ₗ[ℝ] 𝕄) v := by
  obtain ⟨-, w, hw, g, rfl⟩ := h
  obtain ⟨-, w', hw', g', rfl⟩ := h'
  obtain ⟨k, rfl⟩ := hw.unique hw'
  refine ⟨g' * k * g⁻¹, ?_⟩
  rw [lorentz_mul_apply', lorentz_inv_apply', lorentz_mul_apply', map_smul (k : 𝕄 ≃ₗ[ℝ] 𝕄)]

theorem IsRad.ne_zero (hω : B.IsRayDir ω) {z : Susp S} {v : 𝕄} (h : B.IsRad ω z v) : v ≠ 0 := by
  obtain ⟨hz, w, hw, g, rfl⟩ := h
  exact (g : 𝕄 ≃ₗ[ℝ] 𝕄).map_ne_zero_iff.2
    (smul_ne_zero (NNReal.coe_pos.2 hz).ne' (hw.ne_zero hω))

theorem radial_eq (a : LiftedChart S) (z : Susp S) : a.radial z = (z.r : ℝ) • a.lift z.dir := by
  conv_lhs => rw [← Susp.mk_dir_r z]
  rfl

theorem mem_kConeChart_source_iff {κ : ℝ} {a : LiftedChart S} {z : Susp S} :
    z ∈ (a.kConeChart κ).source ↔ 0 < z.r ∧ z.dir ∈ a.chart.source := by
  rw [LiftedChart.kConeChart_source]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, by rw [Susp.dir_mk_of_pos h2]; exact h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(z.dir, z.r), ⟨h2, h1⟩, Susp.mk_dir_r z⟩

theorem mem_kSuspSing_iff_dir {κ : ℝ} {z : Susp S} (hz : 0 < z.r) :
    z ∈ (B.kSuspStructure κ).sing ↔ z.dir ∈ B.sing := by
  conv_lhs => rw [← Susp.mk_dir_r z]
  exact B.mk_mem_kSuspSing_iff (q := (z.dir, z.r)) hz

theorem isRad_radial {a : LiftedChart S} (ha : a ∈ B.atlas) {z : Susp S} (hz : 0 < z.r)
    (hza : z.dir ∈ a.chart.source) : B.IsRad ω z (a.radial z) :=
  ⟨hz, _, Or.inr ⟨a, ha, hza, rfl⟩, 1, radial_eq a z⟩

theorem mem_parWin_self {s δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) : s ∈ parWin s δ :=
  ⟨⟨by linarith, by linarith⟩, hs⟩

theorem parWin_mono {s δ δ' : ℝ} (h : δ ≤ δ') : parWin s δ ⊆ parWin s δ' := fun _ hu =>
  ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩

/-- Windows of a curve continuous on `[0, 1]`. -/
theorem exists_parWin_of_eventually {X : Type*} [TopologicalSpace X] {Γ : ℝ → X}
    (hc : ContinuousOn Γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {P : X → Prop}
    (h : ∀ᶠ z in 𝓝 (Γ s), P z) : ∃ δ > 0, ∀ u ∈ parWin s δ, P (Γ u) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((hc s hs).preimage_mem_nhdsWithin h)
  refine ⟨δ, hδ, fun u hu => hb ⟨?_, hu.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩

/-- **The reading at a regular parameter.** -/
theorem readAt_of_reg {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : 0 < (Γ s).r) (hσ : (Γ s).dir ∉ B.sing) (h : (B.kSuspStructure κ).RegClause R Γ s) :
    B.ReadAt κ ω R Γ s := by
  obtain ⟨a, ha, hsa⟩ := exists_atlas_of_notMem_sing hσ
  have hza : Γ s ∈ (a.kConeChart κ).source := mem_kConeChart_source_iff.2 ⟨hr, hsa⟩
  obtain ⟨δ, hδ, hw⟩ := B.exists_read_of_regClause hc hs h (fun g {_} ha' b => hR g _ b ha') ha hza
  refine ⟨a.radial (Γ s), isRad_radial ha hr hsa, fun W hW => ?_⟩
  obtain ⟨δ', hδ', hw'⟩ := exists_parWin_of_eventually hc hs
    ((a.radialChart.continuousAt (a.mem_radialChart_source hza)).eventually hW)
  refine ⟨min δ δ', lt_min hδ hδ', fun u hu => ⟨a.radial (Γ u),
    hw' u (parWin_mono (min_le_right _ _) hu), ?_, fun hlt => ?_, fun hlt => ?_, fun c hc0 hcv => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := mem_kConeChart_source_iff.1 (hw u (parWin_mono (min_le_left _ _) hu)).1
    exact isRad_radial ha h1 h2
  · exact (hw s (mem_parWin_self hs hδ)).2 u (parWin_mono (min_le_left _ _) hu) hlt
  · exact (hw u (parWin_mono (min_le_left _ _) hu)).2 s (mem_parWin_self hs hδ) hlt
  · have hzu := (hw u (parWin_mono (min_le_left _ _) hu)).1
    have hru := a.r_eq_of_radial_eq hza hzu hc0 hcv
    refine ⟨?_, hru⟩
    have hcr : 0 < c * ((Γ s).r : ℝ) := mul_pos hc0 (NNReal.coe_pos.2 hr)
    have hp : (0 : ℝ≥0) < Real.toNNReal (c * (Γ s).r) := Real.toNNReal_pos.2 hcr
    have hsrc : Susp.mk ((Γ s).dir, Real.toNNReal (c * (Γ s).r)) ∈ (a.kConeChart κ).source := by
      rw [LiftedChart.kConeChart_source]; exact ⟨((Γ s).dir, Real.toNNReal (c * (Γ s).r)), ⟨hsa, hp⟩, rfl⟩
    have e := a.eq_of_radial_eq hsrc hzu (by
      rw [hcv, LiftedChart.radial_mk, radial_eq, Real.coe_toNNReal _ hcr.le, smul_smul])
    rw [e, Susp.dir_mk_of_pos hp]

end Rad

end LiftedSingularHSStructure

/-- A regular point of `e(𝔢(L))` has no developed value on the line `ℝ p`. -/
theorem GammaLinkCircle.DevData.notMem_line_of_mem_atlas {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) {κ : ℝ} {b : LiftedChart (BiSusp L)}
    (hb : b ∈ Δ.liftedSusp.atlas) {y : Susp (BiSusp L)} (hy : y ∈ (b.kConeChart κ).source)
    (c : ℝ) : b.radial y ≠ c • (C.pt : 𝕄) := by
  intro h
  have he : b.kConeChart κ ∈ (Δ.liftedSusp.kSuspStructure κ).atlas := ⟨b, hb, rfl⟩
  obtain ⟨g, s, -, hg⟩ := Δ.exists_kLin_chart_eq he hy
  obtain ⟨-, -, -, -, -, σ, t, r, -, h0, h1, hr, rfl⟩ := Δ.exists_of_mem_atlas he hy
  rw [LiftedChart.coe_kConeChart, h, ← kStraight_lorentz κ (g : Causal.Flat.lorentz 2).2] at hg
  have hg' := (kStraightHomeo 2 κ).injective (Subtype.ext hg)
  have hgp : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := g.2
  rw [map_smul, hgp] at hg'
  have hβ : 0 < pageB (Susp.mk (BiSusp.mk σ t, r)) := by
    rw [pageB_mk]; exact mul_pos (NNReal.coe_pos.2 hr) (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  generalize pageB (Susp.mk (BiSusp.mk σ t, r)) = β at hg' hβ
  generalize pageA (Susp.mk (BiSusp.mk σ t, r)) = α at hg'
  refine Δ.tpMk_vlift_ne s ((tpMk_eq_zero_iff _).2 ⟨β⁻¹ * (c - α), ?_⟩)
  rw [mul_smul, sub_smul, hg', add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]

namespace LiftedSingularHSStructure

section Ray

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}

/-- Near a singular point `σ` there is no other one (`𝒮` discrete). -/
theorem eventually_sing_eq [DiscreteTopology B.sing] {σ : S} (hσ : σ ∈ B.sing) :
    ∀ᶠ τ in 𝓝 σ, τ ∈ B.sing → τ = σ := by
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨σ, hσ⟩} : Set B.sing))
  have hσU : σ ∈ U := by
    have : (⟨σ, hσ⟩ : B.sing) ∈ Subtype.val ⁻¹' U := by rw [he]; rfl
    exact this
  filter_upwards [hU.mem_nhds hσU] with τ hτ hτs
  have : (⟨τ, hτs⟩ : B.sing) ∈ ({⟨σ, hσ⟩} : Set B.sing) := by rw [← he]; exact hτ
  exact congrArg Subtype.val (mem_singleton_iff.1 this)

/-- **The reading at a parameter on a ray over `𝒮`** (every link, every `κ`): the clause of record is
read in the local model which defines `ω σ`, where `Γ s` develops to `Ξ_κ(r · ω σ)`; a regular point
near it has one developed value near that one up to `Γ_p`, which fixes `Ξ_κ(r · ω σ)`. The second part is
the same for the points of the ray itself. -/
theorem readAt_of_ray [DiscreteTopology B.sing] (hω : B.IsRayDir ω) {κ : ℝ}
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : 0 < (Γ s).r) (hσ : (Γ s).dir ∈ B.sing) (h : (B.kSuspStructure κ).LineClauseS R Γ s) :
    B.ReadAt κ ω R Γ s ∧ ∃ δ > 0, ∀ u ∈ parWin s δ, 0 < (Γ u).r → (Γ u).dir = (Γ s).dir →
      (s < u → R (kStraight κ (((Γ s).r : ℝ) • ω (Γ s).dir))
        (kStraight κ (((Γ u).r : ℝ) • ω (Γ s).dir))) ∧
      (u < s → R (kStraight κ (((Γ u).r : ℝ) • ω (Γ s).dir))
        (kStraight κ (((Γ s).r : ℝ) • ω (Γ s).dir))) := by
  obtain ⟨L, _, C, Δ, φ, hσφ, hφ, hωσ⟩ := hω _ hσ
  have hψ := hφ.kSusp_isIso κ
  have hψsrc : ∀ {z : Susp S}, 0 < z.r → z.dir ∈ φ.source → z ∈ (Susp.posChart φ).source :=
    fun {z} h1 h2 => ⟨(z.dir, z.r), ⟨h2, h1⟩, Susp.mk_dir_r z⟩
  have hψe : ∀ z : Susp S, Susp.posChart φ z = Susp.mk (φ z.dir, z.r) := fun z =>
    Susp.map_eq_mk φ z
  have hsA : Γ s ∈ (B.kSuspStructure κ).sing := (mem_kSuspSing_iff_dir hr).2 hσ
  obtain ⟨ε, hε, hcl⟩ := CauchyPrinted.lineClause_in_model hψ hR hs (hc s hs) hsA (hψsrc hr hσφ) h
  have hsing : ∀ {z : Susp S}, 0 < z.r → z.dir ∈ φ.source → z.dir ∈ B.sing →
      Susp.posChart φ z ∈ (Δ.liftedSusp.kSuspStructure κ).sing := fun h1 h2 h3 =>
    (hψ.1 _ (hψsrc h1 h2)).2 ((mem_kSuspSing_iff_dir h1).2 h3)
  have hlv : ∀ {z : Susp S}, z.dir = (Γ s).dir →
      C.lineVal κ (Susp.posChart φ z) = kStraight κ ((z.r : ℝ) • ω (Γ s).dir) := fun {z} hz => by
    rw [hψe, C.lineVal_mk_pole, hz, hωσ]
  have hdv : ∀ {z : Susp S}, 0 < z.r → z.dir = (Γ s).dir →
      Δ.IsDevVal κ (Susp.posChart φ z) (kStraight κ ((z.r : ℝ) • ω (Γ s).dir)) := fun h1 h2 =>
    Or.inr ⟨hsing h1 (h2 ▸ hσφ) (h2 ▸ hσ), (hlv h2).symm⟩
  have hs₀ := mem_parWin_self hs hε
  have hω0 : ω (Γ s).dir ≠ 0 := by
    rw [hωσ]; exact C.poleDir_ne_zero ((hφ.1 _ hσφ).2 hσ)
  constructor
  swap
  · refine ⟨ε, hε, fun u hu hu0 hud => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · exact hcl s hs₀ u hu hlt (Or.inl hsA) _ _ (hdv hr rfl) (hdv hu0 hud)
    · exact hcl u hu s hs₀ hlt (Or.inr hsA) _ _ (hdv hu0 hud) (hdv hr rfl)
  set v₀ : 𝕄 := ((Γ s).r : ℝ) • ω (Γ s).dir with hv₀
  refine ⟨v₀, ⟨hr, _, Or.inl ⟨hσ, rfl⟩, 1, rfl⟩, fun W hW => ?_⟩
  -- the neighbourhood of `Ξ(v₀)` in the ambient space
  have hopen : IsOpen {q : KAmb 2 | -1 < q.1} := isOpen_lt continuous_const continuous_fst
  have hN : kStraightInv ⁻¹' W ∈ 𝓝 (C.lineVal κ (Susp.posChart φ (Γ s))) := by
    rw [hlv rfl]
    refine (continuousOn_kStraightInv.continuousAt
      (hopen.mem_nhds (kStraight_mem_kE κ v₀).2)).preimage_mem_nhds ?_
    rw [kStraightInv_kStraight]; exact hW
  have hgp := CauchyPrinted.eventually_devVal_near_gammaP Δ (hsing hr hσφ hσ) hN
  have hdir := Susp.continuousAt_dir hr
  have hev : ∀ᶠ z in 𝓝 (Γ s), z.dir ∈ φ.source ∧ 0 < z.r ∧ (z.dir ∈ B.sing → z.dir = (Γ s).dir) ∧
      (∀ q, Δ.IsDevVal κ (Susp.posChart φ z) q → ∃ A : GammaP C.pt,
        kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ kStraightInv ⁻¹' W) ∧
      ((z.r : ℝ) • ω (Γ s).dir) ∈ W := by
    refine (hdir.eventually (φ.open_source.mem_nhds hσφ)).and
      ((Susp.continuous_r.continuousAt.eventually (lt_mem_nhds hr)).and
      ((hdir.eventually (eventually_sing_eq hσ)).and
      ((((Susp.posChart φ).continuousAt (hψsrc hr hσφ)).eventually hgp).and ?_)))
    have hcr : Continuous fun z : Susp S => (z.r : ℝ) • ω (Γ s).dir :=
      (NNReal.continuous_coe.comp Susp.continuous_r).smul continuous_const
    exact hcr.continuousAt.eventually hW
  obtain ⟨δ, hδ, hw⟩ := exists_parWin_of_eventually hc hs hev
  refine ⟨min ε δ, lt_min hε hδ, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw u (parWin_mono (min_le_right _ _) hu)
  have huε := parWin_mono (min_le_left ε δ) hu
  by_cases hus : (Γ u).dir ∈ B.sing
  · have hud := h3 hus
    refine ⟨_, h5, ⟨h2, _, Or.inl ⟨hus, rfl⟩, 1, by rw [hud]; rfl⟩, fun hlt => ?_, fun hlt => ?_,
      fun c hc0 hcv => ⟨hud, ?_⟩⟩
    · exact hcl s hs₀ u huε hlt (Or.inl hsA) _ _ (hdv hr rfl) (hdv h2 hud)
    · exact hcl u huε s hs₀ hlt (Or.inr hsA) _ _ (hdv h2 hud) (hdv hr rfl)
    · rw [hv₀, smul_smul] at hcv
      exact smul_left_injective ℝ hω0 hcv
  · obtain ⟨a, ha, hua⟩ := exists_atlas_of_notMem_sing hus
    have hφs : φ (Γ u).dir ∉ Δ.liftedSusp.sing := fun h => hus ((hφ.1 _ h1).1 h)
    obtain ⟨b, hb, hub⟩ := exists_atlas_of_notMem_sing hφs
    obtain ⟨g, hg⟩ := hφ.2 _ h1 hus a ha hua b hb hub
    have hg' := hg.self_of_nhds
    set y := Susp.posChart φ (Γ u) with hy
    have hyr : y.r = (Γ u).r := by rw [hy, hψe]; rfl
    have hyd : y.dir = φ (Γ u).dir := by rw [hy, hψe]; exact Susp.dir_mk_of_pos h2
    have hysrc : y ∈ (b.kConeChart κ).source :=
      mem_kConeChart_source_iff.2 ⟨by rw [hyr]; exact h2, by rw [hyd]; exact hub⟩
    have hyreg : y ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun h =>
      hφs (by rw [← hyd]; exact (mem_kSuspSing_iff_dir (by rw [hyr]; exact h2)).1 h)
    have hq : Δ.IsDevVal κ y (kStraight κ (b.radial y)) :=
      Or.inl ⟨hyreg, _, ⟨b, hb, rfl⟩, hysrc, rfl⟩
    obtain ⟨A, hA⟩ := h4 _ hq
    have hby : b.radial y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (((Γ u).r : ℝ) • a.lift (Γ u).dir) := by
      rw [radial_eq, hyr, hyd, hg', map_smul]
    have hkA : kStraight κ (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (b.radial y)) =
        kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (b.radial y)) :=
      kStraight_lorentz κ (A : Causal.Flat.lorentz 2).2 _
    have hk0 : kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ v₀) =
        kStraight κ v₀ := by
      have := GammaLinkCircle.DevData.kLin_lineVal (C := C) κ A (Susp.posChart φ (Γ s))
      rwa [hlv rfl] at this
    refine ⟨((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (b.radial y), ?_,
      ⟨h2, _, Or.inr ⟨a, ha, hua, rfl⟩, (A : Causal.Flat.lorentz 2) * g, ?_⟩,
      fun hlt => ?_, fun hlt => ?_, fun c hc0 hcv => ?_⟩
    · have := hA
      rw [mem_preimage, ← hkA, kStraightInv_kStraight] at this
      exact this
    · rw [lorentz_mul_apply', hby]
    · have hk := hcl s hs₀ u huε hlt (Or.inl hsA) _ _ (hdv hr rfl) hq
      have := (hR (kLinGroup κ 2 (A : Causal.Flat.lorentz 2)) _ (kStraight κ (b.radial y))
        (kE_subset κ (kStraight_mem_kE κ v₀))).2 hk
      rw [hkA, ← hk0]
      exact this
    · have hk := hcl u huε s hs₀ hlt (Or.inr hsA) _ _ hq (hdv hr rfl)
      have := (hR (kLinGroup κ 2 (A : Causal.Flat.lorentz 2)) _ (kStraight κ v₀)
        (kE_subset κ (kStraight_mem_kE κ (b.radial y)))).2 hk
      rw [hkA, ← hk0]
      exact this
    · exfalso
      have hAp : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := A.2
      refine Δ.notMem_line_of_mem_atlas hb hysrc (c * ((Γ s).r * Real.cos (BiSusp.ht (φ (Γ s).dir)))) ?_
      apply ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄).injective
      rw [hcv, map_smul, hAp, hv₀, hωσ, GammaLinkCircle.poleDir, smul_smul, smul_smul, mul_assoc]

end Ray

/-! ## 3. The trapping argument -/

section Trap

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}

/-- **What the trapping argument uses of a curve**: the readings at the parameters off the vertex; at
the vertex, the regular points nearby are `R`-related to `p₀` (nothing on the ray points); two passages at
the vertex close to each other give `R p₀ p₀`; along a ray the points are `R`-related. It is stable by time
reversal (`IsReadCurve.rev`). -/
structure IsReadCurve (B : LiftedSingularHSStructure S) (κ : ℝ) (ω : S → 𝕄)
    (R : KAmb 2 → KAmb 2 → Prop) (Γ : ℝ → Susp S) : Prop where
  cont : ContinuousOn Γ (Icc 0 1)
  read : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Γ s).r → B.ReadAt κ ω R Γ s
  vertex : ∀ s ∈ Icc (0 : ℝ) 1, (Γ s).r = 0 → ∃ δ > 0, ∀ u ∈ parWin s δ, (Γ u).dir ∉ B.sing →
    ∀ v, B.IsRad ω (Γ u) v → (s < u → R (kBase 2) (kStraight κ v)) ∧
      (u < s → R (kStraight κ v) (kBase 2))
  loop : ∀ s ∈ Icc (0 : ℝ) 1, (Γ s).r = 0 → ∃ δ > 0, ∀ u ∈ parWin s δ, u ≠ s → (Γ u).r = 0 →
    R (kBase 2) (kBase 2)
  ray : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Γ s).r → (Γ s).dir ∈ B.sing → ∃ δ > 0, ∀ u ∈ parWin s δ,
    0 < (Γ u).r → (Γ u).dir = (Γ s).dir →
      (s < u → R (kStraight κ (((Γ s).r : ℝ) • ω (Γ s).dir))
        (kStraight κ (((Γ u).r : ℝ) • ω (Γ s).dir))) ∧
      (u < s → R (kStraight κ (((Γ u).r : ℝ) • ω (Γ s).dir))
        (kStraight κ (((Γ s).r : ℝ) • ω (Γ s).dir)))

/-- **A cone `K` which traps the `R`-curves**: closed, invariant, near the diagonal kept by `R` with
`Q` not increasing, containing what is `R`-related to `p₀`, and such that along a ray outside `K` the radius
does not increase. Instances: `isTrap_future`, `isTrap_past`. -/
structure IsTrap (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (K : 𝕄 → Prop) : Prop where
  closed : IsClosed {v : 𝕄 | K v}
  inv : ∀ (g : Causal.Flat.lorentz 2) (v : 𝕄), K ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) ↔ K v
  smul : ∀ {c : ℝ}, 0 < c → ∀ {v : 𝕄}, K v → K (c • v)
  nonpos : ∀ {v : 𝕄}, K v → Causal.Flat.minkQ v ≤ 0
  step : ∀ v : 𝕄, K v → v ≠ 0 → ∀ᶠ p in 𝓝 (v, v), K p.1 →
    R (kStraight κ p.1) (kStraight κ p.2) → K p.2 ∧
      Causal.Flat.minkQ p.2 ≤ Causal.Flat.minkQ p.1 ∧
        (Causal.Flat.minkQ p.2 = Causal.Flat.minkQ p.1 → ∃ c : ℝ, 1 ≤ c ∧ p.2 = c • p.1)
  base : ∀ u : 𝕄, R (kBase 2) (kStraight κ u) → K u
  ray : ∀ w : 𝕄, w ≠ 0 → ¬ K w → ∀ r₀ : ℝ, 0 < r₀ → ∀ᶠ q in 𝓝 (r₀, r₀), 0 < q.1 → 0 < q.2 →
    R (kStraight κ (q.1 • w)) (kStraight κ (q.2 • w)) → q.2 ≤ q.1

/-- Every developed radial value of `z` lies in `K` (vacuous at the vertex). -/
def ValIn (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (K : 𝕄 → Prop) (z : Susp S) : Prop :=
  ∀ v, B.IsRad ω z v → K v

theorem valIn_of_r_eq_zero {K : 𝕄 → Prop} {z : Susp S} (hz : z.r = 0) : B.ValIn ω K z :=
  fun _ h => absurd h.1 (by rw [hz]; exact lt_irrefl _)

theorem valIn_of_isRad {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {K : 𝕄 → Prop} (hK : IsTrap κ R K)
    {z : Susp S} {v : 𝕄} (hv : B.IsRad ω z v) (h : K v) : B.ValIn ω K z := fun v' hv' => by
  obtain ⟨g, rfl⟩ := hv.unique hv'
  exact (hK.inv g v).2 h

/-- Pointwise decrease implies decrease. -/
theorem le_of_pointwise {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ s ∈ Icc a b, ∃ δ > 0, ∀ u ∈ parWin s δ, u ∈ Icc a b →
      (s < u → f u ≤ f s) ∧ (u < s → f s ≤ f u)) : f b ≤ f a := by
  have key := Icc_subset_of_step {t | t < a ∨ b < t ∨ f t ≤ f a} ?_ ?_ ?_
  · rcases key ⟨ha.trans hab, hb⟩ with h | h | h
    · linarith
    · exact absurd h (lt_irrefl _)
    · exact h
  · rcases ha.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by rw [← h]))
  · intro s hs hsT
    rcases lt_or_ge s a with hsa | hsa
    · exact ⟨a - s, by linarith, fun u _ _ hu => Or.inl (by linarith)⟩
    rcases lt_or_ge b s with hsb | hsb
    · exact ⟨1, one_pos, fun u _ hu _ => Or.inr (Or.inl (by linarith))⟩
    have hfs : f s ≤ f a := by
      rcases hsT with h | h | h
      · linarith
      · linarith
      · exact h
    obtain ⟨δ, hδ, hw⟩ := h s ⟨hsa, hsb⟩
    refine ⟨δ, hδ, fun u hu hsu huδ => ?_⟩
    rcases lt_or_ge b u with hub | hub
    · exact Or.inr (Or.inl hub)
    rcases hsu.lt_or_eq with hlt | rfl
    · exact Or.inr (Or.inr (((hw u ⟨⟨by linarith, huδ⟩, hu⟩ ⟨hsa.trans hsu, hub⟩).1 hlt).trans hfs))
    · exact Or.inr (Or.inr hfs)
  · intro s hs hT
    rcases lt_trichotomy s a with hsa | hsa | hsa
    · exact Or.inl hsa
    · exact Or.inr (Or.inr (by rw [hsa]))
    rcases lt_or_ge b s with hsb | hsb
    · exact Or.inr (Or.inl hsb)
    obtain ⟨δ, hδ, hw⟩ := h s ⟨hsa.le, hsb⟩
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hsa (show s - δ < s by linarith))
    have hua := (le_max_left _ _).trans_lt hu1
    have huδ := (le_max_right _ _).trans_lt hu1
    have h1 := (hw u ⟨⟨huδ, by linarith⟩, by linarith, by linarith⟩ ⟨hua.le, by linarith⟩).2 hu2
    rcases hT u ⟨by linarith, hu2⟩ with h | h | h
    · linarith
    · linarith
    · exact Or.inr (Or.inr (h1.trans h))

variable {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {K : 𝕄 → Prop} {Γ : ℝ → Susp S}

/-- **Trapping off the vertex.** -/
theorem IsReadCurve.trap_off (hω : B.IsRayDir ω) (hK : IsTrap κ R K) (hΓ : B.IsReadCurve κ ω R Γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hr : ∀ s ∈ Icc a b, 0 < (Γ s).r)
    (h : B.ValIn ω K (Γ a)) : B.ValIn ω K (Γ b) := by
  have key := Icc_subset_of_step {t | t < a ∨ b < t ∨ B.ValIn ω K (Γ t)} ?_ ?_ ?_
  · rcases key ⟨ha.trans hab, hb⟩ with h | h | h
    · linarith
    · exact absurd h (lt_irrefl _)
    · exact h
  · rcases ha.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (h' ▸ h))
  · intro s hs hsT
    rcases lt_or_ge s a with hsa | hsa
    · exact ⟨a - s, by linarith, fun u _ _ hu => Or.inl (by linarith)⟩
    rcases lt_or_ge b s with hsb | hsb
    · exact ⟨1, one_pos, fun u _ hu _ => Or.inr (Or.inl (by linarith))⟩
    have hfs : B.ValIn ω K (Γ s) := by
      rcases hsT with h | h | h
      · linarith
      · linarith
      · exact h
    obtain ⟨v₀, hv₀, hw⟩ := hΓ.read s hs (hr s ⟨hsa, hsb⟩)
    have hst := (hK.step v₀ (hfs _ hv₀) (hv₀.ne_zero hω))
    obtain ⟨δ, hδ, hw⟩ := hw _ ((Continuous.prodMk_right v₀).continuousAt.eventually hst)
    refine ⟨δ, hδ, fun u hu hsu huδ => ?_⟩
    rcases hsu.lt_or_eq with hlt | rfl
    · obtain ⟨v, hvW, hv, h1, -, -⟩ := hw u ⟨⟨by linarith, huδ⟩, hu⟩
      exact Or.inr (Or.inr (valIn_of_isRad hK hv (hvW (hfs _ hv₀) (h1 hlt)).1))
    · exact Or.inr (Or.inr hfs)
  · intro s hs hT
    rcases lt_trichotomy s a with hsa | hsa | hsa
    · exact Or.inl hsa
    · exact Or.inr (Or.inr (hsa ▸ h))
    rcases lt_or_ge b s with hsb | hsb
    · exact Or.inr (Or.inl hsb)
    obtain ⟨v₀, hv₀, hw⟩ := hΓ.read s ⟨hs.1.le, hs.2⟩ (hr s ⟨hsa.le, hsb⟩)
    refine Or.inr (Or.inr (valIn_of_isRad hK hv₀ ?_))
    by_contra hn
    obtain ⟨δ, hδ, hw⟩ := hw _ (hK.closed.isOpen_compl.mem_nhds hn)
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hsa (show s - δ < s by linarith))
    have hua := (le_max_left _ _).trans_lt hu1
    have huδ := (le_max_right _ _).trans_lt hu1
    obtain ⟨v, hvW, hv, -⟩ := hw u ⟨⟨huδ, by linarith⟩, by linarith, by linarith⟩
    rcases hT u ⟨by linarith, hu2⟩ with h | h | h
    · linarith
    · linarith
    · exact hvW (h v hv)

/-- **Leaving the vertex inside a ray**: if on `]m, m′[` the curve is in the rays over `𝒮` off the
vertex, `Γ m` the vertex, it is in one ray, whose direction is in `K`. -/
theorem IsReadCurve.exists_ray [DiscreteTopology B.sing] (hω : B.IsRayDir ω) (hK : IsTrap κ R K)
    (hΓ : B.IsReadCurve κ ω R Γ) {m m' : ℝ} (h0 : 0 ≤ m) (hm : m < m') (h1 : m' ≤ 1)
    (hO : (Γ m).r = 0) (hr : ∀ s ∈ Ioo m m', 0 < (Γ s).r)
    (hs : ∀ s ∈ Ioo m m', (Γ s).dir ∈ B.sing) :
    ∃ σ ∈ B.sing, K (ω σ) ∧ ∀ s ∈ Ioo m m', (Γ s).dir = σ := by
  have hI : Ioo m m' ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hm
  have hdc : ContinuousOn (fun s => (Γ s).dir) (Ioo m m') := fun s hs =>
    (Susp.continuousAt_dir (hr s hs)).comp_continuousWithinAt ((hΓ.cont s (hI hs)).mono hI)
  have hc : ∀ s ∈ Ioo m m', (Γ s).dir = (Γ t₀).dir := fun s hsI =>
    isPreconnected_Ioo.constant_of_mapsTo ⟨‹DiscreteTopology B.sing›⟩ hdc (fun s h => hs s h) hsI ht₀
  refine ⟨_, hs t₀ ht₀, ?_, hc⟩
  by_contra hn
  set w := ω (Γ t₀).dir with hw
  have hw0 : w ≠ 0 := IsDir.ne_zero hω (Or.inl ⟨hs t₀ ht₀, rfl⟩)
  have hrc : ContinuousOn (fun s => ((Γ s).r : ℝ)) (Icc 0 1) :=
    (NNReal.continuous_coe.comp Susp.continuous_r).comp_continuousOn hΓ.cont
  -- the radius decreases on `]m, m′[`
  have hmono : ∀ u ∈ Ioo m m', ∀ v ∈ Ioo m m', u ≤ v → ((Γ v).r : ℝ) ≤ (Γ u).r := by
    intro u hu v hv huv
    refine le_of_pointwise (f := fun s => ((Γ s).r : ℝ)) (hI hu).1 huv (hI hv).2 fun s hsI => ?_
    have hsm : s ∈ Ioo m m' := ⟨hu.1.trans_le hsI.1, hsI.2.trans_lt hv.2⟩
    obtain ⟨δ₁, hδ₁, hw₁⟩ := hΓ.ray s (hI hsm) (hr s hsm) (hs s hsm)
    have hev := hK.ray w hw0 hn _ (NNReal.coe_pos.2 (hr s hsm))
    obtain ⟨δ₂, hδ₂, hw₂⟩ := exists_parWin_of_eventually hrc (hI hsm)
      (((Continuous.prodMk_right (((Γ s).r : ℝ))).continuousAt.eventually hev).and
        ((Continuous.prodMk_left (((Γ s).r : ℝ))).continuousAt.eventually hev))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hxI => ?_⟩
    have hxm : x ∈ Ioo m m' := ⟨hu.1.trans_le hxI.1, hxI.2.trans_lt hv.2⟩
    have hd : (Γ x).dir = (Γ s).dir := (hc x hxm).trans (hc s hsm).symm
    obtain ⟨k1, k2⟩ := hw₁ x (parWin_mono (min_le_left _ _) hx) (hr x hxm) hd
    obtain ⟨k3, k4⟩ := hw₂ x (parWin_mono (min_le_right _ _) hx)
    have e : ω (Γ s).dir = w := by rw [hc s hsm]
    rw [e] at k1 k2
    exact ⟨fun hlt => k3 (NNReal.coe_pos.2 (hr s hsm)) (NNReal.coe_pos.2 (hr x hxm)) (k1 hlt),
      fun hlt => k4 (NNReal.coe_pos.2 (hr x hxm)) (NNReal.coe_pos.2 (hr s hsm)) (k2 hlt)⟩
  -- and it tends to `0` at `m`
  have hmI : m ∈ Icc (0 : ℝ) 1 := ⟨h0, hm.le.trans h1⟩
  have hpos : (0 : ℝ) < (Γ t₀).r := NNReal.coe_pos.2 (hr t₀ ht₀)
  obtain ⟨δ, hδ, hwδ⟩ := exists_parWin_of_eventually hrc hmI (P := fun x => x < ((Γ t₀).r : ℝ))
    (gt_mem_nhds (by rw [hO]; exact hpos))
  obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min ht₀.1 (show m < m + δ by linarith))
  have hut := hu2.trans_le (min_le_left _ _)
  have huI : u ∈ Ioo m m' := ⟨hu1, hut.trans ht₀.2⟩
  have k1 := hwδ u ⟨⟨by linarith, hu2.trans_le (min_le_right _ _)⟩, hI huI⟩
  have k2 := hmono u huI t₀ ht₀ hut.le
  exact absurd k1 (not_lt.2 k2)

/-- **Right after the vertex** (the curve not coming back to it on `]m, b]`) some value is in `K`: at a
regular point by the vertex clause, and if there is none near `m` the curve is inside one ray, on which the
radius grows from `0`. -/
theorem IsReadCurve.exists_after [DiscreteTopology B.sing] (hω : B.IsRayDir ω) (hK : IsTrap κ R K)
    (hΓ : B.IsReadCurve κ ω R Γ) {m b : ℝ} (h0 : 0 ≤ m) (hm : m < b) (h1 : b ≤ 1)
    (hO : (Γ m).r = 0) (hr : ∀ s ∈ Ioc m b, 0 < (Γ s).r) :
    ∃ u ∈ Ioc m b, B.ValIn ω K (Γ u) := by
  obtain ⟨δ, hδ, hw⟩ := hΓ.vertex m ⟨h0, hm.le.trans h1⟩ hO
  have hm' : m < min b (m + δ) := lt_min hm (by linarith)
  have hsub : ∀ s ∈ Ioo m (min b (m + δ)), s ∈ Ioc m b ∧ s ∈ parWin m δ := fun s hs => by
    have k1 := hs.2.trans_le (min_le_left _ _)
    have k2 := hs.2.trans_le (min_le_right _ _)
    exact ⟨⟨hs.1, k1.le⟩, ⟨by linarith [hs.1], k2⟩, by linarith [hs.1], by linarith⟩
  by_cases hs : ∀ s ∈ Ioo m (min b (m + δ)), (Γ s).dir ∈ B.sing
  · obtain ⟨σ, hσ, hKσ, hd⟩ := hΓ.exists_ray hω hK h0 hm' ((min_le_left _ _).trans h1) hO
      (fun s h => hr s (hsub s h).1) hs
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 hm'
    refine ⟨u, (hsub u hu).1, valIn_of_isRad hK (v := ((Γ u).r : ℝ) • ω σ)
      ⟨hr u (hsub u hu).1, _, Or.inl ⟨hs u hu, rfl⟩, 1, by rw [hd u hu]; rfl⟩
      (hK.smul (NNReal.coe_pos.2 (hr u (hsub u hu).1)) hKσ)⟩
  · push Not at hs
    obtain ⟨u, hu, hus⟩ := hs
    exact ⟨u, (hsub u hu).1, fun v hv => hK.base v ((hw u (hsub u hu).2 hus v hv).1 hu.1)⟩

/-- The last passage at the vertex. -/
theorem exists_last_vertex (hc : ContinuousOn Γ (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∃ s ∈ Icc a b, (Γ s).r = 0) :
    ∃ m ∈ Icc a b, (Γ m).r = 0 ∧ ∀ s ∈ Ioc m b, 0 < (Γ s).r := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have hcl : IsClosed (Icc a b ∩ (fun s => (Γ s).r) ⁻¹' {0}) :=
    ((Susp.continuous_r.comp_continuousOn hc).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hcp : IsCompact (Icc a b ∩ (fun s => (Γ s).r) ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨m, ⟨hm, hm0⟩, hmax⟩ := hcp.exists_isGreatest (by obtain ⟨s, h1, h2⟩ := h; exact ⟨s, h1, h2⟩)
  refine ⟨m, hm, hm0, fun s hs => pos_iff_ne_zero.2 fun h => ?_⟩
  exact absurd (hmax ⟨⟨hm.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)

/-- **The trapping theorem**, the vertex and the rays allowed. -/
theorem IsReadCurve.trap [DiscreteTopology B.sing] (hω : B.IsRayDir ω) (hK : IsTrap κ R K)
    (hΓ : B.IsReadCurve κ ω R Γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : B.ValIn ω K (Γ a)) : B.ValIn ω K (Γ b) := by
  by_cases hv : ∃ s ∈ Icc a b, (Γ s).r = 0
  · obtain ⟨m, hm, hm0, hmr⟩ := exists_last_vertex hΓ.cont ha hb hv
    rcases hm.2.lt_or_eq with hlt | rfl
    · obtain ⟨u, hu, huK⟩ := hΓ.exists_after hω hK (ha.trans hm.1) hlt hb hm0 hmr
      exact hΓ.trap_off hω hK (ha.trans (hm.1.trans hu.1.le)) hu.2 hb
        (fun s hs => hmr s ⟨hu.1.trans_le hs.1, hs.2⟩) huK
    · exact valIn_of_r_eq_zero hm0
  · push Not at hv
    exact hΓ.trap_off hω hK ha hab hb (fun s hs => pos_iff_ne_zero.2 (hv s hs)) h

open Classical in
/-- `Q` of a developed radial value of `z` (it does not depend on the value, `valQ_eq`). -/
def valQ (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (z : Susp S) : ℝ :=
  if h : ∃ v, B.IsRad ω z v then Causal.Flat.minkQ h.choose else 0

theorem valQ_eq {z : Susp S} {v : 𝕄} (hv : B.IsRad ω z v) :
    B.valQ ω z = Causal.Flat.minkQ v := by
  have h : ∃ v, B.IsRad ω z v := ⟨v, hv⟩
  rw [valQ, dif_pos h]
  obtain ⟨g, hg⟩ := h.choose_spec.unique hv
  rw [hg, Causal.Flat.lorentz.minkQ_apply g.2]

/-- **In the cone, off the vertex, `Q` does not increase** along the curve; where it is constant, the
direction is constant and the radius does not decrease. -/
theorem IsReadCurve.valQ_step (hω : B.IsRayDir ω) (hK : IsTrap κ R K) (hΓ : B.IsReadCurve κ ω R Γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < (Γ s).r) (h : B.ValIn ω K (Γ s)) :
    ∃ δ > 0, ∀ u ∈ parWin s δ, B.ValIn ω K (Γ u) →
      (s < u → B.valQ ω (Γ u) ≤ B.valQ ω (Γ s) ∧ (B.valQ ω (Γ u) = B.valQ ω (Γ s) →
        (Γ u).dir = (Γ s).dir ∧ ((Γ s).r : ℝ) ≤ (Γ u).r)) ∧
      (u < s → B.valQ ω (Γ s) ≤ B.valQ ω (Γ u) ∧ (B.valQ ω (Γ u) = B.valQ ω (Γ s) →
        (Γ u).dir = (Γ s).dir ∧ ((Γ u).r : ℝ) ≤ (Γ s).r)) := by
  obtain ⟨v₀, hv₀, hw⟩ := hΓ.read s hs hr
  have hst := (hK.step v₀ (h _ hv₀) (hv₀.ne_zero hω))
  obtain ⟨δ, hδ, hw⟩ := hw _ (((Continuous.prodMk_right v₀).continuousAt.eventually hst).and
    ((Continuous.prodMk_left v₀).continuousAt.eventually hst))
  have hr' : (0 : ℝ) ≤ (Γ s).r := NNReal.coe_nonneg _
  refine ⟨δ, hδ, fun u hu huK => ?_⟩
  obtain ⟨v, ⟨h1, h2⟩, hv, k1, k2, k3⟩ := hw u hu
  rw [valQ_eq hv, valQ_eq hv₀]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · obtain ⟨-, j2, j3⟩ := h1 (h _ hv₀) (k1 hlt)
    refine ⟨j2, fun e => ?_⟩
    obtain ⟨c, hc, hcv⟩ := j3 e
    obtain ⟨i1, i2⟩ := k3 c (by linarith) hcv
    exact ⟨i1, by rw [i2]; nlinarith⟩
  · obtain ⟨-, j2, j3⟩ := h2 (huK _ hv) (k2 hlt)
    refine ⟨j2, fun e => ?_⟩
    obtain ⟨c, hc, hcv⟩ := j3 e.symm
    have hc0 : 0 < c := by linarith
    have hcv' : v = c⁻¹ • v₀ := by
      have hcv' : v₀ = c • v := hcv
      rw [hcv', smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    obtain ⟨i1, i2⟩ := k3 c⁻¹ (inv_pos.2 hc0) hcv'
    refine ⟨i1, ?_⟩
    rw [i2]
    exact mul_le_of_le_one_left hr' (inv_le_one_of_one_le₀ hc)

/-- **A closed curve with one point in the trap is constant**, the vertex allowed. -/
theorem IsReadCurve.eq_of_closed [DiscreteTopology B.sing] (hω : B.IsRayDir ω) (hK : IsTrap κ R K)
    {R' : KAmb 2 → KAmb 2 → Prop} {K' : 𝕄 → Prop} (hK' : IsTrap κ R' K')
    (hKK : ∀ v, K v → K' v → v = 0) (hΓ : B.IsReadCurve κ ω R Γ)
    (hΓ' : B.IsReadCurve κ ω R' fun s => Γ (1 - s)) (h01 : Γ 0 = Γ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : B.ValIn ω K (Γ t)) :
    ∀ s ∈ Icc (0 : ℝ) 1, Γ s = Γ 0 := by
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, B.ValIn ω K (Γ s) := fun s hs =>
    hΓ.trap hω hK le_rfl hs.1 hs.2 (h01 ▸ hΓ.trap hω hK ht.1 ht.2 le_rfl h)
  by_cases hv : ∃ m ∈ Icc (0 : ℝ) 1, (Γ m).r = 0
  · obtain ⟨m, hm, hm0⟩ := hv
    have h1 : B.ValIn ω K' (Γ 0) := by
      have := hΓ'.trap hω hK' (a := 1 - m) (b := 1) (by linarith [hm.2]) (by linarith [hm.1]) le_rfl
        (by simp only [sub_sub_cancel]; exact valIn_of_r_eq_zero hm0)
      simpa using this
    have h2 : ∀ s ∈ Icc (0 : ℝ) 1, B.ValIn ω K' (Γ s) := fun s hs => by
      have := hΓ'.trap hω hK' (a := 0) (b := 1 - s) le_rfl (by linarith [hs.2]) (by linarith [hs.1])
        (by simp only [sub_zero]; rw [← h01]; exact h1)
      simpa using this
    have h3 : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ (Susp.O : Set (Susp S)) := fun s hs => by
      by_contra hn
      obtain ⟨v, hv⟩ := exists_isRad (B := B) (ω := ω) (Susp.notMem_O_iff.1 hn)
      exact hv.ne_zero hω (hKK v (hall s hs v hv) (h2 s hs v hv))
    exact fun s hs => Susp.eq_of_mem_O (h3 s hs) (h3 0 ⟨le_rfl, zero_le_one⟩)
  push Not at hv
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Γ s).r := fun s hs => pos_iff_ne_zero.2 (hv s hs)
  have hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → B.valQ ω (Γ b) ≤ B.valQ ω (Γ a) := by
    intro a b ha hab hb
    refine le_of_pointwise (f := fun s => B.valQ ω (Γ s)) ha hab hb fun s hs => ?_
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
    obtain ⟨δ, hδ, hw⟩ := hΓ.valQ_step hω hK hsI (hpos s hsI) (hall s hsI)
    exact ⟨δ, hδ, fun u hu _ => ⟨fun hlt => ((hw u hu (hall u hu.2)).1 hlt).1,
      fun hlt => ((hw u hu (hall u hu.2)).2 hlt).1⟩⟩
  have hfc : ∀ s ∈ Icc (0 : ℝ) 1, B.valQ ω (Γ s) = B.valQ ω (Γ 0) := fun s hs =>
    le_antisymm (hf 0 s le_rfl hs.1 hs.2) (by
      have := hf s 1 hs.1 hs.2 le_rfl
      rwa [← h01] at this)
  have hst : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ u ∈ parWin s δ, (Γ u).dir = (Γ s).dir ∧
      (s < u → ((Γ s).r : ℝ) ≤ (Γ u).r) ∧ (u < s → ((Γ u).r : ℝ) ≤ (Γ s).r) := fun s hs => by
    obtain ⟨δ, hδ, hw⟩ := hΓ.valQ_step hω hK hs (hpos s hs) (hall s hs)
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have e : B.valQ ω (Γ u) = B.valQ ω (Γ s) := (hfc u hu.2).trans (hfc s hs).symm
    obtain ⟨k1, k2⟩ := hw u hu (hall u hu.2)
    rcases lt_trichotomy s u with hlt | rfl | hlt
    · exact ⟨((k1 hlt).2 e).1, fun _ => ((k1 hlt).2 e).2, fun h => absurd h hlt.asymm⟩
    · exact ⟨rfl, fun _ => le_rfl, fun _ => le_rfl⟩
    · exact ⟨((k2 hlt).2 e).1, fun h => absurd h hlt.asymm, fun _ => ((k2 hlt).2 e).2⟩
  have hrm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ((Γ a).r : ℝ) ≤ (Γ b).r := by
    intro a b ha hab hb
    have := le_of_pointwise (f := fun s => -((Γ s).r : ℝ)) ha hab hb fun s hs => by
      obtain ⟨δ, hδ, hw⟩ := hst s ⟨ha.trans hs.1, hs.2.trans hb⟩
      exact ⟨δ, hδ, fun u hu _ => ⟨fun hlt => neg_le_neg ((hw u hu).2.1 hlt),
        fun hlt => neg_le_neg ((hw u hu).2.2 hlt)⟩⟩
    linarith
  intro s hs
  refine Susp.eq_of_dir_eq_of_r_eq ?_ (NNReal.coe_injective (le_antisymm ?_ (hrm 0 s le_rfl hs.1 hs.2)))
  · by_contra hne
    classical
    have := le_of_pointwise (f := fun u => if (Γ u).dir = (Γ 0).dir then (0 : ℝ) else 1) le_rfl
      hs.1 hs.2 fun x hx => by
        obtain ⟨δ, hδ, hw⟩ := hst x ⟨hx.1, hx.2.trans hs.2⟩
        exact ⟨δ, hδ, fun u hu _ => by simp only [(hw u hu).1, le_refl, implies_true, and_self]⟩
    simp only [hne, if_false, if_true] at this
    linarith
  · have := hrm s 1 hs.1 hs.2 le_rfl
    rwa [← h01] at this

end Trap

/-! ## 4. The own curves are read curves; time reversal; the two causal cones -/

section Own

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}
variable {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {Γ : ℝ → Susp S}

/-- **An own curve is a read curve**, `Σ` a lifted singular HS-surface. -/
theorem IsOwnCurve.isReadCurve (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    (hR : IsKInvariant κ R) (hΓ : B.IsOwnCurve κ R Γ) : B.IsReadCurve κ ω R Γ := by
  haveI := hB.2.1
  obtain ⟨hc, h⟩ := hΓ
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Γ s).r → (Γ s).dir ∈ B.sing →
      (B.kSuspStructure κ).LineClauseS R Γ s := fun s hs hr hσ => by
    have hsA := (mem_kSuspSing_iff_dir (κ := κ) hr).2 hσ
    have hO := Susp.notMem_O_iff.2 hr
    obtain ⟨-, -, -, -, -, L, tL, C, Δ, -, -, -, hv⟩ := B.isSingLinePoint_of_notMem_O κ hB hsA hO
    exact (h s hs).2.1 hO ⟨hsA, L, tL, C, Δ, hv⟩
  refine ⟨hc, fun s hs hr => ?_, fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs hr hσ => ?_⟩
  · by_cases hσ : (Γ s).dir ∈ B.sing
    · exact (readAt_of_ray hω hR hc hs hr hσ (hline s hs hr hσ)).1
    · exact readAt_of_reg hR hc hs hr hσ
        ((h s hs).1 fun hn => hσ ((mem_kSuspSing_iff_dir hr).1 hn))
  · obtain ⟨δ, hδ, hw⟩ := (h s hs).2.2 h0
    refine ⟨δ, hδ, fun u hu hus v hv => ?_⟩
    obtain ⟨hur, w, hw', g, rfl⟩ := hv
    rcases hw' with ⟨hn, -⟩ | ⟨a, ha, hua, rfl⟩
    · exact absurd hn hus
    have hdv : B.IsVDevVal κ (Γ u) (kStraight κ (a.radial (Γ u))) :=
      Or.inl ⟨fun hn => hus ((mem_kSuspSing_iff_dir hur).1 hn), a, ha,
        mem_kConeChart_source_iff.2 ⟨hur, hua⟩, rfl⟩
    have hdv₀ : B.IsVDevVal κ (Γ s) (kBase 2) := Or.inr ⟨h0, rfl⟩
    have e : kStraight κ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (((Γ u).r : ℝ) • a.lift (Γ u).dir)) =
        kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (a.radial (Γ u))) := by
      rw [← radial_eq]; exact kStraight_lorentz κ g.2 _
    rw [e]
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have := (hR (kLinGroup κ 2 g) _ (kStraight κ (a.radial (Γ u))) (kBase_mem κ)).2
        (hw s (mem_parWin_self hs hδ) u hu hlt (Or.inl h0) _ _ hdv₀ hdv)
      rw [← kLin_kBase (g : 𝕄 ≃ₗ[ℝ] 𝕄)]; exact this
    · have := (hR (kLinGroup κ 2 g) _ (kBase 2) (kE_subset κ (kStraight_mem_kE κ _))).2
        (hw u hu s (mem_parWin_self hs hδ) hlt (Or.inr h0) _ _ hdv hdv₀)
      rw [← kLin_kBase (g : 𝕄 ≃ₗ[ℝ] 𝕄)]; exact this
  · obtain ⟨δ, hδ, hw⟩ := (h s hs).2.2 h0
    refine ⟨δ, hδ, fun u hu hne hu0 => ?_⟩
    have hdv : ∀ t, (Γ t).r = 0 → B.IsVDevVal κ (Γ t) (kBase 2) := fun t ht => Or.inr ⟨ht, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hw u hu s (mem_parWin_self hs hδ) hlt (Or.inr h0) _ _ (hdv u hu0) (hdv s h0)
    · exact hw s (mem_parWin_self hs hδ) u hu hlt (Or.inl h0) _ _ (hdv s h0) (hdv u hu0)
  · exact (readAt_of_ray hω hR hc hs hr hσ (hline s hs hr hσ)).2

theorem IsOwnCurve.mono {R' : KAmb 2 → KAmb 2 → Prop} (hR : ∀ a b, R a b → R' a b)
    (h : B.IsOwnCurve κ R Γ) : B.IsOwnCurve κ R' Γ := by
  refine ⟨h.1, fun s hs => ⟨fun hn => ?_, fun hO hl => ?_, fun hO => ?_⟩⟩
  · obtain ⟨e, he, ε, hε, hw⟩ := (h.2 s hs).1 hn
    exact ⟨e, he, ε, hε, fun s₁ h₁ => ⟨(hw s₁ h₁).1, fun s₂ h₂ h12 =>
      hR _ _ ((hw s₁ h₁).2 s₂ h₂ h12)⟩⟩
  · obtain ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := (h.2 s hs).2.1 hO hl
    exact ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, fun s₁ h₁ s₂ h₂ h12 ho q₁ q₂ k₁ k₂ =>
      hR _ _ (hw s₁ h₁ s₂ h₂ h12 ho q₁ q₂ k₁ k₂)⟩
  · obtain ⟨ε, hε, hw⟩ := (h.2 s hs).2.2 hO
    exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 ho q₁ q₂ k₁ k₂ => hR _ _ (hw s₁ h₁ s₂ h₂ h12 ho q₁ q₂ k₁ k₂)⟩

theorem mem_parWin_rev {s u δ : ℝ} (hu : u ∈ parWin (1 - s) δ) : 1 - u ∈ parWin s δ :=
  ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, by linarith [hu.2.2], by linarith [hu.2.1]⟩

/-- **Time reversal.** -/
theorem IsReadCurve.rev (h : B.IsReadCurve κ ω R Γ) :
    B.IsReadCurve κ ω (fun x y => R y x) fun s => Γ (1 - s) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hW : ∀ {s u δ : ℝ}, u ∈ parWin s δ → 1 - u ∈ parWin (1 - s) δ := fun hu =>
    mem_parWin_rev (by rwa [sub_sub_cancel])
  refine ⟨h.cont.comp (continuousOn_const.sub continuousOn_id) hI, fun s hs hr => ?_,
    fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs hr hσ => ?_⟩
  · obtain ⟨v₀, hv₀, hw⟩ := h.read _ (hI s hs) hr
    refine ⟨v₀, hv₀, fun W hW' => ?_⟩
    obtain ⟨δ, hδ, hw⟩ := hw W hW'
    refine ⟨δ, hδ, fun u hu => ?_⟩
    obtain ⟨v, hvW, hv, k1, k2, k3⟩ := hw _ (hW hu)
    exact ⟨v, hvW, hv, fun hlt => k2 (by linarith), fun hlt => k1 (by linarith), k3⟩
  · obtain ⟨δ, hδ, hw⟩ := h.vertex _ (hI s hs) h0
    exact ⟨δ, hδ, fun u hu hus v hv => ⟨fun hlt => (hw _ (hW hu) hus v hv).2 (by linarith),
      fun hlt => (hw _ (hW hu) hus v hv).1 (by linarith)⟩⟩
  · obtain ⟨δ, hδ, hw⟩ := h.loop _ (hI s hs) h0
    exact ⟨δ, hδ, fun u hu hne hu0 => hw _ (hW hu) (fun e => hne (by linarith)) hu0⟩
  · obtain ⟨δ, hδ, hw⟩ := h.ray _ (hI s hs) hr hσ
    exact ⟨δ, hδ, fun u hu hu0 hd => ⟨fun hlt => (hw _ (hW hu) hu0 hd).2 (by linarith),
      fun hlt => (hw _ (hW hu) hu0 hd).1 (by linarith)⟩⟩

/-- `KLe κ` traps in the closed future cone. -/
theorem isTrap_future (κ : ℝ) : IsTrap κ (KLe κ) (CausCone true) where
  closed := isClosed_causCone true
  inv g _ := Causal.Flat.lorentz.isFutureCausal_apply_iff g.2
  smul hc _ h := (causCone_smul hc).2 h
  nonpos h := h.2
  step _ hv hv0 := eventually_kle_future hv hv0
  base _ h := isFutureCausal_of_kle_kBase_kStraight h
  ray w hw0 hw r₀ hr₀ := by
    rcases minkQ_pos_or_isFutureCausal_or_neg w with hp | hp | hp
    · exact Eventually.of_forall fun q h1 h2 h => (eq_of_kle_ray_of_pos hp h1 h2 h).ge
    · exact absurd hp hw
    · exact eventually_le_of_kle_ray_of_past hp hw0 hr₀

/-- The reversed `KLe κ` traps in the closed past cone. -/
theorem isTrap_past (κ : ℝ) : IsTrap κ (fun x y => KLe κ y x) (CausCone false) where
  closed := isClosed_causCone false
  inv g v := by
    show Causal.Flat.IsFutureCausal (-((g : 𝕄 ≃ₗ[ℝ] 𝕄) v)) ↔ Causal.Flat.IsFutureCausal (-v)
    rw [← map_neg]; exact Causal.Flat.lorentz.isFutureCausal_apply_iff g.2
  smul hc _ h := (causCone_smul hc).2 h
  nonpos {v} h := by have := h.2; rwa [Causal.Flat.minkQ_neg] at this
  step _ hv hv0 := eventually_kle_past hv hv0
  base _ h := isFutureCausal_neg_of_kle_kStraight_kBase h
  ray w hw0 hw r₀ hr₀ := by
    rcases minkQ_pos_or_isFutureCausal_or_neg w with hp | hp | hp
    · exact Eventually.of_forall fun q h1 h2 h => (eq_of_kle_ray_of_pos hp h2 h1 h).le
    · exact Eventually.of_forall fun q h1 h2 h => le_of_kle_ray_of_future hp hw0 h2 h1 h
    · exact absurd hp hw

/-! ### `KLt` is strict -/

theorem klt_irrefl {κ : ℝ} {a : KAmb 2} (ha : a ∈ kModel κ 2) : ¬ KLt κ a a := by
  rintro ⟨-, h, -⟩
  rw [show kPolar κ a a = 1 by rw [kPolar_self]; exact ha, one_smul, sub_self] at h
  simp [kMetric, Causal.Flat.minkQ] at h

theorem minkQ_neg_of_klt_kBase {κ : ℝ} {u : 𝕄} (h : KLt κ (kBase 2) (kStraight κ u)) :
    Causal.Flat.minkQ u < 0 := by
  obtain ⟨-, hm, -⟩ := h
  have e : kStraight κ u - kPolar κ (kBase 2) (kStraight κ u) • kBase 2 =
      ((0 : ℝ), kStrM (κ * Causal.Flat.minkQ u) • u) := by
    rw [kPolar_kBase]
    refine Prod.ext ?_ ?_ <;> simp [kBase, kStraight]
  rw [e] at hm
  simp only [kMetric, Causal.Flat.minkQ_smul] at hm
  have hm' : kStrM (κ * Causal.Flat.minkQ u) ^ 2 * Causal.Flat.minkQ u < 0 := by simpa using hm
  by_contra hn
  exact absurd hm' (not_lt.2 (mul_nonneg (sq_nonneg _) (not_lt.1 hn)))

theorem minkQ_ne_zero_of_klt_ray {κ : ℝ} {w : 𝕄} {r₁ r₂ : ℝ}
    (h : KLt κ (kStraight κ (r₁ • w)) (kStraight κ (r₂ • w))) : Causal.Flat.minkQ w ≠ 0 := by
  intro hQ
  have e : ∀ t : ℝ, kStraight κ (t • w) = ((1 : ℝ), t • w) := fun t => by
    simp only [kStraight, Causal.Flat.minkQ_smul, hQ, mul_zero, kStrX_of_nonpos le_rfl,
      kStrM_of_nonpos le_rfl, sub_zero, Real.sqrt_one, one_smul]
  obtain ⟨-, hm, -⟩ := h
  rw [e, e] at hm
  have hP : kPolar κ ((1 : ℝ), r₁ • w) ((1 : ℝ), r₂ • w) = 1 := by
    simp only [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      ← Causal.Flat.minkQ_eq_minkB, hQ]; ring
  rw [hP, one_smul] at hm
  simp only [kMetric, Prod.fst_sub, Prod.snd_sub, sub_self, ← sub_smul, Causal.Flat.minkQ_smul,
    hQ] at hm
  simp at hm

theorem minkQ_neg_of_klt_kBase' {κ : ℝ} {u : 𝕄} (h : KLt κ (kStraight κ u) (kBase 2)) :
    Causal.Flat.minkQ u < 0 := by
  have hc := isFutureCausal_neg_of_kle_kStraight_kBase h.kle
  have hQ : Causal.Flat.minkQ u ≤ 0 := by have := hc.2; rwa [Causal.Flat.minkQ_neg] at this
  refine lt_of_le_of_ne hQ fun h0 => ?_
  refine minkQ_ne_zero_of_klt_ray (κ := κ) (w := u) (r₁ := 1) (r₂ := 0) ?_ h0
  rwa [one_smul, zero_smul, kStraight_zero]

/-- **From the vertex, a strict curve ends in the open cone.** -/
theorem IsReadCurve.neg_of_vertex [DiscreteTopology B.sing] (hω : B.IsRayDir ω) {K : 𝕄 → Prop}
    (hK : IsTrap κ R K) {R' : KAmb 2 → KAmb 2 → Prop}
    (hb : ∀ u : 𝕄, R' (kBase 2) (kStraight κ u) → Causal.Flat.minkQ u < 0)
    (hray : ∀ (w : 𝕄) (r₁ r₂ : ℝ), R' (kStraight κ (r₁ • w)) (kStraight κ (r₂ • w)) →
      Causal.Flat.minkQ w ≠ 0)
    (hΓ : B.IsReadCurve κ ω R Γ) (hΓ' : B.IsReadCurve κ ω R' Γ) (h0 : (Γ 0).r = 0)
    (h1 : 0 < (Γ 1).r) : B.ValIn ω K (Γ 1) ∧ B.valQ ω (Γ 1) < 0 := by
  have hG : ∀ s ∈ Icc (0 : ℝ) 1, B.ValIn ω K (Γ s) := fun s hs =>
    hΓ.trap hω hK le_rfl hs.1 hs.2 (valIn_of_r_eq_zero h0)
  refine ⟨hG 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  obtain ⟨m, hm, hm0, hmr⟩ := exists_last_vertex hΓ.cont (a := 0) (b := 1) le_rfl le_rfl
    ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hm1 : m < 1 := lt_of_le_of_ne hm.2 fun h => by rw [h] at hm0; exact h1.ne' hm0
  -- a parameter after `m` with `Q < 0`
  obtain ⟨u, hu, huQ⟩ : ∃ u ∈ Ioc m 1, B.valQ ω (Γ u) < 0 := by
    obtain ⟨δ, hδ, hw⟩ := hΓ'.vertex m hm hm0
    have hm' : m < min 1 (m + δ) := lt_min hm1 (by linarith)
    have hsub : ∀ s ∈ Ioo m (min 1 (m + δ)), s ∈ Ioc m 1 ∧ s ∈ parWin m δ := fun s hs => by
      have k1 := hs.2.trans_le (min_le_left _ _)
      have k2 := hs.2.trans_le (min_le_right _ _)
      exact ⟨⟨hs.1, k1.le⟩, ⟨by linarith [hs.1], k2⟩, by linarith [hs.1, hm.1], by linarith⟩
    by_cases hs : ∀ s ∈ Ioo m (min 1 (m + δ)), (Γ s).dir ∈ B.sing
    · obtain ⟨σ, hσ, hKσ, hd⟩ := hΓ.exists_ray hω hK hm.1 hm' (min_le_left _ _) hm0
        (fun s h => hmr s (hsub s h).1) hs
      obtain ⟨s, hsI⟩ := nonempty_Ioo.2 hm'
      have hsr := hmr s (hsub s hsI).1
      obtain ⟨δ', hδ', hw'⟩ := hΓ'.ray s (hsub s hsI).2.2 hsr (hs s hsI)
      obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hsI.2 (show s < s + δ' by linarith))
      have huI : u ∈ Ioo m (min 1 (m + δ)) := ⟨hsI.1.trans hu1, hu2.trans_le (min_le_left _ _)⟩
      have hur := hmr u (hsub u huI).1
      have hk := (hw' u ⟨⟨by linarith, hu2.trans_le (min_le_right _ _)⟩, (hsub u huI).2.2⟩ hur
        ((hd u huI).trans (hd s hsI).symm)).1 hu1
      rw [hd s hsI] at hk
      have hQ : Causal.Flat.minkQ (ω σ) < 0 := lt_of_le_of_ne (hK.nonpos hKσ) (hray _ _ _ hk)
      refine ⟨u, (hsub u huI).1, ?_⟩
      rw [valQ_eq (v := ((Γ u).r : ℝ) • ω σ) ⟨hur, _, Or.inl ⟨hs u huI, rfl⟩, 1, by
        rw [hd u huI]; rfl⟩, Causal.Flat.minkQ_smul]
      exact mul_neg_of_pos_of_neg (pow_pos (NNReal.coe_pos.2 hur) 2) hQ
    · push Not at hs
      obtain ⟨u, hu, hus⟩ := hs
      obtain ⟨v, hv⟩ := exists_isRad (B := B) (ω := ω) (hmr u (hsub u hu).1)
      exact ⟨u, (hsub u hu).1, by
        rw [valQ_eq hv]; exact hb v ((hw u (hsub u hu).2 hus v hv).1 hu.1)⟩
  refine lt_of_le_of_lt ?_ huQ
  refine le_of_pointwise (f := fun s => B.valQ ω (Γ s)) (hm.1.trans hu.1.le) hu.2 le_rfl fun s hs => ?_
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(hm.1.trans hu.1.le).trans hs.1, hs.2⟩
  obtain ⟨δ, hδ, hw⟩ := hΓ.valQ_step hω hK hsI (hmr s ⟨hu.1.trans_le hs.1, hs.2⟩) (hG s hsI)
  exact ⟨δ, hδ, fun x hx _ => ⟨fun hlt => ((hw x hx (hG x hx.2)).1 hlt).1,
    fun hlt => ((hw x hx (hG x hx.2)).2 hlt).1⟩⟩

end Own

/-! ## 5. The parts of `Σ` -/

section Parts

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}

/-- **`ℍ²±(Σ) ∪ ∂ℍ²±(Σ)`**, singular points included: `hypPart b` (`ℍ²±(Σ)`) and the photons of sign
`b` (`PhotonSides.bdPart`: the points whose chart value, or the base point of a link of which, is in `∂ℍ²±`). -/
def causPart (B : LiftedSingularHSStructure S) (b : Bool) : Set S :=
  B.toSingular.hypPart b ∪ PhotonSides.bdPart B.toSingular b

/-- The direction of a singular point is the base point of a link of it at `p̄`. -/
theorem exists_link_of_isRayDir (hω : B.IsRayDir ω) {σ : S} (hσ : σ ∈ B.sing) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), B.toSingular.IsApexLink σ C ∧
      ω σ = (C.pt : 𝕄) := by
  obtain ⟨L, tL, C, Δ, φ, hσφ, hφ, hw⟩ := hω σ hσ
  have hi : B.toSingular.IsIso Δ.suspStructure φ := by
    rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso
  haveI := C.nonempty
  rcases (hφ.1 σ hσφ).2 hσ with h0 | h0
  · exact ⟨L, tL, C, ⟨Δ, φ, hσφ, hi, h0⟩, by rw [hw, GammaLinkCircle.poleDir, h0]; simp⟩
  · refine ⟨L, tL, C.antipode, SingularHSStructure.isApexLink_antipode_of_south Δ hσφ hi (BiSusp.eq_south_of_ht h0), ?_⟩
    rw [hw, GammaLinkCircle.poleDir, h0, GammaLinkCircle.antipode_pt, coe_neg_sphere]; simp

theorem mem_regPiece_iff_lift {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S}
    (hσ : σ ∈ a.chart.source) (P : HSPiece) :
    σ ∈ B.toSingular.regPiece P ↔ a.chart σ ∈ HS.piece 2 P := by
  rw [HS.mem_piece_iff_region]
  exact B.toSingular.mem_regPiece_iff_region (e := a.chart) ⟨a, ha, rfl⟩ hσ

theorem IsDir.hypCone_iff (hω : B.IsRayDir ω) {σ : S} {w : 𝕄} (h : B.IsDir ω σ w) (b : Bool) :
    HypCone b w ↔ σ ∈ B.toSingular.hypPart b := by
  rcases h with ⟨hσ, rfl⟩ | ⟨a, ha, hσ, rfl⟩
  · obtain ⟨L, tL, C, hC, hw⟩ := exists_link_of_isRayDir hω hσ
    rw [hw, ← GammaLinkCircle.DevData.mem_piece_hypPiece_iff]
    constructor
    · exact fun h => Or.inr ⟨L, tL, C, hC, h⟩
    · rintro (h | h)
      · exact absurd hσ (B.toSingular.regPiece_subset_compl_sing _ h)
      · exact (SingularHSStructure.mem_singPiece_iff_forall.1 h).2 L tL C hC
  · rw [a.lift_eq σ hσ, hypCone_smul (norm_pos_iff.2 (a.lift_ne σ hσ)), ← GammaLinkCircle.DevData.mem_piece_hypPiece_iff,
      ← mem_regPiece_iff_lift ha hσ]
    exact ⟨Or.inl, fun h => h.resolve_right fun h' =>
      notMem_sing_of_mem_chart ha hσ (B.toSingular.singPiece_subset_sing _ h')⟩

theorem IsDir.causCone_iff (hω : B.IsRayDir ω) {σ : S} {w : 𝕄} (h : B.IsDir ω σ w) (b : Bool) :
    CausCone b w ↔ σ ∈ B.causPart b := by
  have key : ∀ x : HS 2, CausCone b (x : 𝕄) ↔ HypCone b (x : 𝕄) ∨ x ∈ HS.piece 2 (bdPiece b) :=
    fun x => by rw [← mem_closedPiece_iff, ← GammaLinkCircle.DevData.mem_piece_hypPiece_iff]; rfl
  have hh := h.hypCone_iff hω b
  rw [causPart, mem_union, ← hh]
  rcases h with ⟨hσ, rfl⟩ | ⟨a, ha, hσ, rfl⟩
  · obtain ⟨L, tL, C, hC, hw⟩ := exists_link_of_isRayDir hω hσ
    rw [hw, key]
    refine or_congr_right ⟨fun h => Or.inr ⟨L, tL, C, hC, h⟩, ?_⟩
    rintro (h | h)
    · exact absurd hσ (B.toSingular.regPiece_subset_compl_sing _ h)
    · exact (SingularHSStructure.mem_singPiece_iff_forall.1 h).2 L tL C hC
  · rw [a.lift_eq σ hσ, hypCone_smul (norm_pos_iff.2 (a.lift_ne σ hσ)),
      causCone_smul (norm_pos_iff.2 (a.lift_ne σ hσ)), key, ← mem_regPiece_iff_lift ha hσ]
    exact or_congr_right ⟨Or.inl, fun h => h.resolve_right fun h' =>
      notMem_sing_of_mem_chart ha hσ (B.toSingular.singPiece_subset_sing _ h')⟩

theorem causCone_lorentz (g : Causal.Flat.lorentz 2) {b : Bool} {v : 𝕄} :
    CausCone b ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) ↔ CausCone b v := by
  cases b
  · exact (isTrap_past 0).inv g v
  · exact (isTrap_future 0).inv g v

theorem IsRad.causCone_iff (hω : B.IsRayDir ω) {z : Susp S} {v : 𝕄} (h : B.IsRad ω z v)
    (b : Bool) : CausCone b v ↔ z.dir ∈ B.causPart b := by
  obtain ⟨hz, w, hw, g, rfl⟩ := h
  rw [causCone_lorentz, causCone_smul (NNReal.coe_pos.2 hz), hw.causCone_iff hω]

theorem IsRad.hypCone_iff (hω : B.IsRayDir ω) {z : Susp S} {v : 𝕄} (h : B.IsRad ω z v)
    (b : Bool) : CausCone b v ∧ Causal.Flat.minkQ v < 0 ↔ z.dir ∈ B.toSingular.hypPart b := by
  obtain ⟨hz, w, hw, g, rfl⟩ := h
  have hr : (0 : ℝ) < z.r := NNReal.coe_pos.2 hz
  rw [causCone_lorentz, causCone_smul hr, Causal.Flat.lorentz.minkQ_apply g.2,
    Causal.Flat.minkQ_smul, ← hw.hypCone_iff hω]
  constructor
  · rintro ⟨h1, h2⟩
    exact hypCone_of_causCone h1 (by
      by_contra hn; exact absurd h2 (not_lt.2 (mul_nonneg (sq_nonneg _) (not_lt.1 hn))))
  · intro h
    refine ⟨h.causCone, mul_neg_of_pos_of_neg (pow_pos hr 2) ?_⟩
    cases b
    · have := h.2; rwa [Causal.Flat.minkQ_neg] at this
    · exact h.2

omit [TopologicalSpace S] in
theorem mem_suspCone_iff {H : Set S} {z : Susp S} : z ∈ suspCone H ↔ 0 < z.r ∧ z.dir ∈ H := by
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, by rw [Susp.dir_mk_of_pos h2]; exact h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(z.dir, z.r), ⟨h2, h1⟩, Susp.mk_dir_r z⟩

theorem valIn_iff (hω : B.IsRayDir ω) (b : Bool) (z : Susp S) :
    B.ValIn ω (CausCone b) z ↔ z ∈ (Susp.O : Set (Susp S)) ∪ suspCone (B.causPart b) := by
  rw [mem_union, mem_suspCone_iff]
  constructor
  · intro h
    by_cases hz : z ∈ (Susp.O : Set (Susp S))
    · exact Or.inl hz
    · have hz' := Susp.notMem_O_iff.1 hz
      obtain ⟨v, hv⟩ := exists_isRad (B := B) (ω := ω) hz'
      exact Or.inr ⟨hz', (hv.causCone_iff hω b).1 (h v hv)⟩
  · rintro (h | ⟨-, h⟩)
    · exact valIn_of_r_eq_zero h
    · exact fun v hv => (hv.causCone_iff hω b).2 h

end Parts

/-! ## 6. The radial curves -/

section Radial

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}

/-- The radial curve of the ray over `σ`: from the vertex to `[σ, r]` (`b = true`), or from `[σ, r]` to
the vertex. -/
def rayCurve (b : Bool) (σ : S) (r : ℝ) (s : ℝ) : Susp S :=
  Susp.mk (σ, Real.toNNReal (GammaLinkCircle.DevData.radPar b r s))

open GammaLinkCircle.DevData in
theorem isOwnCurve_rayCurve (hω : B.IsRayDir ω) {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {b : Bool}
    {σ : S} {r : ℝ} (hr : 0 < r)
    (hrad : ∀ w, B.IsDir ω σ w → ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ →
      R (kStraight κ (radPar b r s₁ • w)) (kStraight κ (radPar b r s₂ • w))) :
    B.IsOwnCurve κ R (rayCurve b σ r) := by
  have hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ radPar b r s := fun s hs => radPar_nonneg b hr hs
  have hγc : Continuous (rayCurve b σ r) := Susp.continuous_mk.comp (continuous_const.prodMk
    (continuous_real_toNNReal.comp (continuous_radPar b _)))
  have hO : ∀ s ∈ Icc (0 : ℝ) 1, (rayCurve b σ r s ∈ (Susp.O : Set (Susp S)) ↔ radPar b r s = 0) :=
    fun s hs => (Real.toNNReal_eq_zero (r := radPar b r s)).trans
      ⟨fun h => le_antisymm h (hnn s hs), fun h => h.le⟩
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, rayCurve b σ r s ∉ (Susp.O : Set (Susp S)) →
      0 < radPar b r s := fun s hs h => lt_of_le_of_ne (hnn s hs) fun e => h ((hO s hs).2 e.symm)
  have hwin : ∀ s, 0 < radPar b r s → ∀ s₁ ∈ parWin s (radPar b r s / r), 0 < radPar b r s₁ := by
    intro s hpos s₁ hs₁
    have hw := hs₁.1
    rw [mem_Ioo] at hw
    simp only [radPar] at hpos hw ⊢
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hpos hw ⊢ <;>
      rw [mul_div_cancel_right₀ _ hr.ne'] at hw
    · exact mul_pos (by linarith [hw.2]) hr
    · exact mul_pos (by linarith [hw.1]) hr
  refine ⟨hγc.continuousOn, fun s hs => ⟨fun hn => ?_, fun hn hl => ?_, fun h0 => ?_⟩⟩
  · have hp := hpos s hs fun h => hn (Or.inl h)
    have hσ : σ ∉ B.sing := fun h => hn (Or.inr ⟨(σ, _), ⟨h, trivial⟩, rfl⟩)
    obtain ⟨a, ha, hσa⟩ := exists_atlas_of_notMem_sing hσ
    refine ⟨a.kConeChart κ, ⟨a, ha, rfl⟩, _, div_pos hp hr, fun s₁ hs₁ => ⟨?_, fun s₂ hs₂ h12 => ?_⟩⟩
    · rw [LiftedChart.kConeChart_source]
      exact ⟨(σ, Real.toNNReal (radPar b r s₁)),
        ⟨hσa, Real.toNNReal_pos.2 (hwin s hp s₁ hs₁)⟩, rfl⟩
    · have := hrad _ (Or.inr ⟨a, ha, hσa, rfl⟩) s₁ hs₁.2 s₂ hs₂.2 h12
      rw [rayCurve, rayCurve, LiftedChart.kConeChart_mk, LiftedChart.kConeChart_mk,
        Real.coe_toNNReal _ (hnn s₁ hs₁.2), Real.coe_toNNReal _ (hnn s₂ hs₂.2)]
      exact this
  · have hp := hpos s hs hn
    have hσ : σ ∈ B.sing :=
      (B.mk_mem_kSuspSing_iff (q := (σ, _)) (Real.toNNReal_pos.2 hp)).1 hl.1
    obtain ⟨L, tL, C, Δ, φ, hσφ, hφ, hw⟩ := hω σ hσ
    have hval : ∀ s₁ ∈ Icc (0 : ℝ) 1, 0 < radPar b r s₁ → ∀ q,
        Δ.IsDevVal κ (Susp.posChart φ (rayCurve b σ r s₁)) q →
          q = kStraight κ (radPar b r s₁ • ω σ) := by
      intro s₁ hs₁ hp₁ q hq
      have e : Susp.posChart φ (rayCurve b σ r s₁) =
        Susp.mk (φ σ, Real.toNNReal (radPar b r s₁)) := rfl
      rw [e] at hq
      rcases hq with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd (Or.inr ⟨(φ σ, _), ⟨(hφ.1 σ hσφ).2 hσ, trivial⟩, rfl⟩) h
      · rw [C.lineVal_mk_pole, Real.coe_toNNReal _ hp₁.le, hw]
    refine ⟨L, tL, C, Δ, Susp.posChart φ, hφ.kSusp_isIso κ, _, div_pos hp hr, fun s₁ hs₁ => ?_,
      fun s₁ hs₁ s₂ hs₂ h12 _ q₁ q₂ hq₁ hq₂ => ?_⟩
    · exact ⟨(σ, Real.toNNReal (radPar b r s₁)),
        ⟨hσφ, Real.toNNReal_pos.2 (hwin s hp s₁ hs₁)⟩, rfl⟩
    · rw [hval s₁ hs₁.2 (hwin s hp s₁ hs₁) q₁ hq₁, hval s₂ hs₂.2 (hwin s hp s₂ hs₂) q₂ hq₂]
      exact hrad _ (Or.inl ⟨hσ, rfl⟩) s₁ hs₁.2 s₂ hs₂.2 h12
  · have hval : ∀ s₁ ∈ Icc (0 : ℝ) 1, 0 < radPar b r s₁ → ∀ q,
        B.IsVDevVal κ (rayCurve b σ r s₁) q → ∃ w, B.IsDir ω σ w ∧
          q = kStraight κ (radPar b r s₁ • w) := by
      intro s₁ hs₁ hp₁ q hq
      rcases hq with ⟨-, a, ha, hz, rfl⟩ | ⟨h, -⟩
      · have hz' := (mem_kConeChart_source_iff.1 hz).2
        rw [rayCurve, Susp.dir_mk_of_pos (Real.toNNReal_pos.2 hp₁)] at hz'
        exact ⟨_, Or.inr ⟨a, ha, hz', rfl⟩, by
          rw [rayCurve, LiftedChart.kConeChart_mk, Real.coe_toNNReal _ hp₁.le]⟩
      · exact absurd ((hO s₁ hs₁).1 h) hp₁.ne'
    have hval0 : ∀ s₁ ∈ Icc (0 : ℝ) 1, rayCurve b σ r s₁ ∈ (Susp.O : Set (Susp S)) → ∀ q,
        B.IsVDevVal κ (rayCurve b σ r s₁) q → q = kBase 2 := by
      intro s₁ hs₁ h q hq
      rcases hq with ⟨hn, -⟩ | ⟨-, rfl⟩
      · exact absurd (Or.inl h) hn
      · rfl
    have hb0 : ∀ w : 𝕄, kBase 2 = kStraight κ ((0 : ℝ) • w) := fun w => by
      rw [zero_smul, kStraight_zero]
    refine ⟨1, one_pos, fun s₁ hs₁ s₂ hs₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
    have hne : radPar b r s₁ ≠ radPar b r s₂ := fun h => h12.ne (radPar_injective b hr h)
    rcases hone with h | h
    · have z := (hO s₁ hs₁.2).1 h
      obtain ⟨w, hw, rfl⟩ := hval s₂ hs₂.2 (lt_of_le_of_ne (hnn s₂ hs₂.2) (z ▸ hne)) q₂ hq₂
      rw [hval0 s₁ hs₁.2 h q₁ hq₁, hb0 w, ← z]
      exact hrad w hw s₁ hs₁.2 s₂ hs₂.2 h12
    · have z := (hO s₂ hs₂.2).1 h
      obtain ⟨w, hw, rfl⟩ := hval s₁ hs₁.2
        (lt_of_le_of_ne (hnn s₁ hs₁.2) fun e => hne (e.symm.trans z.symm)) q₁ hq₁
      rw [hval0 s₂ hs₂.2 h q₂ hq₂, hb0 w, ← z]
      exact hrad w hw s₁ hs₁.2 s₂ hs₂.2 h12

omit [TopologicalSpace S] in
theorem rayCurve_start (b : Bool) (σ : S) (r : ℝ) :
    rayCurve b σ r (if b then 0 else 1) ∈ (Susp.O : Set (Susp S)) := by
  show Real.toNNReal _ = 0
  cases b <;> simp [GammaLinkCircle.DevData.radPar]

omit [TopologicalSpace S] in
theorem rayCurve_end (b : Bool) (σ : S) (r : ℝ≥0) :
    rayCurve b σ (r : ℝ) (if b then 1 else 0) = Susp.mk (σ, r) := by
  cases b <;> simp [rayCurve, GammaLinkCircle.DevData.radPar]

/-- The radial curve of a point of `ℍ²±(Σ)` is an own time-like curve, `κ = −1`. -/
theorem isOwnCurve_rayCurve_klt (hB : IsLiftedSingularHSSurface S B) {b : Bool} {σ : S}
    (hσ : σ ∈ B.toSingular.hypPart b) {r : ℝ} (hr : 0 < r) :
    B.IsOwnCurve (-1) (KLt (-1)) (rayCurve b σ r) := by
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  exact isOwnCurve_rayCurve hω hr fun w hw s₁ h₁ s₂ h₂ h12 =>
    GammaLinkCircle.DevData.klt_radial ((hw.hypCone_iff hω b).2 hσ) hr h₁ h₂ h12

/-- The radial curve of a point of `ℍ²±(Σ) ∪ ∂ℍ²±(Σ)` is an own causal curve, `κ = −1`. -/
theorem isOwnCurve_rayCurve_kle (hB : IsLiftedSingularHSSurface S B) {b : Bool} {σ : S}
    (hσ : σ ∈ B.causPart b) {r : ℝ} (hr : 0 < r) :
    B.IsOwnCurve (-1) (KLe (-1)) (rayCurve b σ r) := by
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  exact isOwnCurve_rayCurve hω hr fun w hw s₁ h₁ s₂ h₂ h12 =>
    GammaLinkCircle.DevData.kle_radial ((hw.causCone_iff hω b).2 hσ) hr h₁ h₂ h12

end Radial

/-! ## 7. The theorems -/

section Main

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **`I⁺(x)` in `e(Σ)`, own curves**: the final points of the own time-like curves from `x`. -/
def ownChronFuture (κ : ℝ) (x : Susp S) : Set (Susp S) :=
  {y | ∃ Γ, B.IsOwnCurve κ (KLt κ) Γ ∧ Γ 0 = x ∧ Γ 1 = y}

/-- **`I⁻(x)` in `e(Σ)`, own curves**: the initial points of the own time-like curves to `x`. -/
def ownChronPast (κ : ℝ) (x : Susp S) : Set (Susp S) :=
  {y | ∃ Γ, B.IsOwnCurve κ (KLt κ) Γ ∧ Γ 0 = y ∧ Γ 1 = x}

/-- **`J⁺(x)` in `e(Σ)`, own curves**: the final points of the own causal curves from `x`. -/
def ownCausalFuture (κ : ℝ) (x : Susp S) : Set (Susp S) :=
  {y | ∃ Γ, B.IsOwnCurve κ (KLe κ) Γ ∧ Γ 0 = x ∧ Γ 1 = y}

/-- **`J⁻(x)` in `e(Σ)`, own curves**: the initial points of the own causal curves to `x`. -/
def ownCausalPast (κ : ℝ) (x : Susp S) : Set (Susp S) :=
  {y | ∃ Γ, B.IsOwnCurve κ (KLe κ) Γ ∧ Γ 0 = y ∧ Γ 1 = x}

/-- **A closed own `R`-curve**: closed, not constant. The vertex and the rays over `𝒮` are allowed. -/
def IsClosedOwnCurve (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (Γ : ℝ → Susp S) : Prop :=
  B.IsOwnCurve κ R Γ ∧ Γ 0 = Γ 1 ∧ ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, Γ s₁ ≠ Γ s₂

/-- The vertex and `e(ℍ²±(Σ) ∪ ∂ℍ²±(Σ))`, the rays over the singular points included. -/
def causHull (b : Bool) : Set (Susp S) := Susp.O ∪ suspCone (B.causPart b)

variable {B}

omit [TopologicalSpace S] in
theorem rev_rev (Γ : ℝ → Susp S) : (fun s => (fun t => Γ (1 - t)) (1 - s)) = Γ := by
  funext s; simp

/-- A closed causal curve with one point in either closed cone, or at the vertex, is constant. -/
theorem IsReadCurve.eq_of_closed_of_mem {ω : S → 𝕄} (hB : IsLiftedSingularHSSurface S B)
    (hω : B.IsRayDir ω) {κ : ℝ} {Γ : ℝ → Susp S} (hΓ : B.IsReadCurve κ ω (KLe κ) Γ)
    (h01 : Γ 0 = Γ 1) {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : B.ValIn ω (CausCone b) (Γ t)) : ∀ s ∈ Icc (0 : ℝ) 1, Γ s = Γ 0 := by
  haveI := hB.2.1
  cases b
  · have key := hΓ.rev.eq_of_closed hω (isTrap_past κ) (R' := KLe κ) (isTrap_future κ)
      (fun v h1 h2 => eq_zero_of_isFutureCausal_neg h2 h1) (by rw [rev_rev]; exact hΓ)
      (by simp [h01]) (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (by simpa using h)
    intro s hs
    have := key (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [sub_sub_cancel, sub_zero] at this
    rw [this, h01]
  · exact hΓ.eq_of_closed hω (isTrap_future κ) (isTrap_past κ)
      (fun v h1 h2 => eq_zero_of_isFutureCausal_neg h1 h2) hΓ.rev h01 ht h

/-- **(3), the future** (every `κ`): an own causal curve which is in `{p₀} ∪ e(ℍ²₊(Σ) ∪ ∂ℍ²₊(Σ))` at one
parameter stays in it afterwards. -/
theorem IsOwnCurve.mem_causHull_future (hB : IsLiftedSingularHSSurface S B) {κ : ℝ}
    {Γ : ℝ → Susp S} (hΓ : B.IsOwnCurve κ (KLe κ) Γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) (h : Γ s ∈ B.causHull true) : Γ t ∈ B.causHull true := by
  haveI := hB.2.1
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  exact (valIn_iff hω true _).1 ((hΓ.isReadCurve hB hω (isKInvariant_kle κ)).trap hω
    (isTrap_future κ) hs.1 hst ht.2 ((valIn_iff hω true _).2 h))

/-- **(3), the past** (every `κ`): an own causal curve which is in `{p₀} ∪ e(ℍ²₋(Σ) ∪ ∂ℍ²₋(Σ))` at one
parameter was in it before. -/
theorem IsOwnCurve.mem_causHull_past (hB : IsLiftedSingularHSSurface S B) {κ : ℝ}
    {Γ : ℝ → Susp S} (hΓ : B.IsOwnCurve κ (KLe κ) Γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hts : t ≤ s) (h : Γ s ∈ B.causHull false) :
    Γ t ∈ B.causHull false := by
  haveI := hB.2.1
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  have := (hΓ.isReadCurve hB hω (isKInvariant_kle κ)).rev.trap hω (isTrap_past κ)
    (a := 1 - s) (b := 1 - t) (by linarith [hs.2]) (by linarith) (by linarith [ht.1])
    (by simpa using (valIn_iff hω false _).2 h)
  exact (valIn_iff hω false _).1 (by simpa using this)

/-- **(3), closed curves** (every `κ`): a closed non-constant own causal curve meets neither set; the
vertex is in both. -/
theorem IsClosedOwnCurve.notMem_causHull (hB : IsLiftedSingularHSSurface S B) {κ : ℝ}
    {Γ : ℝ → Susp S} (hΓ : B.IsClosedOwnCurve κ (KLe κ) Γ) (b : Bool) :
    ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ B.causHull b := by
  intro s hs h
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  obtain ⟨hΓ, h01, s₁, hs₁, s₂, hs₂, hne⟩ := hΓ
  have key := (hΓ.isReadCurve hB hω (isKInvariant_kle κ)).eq_of_closed_of_mem hB hω h01 hs
    ((valIn_iff hω b _).2 h)
  exact hne ((key s₁ hs₁).trans (key s₂ hs₂).symm)

/-- **A closed non-constant own causal curve lies in `e(dS²(Σ))`** (every `κ`; l.1086–1087). -/
theorem IsClosedOwnCurve.mem_suspCone_dsPart (hB : IsLiftedSingularHSSurface S B) {κ : ℝ}
    {Γ : ℝ → Susp S} (hΓ : B.IsClosedOwnCurve κ (KLe κ) Γ) :
    ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ suspCone B.toSingular.dsPart := by
  intro s hs
  have h := hΓ.notMem_causHull hB
  have hr : 0 < (Γ s).r := Susp.notMem_O_iff.1 fun hO => h true s hs (Or.inl hO)
  have hc : ∀ b, (Γ s).dir ∉ B.causPart b := fun b hb =>
    h b s hs (Or.inr (mem_suspCone_iff.2 ⟨hr, hb⟩))
  refine mem_suspCone_iff.2 ⟨hr, ?_⟩
  rcases B.toSingular.mem_parts (Γ s).dir with h | h | h | h
  · exact absurd (Or.inl h) (hc true)
  · exact absurd (Or.inl h) (hc false)
  · exact h
  · obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hB.isSingularHSSurface h
    exact absurd (Or.inr hb) (hc b)

/-- **`J⁺` of the vertex, `⊆`, every `κ`** -/
theorem ownCausalFuture_subset (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) : B.ownCausalFuture κ x ⊆ B.causHull true := by
  rintro y ⟨Γ, hΓ, h0, h1⟩
  rw [← h1]
  exact hΓ.mem_causHull_future hB ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    (Or.inl (h0 ▸ hx))

/-- **`J⁻` of the vertex, `⊆`, every `κ`** -/
theorem ownCausalPast_subset (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) : B.ownCausalPast κ x ⊆ B.causHull false := by
  rintro y ⟨Γ, hΓ, h0, h1⟩
  rw [← h0]
  exact hΓ.mem_causHull_past hB ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ zero_le_one
    (Or.inl (h1 ▸ hx))

/-- A strict curve from the vertex ends in `e(ℍ²±(Σ))` (both signs, through the reversed curve). -/
theorem IsReadCurve.mem_hyp {ω : S → 𝕄} (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    {κ : ℝ} {R R' : KAmb 2 → KAmb 2 → Prop} {b : Bool} (hK : IsTrap κ R (CausCone b))
    (hb : ∀ u : 𝕄, R' (kBase 2) (kStraight κ u) → Causal.Flat.minkQ u < 0)
    (hray : ∀ (w : 𝕄) (r₁ r₂ : ℝ), R' (kStraight κ (r₁ • w)) (kStraight κ (r₂ • w)) →
      Causal.Flat.minkQ w ≠ 0) (hirr : ¬ R' (kBase 2) (kBase 2)) {Γ : ℝ → Susp S}
    (hΓ : B.IsReadCurve κ ω R Γ) (hΓ' : B.IsReadCurve κ ω R' Γ)
    (hcl : Γ 0 = Γ 1 → ∀ s ∈ Icc (0 : ℝ) 1, Γ s = Γ 0) (h0 : (Γ 0).r = 0) :
    Γ 1 ∈ suspCone (B.toSingular.hypPart b) := by
  haveI := hB.2.1
  have h1 : 0 < (Γ 1).r := by
    refine pos_iff_ne_zero.2 fun h1 => ?_
    have hc := hcl (Susp.eq_of_mem_O h0 h1)
    obtain ⟨δ, hδ, hw⟩ := hΓ'.loop 0 ⟨le_rfl, zero_le_one⟩ h0
    have hu : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
    have huI : min (δ / 2) 1 ∈ Icc (0 : ℝ) 1 := ⟨hu.le, min_le_right _ _⟩
    exact hirr (hw _ ⟨⟨by linarith, by linarith [min_le_left (δ / 2) 1]⟩, huI⟩ hu.ne'
      (by rw [hc _ huI, h0]))
  obtain ⟨k1, k2⟩ := hΓ.neg_of_vertex hω hK hb hray hΓ' h0 h1
  obtain ⟨v, hv⟩ := exists_isRad (B := B) (ω := ω) h1
  rw [valQ_eq hv] at k2
  exact mem_suspCone_iff.2 ⟨h1, (hv.hypCone_iff hω b).1 ⟨k1 v hv, k2⟩⟩

/-- **`I⁺` of the vertex, `⊆`, every `κ`** -/
theorem ownChronFuture_subset (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronFuture κ x ⊆ suspCone (B.toSingular.hypPart true) := by
  rintro y ⟨Γ, hΓ, rfl, rfl⟩
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  have h2 := (hΓ.mono fun _ _ => KLt.kle).isReadCurve hB hω (isKInvariant_kle κ)
  exact h2.mem_hyp hB hω (isTrap_future κ) (fun u => minkQ_neg_of_klt_kBase)
    (fun w r₁ r₂ => minkQ_ne_zero_of_klt_ray) (klt_irrefl (kBase_mem κ))
    (hΓ.isReadCurve hB hω (isKInvariant_klt κ))
    (fun h => h2.eq_of_closed_of_mem hB hω h (b := true) (t := 0) ⟨le_rfl, zero_le_one⟩
      (valIn_of_r_eq_zero hx)) hx

/-- **`I⁻` of the vertex, `⊆`, every `κ`** -/
theorem ownChronPast_subset (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronPast κ x ⊆ suspCone (B.toSingular.hypPart false) := by
  rintro y ⟨Γ, hΓ, rfl, rfl⟩
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  have h2 := (hΓ.mono fun _ _ => KLt.kle).isReadCurve hB hω (isKInvariant_kle κ)
  have := h2.rev.mem_hyp hB hω (isTrap_past κ) (R' := fun x y => KLt κ y x)
    (fun u => minkQ_neg_of_klt_kBase') (fun w r₁ r₂ => minkQ_ne_zero_of_klt_ray)
    (klt_irrefl (kBase_mem κ)) (hΓ.isReadCurve hB hω (isKInvariant_klt κ)).rev
    (fun h s hs => by
      simp only [sub_zero, sub_self] at h ⊢
      have k := h2.eq_of_closed_of_mem hB hω h.symm (b := true) (t := 1) ⟨zero_le_one, le_rfl⟩
        (valIn_of_r_eq_zero hx) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [k, h]) (by simp only [sub_zero]; exact hx)
  simpa using this

/-- **(1), the future**, `κ = −1`: `I⁺(p₀) = e(ℍ²₊(Σ))` for the own curves, singular points included. -/
theorem ownChronFuture_vertex (hB : IsLiftedSingularHSSurface S B) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronFuture (-1) x = suspCone (B.toSingular.hypPart true) := by
  refine (ownChronFuture_subset hB _ hx).antisymm ?_
  rintro _ ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩
  exact ⟨_, isOwnCurve_rayCurve_klt hB (b := true) hσ (NNReal.coe_pos.2 hr),
    Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hx,
    by simpa using rayCurve_end true σ r⟩

/-- **(1), the past**, `κ = −1`: `I⁻(p₀) = e(ℍ²₋(Σ))`. -/
theorem ownChronPast_vertex (hB : IsLiftedSingularHSSurface S B) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronPast (-1) x = suspCone (B.toSingular.hypPart false) := by
  refine (ownChronPast_subset hB _ hx).antisymm ?_
  rintro _ ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩
  exact ⟨_, isOwnCurve_rayCurve_klt hB (b := false) hσ (NNReal.coe_pos.2 hr),
    by simpa using rayCurve_end false σ r,
    Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hx⟩

/-- **The constant curves are own causal curves**, every point, the vertex included. -/
theorem isOwnCurve_const (B : LiftedSingularHSStructure S) (κ : ℝ) (x : Susp S) :
    B.IsOwnCurve κ (KLe κ) fun _ => x := by
  have h := (B.kSuspStructure κ).isCurve_const x
  refine ⟨h.1, fun s hs => ⟨h.2.1 s hs, fun _ hl => h.2.2 s hs hl, fun hO =>
    ⟨1, one_pos, fun s₁ _ s₂ _ _ _ q₁ q₂ hq₁ hq₂ => ?_⟩⟩⟩
  have e : ∀ q, B.IsVDevVal κ x q → q = kBase 2 := fun q hq => by
    rcases hq with ⟨hn, -⟩ | ⟨-, rfl⟩
    · exact absurd (Or.inl hO) hn
    · rfl
  rw [e q₁ hq₁, e q₂ hq₂]
  exact kle_refl (kBase_mem κ)

/-- The constant curve at the vertex is not an own time-like curve (every `κ`), whereas FutPast's
`IsCurve`, which asks continuity only at an interaction, admits it there. -/
theorem isOwnCurve_klt_const_false (B : LiftedSingularHSStructure S) (κ : ℝ) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) : ¬ B.IsOwnCurve κ (KLt κ) fun _ => x := by
  intro h
  obtain ⟨δ, hδ, hw⟩ := (h.2 0 ⟨le_rfl, zero_le_one⟩).2.2 hx
  have hu : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
  exact klt_irrefl (kBase_mem κ) (hw 0 (mem_parWin_self ⟨le_rfl, zero_le_one⟩ hδ) (min (δ / 2) 1)
    ⟨⟨by linarith, by linarith [min_le_left (δ / 2) 1]⟩, hu.le, min_le_right _ _⟩ hu (Or.inl hx) _ _
    (Or.inr ⟨hx, rfl⟩) (Or.inr ⟨hx, rfl⟩))

/-- **(2), the future**, `κ = −1`: `J⁺(p₀) = {p₀} ∪ e(ℍ²₊(Σ) ∪ ∂ℍ²₊(Σ))`. -/
theorem ownCausalFuture_vertex (hB : IsLiftedSingularHSSurface S B) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownCausalFuture (-1) x = insert x (suspCone (B.causPart true)) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · rcases ownCausalFuture_subset hB _ hx hy with h | h
    · exact Or.inl (Susp.eq_of_mem_O h hx)
    · exact Or.inr h
  · rintro _ (rfl | ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩)
    · exact ⟨_, B.isOwnCurve_const _ _, rfl, rfl⟩
    · exact ⟨_, isOwnCurve_rayCurve_kle hB (b := true) hσ (NNReal.coe_pos.2 hr),
        Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hx,
        by simpa using rayCurve_end true σ r⟩

/-- **(2), the past**, `κ = −1`: `J⁻(p₀) = {p₀} ∪ e(ℍ²₋(Σ) ∪ ∂ℍ²₋(Σ))`. -/
theorem ownCausalPast_vertex (hB : IsLiftedSingularHSSurface S B) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownCausalPast (-1) x = insert x (suspCone (B.causPart false)) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · rcases ownCausalPast_subset hB _ hx hy with h | h
    · exact Or.inl (Susp.eq_of_mem_O h hx)
    · exact Or.inr h
  · rintro _ (rfl | ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩)
    · exact ⟨_, B.isOwnCurve_const _ _, rfl, rfl⟩
    · exact ⟨_, isOwnCurve_rayCurve_kle hB (b := false) hσ (NNReal.coe_pos.2 hr),
        by simpa using rayCurve_end false σ r,
        Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hx⟩

/-- **The complement of `I⁺(p₀) ∪ I⁻(p₀)`**, `κ = −1`: the vertex and `e` of the de Sitter part and of the
photons. -/
theorem compl_ownChron_vertex (hB : IsLiftedSingularHSSurface S B) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)ᶜ =
      insert x (suspCone (B.toSingular.dsPart ∪ B.toSingular.photonPart)) := by
  rw [ownChronFuture_vertex hB hx, ownChronPast_vertex hB hx]
  ext z
  simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_suspCone_iff, not_or, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hz : z ∈ (Susp.O : Set (Susp S))
    · exact Or.inl (Susp.eq_of_mem_O hz hx)
    · have hz' := Susp.notMem_O_iff.1 hz
      refine Or.inr ⟨hz', ?_⟩
      rcases B.toSingular.mem_parts z.dir with h | h | h | h
      · exact absurd h (h1 hz')
      · exact absurd h (h2 hz')
      · exact Or.inl h
      · exact Or.inr h
  · rintro (rfl | ⟨hz, h⟩)
    · have : z.r = 0 := hx
      exact ⟨fun h => absurd h (by rw [this]; exact lt_irrefl _),
        fun h => absurd h (by rw [this]; exact lt_irrefl _)⟩
    · have key : ∀ b, z.dir ∉ B.toSingular.hypPart b := fun b hb => by
        rcases h with h | h
        · exact Set.disjoint_left.1 (B.toSingular.disjoint_hypPart_dsPart b) hb h
        · refine h (Or.inl ?_)
          cases b
          · exact Or.inr hb
          · exact Or.inl hb
      exact ⟨fun _ => key true, fun _ => key false⟩

/-- The closed parts `ℍ²±(Σ) ∪ ∂ℍ²±(Σ)` do not meet `dS²(Σ)`. -/
theorem disjoint_causPart_dsPart (B : LiftedSingularHSStructure S) (b : Bool) :
    Disjoint (B.causPart b) B.toSingular.dsPart := by
  refine Set.disjoint_left.2 fun σ h₁ h₂ => ?_
  rcases h₁ with h₁ | h₁
  · exact Set.disjoint_left.1 (B.toSingular.disjoint_hypPart_dsPart b) h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Set.disjoint_left.1 (B.toSingular.disjoint_regPiece (by cases b <;> decide)) h₁ h₂
  · exact B.toSingular.regPiece_subset_compl_sing _ h₁ (B.toSingular.singPiece_subset_sing _ h₂)
  · exact B.toSingular.regPiece_subset_compl_sing _ h₂ (B.toSingular.singPiece_subset_sing _ h₁)
  · exact Set.disjoint_left.1 (SingularHSStructure.disjoint_singPiece (by cases b <;> decide)) h₁ h₂

/-- **No own causal curve joins the vertex to a point of `e(dS²(Σ))`**, in either direction, every
`κ`; in particular none leaves the vertex along a ray over a space-like singular point. -/
theorem notMem_ownCausal_of_dsPart (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {x y : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) (hy : y ∈ suspCone B.toSingular.dsPart) :
    y ∉ B.ownCausalFuture κ x ∧ y ∉ B.ownCausalPast κ x := by
  obtain ⟨h1, h2⟩ := mem_suspCone_iff.1 hy
  have key : ∀ b, y ∉ B.causHull b := fun b h => by
    rcases h with h | h
    · exact Susp.notMem_O_iff.2 h1 h
    · exact Set.disjoint_left.1 (B.disjoint_causPart_dsPart b) (mem_suspCone_iff.1 h).2 h2
  exact ⟨fun h => key true (ownCausalFuture_subset hB κ hx h),
    fun h => key false (ownCausalPast_subset hB κ hx h)⟩

/-- **The pairs (vertex, ray point), a posteriori**, `κ = −1`: after a passage at the vertex every
developed value of an own causal curve, on a ray over `𝒮` or not, is in the causal future of `p₀`;
before it, `p₀` is in its future. `VClause` asks this for the regular points near the vertex only. -/
theorem IsOwnCurve.kle_kBase (hB : IsLiftedSingularHSSurface S B) {ω : S → 𝕄}
    (hω : B.IsRayDir ω) {Γ : ℝ → Susp S} (hΓ : B.IsOwnCurve (-1) (KLe (-1)) Γ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hO : Γ s ∈ (Susp.O : Set (Susp S))) {v : 𝕄}
    (hv : B.IsRad ω (Γ t) v) :
    (s ≤ t → KLe (-1) (kBase 2) (kStraight (-1) v)) ∧
      (t ≤ s → KLe (-1) (kStraight (-1) v) (kBase 2)) := by
  have hm := kStraight_mem_kE (-1) v
  constructor
  · intro hst
    have := (valIn_iff hω true _).2 (hΓ.mem_causHull_future hB hs ht hst (Or.inl hO)) v hv
    exact (mem_closedCone_iff (b := true) hm.1 hm.2).1 ((kStraight_mem_closedCone_iff true v).2 this)
  · intro hts
    have := (valIn_iff hω false _).2 (hΓ.mem_causHull_past hB hs ht hts (Or.inl hO)) v hv
    exact (mem_closedCone_iff (b := false) hm.1 hm.2).1
      ((kStraight_mem_closedCone_iff false v).2 this)

/-! ### (4) The other notions of curve -/

/-- An `IsVCurve` is an own curve. -/
theorem IsVCurve.isOwnCurve {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {Γ : ℝ → Susp S}
    (h : B.IsVCurve κ R Γ) : B.IsOwnCurve κ R Γ :=
  ⟨h.1, fun s hs => ⟨h.2.1 s hs, fun hO hl => absurd (h.2.2 s hs hl.1).1 hO,
    fun hO => (h.2.2 s hs (Or.inl hO)).2⟩⟩

/-- **(4), first half**: the `IsVCurve` are the own curves which meet no ray over `𝒮` off the vertex. -/
theorem isVCurve_iff_isOwnCurve {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {Γ : ℝ → Susp S} :
    B.IsVCurve κ R Γ ↔ B.IsOwnCurve κ R Γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ suspCone B.sing := by
  constructor
  · refine fun h => ⟨h.isOwnCurve, fun s hs hz => ?_⟩
    obtain ⟨h1, h2⟩ := mem_suspCone_iff.1 hz
    exact Susp.notMem_O_iff.2 h1 (h.2.2 s hs ((mem_kSuspSing_iff_dir h1).2 h2)).1
  · rintro ⟨h, hr⟩
    refine ⟨h.1, fun s hs => (h.2 s hs).1, fun s hs hn => ?_⟩
    have hO : Γ s ∈ (Susp.O : Set (Susp S)) := by
      by_contra hO
      have h1 := Susp.notMem_O_iff.1 hO
      exact hr s hs (mem_suspCone_iff.2 ⟨h1, (mem_kSuspSing_iff_dir h1).1 hn⟩)
    exact ⟨hO, (h.2 s hs).2.2 hO⟩

/-- **(4), off the vertex**: the own curves which avoid the vertex are the curves of record which do. -/
theorem isOwnCurve_iff_isCurve {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {Γ : ℝ → Susp S}
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) :
    B.IsOwnCurve κ R Γ ↔ (B.kSuspStructure κ).IsCurve R Γ :=
  ⟨fun h => ⟨h.1, fun s hs => (h.2 s hs).1, fun s hs => (h.2 s hs).2.1 (hO s hs)⟩,
    fun h => ⟨h.1, fun s hs => ⟨h.2.1 s hs, fun _ => h.2.2 s hs, fun h' => absurd h' (hO s hs)⟩⟩⟩

/-- **(4), second half**: when the vertex is not a singular-line point, an own curve is a curve of
record `IsCurveV` (DEC-269 (c)). -/
theorem IsOwnCurve.isCurveV {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S}
    (hB : IsLiftedSingularHSSurface S B) {κ : ℝ}
    (hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint x)
    {R : KAmb 2 → KAmb 2 → Prop} {Γ : ℝ → Susp S} (h : B.IsOwnCurve κ R Γ) :
    (B.kSuspStructure κ).IsCurveV R Γ := by
  refine ⟨⟨h.1, fun s hs => (h.2 s hs).1, fun s hs hl =>
    (h.2 s hs).2.1 (fun hO => hint _ hO hl) hl⟩, fun s hs hi => ?_⟩
  obtain ⟨hsing, hnl⟩ := SingularChartStructure.isInteraction_iff.1 hi
  have hO : Γ s ∈ (Susp.O : Set (Susp S)) := by
    by_contra hO
    obtain ⟨-, -, -, -, -, L, tL, C, Δ, -, -, -, hv⟩ := B.isSingLinePoint_of_notMem_O κ hB hsing hO
    exact hnl ⟨hsing, L, tL, C, Δ, hv⟩
  obtain ⟨ε, hε, hv⟩ := (h.2 s hs).2.2 hO
  exact ⟨S, inferInstance, B, OpenPartialHomeomorph.refl _, (B.kSuspStructure κ).isIso_refl, hO,
    ε, hε, fun _ _ => mem_univ _, hv⟩

/-- **The closed own causal curves** are the closed causal curves of record which avoid the vertex. -/
theorem isClosedOwnCurve_iff (hB : IsLiftedSingularHSSurface S B) {κ : ℝ} {Γ : ℝ → Susp S} :
    B.IsClosedOwnCurve κ (KLe κ) Γ ↔ (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S)) := by
  constructor
  · intro h
    have hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S)) := fun s hs hO =>
      h.notMem_causHull hB true s hs (Or.inl hO)
    exact ⟨⟨(isOwnCurve_iff_isCurve hO).1 h.1, h.2⟩, hO⟩
  · rintro ⟨h, hO⟩
    exact ⟨(isOwnCurve_iff_isCurve hO).2 h.1, h.2⟩

/-- **An extended closed causal curve of `Σ` lies in `dS²(Σ)`** (every `κ`), at its singular points
included. -/
theorem IsExtClosedCausalCurve.mem_dsPart (hB : IsLiftedSingularHSSurface S B) {κ : ℝ} {σ : ℝ → S}
    (h : B.IsExtClosedCausalCurve κ σ) : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ B.toSingular.dsPart := by
  obtain ⟨Γ, hΓ, hO, hd⟩ := B.isClosedCurve_of_isExtClosedCausalCurve κ h
  intro s hs
  rw [← hd s hs]
  exact (mem_suspCone_iff.1 (((isClosedOwnCurve_iff hB).2 ⟨hΓ, hO⟩).mem_suspCone_dsPart hB s hs)).2

/-- **`e(Σ)` has a closed own causal curve iff `Σ` has an extended closed causal curve** (every
`κ`); its values are then in `dS²(Σ)` (`IsExtClosedCausalCurve.mem_dsPart`). -/
theorem exists_isClosedOwnCurve_iff (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) :
    (∃ Γ, B.IsClosedOwnCurve κ (KLe κ) Γ) ↔ ∃ σ, B.IsExtClosedCausalCurve κ σ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ B.toSingular.dsPart := by
  simp only [isClosedOwnCurve_iff hB]
  rw [B.hasExtCCC_iff_offVertex hB κ]
  exact ⟨fun ⟨σ, h⟩ => ⟨σ, h, h.mem_dsPart hB⟩, fun ⟨σ, h, _⟩ => ⟨σ, h⟩⟩

end Main

end LiftedSingularHSStructure

/-! ## 8. Instances -/

section Instances

open LiftedSingularHSStructure

/-- **Instance 1, `e(HS²)`** (`𝒮 = ∅`): `[pole, 1]` is in the own future of the vertex, which is `e(ℍ²₊)`, and
every own causal curve is a curve of record (the hypothesis of `IsOwnCurve.isCurveV` holds). -/
theorem exists_hs2_own :
    ∃ x : Susp (HS 2), x ∈ (Susp.O : Set (Susp (HS 2))) ∧
      Susp.mk (HS.pole 2, 1) ∈ hs2.ownChronFuture (-1) x ∧
      hs2.ownChronFuture (-1) x = suspCone (hs2.toSingular.hypPart true) ∧
      ∀ Γ : ℝ → Susp (HS 2), hs2.IsOwnCurve (-1) (KLe (-1)) Γ →
        (hs2.kSuspStructure (-1)).IsCurveV (KLe (-1)) Γ := by
  have hx : Susp.mk (HS.pole 2, 0) ∈ (Susp.O : Set (Susp (HS 2))) := rfl
  have h := ownChronFuture_vertex isLiftedSingularHSSurface_hs2 hx
  refine ⟨_, hx, ?_, h, fun Γ hΓ => hΓ.isCurveV isLiftedSingularHSSurface_hs2
    (hs2.not_isSingLinePoint_vertex rfl (-1))⟩
  rw [h]
  refine ⟨(HS.pole 2, 1), ⟨Or.inl ((mem_regPiece_iff_lift (B := hs2) (a := LiftedChart.hs2) rfl trivial _).2 ?_),
    show (0 : ℝ≥0) < 1 from one_pos⟩, rfl⟩
  exact ⟨by simp [LiftedChart.hs2, HS.pole], minkQ_pole_neg⟩

/-- **Instance 2, a time-like curve along a singular ray**: `Σ = 𝔢(L)`, `L` elliptic of cone angle `π`; an
own time-like curve starts at the vertex and runs inside the ray over the singular point `p̄`. -/
theorem exists_timelike_ray_from_vertex :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (σ : BiSusp L)
      (Γ : ℝ → Susp (BiSusp L)), C.coneAngle = Real.pi ∧
      IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧ σ ∈ Δ.liftedSusp.sing ∧
      Δ.liftedSusp.IsOwnCurve (-1) (KLt (-1)) Γ ∧ Γ 0 ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, Γ s ∈ suspCone ({σ} : Set (BiSusp L))) ∧
      Γ 1 = Susp.mk (σ, 1) := by
  obtain ⟨L, _, C, Δ, -, hang, -, h⟩ := exists_susp_elliptic_hypPart Real.pi_pos
  haveI := C.nonempty
  rw [← Δ.toSingular_liftedSusp] at h
  have hB := Δ.isLiftedSingularHSSurface
  refine ⟨L, inferInstance, C, Δ, BiSusp.north L, rayCurve true (BiSusp.north L) ((1 : ℝ≥0) : ℝ),
    hang, hB, Or.inl (by rw [BiSusp.north, BiSusp.ht_mk]),
    isOwnCurve_rayCurve_klt hB h.1 (by norm_num),
    by simpa using rayCurve_start true (BiSusp.north L) ((1 : ℝ≥0) : ℝ), fun s hs => ?_,
    by simpa using rayCurve_end true (BiSusp.north L) 1⟩
  refine ⟨(BiSusp.north L, _), ⟨rfl, Real.toNNReal_pos.2 ?_⟩, rfl⟩
  simpa [GammaLinkCircle.DevData.radPar] using hs.1

/-- **Instance 3, a light-like singular ray**: `Σ = 𝔢(L)`, `L` cuspidal; an own causal curve starts at
the vertex and runs inside the ray over the cuspidal point; its end is not in `I⁺` of the vertex. -/
theorem exists_cuspidal_ray_from_vertex :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (σ : BiSusp L)
      (Γ : ℝ → Susp (BiSusp L)), C.HasType (.cuspidal true) ∧
      IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧ σ ∈ Δ.liftedSusp.sing ∧
      Δ.liftedSusp.toSingular.IsApexLink σ C ∧
      Δ.liftedSusp.IsOwnCurve (-1) (KLe (-1)) Γ ∧ Γ 0 ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, Γ s ∈ suspCone ({σ} : Set (BiSusp L))) ∧
      Γ 1 = Susp.mk (σ, 1) ∧ Γ 1 ∉ Δ.liftedSusp.ownChronFuture (-1) (Γ 0) := by
  obtain ⟨-, L, _, C₀, -, hC₀⟩ := RegionFrontier.exists_suspension_types false
  have hC : C₀.antipode.HasType (.cuspidal true) := hC₀.antipode
  set C := C₀.antipode
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hB := Δ.isLiftedSingularHSSurface
  have hpt : C.pt ∈ HS.piece 2 (bdPiece true) := by
    obtain ⟨-, -, -, -, -, -, hr, -⟩ := hC
    exact HS.mem_piece_iff_region.2 hr
  have hlink : Δ.liftedSusp.toSingular.IsApexLink (BiSusp.north L) C := by
    rw [Δ.toSingular_liftedSusp]; exact Δ.isApexLink_north
  have hσ : BiSusp.north L ∈ Δ.liftedSusp.causPart true := Or.inr (Or.inr ⟨L, _, C, hlink, hpt⟩)
  have h0 : rayCurve true (BiSusp.north L) ((1 : ℝ≥0) : ℝ) 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    simpa using rayCurve_start true (BiSusp.north L) ((1 : ℝ≥0) : ℝ)
  have h1 : rayCurve true (BiSusp.north L) ((1 : ℝ≥0) : ℝ) 1 = Susp.mk (BiSusp.north L, 1) := by
    simpa using rayCurve_end true (BiSusp.north L) 1
  refine ⟨L, inferInstance, C, Δ, BiSusp.north L, rayCurve true (BiSusp.north L) ((1 : ℝ≥0) : ℝ),
    hC, hB, Or.inl (by rw [BiSusp.north, BiSusp.ht_mk]), hlink,
    isOwnCurve_rayCurve_kle hB hσ (by norm_num), h0, fun s hs => ?_, h1, fun h => ?_⟩
  · refine ⟨(BiSusp.north L, _), ⟨rfl, Real.toNNReal_pos.2 ?_⟩, rfl⟩
    simpa [GammaLinkCircle.DevData.radPar] using hs.1
  · rw [ownChronFuture_vertex hB h0, h1, mem_suspCone_iff, Susp.dir_mk_of_pos (by exact one_pos)] at h
    rcases h.2 with h | h
    · exact Δ.liftedSusp.toSingular.regPiece_subset_compl_sing _ h hlink.mem_sing
    · have := (SingularHSStructure.mem_singPiece_iff_forall.1 h).2 L _ C hlink
      rw [HS.mem_piece_iff_region] at this hpt
      rw [hpt] at this
      exact absurd this (by decide)

/-- **Instance 4, `Σ = 𝔢(L)`, `L` Misner**: no own causal curve joins the vertex to a point of the
space-like singular ray over `p̄` (every `κ`), and there is a closed non-constant own causal
curve, which meets no ray over `𝒮`. -/
theorem exists_misner_own :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (σ : BiSusp L)
      (Γ : ℝ → Susp (BiSusp L)), C.HasType .misner ∧
      IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧ σ ∈ Δ.liftedSusp.sing ∧
      (∀ (κ : ℝ) (x : Susp (BiSusp L)) (r : ℝ≥0), x ∈ (Susp.O : Set (Susp (BiSusp L))) → 0 < r →
        Susp.mk (σ, r) ∉ Δ.liftedSusp.ownCausalFuture κ x ∧
          Susp.mk (σ, r) ∉ Δ.liftedSusp.ownCausalPast κ x) ∧
      Δ.liftedSusp.IsClosedOwnCurve (-1) (KLe (-1)) Γ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ suspCone Δ.liftedSusp.sing := by
  obtain ⟨L, _, C, Δ, hC, -, hreg⟩ := exists_misner_hasRegCCC
  haveI := C.nonempty
  have hB := Δ.isLiftedSingularHSSurface
  obtain ⟨Γ, hΓ, hns⟩ := (hreg (-1)).1
  have hlink : Δ.liftedSusp.toSingular.IsApexLink (BiSusp.north L) C := by
    rw [Δ.toSingular_liftedSusp]; exact Δ.isApexLink_north
  have hpt : C.pt ∈ HS.piece 2 .deSitter := by
    obtain ⟨-, -, -, -, -, -, hr, -⟩ := id hC
    exact HS.mem_piece_iff_region.2 hr
  refine ⟨L, inferInstance, C, Δ, BiSusp.north L, Γ, hC, hB,
    Or.inl (by rw [BiSusp.north, BiSusp.ht_mk]), fun κ x r hx hr => ?_,
    (isClosedOwnCurve_iff hB).2 ⟨hΓ, fun s hs hO => hns s hs (Or.inl hO)⟩, fun s hs hz => ?_⟩
  · exact notMem_ownCausal_of_dsPart hB κ hx
      ⟨(BiSusp.north L, r), ⟨Or.inr ⟨L, _, C, hlink, hpt⟩, hr⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_suspCone_iff.1 hz
    exact hns s hs ((mem_kSuspSing_iff_dir h1).2 h2)

end Instances

end GX
