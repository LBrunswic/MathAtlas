import GX.BBS.PushUpRegular
import GX.Lorentz.StaticDomainCauchy
import GX.BTZ.CBG

/-!
# BBS § 6.5, toward `bbsprop:extension2`: the cone slice at a regular point of a singular `(−1)`-structure (the regular case of lean-causal's B4, the slice of Sbierski's Thm 3.6)

Target `T-bbs-s6-cone-slice-regular` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N36 §§ 2–3 (c); DEC-283: the Thm 3.13 route of record for the Hausdorff
step of `bbsprop:extension2`, `papers/bbs/legacy/labeled/colI_v1.tex` l.2708–2750). No ledger
label of its own, nothing is marked. Imports the strict `GX.BBS.PushUpRegular`,
`GX.Lorentz.StaticDomainCauchy` and `GX.BTZ.CBG` (lean-causal through them, DEC-33).
**0 `sorry`**, standard axioms only.

> coneSliceFuture : ∀ y : Y, y ∉ singY 0 → ∀ O : Opens Y, y ∈ O → ∃ K : Set Y, K ⊆ O ∧
>   (∀ z ∈ K, z ∉ singY 0 ∧ z ≠ y ∧ causalityY.le O z y) ∧
>   ∀ V : Set Y, IsOpen V → K ⊆ V → ∃ (N : Opens Y) (Γ : Set Y), y ∈ N ∧ N ≤ O ∧
>     Γ ⊆ N ∧ Γ ⊆ V ∧ causalityY.IsCauchySurfaceOn N Γ
> (lean-causal `Causal/CBG/Geometry.lean` l.680–683; `coneSlicePast` l.689–692 the same with
> `causalityY.le O y z` and no regularity clause)

> (c) T-bbs-s6-cone-slice-regular […] the construction is `minkowski_coneSlice`'s in the static
> `ℝ × AdSHemi 2`: `K` is a closed slice ball on the cone of `y`; `N` is the static domain over a
> slightly larger slice ball, shifted in time; `Γ` is its slice. (N36 § 3, **[r]**)

## Main declarations

* § 1 **Time translations** `GX.staticShift c : ℝ × X ≃ₜ ℝ × X`, `(t, x) ↦ (t + c, x)`, are
  causal automorphisms of every static spacetime (`GX.isCausalIso_staticShift`, every metric
  `Causal.GeodesicSpace X`).
* § 2 **In a geodesic space a ball of radius `δ + ε'` lies in the `ε`-thickening of the closed ball
  of radius `δ`**, `ε' < ε` (`GX.ball_subset_thickening_closedBall_of_geodesic`).
* § 3 **The cone slice of a static spacetime** (`GX.staticCausality_coneSlice`, `s = ±1` as in
  `Causal.Flat.minkowski_coneSlice`): for `X` a metric, geodesic, weakly locally compact space,
  at every point `p` of `ℝ × X` and in every open `O ∋ p`. `K = {t = t(p) − sδ, d(x, x(p)) ≤ δ}`;
  `N` the time translate of the static domain `{|t| < ρ − d(x, x(p))}`, `ρ = δ + ε'`; `Γ` its slice.
  The Cauchy property is the strict `isCauchySurfaceOn_staticDomain_self` transported by
  `GX.isCausalIso_staticShift`.
* § 4 **Transfer through a chart isomorphism**: `GX.ChartIso.trans_isCausalIso` (a chart
  isomorphism followed by a causal isomorphism), `GX.coneSlice_of_chartIso` (a cone slice of the
  model at `e y`, for every open around `e y`, gives one of `C` at `y`, with `K ⊆ e.source`).
* § 5 **The statements** (κ = −1, every Causality `C` with `C.toPrecausality = A.precausality`,
  every `y ∉ A.sing`, every open `O ∋ y`):
  **`GX.SingularChartStructure.coneSliceFuture_of_notMem_sing`** (lean-causal's
  `coneSliceFuture` read on `(M, C)`) and **`GX.SingularChartStructure.coneSlicePast_of_notMem_sing`**
  (`coneSlicePast` at a regular point, with the additional clause `z ∉ A.sing`). Route:
  `exists_isIso_adsCover`, `IsIso.chartIso`, `isCausalIso_adsStaticHomeo`, then §§ 3–4 in
  `ℝ × AdSHemi 2` (`GX.AdSHemi.weaklyLocallyCompactSpace`, a global instance for every `d`
  (T-gx-particle-chart-dedup), so that `LocallyCompactSpace (AdSHemi d)` is found by
  `inferInstance` through mathlib's upgrade of weak local compactness in a metric space).
* § 6 **Instances**: `GX.adsCover_coneSlice_instance` (`ũAdS₃`, every point, both forms) and
  `GX.exists_singular_coneSlice_instance` (a regular point of the elliptic local model `e(𝔢(L))` of
  cone angle `π` at κ = −1, with its § 6 Causality, both forms).

## Hypothesis checklist

| roadmap row | here |
|---|---|
| `A : SingularKStructure (−1) M` | ✓ every one (no manifold, Hausdorff, countability or particle hypothesis) |
| `C` a Causality with `C.toPrecausality = A.precausality` | ✓ |
| `y ∉ A.sing`, `O` open `∋ y` | ✓ |
| `K ⊆ O`, `z ∈ K` regular, `z ≠ y`, `C.le O z y` (resp. `C.le O y z`) | ✓ both forms; the past form also gives `z ∉ A.sing` |
| every open `V ⊇ K`: `N` open, `y ∈ N ≤ O`, `Γ ⊆ N ∩ V`, `C.IsCauchySurfaceOn N Γ` | ✓ |
| static lemma: « holds for every geodesic `X` » (N36 § 3) | ⚠ the static cone slice carries `WeaklyLocallyCompactSpace X` (the compactness of a small closed ball, as N36 § 3 notes); `AdSHemi 2` has it |

## SCOPE (disclosed)

* **(a) Line points** are not here (`T-bbs-s6-cone-slice-line`, after the static chart of a
  time-like line, N36 § 5).
* **(b) `coneSlicePast` at a singular point** is not here: the statement is at `y ∉ A.sing` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin through `GX.BBS.PushUpRegular`, `GX.Lorentz.StaticDomainCauchy` and `GX.BTZ.CBG`.
-/

noncomputable section

open Set Filter Topology Metric

namespace GX

/-! ## 1. Time translations of a static spacetime -/

section Shift

variable {X : Type*} [MetricSpace X]

/-- **The time translation** `(t, x) ↦ (t + c, x)` of `ℝ × X`. -/
def staticShift (c : ℝ) : ℝ × X ≃ₜ ℝ × X where
  toFun p := (p.1 + c, p.2)
  invFun p := (p.1 - c, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem staticShift_apply (c : ℝ) (p : ℝ × X) : staticShift c p = (p.1 + c, p.2) := rfl

@[simp] theorem staticShift_symm_apply (c : ℝ) (p : ℝ × X) :
    (staticShift c).symm p = (p.1 - c, p.2) := rfl

/-- A static curve translated in time. -/
theorem staticCurve_shift {L : ℝ} {U : Set (ℝ × X)} {γ : ℝ → X} {a b : ℝ} (c : ℝ)
    (h : Causal.StaticCurve L U γ a b) :
    Causal.StaticCurve L (staticShift c '' U) (fun τ => γ (τ - c)) (a + c) (b + c) := by
  refine ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ => ⟨(τ - c, γ (τ - c)),
    h.mem _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by simp⟩⟩
  have := h.lip (τ - c) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (τ' - c)
    ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  rwa [show τ - c - (τ' - c) = τ - τ' by ring] at this

theorem staticLe_shift {U : Set (ℝ × X)} {p q : ℝ × X} (c : ℝ) (h : Causal.staticLe U p q) :
    Causal.staticLe (staticShift c '' U) (staticShift c p) (staticShift c q) := by
  obtain ⟨hpq, γ, h1, h2, hγ⟩ := h
  refine ⟨by simp only [staticShift_apply]; linarith, fun τ => γ (τ - c), ?_, ?_,
    staticCurve_shift c hγ⟩
  · simp only [staticShift_apply, add_sub_cancel_right]; exact h1
  · simp only [staticShift_apply, add_sub_cancel_right]; exact h2

theorem staticLt_shift {U : Set (ℝ × X)} {p q : ℝ × X} (c : ℝ) (h : Causal.staticLt U p q) :
    Causal.staticLt (staticShift c '' U) (staticShift c p) (staticShift c q) := by
  obtain ⟨hpq, L, hL, γ, h1, h2, hγ⟩ := h
  refine ⟨by simp only [staticShift_apply]; linarith, L, hL, fun τ => γ (τ - c), ?_, ?_,
    staticCurve_shift c hγ⟩
  · simp only [staticShift_apply, add_sub_cancel_right]; exact h1
  · simp only [staticShift_apply, add_sub_cancel_right]; exact h2

/-- **A time translation is a causal automorphism of the static spacetime.** -/
theorem isCausalIso_staticShift [Causal.GeodesicSpace X] (c : ℝ) :
    Causal.IsCausalIso (Causal.staticCausality X) (Causal.staticCausality X) (staticShift c) := by
  have hback : ∀ p : ℝ × X, staticShift (-c) (staticShift c p) = p := fun p => by simp
  have hbackU : ∀ U : Set (ℝ × X), staticShift (-c) '' (staticShift c '' U) = U := fun U => by
    rw [image_image]; simp only [hback, image_id']
  rw [Causal.isCausalIso_iff]
  intro U x y
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · show Causal.staticLe _ _ _
    rw [Causal.coe_opensCongr]; exact staticLe_shift c h
  · have h' : Causal.staticLe (staticShift c '' (U : Set (ℝ × X))) (staticShift c x)
        (staticShift c y) := by
      have := h; rwa [Causal.staticCausality.le_iff, Causal.coe_opensCongr] at this
    have := staticLe_shift (-c) h'
    rwa [hbackU, hback, hback] at this
  · show Causal.staticLt _ _ _
    rw [Causal.coe_opensCongr]; exact staticLt_shift c h
  · have h' : Causal.staticLt (staticShift c '' (U : Set (ℝ × X))) (staticShift c x)
        (staticShift c y) := by
      have := h; rwa [Causal.staticCausality.lt_iff, Causal.coe_opensCongr] at this
    have := staticLt_shift (-c) h'
    rwa [hbackU, hback, hback] at this

end Shift

/-! ## 2. Balls and thickenings in a geodesic space -/

section Geodesic

variable {X : Type*} [MetricSpace X]

/-- **In a geodesic space, `B(x₀, δ + ε') ⊆ thick_ε (B̄(x₀, δ))`** for `0 ≤ δ`, `0 < ε`, `ε' < ε`
(a point at distance `D ∈ (δ, δ + ε')` is `D − δ` away from the point at distance `δ` on a
geodesic from `x₀`). -/
theorem ball_subset_thickening_closedBall_of_geodesic [Causal.GeodesicSpace X] (x₀ : X)
    {δ ε ε' : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε' : ε' < ε) :
    ball x₀ (δ + ε') ⊆ thickening ε (closedBall x₀ δ) := by
  intro x hx
  rw [mem_ball] at hx
  rw [mem_thickening_iff]
  by_cases hD : dist x x₀ ≤ δ
  · exact ⟨x, mem_closedBall.2 hD, by rw [dist_self]; exact hε⟩
  · rw [not_le] at hD
    have hD0 : 0 < dist x x₀ := by linarith
    obtain ⟨g, hg0, hg1, hg⟩ := Causal.GeodesicSpace.exists_geodesic x₀ x
    set u := δ / dist x x₀ with hu
    have hu0 : 0 ≤ u := div_nonneg hδ hD0.le
    have hu1 : u ≤ 1 := (div_le_one hD0).2 hD.le
    have huD : u * dist x x₀ = δ := div_mul_cancel₀ _ hD0.ne'
    have hdx : dist x₀ x = dist x x₀ := dist_comm _ _
    refine ⟨g u, ?_, ?_⟩
    · rw [mem_closedBall]
      have := hg u ⟨hu0, hu1⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [hg0, sub_zero, abs_of_nonneg hu0, hdx, huD] at this
      rw [this]
    · have := hg 1 ⟨zero_le_one, le_rfl⟩ u ⟨hu0, hu1⟩
      rw [hg1, abs_of_nonneg (by linarith), hdx] at this
      rw [this]
      nlinarith

end Geodesic

/-! ## 3. The cone slice of a static spacetime -/

section StaticSlice

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X] [WeaklyLocallyCompactSpace X]

/-- **The cone slice of the static spacetime `ℝ × X`** (`X` metric, geodesic, weakly locally
compact; `s = 1` the future form, `K` on the past cone of `p`; `s = −1` the past form): in every
open `O ∋ p` a set `K ⊆ O` of points `≠ p`, causally below (resp. above) `p` in `O`, such that every
open `V ⊇ K` contains a Cauchy surface `Γ` of an open `N`, `p ∈ N ≤ O`. `K` is the closed slice
ball `{t = t(p) − sδ, d(x, x(p)) ≤ δ}`; `N` the time translate by `t(p) − sδ` of
`{|t| < ρ − d(x, x(p))}`, `ρ = δ + ε'`, with `Γ` its slice. -/
theorem staticCausality_coneSlice {s : ℝ} (hs : s = 1 ∨ s = -1) (p : ℝ × X)
    (O : TopologicalSpace.Opens (ℝ × X)) (hpO : p ∈ O) :
    ∃ K : Set (ℝ × X), K ⊆ O ∧
      (∀ z ∈ K, z ≠ p ∧ (s = 1 → (Causal.staticCausality X).le O z p) ∧
        (s = -1 → (Causal.staticCausality X).le O p z)) ∧
      ∀ V : Set (ℝ × X), IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens (ℝ × X)) (Γ : Set (ℝ × X)), p ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧
          Γ ⊆ V ∧ (Causal.staticCausality X).IsCauchySurfaceOn N Γ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 O.isOpen p hpO
  obtain ⟨R, hR0, hRc⟩ := exists_isCompact_closedBall p.2
  set δ := min (r / 4) (R / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hδR : δ ≤ R / 2 := min_le_right _ _
  have hs0 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hst : |s * δ| = δ := by rw [abs_mul, hs0, abs_of_pos hδ0, one_mul]
  have hst1 := neg_abs_le (s * δ)
  have hst2 := le_abs_self (s * δ)
  set t₀ := p.1 - s * δ with ht₀
  let f : X → ℝ × X := fun x => (t₀, x)
  have hf : Continuous f := by fun_prop
  have hkey : ∀ w : ℝ × X, dist w p < 3 * δ → w ∈ O := fun w hw =>
    hball (by rw [mem_ball]; linarith)
  have hdist : ∀ x : X, dist x p.2 ≤ δ → dist ((t₀, x) : ℝ × X) p ≤ δ := fun x hx => by
    rw [Prod.dist_eq, Real.dist_eq]
    refine max_le ?_ hx
    rw [ht₀, show p.1 - s * δ - p.1 = -(s * δ) by ring, abs_neg, hst]
  refine ⟨f '' closedBall p.2 δ, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hkey _ (by have := hdist x hx; linarith)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall] at hx
    have hd := hdist x hx
    refine ⟨fun h => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · have h1 : t₀ = p.1 := congrArg Prod.fst h
      rw [ht₀] at h1
      have : s * δ = 0 := by linarith
      rw [this, abs_zero] at hst
      exact hδ0.ne' hst.symm
    · subst h1
      refine (Causal.staticCausality.le_iff).2 (Causal.staticLe_of_ball (ρ := 2 * δ)
        (fun w hw => hkey w ((dist_triangle w _ p).trans_lt (by linarith))) ?_ ?_ ?_)
      · show t₀ ≤ p.1
        rw [ht₀]; linarith
      · show dist x p.2 ≤ p.1 - t₀
        rw [ht₀]; linarith
      · show p.1 - t₀ < 2 * δ
        rw [ht₀]; linarith
    · subst h1
      refine (Causal.staticCausality.le_iff).2 (Causal.staticLe_of_ball (ρ := 2 * δ)
        (fun w hw => hkey w (by linarith)) ?_ ?_ ?_)
      · show p.1 ≤ t₀
        rw [ht₀]; linarith
      · show dist p.2 x ≤ t₀ - p.1
        rw [ht₀, dist_comm]; linarith
      · show t₀ - p.1 < 2 * δ
        rw [ht₀]; linarith
  · intro V hVo hKV
    have hT' : IsOpen (f ⁻¹' V) := hVo.preimage hf
    have hKT : closedBall p.2 δ ⊆ f ⁻¹' V := fun x hx => hKV ⟨x, hx, rfl⟩
    have hcpt : IsCompact (closedBall p.2 δ) :=
      hRc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))
    obtain ⟨ε, hε, hεT⟩ := hcpt.exists_thickening_subset_open hT' hKT
    set ε' := min (ε / 2) δ with hε'
    have hε'0 : 0 < ε' := lt_min (by positivity) hδ0
    have hε'ε : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
    have hε'δ : ε' ≤ δ := min_le_right _ _
    set ρ := δ + ε' with hρ
    have hsub : ball p.2 ρ ⊆ f ⁻¹' V :=
      (ball_subset_thickening_closedBall_of_geodesic p.2 hδ0.le hε hε'ε).trans hεT
    let g : X → ℝ := fun x => ρ - dist x p.2
    have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        show ρ - dist x p.2 - (ρ - dist y p.2) = dist y p.2 - dist x p.2 by ring, dist_comm x y]
      exact abs_dist_sub_le _ _ _
    have hgc : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ g x} := fun c hc => by
      have hcl : IsClosed {x | c ≤ g x} := isClosed_le continuous_const hg.continuous
      have hsubR : {x | c ≤ g x} ⊆ closedBall p.2 R := fun x hx => by
        simp only [mem_setOf_eq, g] at hx
        rw [mem_closedBall]
        linarith
      exact (hRc.of_isClosed_subset hcl hsubR).isComplete
    have hcau1 := (isCausalIso_staticShift t₀).isCauchySurfaceOn_image
      (isCauchySurfaceOn_staticDomain_self hg hgc)
    set N := (staticShift t₀).opensCongr (staticDomain g g hg.continuous hg.continuous) with hN
    have hmemN : ∀ w : ℝ × X, w ∈ N ↔ |w.1 - t₀| < ρ - dist w.2 p.2 := by
      intro w
      rw [← SetLike.mem_coe, hN, Causal.coe_opensCongr, Homeomorph.image_eq_preimage_symm,
        mem_preimage, SetLike.mem_coe, mem_staticDomain_self_iff, staticShift_symm_apply]
    have himS : staticShift t₀ '' {q : ℝ × X | q.1 = 0} = {w | w.1 = t₀} := by
      ext w
      rw [Homeomorph.image_eq_preimage_symm, mem_preimage, staticShift_symm_apply]
      simp only [mem_setOf_eq, sub_eq_zero]
    rw [himS] at hcau1
    refine ⟨N, (N : Set (ℝ × X)) ∩ {w | w.1 = t₀}, ?_, ?_, inter_subset_left, ?_, ?_⟩
    · rw [hmemN, ht₀, show p.1 - (p.1 - s * δ) = s * δ by ring, hst, dist_self]
      linarith
    · intro w hw
      rw [hmemN, abs_lt] at hw
      have h0 := dist_nonneg (x := w.2) (y := p.2)
      apply hball
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
      rw [ht₀] at hw
      refine ⟨⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩, by linarith [hw.1, hw.2]⟩
    · rintro w ⟨hwN, hwt⟩
      have hw := (hmemN w).1 hwN
      have hwt' : w.1 = t₀ := hwt
      rw [hwt', sub_self, abs_zero] at hw
      have hx : w.2 ∈ f ⁻¹' V := hsub (by rw [mem_ball]; linarith)
      have hfw : f w.2 = w := Prod.ext hwt'.symm rfl
      rw [mem_preimage, hfw] at hx
      exact hx
    · exact hcau1.of_inter_eq (Set.ext fun w => ⟨fun h => ⟨h.1.2, h.1.1⟩,
        fun h => ⟨⟨h.2, h.1⟩, h.2⟩⟩)

end StaticSlice

/-- **The gnomonic hemisphere is locally compact** (its topology is the Euclidean one of its
gnomonic coordinate, `AdSHemi.continuous_coord`, `AdSHemi.continuous_of`). -/
theorem AdSHemi.weaklyLocallyCompactSpace (d : ℕ) : WeaklyLocallyCompactSpace (AdSHemi d) := by
  let e : AdSHemi d ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := AdSHemi.coord
      invFun := AdSHemi.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := AdSHemi.continuous_coord
      continuous_invFun := AdSHemi.continuous_of }
  exact e.isClosedEmbedding.weaklyLocallyCompactSpace

attribute [instance] AdSHemi.weaklyLocallyCompactSpace

/-- `LocallyCompactSpace (AdSHemi 2)` is found by instance search (weakly locally compact and
R1, `AdSHemi 2` being metric). -/
example : LocallyCompactSpace (GX.AdSHemi 2) := inferInstance

/-! ## 4. Transfer through a chart isomorphism -/

section Transfer

variable {M Y Z : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z]
  {C : Causal.Causality M} {D : Causal.Causality Y} {E : Causal.Causality Z}

/-- **A chart isomorphism followed by a causal isomorphism is a chart isomorphism.** -/
theorem ChartIso.trans_isCausalIso {e : OpenPartialHomeomorph M Y} {h : Y ≃ₜ Z}
    (he : Causal.ChartIso C D e) (hh : Causal.IsCausalIso D E h) :
    Causal.ChartIso C E (e.trans h.toOpenPartialHomeomorph) := by
  intro U hU x hx y hy
  have hU' : U ≤ Causal.chartSource e := fun z hz => (hU hz).1
  have himg : Causal.chartImage (e.trans h.toOpenPartialHomeomorph) U =
      h.opensCongr (Causal.chartImage e U) := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage, Causal.coe_opensCongr, Causal.coe_chartImage, image_image]
    simp
  rw [himg]
  have h1 := he U hU' x hx y hy
  have h2 := Causal.isCausalIso_iff.1 hh (Causal.chartImage e U) (e x) (e y)
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- **A cone slice of the model at `e y`, for every open around `e y`, is a cone slice of `C` at
`y`** through a chart isomorphism `e` (`s = 1` the future form, `s = −1` the past form), with `K`
inside the source of `e`. -/
theorem coneSlice_of_chartIso {e : OpenPartialHomeomorph M Y} (he : Causal.ChartIso C D e)
    {y : M} (hy : y ∈ e.source) {s : ℝ}
    (hD : ∀ O' : TopologicalSpace.Opens Y, e y ∈ O' → ∃ K' : Set Y, K' ⊆ O' ∧
      (∀ z ∈ K', z ≠ e y ∧ (s = 1 → D.le O' z (e y)) ∧ (s = -1 → D.le O' (e y) z)) ∧
      ∀ V' : Set Y, IsOpen V' → K' ⊆ V' →
        ∃ (N' : TopologicalSpace.Opens Y) (Γ' : Set Y), e y ∈ N' ∧ N' ≤ O' ∧ Γ' ⊆ N' ∧
          Γ' ⊆ V' ∧ D.IsCauchySurfaceOn N' Γ')
    (O : TopologicalSpace.Opens M) (hyO : y ∈ O) :
    ∃ K : Set M, K ⊆ O ∧
      (∀ z ∈ K, z ∈ e.source ∧ z ≠ y ∧ (s = 1 → C.le O z y) ∧ (s = -1 → C.le O y z)) ∧
      ∀ V : Set M, IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
          C.IsCauchySurfaceOn N Γ := by
  set W : TopologicalSpace.Opens M := O ⊓ Causal.chartSource e with hW
  have hyW : y ∈ W := ⟨hyO, hy⟩
  have hWe : W ≤ Causal.chartSource e := inf_le_right
  obtain ⟨K', hK'O', hK'rel, hK'V⟩ :=
    hD (Causal.chartImage e W) (Causal.mem_chartImage_of_mem hy hyW)
  refine ⟨e.symm '' K', ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, -, hzW, -, hsymm⟩ := Causal.exists_of_mem_chartImage (hK'O' hw)
    rw [hsymm]; exact hzW.1
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hzW, rfl, hsymm⟩ := Causal.exists_of_mem_chartImage (hK'O' hw)
    rw [hsymm]
    obtain ⟨hne, h1, h2⟩ := hK'rel _ hw
    refine ⟨hz, fun h => hne (by rw [h]), fun hs1 => ?_, fun hs1 => ?_⟩
    · exact C.le_mono inf_le_left (((he W hWe z hzW y hyW).1).2 (h1 hs1))
    · exact C.le_mono inf_le_left (((he W hWe y hyW z hzW).1).2 (h2 hs1))
  · intro V hV hKV
    set W' : TopologicalSpace.Opens M := W ⊓ ⟨V, hV⟩ with hW'
    have hK'W' : K' ⊆ Causal.chartImage e W' := by
      intro w hw
      obtain ⟨z, hz, hzW, rfl, hsymm⟩ := Causal.exists_of_mem_chartImage (hK'O' hw)
      have hzV : z ∈ V := by
        have := hKV ⟨e z, hw, rfl⟩
        rwa [hsymm] at this
      exact Causal.mem_chartImage_of_mem hz ⟨hzW, hzV⟩
    obtain ⟨N', Γ', hyN', hN'O', hΓ'N', hΓ'V', hcau⟩ :=
      hK'V _ (Causal.chartImage e W').isOpen hK'W'
    let N : TopologicalSpace.Opens M := ⟨e.source ∩ e ⁻¹' N',
      e.continuousOn.isOpen_inter_preimage e.open_source N'.isOpen⟩
    have hNe : N ≤ Causal.chartSource e := fun z hz => hz.1
    have hNimg : (N' : Set Y) = e '' N := by
      ext w
      constructor
      · intro hw
        obtain ⟨z, hz, -, rfl, -⟩ := Causal.exists_of_mem_chartImage (hN'O' hw)
        exact ⟨z, ⟨hz, hw⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hz.2
    refine ⟨N, (N : Set M) ∩ e ⁻¹' Γ', ⟨hy, hyN'⟩, ?_, inter_subset_left, ?_, ?_⟩
    · rintro z ⟨hz, hzN⟩
      obtain ⟨z', hz', hz'W, hez', -⟩ := Causal.exists_of_mem_chartImage (hN'O' hzN)
      rw [← e.injOn hz' hz hez']
      exact hz'W.1
    · rintro z ⟨⟨hz, -⟩, hzΓ⟩
      obtain ⟨z', hz', hz'W, hez', -⟩ := Causal.exists_of_mem_chartImage (hΓ'V' hzΓ)
      rw [← e.injOn hz' hz hez']
      exact hz'W.2
    · refine ((E0CBG.isEMorphismOn_of_chartIso he).isCauchySurfaceOn_image_iff e.injOn hNe hNimg
        inter_subset_left).2 ?_
      have him : e '' ((N : Set M) ∩ e ⁻¹' Γ') = Γ' := by
        ext w
        constructor
        · rintro ⟨z, ⟨-, hz⟩, rfl⟩
          exact hz
        · intro hw
          have hwN : w ∈ (N' : Set Y) := hΓ'N' hw
          rw [hNimg] at hwN
          obtain ⟨z, hz, rfl⟩ := hwN
          exact ⟨z, ⟨hz, hw⟩, rfl⟩
      rw [him]
      exact hcau

end Transfer

/-! ## 5. The cone slice at a regular point of a singular `(−1)`-structure -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M}

/-- The cone slice at a regular point, in the `s = ±1` form (§ 5's common core). -/
theorem coneSlice_of_notMem_sing (hC : C.toPrecausality = A.precausality) {y : M}
    (hy : y ∉ A.sing) {s : ℝ} (hs : s = 1 ∨ s = -1) (O : TopologicalSpace.Opens M)
    (hyO : y ∈ O) :
    ∃ K : Set M, K ⊆ O ∧
      (∀ z ∈ K, z ∉ A.sing ∧ z ≠ y ∧ (s = 1 → C.le O z y) ∧ (s = -1 → C.le O y z)) ∧
      ∀ V : Set M, IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
          C.IsCauchySurfaceOn N Γ := by
  obtain ⟨ψ, hyψ, hψs, hψ⟩ := exists_isIso_adsCover hy
  have hψC : Causal.ChartIso C adsCoverCausality ψ := hψ.chartIso hC rfl
  have hΦ := ChartIso.trans_isCausalIso hψC isCausalIso_adsStaticHomeo
  have hyΦ : y ∈ (ψ.trans adsStaticHomeo.toOpenPartialHomeomorph).source := by
    simp [hyψ]
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlice_of_chartIso hΦ hyΦ (s := s)
    (fun O' hO' => staticCausality_coneSlice hs _ O' hO') O hyO
  refine ⟨K, hKO, fun z hz => ?_, hKV⟩
  obtain ⟨hzs, hne, h1, h2⟩ := hKrel z hz
  exact ⟨hψs hzs.1, hne, h1, h2⟩

/-- **The cone slice, future form, at a regular point** (κ = −1; lean-causal's `coneSliceFuture`,
`Causal/CBG/Geometry.lean` l.680, read on `(M, C)` for every Causality `C` extending
`A.precausality`): in every open `O ∋ y` a set `K ⊆ O` of regular points `z ≠ y` with `z ≤_O y`
such that every open `V ⊇ K` contains a Cauchy surface `Γ` of an open `N`, `y ∈ N ≤ O`. -/
theorem coneSliceFuture_of_notMem_sing (hC : C.toPrecausality = A.precausality) {y : M}
    (hy : y ∉ A.sing) (O : TopologicalSpace.Opens M) (hyO : y ∈ O) :
    ∃ K : Set M, K ⊆ O ∧ (∀ z ∈ K, z ∉ A.sing ∧ z ≠ y ∧ C.le O z y) ∧
      ∀ V : Set M, IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
          C.IsCauchySurfaceOn N Γ := by
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlice_of_notMem_sing hC hy (Or.inl rfl) O hyO
  exact ⟨K, hKO, fun z hz => ⟨(hKrel z hz).1, (hKrel z hz).2.1, (hKrel z hz).2.2.1 rfl⟩, hKV⟩

/-- **The cone slice, past form, at a regular point** (κ = −1; lean-causal's `coneSlicePast`,
`Causal/CBG/Geometry.lean` l.689, at `y ∉ A.sing`, with the additional clause `z ∉ A.sing`). -/
theorem coneSlicePast_of_notMem_sing (hC : C.toPrecausality = A.precausality) {y : M}
    (hy : y ∉ A.sing) (O : TopologicalSpace.Opens M) (hyO : y ∈ O) :
    ∃ K : Set M, K ⊆ O ∧ (∀ z ∈ K, z ∉ A.sing ∧ z ≠ y ∧ C.le O y z) ∧
      ∀ V : Set M, IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
          C.IsCauchySurfaceOn N Γ := by
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlice_of_notMem_sing hC hy (Or.inr rfl) O hyO
  exact ⟨K, hKO, fun z hz => ⟨(hKrel z hz).1, (hKrel z hz).2.1, (hKrel z hz).2.2.2 rfl⟩, hKV⟩

end SingularChartStructure

/-! ## 6. Instances -/

open SingularChartStructure

/-- **Instance, `ũAdS₃`**: every point is regular, `adsCoverCausality` extends the precausality,
and both cone slices hold at every point and in every open set. -/
theorem adsCover_coneSlice_instance (y : AdSCover 2) (O : TopologicalSpace.Opens (AdSCover 2))
    (hyO : y ∈ O) :
    y ∉ adsCoverStructure.sing ∧
    (∃ K : Set (AdSCover 2), K ⊆ O ∧ (∀ z ∈ K, z ≠ y ∧ adsCoverCausality.le O z y) ∧
      ∀ V : Set (AdSCover 2), IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens (AdSCover 2)) (Γ : Set (AdSCover 2)), y ∈ N ∧ N ≤ O ∧
          Γ ⊆ N ∧ Γ ⊆ V ∧ adsCoverCausality.IsCauchySurfaceOn N Γ) ∧
    (∃ K : Set (AdSCover 2), K ⊆ O ∧ (∀ z ∈ K, z ≠ y ∧ adsCoverCausality.le O y z) ∧
      ∀ V : Set (AdSCover 2), IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens (AdSCover 2)) (Γ : Set (AdSCover 2)), y ∈ N ∧ N ≤ O ∧
          Γ ⊆ N ∧ Γ ⊆ V ∧ adsCoverCausality.IsCauchySurfaceOn N Γ) := by
  have hy : y ∉ adsCoverStructure.sing := by simp [adsCoverStructure_sing]
  obtain ⟨K, hKO, hKrel, hKV⟩ :=
    coneSliceFuture_of_notMem_sing (A := adsCoverStructure) (C := adsCoverCausality) rfl hy O hyO
  obtain ⟨K', hK'O, hK'rel, hK'V⟩ :=
    coneSlicePast_of_notMem_sing (A := adsCoverStructure) (C := adsCoverCausality) rfl hy O hyO
  exact ⟨hy, ⟨K, hKO, fun z hz => (hKrel z hz).2, hKV⟩,
    ⟨K', hK'O, fun z hz => (hK'rel z hz).2, hK'V⟩⟩

/-- **Instance, singular**: the elliptic local model `e(𝔢(L))` of cone angle `π` at κ = −1 (a
particle structure with singular points) has a regular point `x`, at which both cone slices hold
for its § 6 Causality in every open set. -/
theorem exists_singular_coneSlice_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ∃ x, x ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ∀ O : TopologicalSpace.Opens (Susp (BiSusp L)), x ∈ O →
          (∃ K : Set (Susp (BiSusp L)), K ⊆ O ∧
            (∀ z ∈ K, z ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ z ≠ x ∧
              ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).le O z x) ∧
            ∀ V : Set (Susp (BiSusp L)), IsOpen V → K ⊆ V →
              ∃ (N : TopologicalSpace.Opens (Susp (BiSusp L))) (Γ : Set (Susp (BiSusp L))),
                x ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
                ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).IsCauchySurfaceOn
                  N Γ) ∧
          (∃ K : Set (Susp (BiSusp L)), K ⊆ O ∧
            (∀ z ∈ K, z ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ z ≠ x ∧
              ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).le O x z) ∧
            ∀ V : Set (Susp (BiSusp L)), IsOpen V → K ⊆ V →
              ∃ (N : TopologicalSpace.Opens (Susp (BiSusp L))) (Γ : Set (Susp (BiSusp L))),
                x ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
                ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).IsCauchySurfaceOn
                  N Γ) := by
  obtain ⟨L, _, C, Δ, hθ, h⟩ := exists_isMassiveParticleStructure
  obtain ⟨hA, x₀, hx₀⟩ := h (-1)
  have hP := hA.isParticleStructure
  obtain ⟨x, -, hx⟩ := hP.exists_notMem_sing isOpen_univ (mem_univ x₀)
  have hD := adsParticleCausality_toPrecausality (Δ.liftedSusp.kSuspStructure (-1)) hP
  exact ⟨L, inferInstance, C, Δ, hP, hθ, ⟨x₀, hx₀⟩, x, hx, fun O hxO =>
    ⟨coneSliceFuture_of_notMem_sing hD hx O hxO, coneSlicePast_of_notMem_sing hD hx O hxO⟩⟩

end GX
