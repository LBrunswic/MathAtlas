import Lorentz.BornInfeldGHDs.Theorems
import Lorentz.BornInfeldCompact.Profile

/-!
# Compactly supported data with two globally hyperbolic developments that differ: the remark after ERS 1802.03020, Theorem 3.45

Programme target T-loc-born-infeld-compact-data (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`. Certified:

* **`ersrem:initial_data_constructed_proof`** — Remark 3.57, `:734–736`: `Lorentz.Quasilinear.BornInfeld.ers_remark_compact`; with the data on `{x⁰ = 0}`, `ers_remark_compact_zero`.

> The initial data constructed in the proof of Theorem \ref{ThmNonUniqueness} are not compactly supported. However, by a standard domain of dependence argument one can cut off the
> initial data outside a large enough ball to produce compactly supported initial data and two GHDs thereof which satisfy the statement of Theorem \ref{ThmNonUniqueness}.
> (Remark after Theorem 3.45, `:734–736`)

* `ers_remark_compact`: **the remark**, for the data `D` of the paper's construction on `{x⁰ = -T}`: `D` is not of compact support, neither `f₀` nor `α₀`; and for every `R₀` there are data with
  compact support, **equal to `D` on `{|x¹| ≤ R₀}`**, with two globally hyperbolic developments that differ at a common point.
* `ers_remark_compact_zero`: the same on `{x⁰ = 0}`.
* `IsCompactTwin`: what is asked of the second pair of profiles. `IsCut.isCompactTwin`: the cut profile has it.

**The proof is not that of the paper**, which cuts off the data and appeals to the domain of dependence, and to the existence of a development of the cut data (Theorem 4.75, `:1001`, which rests on a cited local existence). Here the profile `φ` is cut off,
not the data, so the two developments are explicit solutions, by the same formulas and with regions of the same shape. The cut profile has the same `φ`, `φ'`, `∫_ρ^∞ φ'²`, `∫_{-∞}^σ φ'²` as the Gaussian one on
`[-R, R]`, exactly (`IsCut`), so the new data are equal to the old ones in the ball, not only close to them, and `T` does not change.

## Hypothesis checklist

| paper | here |
|---|---|
| the initial data constructed in the proof of Theorem 3.45 | ✓ `D`, with the two developments on `Ψ(V_a)` and `Ψ(V_b)`; every `a > 1`, `T` large |
| « are not compactly supported » | ✓ neither the value nor the one-form is; in the proof, they vanish nowhere |
| « cut off outside a large enough ball » | ✓ the new data are `D` for `-R₀ ≤ x¹ ≤ R₀`, and zero outside a larger ball; every `R₀` |
| « compactly supported » | ✓ `HasCompactSupport` for `f₀` and for `α₀` |
| « two GHDs thereof which satisfy the statement of Theorem 3.45 » | ✓ `WaveData.IsGHD`, on connected domains, with a common point where they differ |

## SCOPE (disclosed)

* Between the two balls the new data are those of the cut profile; the print does not say what they are there. They are not `D` multiplied by a cutoff function `χ`: `(χ f₀, χ α₀)` is not initial data where
  `χ' ≠ 0`, since `X(f₀) = α₀(X)` (`:814`) fails, `f₀` being positive. That other ways to cut `D` off also give two developments that differ is not proved.
* The larger ball depends on `R₀` and is not estimated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {Φ₁ Φ₂ Χ₁ Χ₂ : ℝ → ℝ} {c t : ℝ}

/-! ### The data and the developments of two regions -/

/-- The value of (3.21) at `Ψ(p)`. -/
theorem hodographSolution_apply_of_injOn {V : Opens (ℝ × ℝ)} (hi : InjOn (hodograph Φ₁ Φ₂) V) {p : ℝ × ℝ} (hp : p ∈ V) :
    hodographSolution Φ₁ Φ₂ V (hodographPt Φ₁ Φ₂ p) = Φ₁ p.1 + Φ₂ p.2 := by
  have h1 : nullCoord (hodographPt Φ₁ Φ₂ p) = hodograph Φ₁ Φ₂ p := nullCoord.apply_symm_apply _
  have h2 : Function.invFunOn (hodograph Φ₁ Φ₂) V (hodograph Φ₁ Φ₂ p) = p := hi.leftInvOn_invFunOn hp
  rw [hodographSolution, h1, h2]

/-- **Two regions: the data, explicitly, and the two developments.** At `(t, s) = Ψ(p)`, `f₀ = Φ₁(ρ) + Φ₂(σ)` and `α₀` is (3.26). -/
theorem exists_explicit_data (h : IsProfile Φ₁ Φ₂) {Va Vb : Opens (ℝ × ℝ)} (ha : IsGHDRegion Φ₁ Φ₂ t Va) (hb : IsGHDRegion Φ₁ Φ₂ t Vb) (hc : 0 < c)
    (hx : ∃ p ∈ Va, ∃ q ∈ Vb, hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q ∧ Φ₁ p.1 + Φ₂ p.2 ≠ Φ₁ q.1 + Φ₂ q.2) :
    ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), (∀ s, D.emb s = (t, s)) ∧
      (∀ s p, hodographPt Φ₁ Φ₂ p = (t, s) → D.val s = Φ₁ p.1 + Φ₂ p.2 ∧
        D.form s = nullCovec (deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2))) ∧
      (Ua : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Va ∧ (Ub : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Vb ∧
      IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
      D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb) ∧
      ∃ x ∈ Ua ⊓ Ub, hodographSolution Φ₁ Φ₂ Va x ≠ hodographSolution Φ₁ Φ₂ Vb x := by
  obtain ⟨D₀, hS, G⟩ := ha.exists_developments h hc
  obtain ⟨Wa, a1, a2, a3⟩ := G Va ha
  obtain ⟨Wb, b1, b2, b3⟩ := G Vb hb
  -- the same datum with the embedding `s ↦ (t, s)`
  have hWa : {x : ℝ × ℝ | x.1 = t} ⊆ Wa := hS ▸ a3.2.1
  set D := sliceData hc t a3.1.1 hWa with hD
  have hsurf : D.surface = D₀.surface := (sliceData_surface hc t a3.1.1 hWa).trans hS.symm
  have tr : ∀ {U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ}, D₀.IsGHD (fun _ _ ↦ 0) U Φ → D.IsGHD (fun _ _ ↦ 0) U Φ := fun {U Φ} hU ↦ by
    refine ⟨⟨hU.1.1, fun s _ ↦ ?_⟩, hsurf ▸ hU.2.1, hsurf ▸ hU.2.2⟩
    have hs : ((t, s) : ℝ × ℝ) ∈ D₀.surface := by rw [hS]; rfl
    have h1 := hU.2.1 hs
    have h2 := a3.2.1 hs
    change Φ (t, s) = hodographSolution Φ₁ Φ₂ Va (t, s) ∧ fderiv ℝ Φ (t, s) = fderiv ℝ (hodographSolution Φ₁ Φ₂ Va) (t, s)
    obtain ⟨s', hs'⟩ := hs
    rw [← hs'] at h1 h2 ⊢
    exact ⟨(hU.1.2 s' h1).1.trans (a3.1.2 s' h2).1.symm, (hU.1.2 s' h1).2.trans (a3.1.2 s' h2).2.symm⟩
  have hdat : ∀ s p, hodographPt Φ₁ Φ₂ p = (t, s) → D.val s = Φ₁ p.1 + Φ₂ p.2 ∧
      D.form s = nullCovec (deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) := fun s p hp ↦ by
    obtain ⟨_, hda, _⟩ := ha.exists_isDiffeoOn h
    have hpa := ha.level p (by rw [hp])
    change hodographSolution Φ₁ Φ₂ Va (t, s) = _ ∧ fderiv ℝ (hodographSolution Φ₁ Φ₂ Va) (t, s) = _
    rw [← hp]
    exact ⟨hda.isHodographSolution p hpa, h.fderiv_solution hda hda.isHodographSolution hpa⟩
  obtain ⟨p, hp, q, hq, he, hne⟩ := hx
  have he' : hodographPt Φ₁ Φ₂ p = hodographPt Φ₁ Φ₂ q := congrArg nullCoord.symm he
  refine ⟨D, Wa, Wb, fun _ ↦ rfl, hdat, a1, b1, a2, b2, tr a3, tr b3, hodographPt Φ₁ Φ₂ p, ⟨?_, ?_⟩, ?_⟩
  · rw [a1]; exact mem_image_of_mem _ hp
  · rw [b1, he']; exact mem_image_of_mem _ hq
  · rwa [hodographSolution_apply_of_injOn ha.injOn hp, he', hodographSolution_apply_of_injOn hb.injOn hq]

/-! ### A second pair of profiles -/

/-- **The profiles `Χ₁`, `Χ₂`, with two regions, give data with compact support on `{x⁰ = t}`, equal to those of `Φ₁`, `Φ₂` for `|x¹| ≤ R₀`.** -/
structure IsCompactTwin (Φ₁ Φ₂ : ℝ → ℝ) (t R₀ : ℝ) (Χ₁ Χ₂ : ℝ → ℝ) (Va Vb : Opens (ℝ × ℝ)) : Prop where
  profile : IsProfile Χ₁ Χ₂
  regionA : IsGHDRegion Χ₁ Χ₂ t Va
  regionB : IsGHDRegion Χ₁ Χ₂ t Vb
  crossing : ∃ p ∈ Va, ∃ q ∈ Vb, hodograph Χ₁ Χ₂ p = hodograph Χ₁ Χ₂ q ∧ Χ₁ p.1 + Χ₂ p.2 ≠ Χ₁ q.1 + Χ₂ q.2
  /-- The two solutions have the same data at `(t, s)`, `|s| ≤ R₀`: the same preimage, the same values and derivatives of the profiles there. -/
  agree : ∀ s, |s| ≤ R₀ → ∃ p, hodographPt Φ₁ Φ₂ p = (t, s) ∧ hodographPt Χ₁ Χ₂ p = (t, s) ∧ Χ₁ p.1 = Φ₁ p.1 ∧ Χ₂ p.2 = Φ₂ p.2 ∧
    deriv Χ₁ p.1 = deriv Φ₁ p.1 ∧ deriv Χ₂ p.2 = deriv Φ₂ p.2
  /-- The profiles vanish at the preimages of `(t, s)`, `|s|` large. -/
  vanish : ∃ B, ∀ s, B < |s| → ∀ p, hodographPt Χ₁ Χ₂ p = (t, s) → Χ₁ p.1 = 0 ∧ Χ₂ p.2 = 0 ∧ deriv Χ₁ p.1 = 0 ∧ deriv Χ₂ p.2 = 0

theorem not_hasCompactSupport_of_ne_zero {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ → E} (hf : ∀ x, f x ≠ 0) : ¬ HasCompactSupport f := fun h ↦ by
  have h1 : tsupport f = univ := univ_subset_iff.1 fun x _ ↦ subset_tsupport f (Function.mem_support.2 (hf x))
  rw [HasCompactSupport, h1] at h
  exact noncompact_univ ℝ h

/-- **The remark from the profiles.** -/
theorem exists_compact_data (h : IsProfile Φ₁ Φ₂) {Va Vb : Opens (ℝ × ℝ)} (ha : IsGHDRegion Φ₁ Φ₂ t Va) (hb : IsGHDRegion Φ₁ Φ₂ t Vb) (hc : 0 < c)
    (hx : ∃ p ∈ Va, ∃ q ∈ Vb, hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q ∧ Φ₁ p.1 + Φ₂ p.2 ≠ Φ₁ q.1 + Φ₂ q.2)
    (h1 : ∀ x, 0 < Φ₁ x) (h2 : ∀ x, 0 < Φ₂ x) (h1' : ∀ x, 0 < deriv Φ₁ x) (H : ∀ R₀, ∃ Χ₁ Χ₂ Va' Vb', IsCompactTwin Φ₁ Φ₂ t R₀ Χ₁ Χ₂ Va' Vb') :
    ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), (∀ s, D.emb s = (t, s)) ∧
      (Ua : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Va ∧ (Ub : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Vb ∧
      IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
      D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb) ∧
      (∃ x ∈ Ua ⊓ Ub, hodographSolution Φ₁ Φ₂ Va x ≠ hodographSolution Φ₁ Φ₂ Vb x) ∧
      (¬ HasCompactSupport D.val ∧ ¬ HasCompactSupport D.form) ∧
      ∀ R₀ : ℝ, ∃ (D' : WaveData (biForm c) ℝ ℝ) (Ua' Ub' : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), (∀ s, D'.emb s = (t, s)) ∧
        HasCompactSupport D'.val ∧ HasCompactSupport D'.form ∧ (∀ s, |s| ≤ R₀ → D'.val s = D.val s ∧ D'.form s = D.form s) ∧
        IsConnected (Ua' : Set (ℝ × ℝ)) ∧ IsConnected (Ub' : Set (ℝ × ℝ)) ∧
        D'.IsGHD (fun _ _ ↦ 0) Ua' Φa ∧ D'.IsGHD (fun _ _ ↦ 0) Ub' Φb ∧ ∃ x ∈ Ua' ⊓ Ub', Φa x ≠ Φb x := by
  obtain ⟨D, Ua, Ub, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := exists_explicit_data h ha hb hc hx
  have hsur : ∀ {Χ₁ Χ₂ : ℝ → ℝ}, IsProfile Χ₁ Χ₂ → ∀ s, ∃ p, hodographPt Χ₁ Χ₂ p = (t, s) := fun hΧ s ↦ by
    obtain ⟨p, hp⟩ := hΧ.surjective_hodograph (nullCoord ((t, s) : ℝ × ℝ))
    exact ⟨p, by rw [hodographPt, hp, nullCoord.symm_apply_apply]⟩
  refine ⟨D, Ua, Ub, a1, a3, a4, a5, a6, a7, a8, a9, ⟨not_hasCompactSupport_of_ne_zero fun s ↦ ?_, not_hasCompactSupport_of_ne_zero fun s ↦ ?_⟩, fun R₀ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hsur h s
    rw [(a2 s p hp).1]; exact (add_pos (h1 _) (h2 _)).ne'
  · obtain ⟨p, hp⟩ := hsur h s
    rw [(a2 s p hp).2]
    intro h0
    have h3 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (nullCoord.symm (1, 0))) h0
    simp only [nullCovec_nullCoord_symm, mul_one, mul_zero, add_zero, zero_apply] at h3
    have h4 := ha.jacobian p (ha.level p (by rw [hp]))
    rcases div_eq_zero_iff.1 h3 with h5 | h5
    · exact (h1' _).ne' h5
    · refine h4 ?_
      rw [← mul_pow, show deriv Φ₁ p.1 * deriv Φ₂ p.2 = 1 by linarith, one_pow]
  · obtain ⟨Χ₁, Χ₂, Va', Vb', K⟩ := H R₀
    obtain ⟨D', Ua', Ub', b1, b2, -, -, b5, b6, b7, b8, b9⟩ := exists_explicit_data K.profile K.regionA K.regionB hc K.crossing
    obtain ⟨B, hB⟩ := K.vanish
    have hz : ∀ s, s ∉ Icc (-B) B → D'.val s = 0 ∧ D'.form s = 0 := fun s hs ↦ by
      obtain ⟨p, hp⟩ := hsur K.profile s
      obtain ⟨z1, z2, z3, z4⟩ := hB s (not_le.1 fun h ↦ hs (abs_le.1 h)) p hp
      rw [(b2 s p hp).1, (b2 s p hp).2, z1, z2, z3, z4]
      exact ⟨by simp, by ext <;> simp⟩
    refine ⟨D', Ua', Ub', _, _, b1, .intro isCompact_Icc fun s hs ↦ (hz s hs).1, .intro isCompact_Icc fun s hs ↦ (hz s hs).2, fun s hs ↦ ?_, b5, b6, b7, b8, b9⟩
    obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := K.agree s hs
    rw [(b2 s p p2).1, (b2 s p p2).2, (a2 s p p1).1, (a2 s p p1).2, p3, p4, p5, p6]
    exact ⟨rfl, rfl⟩

/-- The translation in `x⁰`. -/
theorem IsCompactTwin.shift {T R₀ : ℝ} {Va Vb : Opens (ℝ × ℝ)} (K : IsCompactTwin Φ₁ Φ₂ (-T) R₀ Χ₁ Χ₂ Va Vb) :
    IsCompactTwin (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) 0 R₀ (fun x ↦ Χ₁ (x + T)) (fun x ↦ Χ₂ (x + -T)) (shiftRegion T Va) (shiftRegion T Vb) := by
  have e : ∀ p : ℝ × ℝ, ((p.1 - T + T, p.2 + T + -T) : ℝ × ℝ) = p := fun p ↦ by ext <;> simp
  refine ⟨K.profile.shift T, K.regionA.shift, K.regionB.shift, ?_, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨p, hp, q, hq, he, hne⟩ := K.crossing
    refine ⟨(p.1 - T, p.2 + T), ?_, (q.1 - T, q.2 + T), ?_, ?_, ?_⟩
    · change (p.1 - T + T, p.2 + T + -T) ∈ Va; rwa [e]
    · change (q.1 - T + T, q.2 + T + -T) ∈ Vb; rwa [e]
    · rw [hodograph_shift, hodograph_shift]; simp only [e, he]
    · simpa using hne
  · obtain ⟨p, p1, p2, p3⟩ := K.agree s hs
    refine ⟨(p.1 - T, p.2 + T), ?_, ?_, ?_⟩
    · rw [hodographPt_shift]; simp only [e]; rw [p1]; ext <;> simp
    · rw [hodographPt_shift]; simp only [e]; rw [p2]; ext <;> simp
    · simpa [deriv_comp_add_const] using p3
  · obtain ⟨B, hB⟩ := K.vanish
    refine ⟨B, fun s hs p hp ↦ ?_⟩
    simp only [deriv_comp_add_const]
    refine hB s hs (p.1 + T, p.2 + -T) ?_
    rw [hodographPt_shift] at hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    exact Prod.ext (by linarith) h2

/-! ### The cut profile -/

/-- A crossing of two regions, with the inequality of the values, for increasing profiles. -/
theorem crossing_values (h : IsProfile Φ₁ Φ₂) (m₁ : StrictMono Φ₁) (m₂ : StrictMono Φ₂) {Va Vb : Opens (ℝ × ℝ)}
    (hx : ∃ p ∈ Va, ∃ q ∈ Vb, p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    ∃ p ∈ Va, ∃ q ∈ Vb, hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q ∧ Φ₁ p.1 + Φ₂ p.2 ≠ Φ₁ q.1 + Φ₂ q.2 := by
  obtain ⟨p, hp, q, hq, hpq, he⟩ := hx
  refine ⟨p, hp, q, hq, he, ?_⟩
  rcases mul_pos_iff.1 (h.delta_mul_pos hpq he) with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact (add_lt_add (m₁ (sub_pos.1 h2)) (m₂ (sub_pos.1 h3))).ne
  · exact (add_lt_add (m₁ (sub_neg.1 h2)) (m₂ (sub_neg.1 h3))).ne'

/-- The preimages of `(-T, s)`: `ρ - (s + T)` and `(s - T) - σ` are in `[0, ∫ φ'²]`. -/
theorem IsBump.preimage_bounds {φ : ℝ → ℝ} {r T s : ℝ} (h : IsBump φ r) {p : ℝ × ℝ} (hp : hodographPt φ φ p = (-T, s)) :
    (s + T ≤ p.1 ∧ p.1 ≤ s + T + ∫ x, deriv φ x ^ 2) ∧ s - T - (∫ x, deriv φ x ^ 2) ≤ p.2 ∧ p.2 ≤ s - T := by
  have h1 : hodograph φ φ p = nullCoord (-T, s) := by rw [← hp, hodographPt, nullCoord.apply_symm_apply]
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [hodograph, nullCoord_apply] at h2 h3
  have k1 : 0 ≤ ∫ x in Iic p.2, deriv φ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have k2 : ∫ x in Iic p.2, deriv φ x ^ 2 ≤ ∫ x, deriv φ x ^ 2 := setIntegral_le_integral h.integrable (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have k3 : 0 ≤ ∫ x in Ioi p.1, deriv φ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have k4 : ∫ x in Ioi p.1, deriv φ x ^ 2 ≤ ∫ x, deriv φ x ^ 2 := setIntegral_le_integral h.integrable (Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

section Cut

variable {a R : ℝ} {k : ℝ → ℝ} (H : IsCut a R k) (hR : 0 ≤ R)
include H hR

theorem IsCut.eta_eq {p : ℝ × ℝ} (hp : |p.1| ≤ R) : eta (cutProfile k) p = eta (gaussProfile a) p := by rw [eta, eta, H.rightTail_eq hR hp]

/-- **`Ψ` is the same for the two profiles on `[-R, R]²`.** -/
theorem IsCut.hodograph_eq {p : ℝ × ℝ} (h1 : |p.1| ≤ R) (h2 : |p.2| ≤ R) :
    hodograph (cutProfile k) (cutProfile k) p = hodograph (gaussProfile a) (gaussProfile a) p :=
  Prod.ext (congrArg (p.1 - ·) (H.leftTail_eq h2)) (H.eta_eq hR h1)

/-- The point of contact is the same. -/
theorem IsCut.isContact (hr : bumpRadius a ≤ R) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) :
    IsContact (cutProfile k) (bumpRadius a) p := by
  have key : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = bumpRadius a ^ 2 → |q.1| ≤ R := fun q hq ↦
    (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.2]) (show 0 ≤ bumpRadius a from Real.sqrt_nonneg _)).trans hr
  refine ⟨hp.1, fun q hq hne ↦ ?_⟩
  rw [H.eta_eq hR (key p hp.1), H.eta_eq hR (key q hq)]
  exact hp.2 q hq hne

end Cut

/-- **The cut profile gives a compact twin**, for every `R₀`. -/
theorem exists_isCompactTwin {a : ℝ} (ha : 1 < a) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ T : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) (h1 : ρ₀ < T) (h2 : bumpRadius a < T)
    (h3 : (∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p < T) (R₀ : ℝ) :
    ∃ Χ₁ Χ₂ Va Vb, IsCompactTwin (gaussProfile a) (gaussProfile a) (-T) R₀ Χ₁ Χ₂ Va Vb := by
  have B := isBump_gaussProfile ha
  have hm := strictMono_gaussProfile (one_pos.trans ha)
  obtain ⟨x, hx, y, hy, he, hne⟩ := crossing_values B.profile hm hm (Va := B.openA p ρ₀) (Vb := B.openB p) (B.exists_crossing hp ρ₀)
  change x ∈ BornInfeld.regionA _ _ _ _ at hx
  change y ∈ BornInfeld.regionB _ _ _ at hy
  obtain ⟨R₁, hR₁⟩ := exists_isCut ha
  set C := ∫ s, deriv (gaussProfile a) s ^ 2 with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  -- `R` large
  obtain ⟨R, hRR⟩ := exists_gt (|R₁| + bumpRadius a + (|x.1| + |x.2| + |y.1| + |y.2|) + (|R₀| + |T| + C))
  have n0 := abs_nonneg R₁; have n1 := abs_nonneg x.1; have n2 := abs_nonneg x.2; have n3 := abs_nonneg y.1; have n4 := abs_nonneg y.2
  have n5 := abs_nonneg R₀; have n6 := abs_nonneg T; have n7 := B.pos
  have hR : 0 ≤ R := by linarith
  have hr : bumpRadius a ≤ R := by linarith
  obtain ⟨k, H⟩ := hR₁ R (by linarith [le_abs_self R₁])
  have B' := H.isBump ha hr
  have hp' := H.isContact hR hr hp
  have hpR : |p.1| ≤ R := (abs_le_of_sq_le_sq (by nlinarith [hp.1, sq_nonneg p.2]) B.pos.le).trans hr
  have eC : ∫ s, deriv (cutProfile k) s ^ 2 = C := H.integral_sq_eq hR
  have ep := H.eta_eq hR hpR
  have hx1 : |x.1| ≤ R := by linarith
  have hx2 : |x.2| ≤ R := by linarith
  have hy1 : |y.1| ≤ R := by linarith
  have hy2 : |y.2| ≤ R := by linarith
  have hb := B'.isGHDRegion_regionB hp' h2 (by rw [eC, ep]; exact h3)
  refine ⟨cutProfile k, cutProfile k, _, _, H.isProfile, B'.isGHDRegion_regionA hp' (by rw [eC]; exact hρ₀) h1, hb, ⟨x, ?_, y, ?_, ?_, ?_⟩, fun s hs ↦ ?_, ?_⟩
  · change x ∈ BornInfeld.regionA _ _ _ _
    simpa only [BornInfeld.regionA, mem_union, mem_inter_iff, mem_setOf_eq, ep, H.eta_eq hR hx1] using hx
  · change y ∈ BornInfeld.regionB _ _ _
    simpa only [BornInfeld.regionB, mem_union, mem_inter_iff, mem_setOf_eq, ep, H.eta_eq hR hy1] using hy
  · rw [H.hodograph_eq hR hx1 hx2, H.hodograph_eq hR hy1 hy2, he]
  · rwa [H.profile_eq hx1, H.profile_eq hx2, H.profile_eq hy1, H.profile_eq hy2]
  · obtain ⟨q, hq⟩ := B.profile.surjective_hodograph (nullCoord ((-T, s) : ℝ × ℝ))
    have hq' : hodographPt (gaussProfile a) (gaussProfile a) q = (-T, s) := by rw [hodographPt, hq, nullCoord.symm_apply_apply]
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := B.preimage_bounds hq'
    have k5 := abs_le.1 (hs.trans (le_abs_self R₀))
    have k6 := abs_le.1 (le_refl |T|)
    have q1 : |q.1| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩
    have q2 : |q.2| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨q, hq', by rw [hodographPt, H.hodograph_eq hR q1 q2]; exact hq', H.profile_eq q1, H.profile_eq q2, H.deriv_eq_of_le q1, H.deriv_eq_of_le q2⟩
  · obtain ⟨L, hL⟩ := H.exists_eq_zero
    refine ⟨|L| + |T| + C, fun s hs q hq ↦ ?_⟩
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := B'.preimage_bounds hq
    rw [eC] at k2 k3
    have k6 := abs_le.1 (le_refl |T|)
    have k7 := le_abs_self L
    have key : L < |q.1| ∧ L < |q.2| := by
      rcases le_total 0 s with h0 | h0
      · rw [abs_of_nonneg h0] at hs
        exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _), lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
      · rw [abs_of_nonpos h0] at hs
        exact ⟨lt_of_lt_of_le (by linarith) (neg_le_abs _), lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
    rw [H.deriv_eq]
    exact ⟨(hL _ key.1).1, (hL _ key.2).1, (hL _ key.1).2, (hL _ key.2).2⟩

/-! ### The remark -/

theorem gaussProfile_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < gaussProfile a x := by
  have h1 : 0 ≤ gaussProfile a (x - 1) := integral_nonneg fun s ↦ by positivity
  exact h1.trans_lt (strictMono_gaussProfile ha (sub_one_lt x))

/-- **The remark after Theorem 3.45, on compactly supported data** (`ghd_02_19.tex:734–736`). `D` is the datum on `{x⁰ = -T}` constructed in the proof of the theorem, `a > 1`, `c > 0`, `T` large, with its
two globally hyperbolic developments. `D` is not of compact support. For every `R₀` there are data `D'` on `{x⁰ = -T}` with compact support, equal to `D` where `|x¹| ≤ R₀`, and two globally hyperbolic
developments of `D'`, on connected domains, that take different values at a common point. -/
theorem ers_remark_compact {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), (∀ s, D.emb s = (-T, s)) ∧
        (Ua : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionA (gaussProfile a) (bumpRadius a) p ρ₀ ∧
        (Ub : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionB (gaussProfile a) (bumpRadius a) p ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) ∧
        (∃ x ∈ Ua ⊓ Ub, hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀) x ≠
          hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p) x) ∧
        (¬ HasCompactSupport D.val ∧ ¬ HasCompactSupport D.form) ∧
        ∀ R₀ : ℝ, ∃ (D' : WaveData (biForm c) ℝ ℝ) (Ua' Ub' : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), (∀ s, D'.emb s = (-T, s)) ∧
          HasCompactSupport D'.val ∧ HasCompactSupport D'.form ∧ (∀ s, |s| ≤ R₀ → D'.val s = D.val s ∧ D'.form s = D.form s) ∧
          IsConnected (Ua' : Set (ℝ × ℝ)) ∧ IsConnected (Ub' : Set (ℝ × ℝ)) ∧
          D'.IsGHD (fun _ _ ↦ 0) Ua' Φa ∧ D'.IsGHD (fun _ _ ↦ 0) Ub' Φb ∧ ∃ x ∈ Ua' ⊓ Ub', Φa x ≠ Φb x := by
  have h := isBump_gaussProfile ha
  have ha0 := one_pos.trans ha
  have hm := strictMono_gaussProfile ha0
  have hd : ∀ x, 0 < deriv (gaussProfile a) x := fun x ↦ by rw [deriv_gaussProfile]; positivity
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  exact exists_compact_data h.profile (h.isGHDRegion_regionA hp hρ₀ h1) (h.isGHDRegion_regionB hp h3 h4) hc (crossing_values h.profile hm hm (h.exists_crossing hp ρ₀))
    (gaussProfile_pos ha0) (gaussProfile_pos ha0) hd (exists_isCompactTwin ha hp hρ₀ h1 h3 h4)

/-- **The remark on `{x⁰ = 0}`**, the hypersurface of Theorem 3.45: `D` and its two developments are those of `ers_theorem_3_45_construction_zero`. -/
theorem ers_remark_compact_zero {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), (∀ s, D.emb s = (0, s)) ∧
        (Ua : Set (ℝ × ℝ)) = hodographPt (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) '' shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀) ∧
        (Ub : Set (ℝ × ℝ)) = hodographPt (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) '' shiftRegion T ((isBump_gaussProfile ha).openB p) ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
          (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀))) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
          (shiftRegion T ((isBump_gaussProfile ha).openB p))) ∧
        (∃ x ∈ Ua ⊓ Ub, hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
            (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀)) x ≠
          hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) (shiftRegion T ((isBump_gaussProfile ha).openB p)) x) ∧
        (¬ HasCompactSupport D.val ∧ ¬ HasCompactSupport D.form) ∧
        ∀ R₀ : ℝ, ∃ (D' : WaveData (biForm c) ℝ ℝ) (Ua' Ub' : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), (∀ s, D'.emb s = (0, s)) ∧
          HasCompactSupport D'.val ∧ HasCompactSupport D'.form ∧ (∀ s, |s| ≤ R₀ → D'.val s = D.val s ∧ D'.form s = D.form s) ∧
          IsConnected (Ua' : Set (ℝ × ℝ)) ∧ IsConnected (Ub' : Set (ℝ × ℝ)) ∧
          D'.IsGHD (fun _ _ ↦ 0) Ua' Φa ∧ D'.IsGHD (fun _ _ ↦ 0) Ub' Φb ∧ ∃ x ∈ Ua' ⊓ Ub', Φa x ≠ Φb x := by
  have h := isBump_gaussProfile ha
  have ha0 := one_pos.trans ha
  have hm := strictMono_gaussProfile ha0
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  refine exists_compact_data (h.profile.shift T) (h.isGHDRegion_regionA hp hρ₀ h1).shift (h.isGHDRegion_regionB hp h3 h4).shift hc
    (crossing_values (h.profile.shift T) (hm.comp fun _ _ h ↦ add_lt_add_left h T) (hm.comp fun _ _ h ↦ add_lt_add_left h (-T))
      (exists_crossing_shift T (Va := h.openA p ρ₀) (Vb := h.openB p) (h.exists_crossing hp ρ₀)))
    (fun x ↦ gaussProfile_pos ha0 _) (fun x ↦ gaussProfile_pos ha0 _) (fun x ↦ ?_) fun R₀ ↦ ?_
  · rw [deriv_comp_add_const, deriv_gaussProfile]; positivity
  · obtain ⟨Χ₁, Χ₂, Va, Vb, K⟩ := exists_isCompactTwin ha hp hρ₀ h1 h3 h4 R₀
    exact ⟨_, _, _, _, K.shift⟩

end BornInfeld

end Quasilinear

end Lorentz
