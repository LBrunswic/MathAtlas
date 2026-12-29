import GX.BBS.HSBlackHole
import GX.Lorentz.HSTriangle
import GX.Lorentz.ThierryWhiteBlack
import GX.BBS.ThierryLiteralSphere
import GX.BBS.GottPair

/-!
# Two particles whose total holonomy is hyperbolic form a black hole: the double of the triangle of `HS²` with one vertex in `dS²` and two in `ℍ²₋`

Research target `T-3p1-gott-black-hole` (`roadmap/roadmap.toml`); `papers/bbs/NOTES-3+1.md` N75 § 1 and N5. **No label is marked**: there is no printed statement. 0 `sorry`, standard axioms only.

> *An example that shows it*, and is the simplest answer to « what do two particles do when their total momentum is space-like ? »: the double of the triangle of `HS²` with vertices `v₀ = (0, 1, 0)` in `dS²` and `v_± = (−cosh s, 0, ± sinh s)` in `ℍ²₋`, `s > 0`. […]
> In general every `v₀ ∈ dS²`, `v₁, v₂ ∈ ℍ²₋` independent will do (N75 § 1)

## The surface

`HoleTriangle`: a triangle with `v₀ ∈ dS²`, `v₁, v₂ ∈ ℍ²₋`, linearly independent; `exists_of_vertices`: any such vectors. `Σ = T.double`, a structure on `𝕊²` (`GX.HSTri.SideTriangle.double`), singular at the three vertices.
`α₁`, `α₂` are the angles at `v₁`, `v₂`; `ℓ = T.rap` is the rapidity between the two planes through `v₀`; `η`, `cosh η = −⟨v₁, v₂⟩`, the relative rapidity of the particles, or the distance in `ℍ²` of the two cone points.

## Main declarations (namespace `GX.GottHole`)

* **The instance** `HoleTriangle.black_hole`, for every `T`: all the hypotheses of `GX.BlackHole.whole_surface` at once (`GX.BlackHole.Example`), with `b = false`; `H` **is an open disc**, with two cone points of angles `2α₁`, `2α₂ < 2π` (`isApexLink`); the lifted holonomy `f` of the circle of photons is hyperbolic with a fixed point;
  and the conclusion of `GX.BlackHole.black_hole`: the de Sitter region `D` is an open disc with one BTZ-like point, future, and reaches no other hyperbolic region.
* **The whole of `Σ`**: `surface` (closed, connected, causal), `isPositiveGlue`, `isPositive`, `sTwo_eq` (no tachyon), `btzFuture` (`v₀` is future BTZ-like), `hypRegions_eq` (`H` is the only hyperbolic region, there is no future one), `isOpenDisk_H`, `picture'` (one de Sitter region; the photons are one circle, the common boundary),
  `thierryHoles` (situation (2) of `bbsthm:thierry`, with particles).
* **The holonomy.** `exists_pair`: an explicit pair `(E, D)` from the side of `H`, `D` with values in `]1/4, 3/4[`, `lor f = g σ₁σ₂ g⁻¹`. `momentum`: `σ₁σ₂ = (σ₁σ₀)(σ₀σ₂)`, the product of the momenta of the two particles. `momentum_boost`: it is a boost of rapidity `2ℓ`.
* **Gott's condition.** `cosh_rap_eq`: `cosh ℓ = cosh η sin α₁ sin α₂ − cos α₁ cos α₂`. `exists_iff`: for given `α₁`, `α₂`, `η > 0`, there is a triangle iff the right side is `> 1` (by hand: iff the product of the two rotations, of angles `2α₁`, `2α₂`, is hyperbolic); `exists_iff_equal`: if `α₁ = α₂ = β`, iff `sin β cosh (η/2) > 1`; for `β = π/2`, always.
* **Gott's pair** (`GX.GottPair`), cone angles `π`: `gott_black_hole`, for every `η > 0`, `f` a boost of rapidity `2η`. `gott_holonomy`: with `T = gottTriangle η`, the directions of the lines `ℓ₀`, `ℓ₁` are `−v₁`, `−v₂`, the two momenta are the linear parts of the half-turns `σ₀`, `σ₁` of `GX.GottPair`, and `σ₁σ₂` is
  the linear part of `τ₁ = σ₁σ₀`, for every distance `a`. `black_hole_iff_hasCCC`: such a triangle exists iff the flat spacetime of `gott_pair` has a closed causal curve, both iff `η ≠ 0`. `symmetric_case`: the vertices of N75, `ℓ = 2s`, so a translation of length `4s`.
* **The collision** `HoleTriangle.collision`: in `e(Σ)` the vertex `x` is an interaction, with two massive particles in its past and a future BTZ-like line; `I⁺(x) = ∅`, `J⁺(x) = {x}`; no closed causal curve in the regular part.
* **General**: `no_ccc_double`, the double of any triangle with sides in time-like planes has no closed causal curve; `exists_germ`.

## The proof

Causality: the time of the fold, as in `GX.DSTriangle.noCCC_double`. The link of `v₀`: near `v₀` the double is that of a small de Sitter triangle with the same two sides (`exists_germ`), whose vertex is known. The shape: `GX.Thierry.thierry`. `H`: the segments from `v₀` are stretched, so `H ≃ₜ 𝕊² ∖ {v₀}`.
The circle: in normal position (`IsNormal`) it is developed by `r ↦ [(−cosh r, 1, sinh r)]`, all `r ∈ ℝ`, period `2ℓ`.

## Hypothesis checklist

| the target | here |
|---|---|
| « every `v₀ ∈ dS²`, `v₁, v₂ ∈ ℍ²₋` independent » | ✓ `exists_of_vertices` |
| « two cone points of angle `< 2π` in one past hyperbolic region, a disc » | ✓ `isApexLink`, `isOpenDisk_H` |
| « one future BTZ-like point at `v₀`, no future hyperbolic region » | ✓ |
| « alone », « causal », « positive » | ✓ three singular points; ⚠ the readings of `GX.BlackHole` |
| « cone angles `π`, holonomy a translation of length `4s` » | ✓ `symmetric_case`, `momentum_boost` |
| « a BTZ-like line in its future » | ✗ **imprecise**: this line is space-like, in neither `J⁺(x)` nor `J⁻(x)` (`collision`); « future » is the type of the line |

## SCOPE (disclosed)

* **(a) Not all pairs of particles.** `exists_iff` decides which `(α₁, α₂, η)` occur in the double of a triangle. That a sphere of `whole_surface` with two cone points in `H` is one of these is not claimed, nor what happens if the condition fails. That the condition is « the product of the rotations of angles `2α₁`, `2α₂` about points at distance `η` is hyperbolic » is by hand: half its trace is `cos α₁ cos α₂ − cosh η sin α₁ sin α₂ ≤ 1`.
* **(b) The link with `gott_pair`** is on the holonomies and on the condition `η ≠ 0`. Gott's lines are at a distance `a > 0` and do not meet; the particles of `e(Σ)` meet at `x`. No map between the two spacetimes is given, and nothing is proved here on the limit `a → 0`. For cone angles `≠ π` only the condition is given. The name « Gott's condition » is by hand: `sin β = sin (δ/2)`, `δ = 2π − 2β` the deficit, `tanh (η/2)` the speed in the symmetric frame; [gott] itself was not consulted.
* **(c)** `collision` is for `κ = −1` in its clauses on `I±`, `J±`, and for every `κ` in the others; the closed curves through singular points are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; section 1 follows `GX.Lorentz.ThierryWhiteBlack`, `exists_of_vertices` follows `GX.HSTri.HSTriangle.existsUnique_of_vertices`.
-/

noncomputable section

open Set Filter Topology Real GX.HSTri

namespace GX.GottHole

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open Causal.Flat

/-! ## 1. The double of a triangle with time-like sides has no closed causal curve -/

section Causality

variable (t : SideTriangle)

theorem rfold_of_nonneg {k : Fin 3} {z : 𝕄} (h : 0 ≤ minkB (t.n k) z) : t.rfold k z = z := if_pos h

theorem rfold_of_nonpos {k : Fin 3} {z : 𝕄} (h : minkB (t.n k) z ≤ 0) : t.rfold k z = t.σ k z := by
  rcases lt_or_eq_of_le h with h | h
  · exact if_neg (not_le.2 h)
  · rw [rfold_of_nonneg t h.ge, t.σ_of_minkB_eq_zero h]

theorem minkQ_rfold (k : Fin 3) (z : 𝕄) : Causal.Flat.minkQ (t.rfold k z) = Causal.Flat.minkQ z := by
  unfold SideTriangle.rfold
  split_ifs
  · rfl
  · exact minkQ_minkRefl _ _

theorem rfold_smul (k : Fin 3) {c : ℝ} (hc : 0 < c) (z : 𝕄) : t.rfold k (c • z) = c • t.rfold k z := by
  unfold SideTriangle.rfold
  have e : 0 ≤ minkB (t.n k) (c • z) ↔ 0 ≤ minkB (t.n k) z := by
    rw [minkB_smul_right, mul_nonneg_iff_of_pos_left hc]
  by_cases h : 0 ≤ minkB (t.n k) z
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (mt e.1 h), if_neg h, map_smul]

/-- **A chart value in `dS²`, unfolded across the side `k`, is the fold** (on the hyperboloid). -/
theorem rfold_dsHat_devRay (k : Fin 3) (y : Dbl) (h : t.devRay k y ∈ HS.piece 2 .deSitter) :
    t.rfold k (dsHat (t.devRay k y)) = dsHat (t.fold y) := by
  have hq : 0 < Causal.Flat.minkQ (t.devRay k y : 𝕄) := h
  obtain ⟨a, ha, h1, -⟩ := t.devRay_key k y
  have h2 : Causal.Flat.minkQ (a • t.foldV y) = Causal.Flat.minkQ (t.devRay k y : 𝕄) := by rw [← h1, minkQ_rfold]
  rw [dsHat, rfold_smul t k (inv_pos.2 (Real.sqrt_pos.2 hq)), h1, ← h2]
  have hQ : 0 < Causal.Flat.minkQ (t.foldV y) := by
    rw [← h2, Causal.Flat.minkQ_smul] at hq
    exact pos_of_mul_pos_right hq (sq_nonneg a)
  rw [SideTriangle.fold, DSTriangle.dsHat_ray (t.foldV_ne_zero y), smul_smul, Causal.Flat.minkQ_smul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  congr 1
  field_simp

/-- One causal step on the upper side of `n_k`. -/
theorem rfold_sub_of_nonneg {k : Fin 3} {z₁ z₂ : 𝕄} (h₁ : 0 ≤ minkB (t.n k) z₁)
    (h₂ : 0 ≤ minkB (t.n k) z₂) (h : IsFutureCausal (z₂ - z₁)) :
    IsFutureCausal (t.rfold k z₂ - t.rfold k z₁) ∧
      ((t.rfold k z₂ - t.rfold k z₁).1 = 0 → z₁ = z₂) := by
  rw [rfold_of_nonneg t h₁, rfold_of_nonneg t h₂]
  exact ⟨h, fun h0 => (sub_eq_zero.1 (eq_zero_of_fst_eq_zero h0 h.2)).symm⟩

/-- One causal step on the lower side of `n_k`. -/
theorem rfold_sub_of_nonpos {k : Fin 3} {z₁ z₂ : 𝕄} (h₁ : minkB (t.n k) z₁ ≤ 0)
    (h₂ : minkB (t.n k) z₂ ≤ 0) (h : IsFutureCausal (z₂ - z₁)) :
    IsFutureCausal (t.rfold k z₂ - t.rfold k z₁) ∧
      ((t.rfold k z₂ - t.rfold k z₁).1 = 0 → z₁ = z₂) := by
  rw [rfold_of_nonpos t h₁, rfold_of_nonpos t h₂, ← map_sub]
  have hσ : IsFutureCausal (t.σ k (z₂ - z₁)) := isFutureCausal_minkRefl (t.unit k) h
  refine ⟨hσ, fun h0 => ?_⟩
  have h' := eq_zero_of_fst_eq_zero h0 hσ.2
  rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at h'
  exact h'.symm

/-- Two causal steps compose. -/
theorem rfold_sub_trans {k : Fin 3} {z₁ z₂ z₃ : 𝕄}
    (h₁ : IsFutureCausal (t.rfold k z₂ - t.rfold k z₁) ∧ ((t.rfold k z₂ - t.rfold k z₁).1 = 0 → z₁ = z₂))
    (h₂ : IsFutureCausal (t.rfold k z₃ - t.rfold k z₂) ∧ ((t.rfold k z₃ - t.rfold k z₂).1 = 0 → z₂ = z₃)) :
    IsFutureCausal (t.rfold k z₃ - t.rfold k z₁) ∧ ((t.rfold k z₃ - t.rfold k z₁).1 = 0 → z₁ = z₃) := by
  have he : t.rfold k z₃ - t.rfold k z₁ = (t.rfold k z₃ - t.rfold k z₂) + (t.rfold k z₂ - t.rfold k z₁) := by abel
  rw [he]
  refine ⟨isFutureCausal_add h₂.1 h₁.1, fun h0 => ?_⟩
  have a₁ := h₁.1.1
  have a₂ := h₂.1.1
  rw [Prod.fst_add] at h0
  rw [h₁.2 (by linarith), h₂.2 (by linarith)]

/-- **Along a causal curve read in the side chart `k`, the unfolded hyperboloid point moves causally**: a crossing of the side `k` is cut at a zero of `g`. -/
theorem rfold_step {k : Fin 3} {c : ℝ → 𝕄} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hgc : ∀ u ∈ Icc a b, ∃ r > 0, minkB (t.n k) (c u) = r * g u)
    (hc : ∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ → IsFutureCausal (c u₂ - c u₁)) :
    IsFutureCausal (t.rfold k (c b) - t.rfold k (c a)) ∧ ((t.rfold k (c b) - t.rfold k (c a)).1 = 0 → c a = c b) := by
  have hpos : ∀ u ∈ Icc a b, 0 ≤ g u → 0 ≤ minkB (t.n k) (c u) := fun u hu h => by
    obtain ⟨r, hr, e⟩ := hgc u hu
    rw [e]; exact mul_nonneg hr.le h
  have hneg : ∀ u ∈ Icc a b, g u ≤ 0 → minkB (t.n k) (c u) ≤ 0 := fun u hu h => by
    obtain ⟨r, hr, e⟩ := hgc u hu
    rw [e]; nlinarith
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  by_cases hga : 0 ≤ g a <;> by_cases hgb : 0 ≤ g b
  · exact rfold_sub_of_nonneg t (hpos a ha hga) (hpos b hb hgb) (hc a ha b hb hab)
  · obtain ⟨s', hs', hz⟩ := intermediate_value_Icc' hab hg ⟨(not_le.1 hgb).le, hga⟩
    exact rfold_sub_trans t
      (rfold_sub_of_nonneg t (hpos a ha hga) (hpos s' hs' hz.ge) (hc a ha s' hs' hs'.1))
      (rfold_sub_of_nonpos t (hneg s' hs' hz.le) (hneg b hb (not_le.1 hgb).le) (hc s' hs' b hb hs'.2))
  · obtain ⟨s', hs', hz⟩ := intermediate_value_Icc hab hg ⟨(not_le.1 hga).le, hgb⟩
    exact rfold_sub_trans t
      (rfold_sub_of_nonpos t (hneg a ha (not_le.1 hga).le) (hneg s' hs' hz.le) (hc a ha s' hs' hs'.1))
      (rfold_sub_of_nonneg t (hpos s' hs' hz.ge) (hpos b hb hgb) (hc s' hs' b hb hs'.2))
  · exact rfold_sub_of_nonpos t (hneg a ha (not_le.1 hga).le) (hneg b hb (not_le.1 hgb).le) (hc a ha b hb hab)

/-- **The time of the fold increases along the future causal curves** of the double, strictly between distinct points. -/
theorem fold_time_local {γ : ℝ → Dbl} (hγ : t.double.IsFutureCausalCurve γ)
    (s : ℝ) : ∃ ε > 0, ∀ a ∈ Ioo (s - ε) (s + ε), ∀ b ∈ Ioo (s - ε) (s + ε), a ≤ b →
      (dsHat (t.fold (γ a))).1 ≤ (dsHat (t.fold (γ b))).1 ∧
        ((dsHat (t.fold (γ a))).1 = (dsHat (t.fold (γ b))).1 → γ a = γ b) := by
  obtain ⟨hγc, hγ⟩ := hγ
  obtain ⟨e, he, ε, hε, H⟩ := hγ s
  obtain ⟨k, rfl⟩ := he
  refine ⟨ε, hε, fun a ha b hb hab => ?_⟩
  have hsub : Icc a b ⊆ Ioo (s - ε) (s + ε) := fun u hu =>
    ⟨by linarith [ha.1, hu.1], by linarith [hb.2, hu.2]⟩
  have hU : ∀ u ∈ Icc a b, γ u ∈ U k := fun u hu => by
    rw [← t.devK_source]; exact (H u (hsub hu)).1
  have hds : ∀ u ∈ Icc a b, t.devK k (γ u) ∈ HS.piece 2 .deSitter := fun u hu =>
    ((H u (hsub hu)).2 u (hsub hu) le_rfl).1
  set c : ℝ → 𝕄 := fun u => dsHat (t.devK k (γ u)) with hcdef
  have hcf : ∀ u ∈ Icc a b, dsHat (t.fold (γ u)) = t.rfold k (c u) := fun u hu => by
    have h := hds u hu
    rw [hcdef]; dsimp only
    rw [t.devK_apply (hU u hu)] at h ⊢
    rw [rfold_dsHat_devRay t k _ h]
  have hcont : ContinuousOn (fun u => minkB (t.n k) (t.devK k (γ u) : 𝕄)) (Icc a b) :=
    (HypTriangle.continuous_minkB_fixLeft (t.n k)).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ((t.devK k).continuousOn.comp
        hγc.continuousOn fun u hu => (H u (hsub hu)).1))
  have hscal : ∀ u ∈ Icc a b, ∃ r > 0, minkB (t.n k) (c u) = r * minkB (t.n k) (t.devK k (γ u) : 𝕄) :=
    fun u hu => by
      have hQ : 0 < Causal.Flat.minkQ (t.devK k (γ u) : 𝕄) := hds u hu
      refine ⟨(Real.sqrt (Causal.Flat.minkQ (t.devK k (γ u) : 𝕄)))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hQ), ?_⟩
      rw [hcdef]; dsimp only
      rw [dsHat, minkB_smul_right]
  have hcaus : ∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ → IsFutureCausal (c u₂ - c u₁) :=
    fun u₁ h₁ u₂ h₂ h12 => ((H u₁ (hsub h₁)).2 u₂ (hsub h₂) h12).2.2
  obtain ⟨hF, hE⟩ := rfold_step t hab hcont hscal hcaus
  have ha' : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb' : b ∈ Icc a b := right_mem_Icc.2 hab
  rw [hcf a ha', hcf b hb']
  refine ⟨by have := hF.1; rw [Prod.fst_sub] at this; linarith, fun he => ?_⟩
  have h0 := hE (by rw [Prod.fst_sub, he, sub_self])
  have hd : t.devK k (γ a) = t.devK k (γ b) := (dsHat_eq_iff (hds a ha') (hds b hb')).1 h0
  exact (t.devK k).injOn (H a (hsub ha')).1 (H b (hsub hb')).1 hd

/-- **The double of any triangle of `HS²` with its three sides on time-like planes has no closed causal curve**: the time of the fold is non-decreasing along the causal curves, and constant only on constant ones. -/
theorem no_ccc_double : ¬ t.double.HasCCC := by
  rintro ⟨γ, hγ, hper, s₁, s₂, hne⟩
  set h : Dbl → ℝ := fun y => (dsHat (t.fold y)).1 with hdef
  have hloc := fold_time_local t hγ
  have hmon : Monotone (h ∘ γ) := monotone_of_local fun s => by
    obtain ⟨ε, hε, H⟩ := hloc s
    exact ⟨ε, hε, fun a ha b hb hab => (H a ha b hb hab).1⟩
  have hp : Function.Periodic (h ∘ γ) 1 := fun s => by
    show h (γ (s + 1)) = h (γ s); rw [hper s]
  have hconst : ∀ s, h (γ s) = h (γ 0) := fun s => by
    have h1 : h (γ (s - ⌊s⌋)) = h (γ s) := by simpa using hp.sub_int_mul_eq ⌊s⌋ (x := s)
    have h0 : h (γ 0) ≤ h (γ (s - ⌊s⌋)) := hmon (by linarith [Int.floor_le s])
    have h2 : h (γ (s - ⌊s⌋)) ≤ h (γ 1) := hmon (by linarith [Int.lt_floor_add_one s])
    have h3 : h (γ 1) = h (γ 0) := by simpa using hp 0
    linarith
  have hlc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun s => ?_
    obtain ⟨ε, hε, H⟩ := hloc s
    have hs : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
    have e : h (γ a) = h (γ s) := by rw [hconst a, hconst s]
    rcases le_total a s with has | has
    · exact (H a ha s hs has).2 e
    · exact ((H s hs a ha has).2 e.symm).symm
  exact hne (hlc.apply_eq_of_preconnectedSpace s₁ s₂)

end Causality

/-! ## 2. The triangle: one vertex in `dS²`, two in `ℍ²₋` -/

/-- **A triangle of `HS²` with one vertex `v₀ ∈ dS²` and two vertices `v₁, v₂ ∈ ℍ²₋`**, linearly independent. -/
structure HoleTriangle extends SideTriangle where
  v₀_unit : Causal.Flat.minkQ (v 0) = 1
  v₁_unit : Causal.Flat.minkQ (v 1) = -1
  v₂_unit : Causal.Flat.minkQ (v 2) = -1
  past₁ : (v 1).1 < 0
  past₂ : (v 2).1 < 0

namespace HoleTriangle

variable (T : HoleTriangle)

theorem ft₁ : IsFutureTimelike (-T.v 1) :=
  ⟨by rw [Prod.fst_neg]; linarith [T.past₁], by rw [Causal.Flat.minkQ_neg, T.v₁_unit]; norm_num⟩

theorem ft₂ : IsFutureTimelike (-T.v 2) :=
  ⟨by rw [Prod.fst_neg]; linarith [T.past₂], by rw [Causal.Flat.minkQ_neg, T.v₂_unit]; norm_num⟩

/-- `b₁ v₁ + b₂ v₂`, `b₁, b₂ ≥ 0` not both `0`, is past time-like. -/
theorem ft_comb {b₁ b₂ : ℝ} (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (h : 0 < b₁ + b₂) : IsFutureTimelike (-(b₁ • T.v 1 + b₂ • T.v 2)) := by
  have hB : minkB (-T.v 1) (-T.v 2) < 0 := minkB_neg_of_future ⟨T.ft₁.1.le, T.ft₁.2.le⟩
    (fun h => by have := T.ft₁.1; rw [h] at this; exact lt_irrefl _ this) T.ft₂
  rw [minkB_neg_neg] at hB
  have p1 := T.past₁
  have p2 := T.past₂
  constructor
  · simp only [Prod.fst_neg, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases h1.lt_or_eq with h1' | h1'
    · nlinarith
    · have : 0 < b₂ := by linarith
      nlinarith
  · rw [Causal.Flat.minkQ_neg, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, T.v₁_unit, T.v₂_unit, minkB_smul_left, minkB_smul_right]
    have := mul_nonneg (mul_nonneg h1 h2) (neg_nonneg.2 hB.le)
    have h3 : 0 < b₁ ^ 2 + b₂ ^ 2 := by
      rcases h1.lt_or_eq with h1' | h1'
      · positivity
      · have : 0 < b₂ := by linarith
        positivity
    nlinarith

theorem foldV_eq (y : Dbl) : T.foldV y = bary y 0 • T.v 0 + (bary y 1 • T.v 1 + bary y 2 • T.v 2) := by
  rw [SideTriangle.foldV, Fin.sum_univ_three, add_assoc]

theorem bary_sum (y : Dbl) : bary y 0 + bary y 1 + bary y 2 = 1 := by rw [← Fin.sum_univ_three]; exact sum_bary y

/-- The side `[v₁, v₂]` is in `ℍ²₋`. -/
theorem bary_zero_pos {y : Dbl} (h : 0 ≤ Causal.Flat.minkQ (T.foldV y)) : 0 < bary y 0 := by
  refine lt_of_le_of_ne (bary_nonneg y 0) fun h0 => ?_
  have h1 := T.ft_comb (bary_nonneg y 1) (bary_nonneg y 2) (by linarith [bary_sum y])
  have e := T.foldV_eq y
  rw [← h0, zero_smul, zero_add] at e
  have := h1.2
  rw [← e, Causal.Flat.minkQ_neg] at this
  linarith

/-- **The triangle has no point in the closure of `ℍ²₊`.** -/
theorem foldV_past {y : Dbl} (h : Causal.Flat.minkQ (T.foldV y) ≤ 0) : (T.foldV y).1 < 0 := by
  by_contra hf
  push Not at hf
  have hc : IsFutureCausal (T.foldV y) := ⟨hf, h⟩
  have e := T.foldV_eq y
  rcases (bary_nonneg y 0).lt_or_eq with h0 | h0
  swap
  · have h1 := T.ft_comb (bary_nonneg y 1) (bary_nonneg y 2) (by linarith [bary_sum y])
    rw [← h0, zero_smul, zero_add] at e
    rw [← e] at h1
    have := h1.1
    rw [Prod.fst_neg] at this; linarith
  have e2 : bary y 0 • T.v 0 = T.foldV y + -(bary y 1 • T.v 1 + bary y 2 • T.v 2) := by rw [e]; abel
  have h2 : IsFutureCausal (bary y 0 • T.v 0) := by
    rw [e2]
    refine isFutureCausal_add hc ?_
    rcases (add_nonneg (bary_nonneg y 1) (bary_nonneg y 2)).lt_or_eq with h3 | h3
    · have := T.ft_comb (bary_nonneg y 1) (bary_nonneg y 2) h3
      exact ⟨this.1.le, this.2.le⟩
    · have a1 : bary y 1 = 0 := by linarith [bary_nonneg y 1, bary_nonneg y 2]
      have a2 : bary y 2 = 0 := by linarith [bary_nonneg y 1, bary_nonneg y 2]
      rw [a1, a2, zero_smul, zero_smul, add_zero, neg_zero]
      exact ⟨le_rfl, by simp⟩
  have := h2.2
  rw [Causal.Flat.minkQ_smul, T.v₀_unit] at this
  nlinarith

end HoleTriangle

/-! ## 3. The two sides through `v₀`: their rapidity, and the normal position -/

namespace HoleTriangle

variable (T : HoleTriangle)

/-- **The two time-like planes through `v₀` do not meet in `ℍ²`**: `⟨n₁, n₂⟩ < −1`. -/
theorem gram_lt : minkB (T.n 1) (T.n 2) < -1 := by
  set c := minkB (T.n 1) (T.n 2) with hc
  have u : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
  have o1 : minkB (T.n 1) (T.v 0) = 0 := T.orth 0 1 (by decide)
  have o2 : minkB (T.n 2) (T.v 0) = 0 := T.orth 0 2 (by decide)
  have o12 : minkB (T.n 1) (T.v 2) = 0 := T.orth 2 1 (by decide)
  have o21 : minkB (T.n 2) (T.v 1) = 0 := T.orth 1 2 (by decide)
  have i1 := T.inside 1
  have i2 := T.inside 2
  have hv0 : minkB (T.v 0) (T.v 0) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₀_unit
  set p := T.n 1 - c • T.n 2 with hp
  have p1 : minkB p (T.v 1) = minkB (T.n 1) (T.v 1) := by
    rw [hp, minkB_sub_left, minkB_smul_left, o21]; ring
  have p2 : minkB p (T.v 2) = -c * minkB (T.n 2) (T.v 2) := by
    rw [hp, minkB_sub_left, minkB_smul_left, o12]; ring
  have p0 : minkB p (T.v 0) = 0 := by rw [hp, minkB_sub_left, minkB_smul_left, o1, o2]; ring
  have pn : minkB p (T.n 2) = 0 := by rw [hp, minkB_sub_left, minkB_smul_left, u, ← hc]; ring
  have pne : p ≠ 0 := fun h => by rw [h, minkB_zero_left] at p1; linarith
  have pQ : minkB p p = 1 - c ^ 2 := by
    have : minkB p p = minkB p (T.n 1) - c * minkB p (T.n 2) := by
      conv_lhs => rw [hp]
      rw [← hp, minkB_sub_right, minkB_smul_right]
    rw [this, pn, hp, minkB_sub_left, minkB_smul_left, u, minkB_comm (T.n 2) (T.n 1), ← hc]; ring
  have hle : 1 ≤ c ^ 2 := by
    have h := vol3_sq_eq_neg_gram (T.v 0) p (T.n 2)
    rw [hv0, u, pn, pQ, minkB_comm (T.v 0) p, p0, minkB_comm (T.v 0) (T.n 2), o2] at h
    nlinarith [sq_nonneg (vol3 (T.v 0) p (T.n 2))]
  by_contra hcon
  push Not at hcon
  have hcs : p.1 ≠ 0 := fun h => pne (eq_zero_of_fst_eq_zero h (by rw [Causal.Flat.minkQ_eq_minkB, pQ]; linarith))
  have hq : Causal.Flat.minkQ p ≤ 0 := by rw [Causal.Flat.minkQ_eq_minkB, pQ]; linarith
  rcases hcon.lt_or_eq with h1 | h1
  · -- `c ≥ 1`: a causal vector separates `v₁` from `v₂`
    have hc1 : 0 < c := by nlinarith
    have s1 : 0 < minkB p (T.v 1) := by rw [p1]; exact i1
    have s2 : minkB p (T.v 2) < 0 := by rw [p2]; nlinarith
    rcases lt_or_gt_of_ne hcs with h | h
    · have := minkB_neg_of_future (z := -p) ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg]; exact hq⟩ (neg_ne_zero.2 pne) T.ft₁
      rw [minkB_neg_neg] at this; linarith
    · have := minkB_neg_of_future (z := p) ⟨h.le, hq⟩ pne T.ft₂
      rw [minkB_neg_right] at this; linarith
  · -- `c = −1`: `p` is orthogonal to the three sides' vectors
    have pn1 : minkB p (T.n 1) = 0 := by
      rw [hp, minkB_sub_left, minkB_smul_left, u, minkB_comm (T.n 2) (T.n 1), ← hc, ← h1]; ring
    have e := T.eq_sum p
    have m1 : T.μ 1 p = 0 := T.μ_eq_zero_iff.2 (by rw [minkB_comm]; exact pn1)
    have m2 : T.μ 2 p = 0 := T.μ_eq_zero_iff.2 (by rw [minkB_comm]; exact pn)
    rw [Fin.sum_univ_three, m1, m2, zero_smul, zero_smul, add_zero, add_zero] at e
    have m0 : T.μ 0 p = 0 := by
      have := p0
      rw [e, minkB_smul_left, hv0, mul_one] at this; exact this
    exact pne (by rw [e, m0, zero_smul])

/-- **The rapidity `ℓ` between the two sides through `v₀`**, the distance in `ℍ²` of the two geodesics they cut: `cosh ℓ = −⟨n₁, n₂⟩`. -/
def rap : ℝ := arcosh (-minkB (T.n 1) (T.n 2))

theorem rap_pos : 0 < T.rap := arcosh_pos (by linarith [T.gram_lt])

theorem cosh_rap : cosh T.rap = -minkB (T.n 1) (T.n 2) := cosh_arcosh (by linarith [T.gram_lt])

/-- The triangle moved by an element of `SO₀(1,2)`. -/
def map (g : Causal.Flat.lorentz 2) : HoleTriangle where
  toSideTriangle := T.toSideTriangle.map g
  v₀_unit := by
    show Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 0)) = _
    rw [g.2.1]; exact T.v₀_unit
  v₁_unit := by
    show Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 1)) = _
    rw [g.2.1]; exact T.v₁_unit
  v₂_unit := by
    show Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 2)) = _
    rw [g.2.1]; exact T.v₂_unit
  past₁ := by
    have := (lorentz.isFutureTimelike_apply g.2 T.ft₁).1
    rw [map_neg, Prod.fst_neg] at this
    show ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 1)).1 < 0
    linarith
  past₂ := by
    have := (lorentz.isFutureTimelike_apply g.2 T.ft₂).1
    rw [map_neg, Prod.fst_neg] at this
    show ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 2)).1 < 0
    linarith

end HoleTriangle

/-- **Normal position**: `v₀ = (0, 1, 0)`, one of the two sides through it in the plane `y = 0`, the other in the plane at rapidity `ℓ`. -/
structure IsNormal (t : SideTriangle) (j j' : Fin 3) (ℓ : ℝ) : Prop where
  hj : j ≠ 0
  hj' : j' ≠ 0
  hjj' : j ≠ j'
  pos : 0 < ℓ
  v₀ : t.v 0 = mink3 0 1 0
  nj' : t.n j' = mink3 0 0 1
  nj : t.n j = mink3 (sinh ℓ) 0 (-cosh ℓ)

/-- **Every triangle can be put in normal position** by an element of `SO₀(1,2)`. -/
theorem HoleTriangle.exists_isNormal (T : HoleTriangle) :
    ∃ (g : Causal.Flat.lorentz 2) (j j' : Fin 3), IsNormal (T.map g).toSideTriangle j j' T.rap := by
  have u : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
  have hv0 : minkB (T.v 0) (T.v 0) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₀_unit
  have hs := sinh_pos_iff.2 T.rap_pos
  have hcs := cosh_sq_sub_sinh_sq T.rap
  have main : ∀ j j' : Fin 3, j ≠ 0 → j' ≠ 0 → j ≠ j' → minkB (T.n j) (T.n j') = -cosh T.rap → IsFutureTimelike (-T.v j') →
      0 < vol3 (T.n j) (T.v 0) (T.n j') →
      ∃ (g : Causal.Flat.lorentz 2) (j j' : Fin 3), IsNormal (T.map g).toSideTriangle j j' T.rap := by
    intro j j' hj hj' hjj' hg hft hvol
    set ℓ := T.rap
    set a : 𝕄 := (sinh ℓ)⁻¹ • T.n j + ((sinh ℓ)⁻¹ * cosh ℓ) • T.n j' with ha
    have F : IsOrthoFrame2 a (T.v 0) (T.n j') := by
      refine ⟨?_, hv0, u j', ?_, ?_, ?_⟩
      · simp only [ha, minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, u, minkB_comm (T.n j') (T.n j), hg]
        field_simp
        linear_combination -hcs
      · rw [ha, minkB_add_left, minkB_smul_left, minkB_smul_left, T.orth 0 j hj, T.orth 0 j' hj']; ring
      · rw [ha, minkB_add_left, minkB_smul_left, minkB_smul_left, u, hg]; ring
      · rw [minkB_comm]; exact T.orth 0 j' hj'
    have haf : 0 < a.1 := by
      have hq : Causal.Flat.minkQ a < 0 := by rw [Causal.Flat.minkQ_eq_minkB, F.aa]; norm_num
      refine (Causal.Flat.isFutureTimelike_of_minkB_neg hq (u := -T.v j') ⟨hft.1.le, hft.2.le⟩ ?_).1
      rw [minkB_neg_right, ha, minkB_add_left, minkB_smul_left, minkB_smul_left, T.orth j' j hjj']
      have := T.inside j'
      have h2 : 0 < (sinh ℓ)⁻¹ * cosh ℓ := mul_pos (inv_pos.2 hs) (cosh_pos _)
      nlinarith [mul_pos h2 this]
    have hv1 : vol3 a (T.v 0) (T.n j') = 1 := by
      refine F.vol3_eq_one ?_
      have : vol3 a (T.v 0) (T.n j') = (sinh ℓ)⁻¹ * vol3 (T.n j) (T.v 0) (T.n j') := by
        rw [ha, vol3_eq, vol3_eq]; simp; ring
      rw [this]; exact mul_pos (inv_pos.2 hs) hvol
    let G : Causal.Flat.lorentz 2 := ⟨F.toLin, F.toLin_mem_lorentz haf hv1⟩
    have hinv : ∀ w z : 𝕄, F.toLin w = z → ((G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) z = w := fun w z h => by
      show F.toLin.symm z = w
      rw [← h, LinearEquiv.symm_apply_apply]
    refine ⟨G⁻¹, j, j', hj, hj', hjj', T.rap_pos, ?_, ?_, ?_⟩
    · refine hinv _ _ ?_
      rw [F.toLin_mink3]; simp
    · refine hinv _ _ ?_
      rw [F.toLin_mink3]; simp
    · refine hinv _ _ ?_
      rw [F.toLin_mink3, ha, zero_smul, add_zero, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', ← mul_assoc, mul_inv_cancel₀ hs.ne']
      module
  have hc := T.cosh_rap
  have h12 : minkB (T.n 1) (T.n 2) = -cosh T.rap := by rw [hc]; ring
  have hsq : 0 < vol3 (T.n 1) (T.v 0) (T.n 2) ^ 2 := by
    rw [vol3_sq_eq_neg_gram, u, u, hv0, T.orth 0 1 (by decide), h12, minkB_comm (T.v 0) (T.n 2), T.orth 0 2 (by decide)]
    nlinarith [mul_pos hs hs]
  rcases lt_trichotomy (vol3 (T.n 1) (T.v 0) (T.n 2)) 0 with h | h | h
  · refine main 2 1 (by decide) (by decide) (by decide) (by rw [minkB_comm]; exact h12) T.ft₁ ?_
    have : vol3 (T.n 2) (T.v 0) (T.n 1) = -vol3 (T.n 1) (T.v 0) (T.n 2) := by rw [vol3_eq, vol3_eq]; ring
    linarith
  · rw [h] at hsq; norm_num at hsq
  · exact main 1 2 (by decide) (by decide) (by decide) h12 T.ft₂ h

/-! ## 4. The vertex `v₀` is a future BTZ-like point -/

section Germ

/-- A small de Sitter triangle with the same vertex `v₀` and the same two sides through it. -/
theorem exists_dsTriangle {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ s : DSTriangle, s.v 0 = mink3 0 1 0 ∧ s.n 1 = mink3 (sinh ℓ) 0 (-cosh ℓ) ∧
    s.n 2 = mink3 0 0 1 ∧ (s.v 1).1 < 0 ∧ (s.v 2).1 < 0 := by
  have hs := sinh_pos_iff.2 hℓ
  have hc := cosh_pos ℓ
  have hcs := cosh_sq_sub_sinh_sq ℓ
  set S : ℝ := (4 * cosh ℓ)⁻¹ with hS
  have hS0 : 0 < S := by positivity
  have hSc : S * cosh ℓ = 1 / 4 := by rw [hS]; field_simp
  set C : ℝ := √(1 + S ^ 2) with hC
  have hC2 : C ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hC0 : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC1 : 1 ≤ C := by nlinarith
  set y : ℝ := -(3 * C - 5 / 4) / (S * sinh ℓ) with hy
  have hyS : y * (S * sinh ℓ) = -(3 * C - 5 / 4) := by rw [hy]; field_simp
  have hyQ : 16 < y ^ 2 := by
    have h1 : (y * (S * sinh ℓ)) ^ 2 = (3 * C - 5 / 4) ^ 2 := by rw [hyS]; ring
    have h2 : (S * sinh ℓ) ^ 2 ≤ 1 / 16 := by
      have : (S * sinh ℓ) ^ 2 = (S * cosh ℓ) ^ 2 - S ^ 2 := by linear_combination -S ^ 2 * hcs
      rw [this, hSc]; nlinarith
    by_contra hle
    push Not at hle
    have h3 : (y * (S * sinh ℓ)) ^ 2 ≤ 16 * (1 / 16) := by
      rw [mul_pow]; exact mul_le_mul hle h2 (sq_nonneg _) (by norm_num)
    rw [h1] at h3
    nlinarith
  set q : ℝ := -25 + 9 + y ^ 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  set c : ℝ := (√q)⁻¹ with hcq
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hq0)
  have hcq2 : c ^ 2 * q = 1 := by rw [hcq, inv_pow, Real.sq_sqrt hq0.le, inv_mul_cancel₀ hq0.ne']
  refine ⟨
    { n := ![mink3 (-5 * c) (3 * c) (y * c), mink3 (sinh ℓ) 0 (-cosh ℓ), mink3 0 0 1]
      v := ![mink3 0 1 0, mink3 (-(3 / 4)) (5 / 4) 0, mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)]
      unit := fun k => ?_
      v_unit := fun k => ?_
      v_x_pos := fun k => ?_
      v_orth₁ := fun k => ?_
      v_orth₂ := fun k => ?_
      v_inside := fun k => ?_
      timelike := fun i j hij => ?_ }, rfl, rfl, rfl, ?_, ?_⟩
  · fin_cases k
    · show Causal.Flat.minkQ (mink3 (-5 * c) (3 * c) (y * c)) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      rw [← hcq2, hq]; ring
    · show Causal.Flat.minkQ (mink3 (sinh ℓ) 0 (-cosh ℓ)) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith
    · show Causal.Flat.minkQ (mink3 0 0 1) = 1
      rw [minkQ_coords]; simp
  · fin_cases k
    · show Causal.Flat.minkQ (mink3 0 1 0) = 1
      rw [minkQ_coords]; simp
    · show Causal.Flat.minkQ (mink3 (-(3 / 4)) (5 / 4) 0) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; norm_num
    · show Causal.Flat.minkQ (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      linear_combination hC2 - S ^ 2 * hcs
  · fin_cases k
    · show 0 < (mink3 0 1 0).2 0
      simp
    · show 0 < (mink3 (-(3 / 4)) (5 / 4) 0).2 0
      rw [mink3_snd_zero]; norm_num
    · show 0 < (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)).2 0
      rw [mink3_snd_zero]; exact hC0
  · fin_cases k
    · show minkB (mink3 (sinh ℓ) 0 (-cosh ℓ)) (mink3 0 1 0) = 0
      rw [minkB_coords]; simp
    · show minkB (mink3 0 0 1) (mink3 (-(3 / 4)) (5 / 4) 0) = 0
      rw [minkB_coords]; simp
    · show minkB (mink3 (-5 * c) (3 * c) (y * c)) (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) = 0
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      linear_combination c * hyS - 5 * c * hSc
  · fin_cases k
    · show minkB (mink3 0 0 1) (mink3 0 1 0) = 0
      rw [minkB_coords]; simp
    · show minkB (mink3 (-5 * c) (3 * c) (y * c)) (mink3 (-(3 / 4)) (5 / 4) 0) = 0
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
    · show minkB (mink3 (sinh ℓ) 0 (-cosh ℓ)) (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) = 0
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
  · fin_cases k
    · show 0 < minkB (mink3 (-5 * c) (3 * c) (y * c)) (mink3 0 1 0)
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith
    · show 0 < minkB (mink3 (sinh ℓ) 0 (-cosh ℓ)) (mink3 (-(3 / 4)) (5 / 4) 0)
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith
    · show 0 < minkB (mink3 0 0 1) (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ))
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; nlinarith [mul_pos hS0 hs]
  · have hSC : C ≠ 1 ∧ 1 < C := by
      have : 1 < C := by nlinarith [mul_pos hS0 hS0]
      exact ⟨this.ne', this⟩
    have h01 : 1 < minkB (mink3 0 1 0) (mink3 (-(3 / 4)) (5 / 4) 0) := by
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; norm_num
    have h02 : 1 < minkB (mink3 0 1 0) (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) := by
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith [hSC.2]
    have h12 : 1 < minkB (mink3 (-(3 / 4)) (5 / 4) 0) (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) := by
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; nlinarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · show 1 < minkB (mink3 (-(3 / 4)) (5 / 4) 0) (mink3 0 1 0)
      rw [minkB_comm]; exact h01
    · exact absurd rfl hij
    · exact h12
    · show 1 < minkB (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) (mink3 0 1 0)
      rw [minkB_comm]; exact h02
    · show 1 < minkB (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)) (mink3 (-(3 / 4)) (5 / 4) 0)
      rw [minkB_comm]; exact h12
    · exact absurd rfl hij
  · show (mink3 (-(3 / 4)) (5 / 4) 0).1 < 0
    rw [mink3_fst]; norm_num
  · show (mink3 (-(S * cosh ℓ)) C (S * sinh ℓ)).1 < 0
    rw [mink3_fst, hSc]; norm_num

/-- `v₀` is a black hole of the small de Sitter double. -/
theorem btzFuture_ds (s : DSTriangle) (h0 : s.v 0 = mink3 0 1 0) (h1 : (s.v 1).1 < 0) (h2 : (s.v 2).1 < 0) :
    ExtLeafProduct.IsBTZOfSign s.dsDoubleStructure true (s.vertex 0) := by
  have hf : ∀ j, (s.vtxTan 0 j).1 = (s.v j).1 := fun j => by
    rw [DSTriangle.vtxTan, h0]; simp
  obtain ⟨L, _, C, hC, h, -, -, -⟩ := s.exists_isApexLink_sameCone 0 (K := dsPastDirs (s.vRay 0)) (Or.inl rfl)
    (s.vtx_dirOf_mem_past (DSCircles.fin_ne_add_one 0) (by rw [hf]; exact h1))
    (s.vtx_dirOf_mem_past (DSCircles.fin_ne_add_two 0) (by rw [hf]; exact h2))
  exact ⟨L, inferInstance, C, hC, h rfl⟩

variable {t : SideTriangle} {j j' : Fin 3} {ℓ : ℝ}

theorem forall_iff (hj : j ≠ 0) (hj' : j' ≠ 0) (hjj' : j ≠ j') {P : Fin 3 → Prop} : (∀ l, P l) ↔ P 0 ∧ P j ∧ P j' :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ l => by
    rcases fin3_cases 0 j j' l hj.symm hj'.symm hjj' with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c⟩

theorem side_or (hj : j ≠ 0) (hj' : j' ≠ 0) (hjj' : j ≠ j') (l : Fin 3) : l = 0 ∨ l = j ∨ l = j' :=
  fin3_cases 0 j j' l hj.symm hj'.symm hjj'

/-- **The two doubles are isomorphic near `v₀`**, if the two triangles have the same `v₀` and the same sides through it. -/
theorem exists_germ (hj : j ≠ 0) (hj' : j' ≠ 0) (hjj' : j ≠ j') (s : DSTriangle) (h0 : t.v 0 = s.v 0) (h1 : t.n j = s.n 1) (h2 : t.n j' = s.n 2) :
    ∃ φ : OpenPartialHomeomorph s.DSDouble Dbl, s.vertex 0 ∈ φ.source ∧ φ (s.vertex 0) = vertex 0 ∧ s.dsDoubleStructure.IsIso t.double φ := by
  set c := minkB (s.n 0) (s.v 0) / (2 * (s.v 0).2 0) with hc
  set d := minkB (t.n 0) (s.v 0) / (2 * (s.v 0).2 0) with hd
  have hx0 := s.v_x_pos 0
  have hc0 : 0 < c := div_pos (s.v_inside 0) (by linarith)
  have hd0 : 0 < d := div_pos (by rw [← h0]; exact t.inside 0) (by linarith)
  -- the compact set and its open part
  let W : Set s.DSDouble := {z | c < minkB (s.n 0) (s.foldV z) ∧ d < minkB (t.n 0) (s.foldV z)}
  let Kc : Set s.DSDouble := {z | c ≤ minkB (s.n 0) (s.foldV z) ∧ d ≤ minkB (t.n 0) (s.foldV z)}
  have hcont : ∀ w : 𝕄, Continuous fun z : s.DSDouble => minkB w (s.foldV z) := fun w =>
    (HypTriangle.continuous_minkB_fixLeft w).comp s.continuous_foldV
  have hWo : IsOpen W := (isOpen_lt continuous_const (hcont _)).inter (isOpen_lt continuous_const (hcont _))
  have hKc : IsCompact Kc := ((isClosed_le continuous_const (hcont _)).inter (isClosed_le continuous_const (hcont _))).isCompact
  have hWK : W ⊆ Kc := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hT : ∀ z ∈ Kc, s.foldV z ∈ t.T := fun z hz => by
    refine (forall_iff hj hj' hjj').2 ⟨?_, ?_, ?_⟩ <;> rw [t.μ_nonneg_iff]
    · linarith [hz.2]
    · rw [h1]; exact s.foldV_mem_T z 1
    · rw [h2]; exact s.foldV_mem_T z 2
  let f : s.DSDouble → Dbl := fun z => mkD (t.nrm (s.foldV z)) (s.height z)
  have hbary : ∀ z ∈ Kc, ∀ l, bary (f z) l = t.μ l (s.foldV z) / t.tot (s.foldV z) := fun z hz l => by
    rw [bary_mkD (t.nrm_mem (hT z hz) (s.foldV_ne_zero z)), t.bc_nrm (hT z hz) (s.foldV_ne_zero z)]
  have htot : ∀ z ∈ Kc, 0 < t.tot (s.foldV z) := fun z hz => t.tot_pos (hT z hz) (s.foldV_ne_zero z)
  have hfold : ∀ z ∈ Kc, t.foldV (f z) = (t.tot (s.foldV z))⁻¹ • s.foldV z := fun z hz => t.ext_μ fun l => by
    rw [t.μ_foldV, hbary z hz, t.μ_smul, div_eq_inv_mul]
  have hsheet : ∀ z ∈ Kc, (0 ≤ height (f z) ↔ 0 ≤ s.height z) := fun z hz => by
    constructor
    · intro h
      by_contra hn
      rw [not_le] at hn
      refine not_lt.2 h (height_mkD_neg (fun l => ?_) hn)
      rw [t.bc_nrm_pos_iff (hT z hz) (s.foldV_ne_zero z)]
      revert l
      refine (forall_iff hj hj' hjj').2 ⟨?_, ?_, ?_⟩ <;> rw [t.μ_pos_iff]
      · linarith [hz.2]
      · rw [h1]; exact s.minkB_foldV_pos hn.ne 1
      · rw [h2]; exact s.minkB_foldV_pos hn.ne 2
    · exact fun h => height_mkD_nonneg (t.nrm_mem (hT z hz) (s.foldV_ne_zero z)) h
  have hfc : ContinuousOn f Kc := by
    refine continuousOn_mkD (t.continuousOn_nrm s.continuous_foldV.continuousOn hT fun z _ => s.foldV_ne_zero z)
      s.continuous_height.continuousOn (fun z hz => t.nrm_mem (hT z hz) (s.foldV_ne_zero z)) fun z hz h => ?_
    obtain ⟨l, hl⟩ := (s.height_eq_zero_iff z).1 h
    fin_cases l
    · exact absurd hl (by show minkB (s.n 0) _ ≠ 0; linarith [hz.1])
    · refine ⟨j, ?_⟩
      rw [t.bc_nrm_eq_zero_iff (hT z hz) (s.foldV_ne_zero z), t.μ_eq_zero_iff, h1]; exact hl
    · refine ⟨j', ?_⟩
      rw [t.bc_nrm_eq_zero_iff (hT z hz) (s.foldV_ne_zero z), t.μ_eq_zero_iff, h2]; exact hl
  have hfoldeq : ∀ z ∈ Kc, ∀ z' ∈ Kc, f z = f z' → s.foldV z = s.foldV z' := fun z hz z' hz' h => by
    have e := congrArg t.foldV h
    rw [hfold z hz, hfold z' hz'] at e
    have a := inv_pos.2 (htot z hz)
    have b := inv_pos.2 (htot z' hz')
    have ex := congrArg (fun w : 𝕄 => w.2 0) e
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, s.foldV_x, mul_one] at ex
    rw [ex] at e
    exact smul_right_injective _ b.ne' e
  have hinj : InjOn f Kc := fun z hz z' hz' h => by
    have e := hfoldeq z hz z' hz' h
    have hdisc : s.disc z = s.disc z' := by rw [← s.eK_affOf_foldV, ← s.eK_affOf_foldV, e]
    refine s.ext_height_disc ?_ hdisc
    have h3 := hsheet z hz
    rw [h, hsheet z' hz'] at h3
    have a := s.height_sq_add z
    have b := s.height_sq_add z'
    rw [hdisc] at a
    have e2 : s.height z ^ 2 = s.height z' ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h4 | h4
    · exact h4
    · rcases le_or_gt 0 (s.height z') with h5 | h5
      · have := h3.1 h5; linarith
      · have : ¬ 0 ≤ s.height z := fun h6 => not_lt.2 (h3.2 h6) h5
        push Not at this; linarith
  -- the image
  let O : Set Dbl := {y | 0 < minkB (s.n 0) (t.foldV y) ∧ c * (t.foldV y).2 0 < minkB (s.n 0) (t.foldV y) ∧ d * (t.foldV y).2 0 < minkB (t.n 0) (t.foldV y)}
  have hx : Continuous fun y : Dbl => (t.foldV y).2 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd).comp t.continuous_foldV
  have hcont' : ∀ w : 𝕄, Continuous fun y : Dbl => minkB w (t.foldV y) := fun w =>
    (HypTriangle.continuous_minkB_fixLeft w).comp t.continuous_foldV
  have hOo : IsOpen O := (isOpen_lt continuous_const (hcont' _)).inter
    ((isOpen_lt (continuous_const.mul hx) (hcont' _)).inter (isOpen_lt (continuous_const.mul hx) (hcont' _)))
  have hmemO : ∀ z ∈ Kc, f z ∈ O ↔ z ∈ W := fun z hz => by
    have a := inv_pos.2 (htot z hz)
    show 0 < minkB (s.n 0) (t.foldV (f z)) ∧ c * (t.foldV (f z)).2 0 < _ ∧ d * (t.foldV (f z)).2 0 < _ ↔ _
    rw [hfold z hz, minkB_smul_right, minkB_smul_right]
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, s.foldV_x, mul_one]
    rw [mul_comm c, mul_comm d, mul_lt_mul_iff_right₀ a, mul_lt_mul_iff_right₀ a]
    exact ⟨fun h => h.2, fun h => ⟨mul_pos a (hc0.trans h.1), h⟩⟩
  have himg : f '' W = O := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmemO z (hWK hz)).2 hz
    · rintro hy
      have hT' : t.foldV y ∈ s.T := fun l => by
        fin_cases l
        · exact hy.1.le
        · show 0 ≤ minkB (s.n 1) _
          rw [← h1]; exact t.μ_nonneg_iff.1 (t.foldV_mem y j)
        · show 0 ≤ minkB (s.n 2) _
          rw [← h2]; exact t.μ_nonneg_iff.1 (t.foldV_mem y j')
      have hx' := s.x_pos_of_mem_T hT' (t.foldV_ne_zero y)
      have hK := s.affOf_mem_K hT' (t.foldV_ne_zero y)
      set k := DSTriangle.affOf (t.foldV y) with hk
      have hn := s.norm_eK_le hK
      have hsq : 0 ≤ 1 - ‖s.eK k‖ ^ 2 := by nlinarith [norm_nonneg (s.eK k)]
      set h : ℝ := if 0 ≤ height y then √(1 - ‖s.eK k‖ ^ 2) else -√(1 - ‖s.eK k‖ ^ 2) with hh
      have hh2 : h ^ 2 = 1 - ‖s.eK k‖ ^ 2 := by
        rw [hh]; split_ifs <;> simp [Real.sq_sqrt hsq]
      have hnorm : ‖(WithLp.toLp 2 (h, s.eK k) : Euc3)‖ = 1 := by
        have := norm_toLp_sq h (s.eK k)
        rw [hh2, sub_add_cancel] at this
        nlinarith [norm_nonneg (WithLp.toLp 2 (h, s.eK k) : Euc3)]
      let z : s.DSDouble := s.ofSph2 ⟨WithLp.toLp 2 (h, s.eK k), mem_sphere_zero_iff_norm.2 hnorm⟩
      have hzd : s.disc z = s.eK k := rfl
      have hzh : s.height z = h := rfl
      have hzf : s.foldV z = ((t.foldV y).2 0)⁻¹ • t.foldV y := by
        rw [DSTriangle.foldV, hzd, Homeomorph.symm_apply_apply, hk, DSTriangle.kx_affOf hx'.ne']
      have a := inv_pos.2 hx'
      have hzW : z ∈ W := by
        show c < minkB _ (s.foldV z) ∧ d < minkB _ (s.foldV z)
        rw [hzf, minkB_smul_right, minkB_smul_right, ← div_eq_inv_mul, ← div_eq_inv_mul, lt_div_iff₀ hx', lt_div_iff₀ hx']
        exact ⟨hy.2.1, hy.2.2⟩
      refine ⟨z, hzW, ?_⟩
      have hnrm : t.nrm (s.foldV z) = pt y := by rw [hzf, t.nrm_smul a.ne', t.nrm_foldV]
      show mkD (t.nrm (s.foldV z)) (s.height z) = y
      rw [hnrm, hzh]
      refine mkD_eq (fun hp => ?_) fun hp => ?_
      · rw [hh, if_pos hp.le]; exact Real.sqrt_nonneg _
      · rw [hh, if_neg (not_le.2 hp)]
        refine neg_neg_of_pos (Real.sqrt_pos.2 ?_)
        have : ‖s.eK k‖ < 1 := (s.norm_eK_lt_iff k).2 fun l => by
          rw [hk, DSTriangle.kx_affOf hx'.ne', minkB_smul_right]
          refine mul_pos a ?_
          fin_cases l
          · exact hy.1
          · show 0 < minkB (s.n 1) _
            rw [← h1]; exact t.minkB_n_foldV_pos hp.ne j
          · show 0 < minkB (s.n 2) _
            rw [← h2]; exact t.minkB_n_foldV_pos hp.ne j'
        nlinarith [norm_nonneg (s.eK k)]
  have hop : IsOpenMap (W.restrict f) := isOpenMap_restrict_of_isCompact hKc hWo hWK hfc (hinj.mono hWK)
    (by rw [himg]; exact hOo) fun z hz hzW hz' => hzW ((hmemO z hz).1 (himg ▸ hz'))
  haveI : Nonempty s.DSDouble := ⟨s.vertex 0⟩
  let φ : OpenPartialHomeomorph s.DSDouble Dbl :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinj.mono hWK).toPartialEquiv f W) (hfc.mono hWK) hop hWo
  have hφ : ∀ z, φ z = f z := fun z => rfl
  have hsrc : φ.source = W := rfl
  have hv0 : ∀ z ∈ Kc, (f z = vertex 0 ↔ z = s.vertex 0) := fun z hz => by
    rw [eq_vertex_iff, s.eq_vertex_iff]
    have a := htot z hz
    have key : ∀ l, bary (f z) l = 0 ↔ minkB (t.n l) (s.foldV z) = 0 := fun l => by
      rw [hbary z hz, div_eq_zero_iff, or_iff_left a.ne', t.μ_eq_zero_iff]
    constructor
    · intro h
      exact ⟨by show minkB (s.n 1) _ = 0; rw [← h1]; exact (key j).1 (h j hj), by show minkB (s.n 2) _ = 0; rw [← h2]; exact (key j').1 (h j' hj')⟩
    · rintro ⟨a1, a2⟩ l hl
      rcases side_or hj hj' hjj' l with rfl | rfl | rfl
      · exact absurd rfl hl
      · exact (key _).2 (by rw [h1]; exact a1)
      · exact (key _).2 (by rw [h2]; exact a2)
  have hvW : s.vertex 0 ∈ W := by
    show c < minkB _ (s.foldV _) ∧ d < minkB _ (s.foldV _)
    rw [s.foldV_vertex, minkB_smul_right, minkB_smul_right, hc, hd]
    have e1 := s.v_inside 0
    have e2 : 0 < minkB (t.n 0) (s.v 0) := by rw [← h0]; exact t.inside 0
    constructor
    · rw [div_lt_iff₀ (by linarith)]; field_simp; linarith
    · rw [div_lt_iff₀ (by linarith)]; field_simp; linarith
  refine ⟨φ, hvW, (hv0 _ (hWK hvW)).2 rfl, SingularHSStructure.isIso_of_exists_chart (fun z hz => ?_) fun z hz hzs => ?_⟩
  · have hz' : z ∈ Kc := hWK hz
    have hb0 : bary (f z) 0 ≠ 0 := by
      rw [hbary z hz']; exact (div_pos (t.μ_pos_iff.2 (hd0.trans hz.2)) (htot z hz')).ne'
    show f z ∈ range vertex ↔ z ∈ range s.vertex
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = 0
      · subst h; exact ⟨0, ((hv0 z hz').1 hi.symm).symm⟩
      · exact absurd ((eq_vertex_iff _ i).1 hi.symm 0 (Ne.symm h)) hb0
    · rintro ⟨i, hi⟩
      by_cases h : i = 0
      · subst h; exact ⟨0, ((hv0 z hz').2 hi.symm).symm⟩
      · have : minkB (s.n 0) (s.foldV z) = 0 := by rw [← hi, s.minkB_foldV_vertex, s.n_v i 0 (Ne.symm h), mul_zero]
        linarith [hz.1]
  · have hz' : z ∈ Kc := hWK hz
    have a := htot z hz'
    have p0 : 0 < minkB (s.n 0) (s.foldV z) := hc0.trans hz.1
    have q0 : 0 < minkB (t.n 0) (s.foldV z) := hd0.trans hz.2
    -- one chart near the side `l`, `l = j` or `j'`
    have main : ∀ (l : Fin 3) (m : Fin 3), t.n l = s.n m → f z ∈ U l → z ∈ s.U m →
        ∃ e ∈ s.dsDoubleStructure.atlas, z ∈ e.source ∧ ∃ e' ∈ t.double.atlas, φ z ∈ e'.source ∧
          ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 z, e' (φ y) = g • e y := by
      intro l m hlm hl hm
      refine ⟨s.devK m, ⟨m, rfl⟩, by rw [s.devK_source]; exact hm, t.devK l, ⟨l, rfl⟩, by rw [t.devK_source]; exact hl, 1, ?_⟩
      have hcz : ContinuousAt f z := hfc.continuousAt (mem_of_superset (hWo.mem_nhds hz) hWK)
      filter_upwards [hWo.mem_nhds hz, (s.isOpen_U m).mem_nhds hm, hcz.preimage_mem_nhds ((isOpen_U l).mem_nhds hl)] with y hy hy1 hy2
      have hyK := hWK hy
      rw [one_smul, hφ, t.devK_apply hy2, s.devK_apply hy1, SideTriangle.devRay, DSTriangle.devRay, SideTriangle.devV, hfold y hyK]
      have b := inv_pos.2 (htot y hyK)
      have hσ : t.σ l (s.foldV y) = s.σ m (s.foldV y) := by rw [t.σ_apply, s.σ_apply, hlm]
      by_cases hh : 0 ≤ s.height y
      · rw [if_pos ((hsheet y hyK).2 hh), if_pos hh, SideTriangle.ray_smul b]
      · rw [if_neg (mt (hsheet y hyK).1 hh), if_neg hh, map_smul, SideTriangle.ray_smul b, hσ]
    have hbp : ∀ l, 0 < bary (f z) l ↔ 0 < minkB (t.n l) (s.foldV z) := fun l => by
      rw [hbary z hz', div_pos_iff_of_pos_right a, t.μ_pos_iff]
    rcases (s.foldV_mem_T z 1).lt_or_eq with hp | hp
    · refine main j' 2 h2 (fun l hl => ?_) ⟨p0, hp⟩
      rw [hbp]
      rcases side_or hj hj' hjj' l with rfl | rfl | rfl
      · exact q0
      · rw [h1]; exact hp
      · exact absurd rfl hl
    · rcases (s.foldV_mem_T z 2).lt_or_eq with hp' | hp'
      · refine main j 1 h1 (fun l hl => ?_) ⟨hp', p0⟩
        rw [hbp]
        rcases side_or hj hj' hjj' l with rfl | rfl | rfl
        · exact q0
        · exact absurd rfl hl
        · rw [h2]; exact hp'
      · exact absurd ⟨0, ((s.eq_vertex_iff z 0).2 ⟨hp.symm, hp'.symm⟩).symm⟩ hzs

/-- **In normal position `v₀` is a future BTZ-like point** of the double. -/
theorem IsNormal.btzFuture (h : IsNormal t j j' ℓ) : ExtLeafProduct.IsBTZOfSign t.double true (vertex 0) := by
  obtain ⟨s, s0, s1, s2, s3, s4⟩ := exists_dsTriangle h.pos
  obtain ⟨φ, h1, h2, h3⟩ := exists_germ h.hj h.hj' h.hjj' s (h.v₀.trans s0.symm) (h.nj.trans s1.symm) (h.nj'.trans s2.symm)
  obtain ⟨L, _, C, hC, ht⟩ := btzFuture_ds s s0 s3 s4
  exact ⟨L, inferInstance, C, h2 ▸ (ConeRecut.isApexLink_iff_of_isIso h3 h1 C).2 hC, ht⟩

end Germ

/-- **The vertex `v₀ ∈ dS²` of every such triangle is a future BTZ-like point of its double.** -/
theorem HoleTriangle.btzFuture (T : HoleTriangle) : ExtLeafProduct.IsBTZOfSign T.double true (vertex 0) := by
  obtain ⟨g, j, j', h⟩ := T.exists_isNormal
  obtain ⟨L, _, C, hC, ht⟩ := h.btzFuture
  exact ⟨L, inferInstance, C, SingularHSStructure.IsApexLink.of_isIso_refl (T.toSideTriangle.isIso_map g) hC, ht⟩

/-! ## 5. The past hyperbolic region of the double is an open disc -/

/-- The point of the double over the vector `c v₀ + b₁ v₁ + b₂ v₂`, on the sheet of `y`. -/
def reb (c : ℝ) (y : Dbl) : Dbl :=
  mkD (ofBary ![c / (c + bary y 1 + bary y 2), bary y 1 / (c + bary y 1 + bary y 2), bary y 2 / (c + bary y 1 + bary y 2)]) (height y)

section Reb

variable {y : Dbl} {c : ℝ}

theorem reb_bc (hτ : 0 < c + bary y 1 + bary y 2) (i : Fin 3) :
    bc i (ofBary ![c / (c + bary y 1 + bary y 2), bary y 1 / (c + bary y 1 + bary y 2), bary y 2 / (c + bary y 1 + bary y 2)]) =
      ![c / (c + bary y 1 + bary y 2), bary y 1 / (c + bary y 1 + bary y 2), bary y 2 / (c + bary y 1 + bary y 2)] i := by
  refine bc_ofBary ?_ i
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← add_div, ← add_div, div_self hτ.ne']

theorem reb_mem (hc : 0 ≤ c) (hτ : 0 < c + bary y 1 + bary y 2) :
    ofBary ![c / (c + bary y 1 + bary y 2), bary y 1 / (c + bary y 1 + bary y 2), bary y 2 / (c + bary y 1 + bary y 2)] ∈ K := fun i => by
  rw [reb_bc hτ]
  fin_cases i
  · exact div_nonneg hc hτ.le
  · exact div_nonneg (bary_nonneg y 1) hτ.le
  · exact div_nonneg (bary_nonneg y 2) hτ.le

theorem bary_reb (hc : 0 ≤ c) (hτ : 0 < c + bary y 1 + bary y 2) :
    bary (reb c y) 0 = c / (c + bary y 1 + bary y 2) ∧ bary (reb c y) 1 = bary y 1 / (c + bary y 1 + bary y 2) ∧
      bary (reb c y) 2 = bary y 2 / (c + bary y 1 + bary y 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [reb, bary_mkD (reb_mem hc hτ), reb_bc hτ] <;> rfl

theorem height_reb_nonneg (hc : 0 ≤ c) (hτ : 0 < c + bary y 1 + bary y 2) (h : 0 ≤ height y) : 0 ≤ height (reb c y) :=
  height_mkD_nonneg (reb_mem hc hτ) h

theorem height_reb_neg (hc : 0 < c) (hτ : 0 < c + bary y 1 + bary y 2) (h : height y < 0) : height (reb c y) < 0 := by
  refine height_mkD_neg (fun i => ?_) h
  rw [reb_bc hτ]
  fin_cases i
  · exact div_pos hc hτ
  · exact div_pos (bary_pos h.ne 1) hτ
  · exact div_pos (bary_pos h.ne 2) hτ

/-- `reb` undoes `reb`: `c` moved to `c'` and `c'` moved back in proportion. -/
theorem reb_reb {c d : ℝ} (hc : 0 ≤ c) (hτ : 0 < c + bary y 1 + bary y 2)
    (hd : d = bary y 0 / (c + bary y 1 + bary y 2)) (h : height y < 0 → 0 < c) : reb d (reb c y) = y := by
  obtain ⟨e0, e1, e2⟩ := bary_reb hc hτ
  have hs : bary y 0 + bary y 1 + bary y 2 = 1 := by rw [← Fin.sum_univ_three]; exact sum_bary y
  have hpt : ofBary ![d / (d + bary (reb c y) 1 + bary (reb c y) 2), bary (reb c y) 1 / (d + bary (reb c y) 1 + bary (reb c y) 2),
      bary (reb c y) 2 / (d + bary (reb c y) 1 + bary (reb c y) 2)] = pt y := by
    have e3 : d + bary (reb c y) 1 + bary (reb c y) 2 = (c + bary y 1 + bary y 2)⁻¹ := by
      rw [e1, e2, hd, ← add_div, ← add_div, hs, one_div]
    have key : ∀ x : ℝ, x / (c + bary y 1 + bary y 2) / (c + bary y 1 + bary y 2)⁻¹ = x := fun x => by field_simp
    rw [e3, e1, e2, hd, key, key, key]
    exact Complex.ext rfl rfl
  rw [reb, hpt]
  exact mkD_eq (fun h' => height_reb_nonneg hc hτ h'.le) fun h' => height_reb_neg (h h') hτ h'

theorem continuousOn_reb {f : Dbl → ℝ} {S : Set Dbl} (hf : ContinuousOn f S) (hS : ∀ y ∈ S, 0 ≤ f y) (hS' : ∀ y ∈ S, bary y 0 = 0 → f y = 0)
    (hτ : ∀ y ∈ S, 0 < f y + bary y 1 + bary y 2) : ContinuousOn (fun y => reb (f y) y) S := by
  have hs : ContinuousOn (fun y => f y + bary y 1 + bary y 2) S := (hf.add (continuous_bary 1).continuousOn).add (continuous_bary 2).continuousOn
  refine continuousOn_mkD (continuous_ofBary.comp_continuousOn (continuousOn_pi.2 fun i => ?_)) continuous_height.continuousOn
    (fun y hy => reb_mem (hS y hy) (hτ y hy)) fun y hy h => ?_
  · fin_cases i
    · exact hf.div hs fun y hy => (hτ y hy).ne'
    · exact (continuous_bary 1).continuousOn.div hs fun y hy => (hτ y hy).ne'
    · exact (continuous_bary 2).continuousOn.div hs fun y hy => (hτ y hy).ne'
  · obtain ⟨i, hi⟩ := (height_eq_zero_iff y).1 h
    refine ⟨i, ?_⟩
    rw [reb_bc (hτ y hy)]
    fin_cases i
    · show f y / _ = 0
      rw [hS' y hy hi, zero_div]
    · show bary y 1 / _ = 0
      rw [show bary y 1 = 0 from hi, zero_div]
    · show bary y 2 / _ = 0
      rw [show bary y 2 = 0 from hi, zero_div]

end Reb

/-- The sphere less a point is a plane. -/
theorem compl_vertex_homeo : Nonempty (({vertex 0}ᶜ : Set Dbl) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  haveI : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨by
    have : Module.finrank ℝ Euc3 = Module.finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq
    rw [this, Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]⟩
  let v : Metric.sphere (0 : Euc3) 1 := homeoSph2 (vertex 0)
  let e := (stereographic' 2 v).toHomeomorphSourceTarget
  have h1 : (stereographic' 2 v).source = {v}ᶜ := stereographic'_source v
  have h2 : (stereographic' 2 v).target = univ := stereographic'_target v
  exact ⟨((Homeomorph.setCongr (show ({vertex 0}ᶜ : Set Dbl) = _ from h1.symm)).trans e).trans
    ((Homeomorph.setCongr h2).trans (Homeomorph.Set.univ _))⟩

namespace HoleTriangle

variable (T : HoleTriangle)

/-- The past time-like part of the double. -/
def H : Set Dbl := {y | Causal.Flat.minkQ (T.foldV y) < 0}

/-- `b₁ v₁ + b₂ v₂`. -/
def w (y : Dbl) : 𝕄 := bary y 1 • T.v 1 + bary y 2 • T.v 2

/-- The root `> 0` of `Q(r v₀ + b₁ v₁ + b₂ v₂) = 0`. -/
def rt (y : Dbl) : ℝ := √(minkB (T.v 0) (T.w y) ^ 2 - Causal.Flat.minkQ (T.w y)) - minkB (T.v 0) (T.w y)

theorem w_past {y : Dbl} (h : 0 < bary y 1 + bary y 2) : Causal.Flat.minkQ (T.w y) < 0 := by
  have := (T.ft_comb (bary_nonneg y 1) (bary_nonneg y 2) h).2
  rwa [Causal.Flat.minkQ_neg] at this

theorem rt_pos {y : Dbl} (h : 0 < bary y 1 + bary y 2) : 0 < T.rt y := by
  have h1 := T.w_past h
  rw [rt, sub_pos]
  refine (le_abs_self _).trans_lt ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem continuous_w : Continuous T.w := ((continuous_bary 1).smul continuous_const).add ((continuous_bary 2).smul continuous_const)

theorem continuous_rt : Continuous T.rt := by
  have h1 : Continuous fun y => minkB (T.v 0) (T.w y) := (HypTriangle.continuous_minkB_fixLeft _).comp T.continuous_w
  exact (Real.continuous_sqrt.comp ((h1.pow 2).sub (Causal.Flat.continuous_minkQ.comp T.continuous_w))).sub h1

theorem mem_H_iff {y : Dbl} (h : 0 < bary y 1 + bary y 2) : y ∈ T.H ↔ bary y 0 < T.rt y := by
  have h1 := T.w_past h
  set B := minkB (T.v 0) (T.w y) with hB
  have e : Causal.Flat.minkQ (T.foldV y) = (bary y 0 + B) ^ 2 - (B ^ 2 - Causal.Flat.minkQ (T.w y)) := by
    rw [T.foldV_eq, show bary y 1 • T.v 1 + bary y 2 • T.v 2 = T.w y from rfl, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, T.v₀_unit, minkB_smul_left, ← hB]
    ring
  have hr := T.rt_pos h
  have hD : 0 ≤ B ^ 2 - Causal.Flat.minkQ (T.w y) := by nlinarith [sq_nonneg B]
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (B ^ 2 - Causal.Flat.minkQ (T.w y))
  have hrt : T.rt y = √(B ^ 2 - Causal.Flat.minkQ (T.w y)) - B := rfl
  have h0 := bary_nonneg y 0
  show Causal.Flat.minkQ (T.foldV y) < 0 ↔ _
  rw [e, hrt]
  set r := √(B ^ 2 - Causal.Flat.minkQ (T.w y))
  rw [← hs]
  have hBr : -r < B := by
    have : B ^ 2 < r ^ 2 := by rw [hs]; linarith
    exact (abs_lt_of_sq_lt_sq' this hs0).1
  constructor
  · intro h2
    have := abs_lt_of_sq_lt_sq' (sub_neg.1 h2) hs0
    linarith [this.2]
  · intro h2
    have : (bary y 0 + B) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    linarith

theorem pos_of_mem_H {y : Dbl} (h : y ∈ T.H) : 0 < bary y 1 + bary y 2 := by
  refine (add_nonneg (bary_nonneg y 1) (bary_nonneg y 2)).lt_of_ne fun h0 => ?_
  have a1 : bary y 1 = 0 := by linarith [bary_nonneg y 1, bary_nonneg y 2]
  have a2 : bary y 2 = 0 := by linarith [bary_nonneg y 1, bary_nonneg y 2]
  have h' : Causal.Flat.minkQ (T.foldV y) < 0 := h
  rw [T.foldV_eq, a1, a2, zero_smul, zero_smul, add_zero, add_zero, Causal.Flat.minkQ_smul, T.v₀_unit] at h'
  nlinarith

theorem pos_of_ne {y : Dbl} (h : y ≠ vertex 0) : 0 < bary y 1 + bary y 2 := by
  refine (add_nonneg (bary_nonneg y 1) (bary_nonneg y 2)).lt_of_ne fun h0 => h ?_
  rw [eq_vertex_iff]
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · show bary y 1 = 0; linarith [bary_nonneg y 1, bary_nonneg y 2]
  · show bary y 2 = 0; linarith [bary_nonneg y 1, bary_nonneg y 2]

theorem rt_reb {y : Dbl} {c : ℝ} (hc : 0 ≤ c) (h : 0 < bary y 1 + bary y 2) : T.rt (reb c y) = T.rt y / (c + bary y 1 + bary y 2) := by
  have hτ : 0 < c + bary y 1 + bary y 2 := by linarith
  obtain ⟨-, e1, e2⟩ := bary_reb hc hτ
  have e : T.w (reb c y) = (c + bary y 1 + bary y 2)⁻¹ • T.w y := by
    rw [w, w, e1, e2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hi := inv_pos.2 hτ
  rw [rt, rt, e, minkB_smul_right, Causal.Flat.minkQ_smul, div_eq_inv_mul, mul_sub]
  congr 1
  rw [show ((c + bary y 1 + bary y 2)⁻¹ * minkB (T.v 0) (T.w y)) ^ 2 - (c + bary y 1 + bary y 2)⁻¹ ^ 2 * Causal.Flat.minkQ (T.w y) =
    (c + bary y 1 + bary y 2)⁻¹ ^ 2 * (minkB (T.v 0) (T.w y) ^ 2 - Causal.Flat.minkQ (T.w y)) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi.le]

theorem isOpen_H : IsOpen T.H := isOpen_lt (Causal.Flat.continuous_minkQ.comp T.continuous_foldV) continuous_const

/-- **`H` is an open disc**: it is homeomorphic to the double less `v₀`, by stretching the segments that start at `v₀`. -/
theorem isOpenDisk_H : IsOpenDisk T.H := by
  obtain ⟨e⟩ := compl_vertex_homeo
  refine ⟨T.isOpen_H, ⟨Homeomorph.trans ?_ e⟩⟩
  let F : Dbl → Dbl := fun y => reb (bary y 0 * T.rt y / (T.rt y - bary y 0)) y
  let G : Dbl → Dbl := fun y => reb (bary y 0 * T.rt y / (T.rt y + bary y 0)) y
  have hFc : ∀ y ∈ T.H, 0 ≤ bary y 0 * T.rt y / (T.rt y - bary y 0) := fun y hy => by
    have h := T.pos_of_mem_H hy
    have := (T.mem_H_iff h).1 hy
    exact div_nonneg (mul_nonneg (bary_nonneg y 0) (T.rt_pos h).le) (by linarith)
  have hGc : ∀ y ∈ ({vertex 0}ᶜ : Set Dbl), 0 ≤ bary y 0 * T.rt y / (T.rt y + bary y 0) := fun y hy => by
    have h := pos_of_ne hy
    have := T.rt_pos h
    exact div_nonneg (mul_nonneg (bary_nonneg y 0) this.le) (by linarith [bary_nonneg y 0])
  have hF : ∀ y ∈ T.H, F y ∈ ({vertex 0}ᶜ : Set Dbl) := fun y hy h => by
    have hp := T.pos_of_mem_H hy
    have hτ := lt_of_lt_of_le hp (show _ ≤ bary y 0 * T.rt y / (T.rt y - bary y 0) + bary y 1 + bary y 2 by linarith [hFc y hy])
    obtain ⟨-, e1, e2⟩ := bary_reb (hFc y hy) hτ
    have h1 := (eq_vertex_iff _ 0).1 h 1 (by decide)
    have h2 := (eq_vertex_iff _ 0).1 h 2 (by decide)
    have h3 : bary (F y) 1 + bary (F y) 2 = (bary y 1 + bary y 2) / (bary y 0 * T.rt y / (T.rt y - bary y 0) + bary y 1 + bary y 2) := by
      rw [e1, e2, add_div]
    rw [h1, h2, add_zero] at h3
    exact absurd h3 (div_pos hp hτ).ne
  have hG : ∀ y ∈ ({vertex 0}ᶜ : Set Dbl), G y ∈ T.H := fun y hy => by
    have hp := pos_of_ne hy
    have hτ := lt_of_lt_of_le hp (show _ ≤ bary y 0 * T.rt y / (T.rt y + bary y 0) + bary y 1 + bary y 2 by linarith [hGc y hy])
    obtain ⟨e0, e1, e2⟩ := bary_reb (hGc y hy) hτ
    have hp' : 0 < bary (G y) 1 + bary (G y) 2 := by rw [e1, e2, ← add_div]; exact div_pos hp hτ
    rw [T.mem_H_iff hp', T.rt_reb (hGc y hy) hp, e0]
    refine div_lt_div_of_pos_right ?_ hτ
    have hr := T.rt_pos hp
    have h0 := bary_nonneg y 0
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine { toFun := fun y => ⟨F y, hF y y.2⟩, invFun := fun y => ⟨G y, hG y y.2⟩, left_inv := fun y => Subtype.ext ?_, right_inv := fun y => Subtype.ext ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · obtain ⟨y, hy⟩ := y
    show G (F y) = y
    have hp := T.pos_of_mem_H hy
    have hlt := (T.mem_H_iff hp).1 hy
    have hr := T.rt_pos hp
    have hτ := lt_of_lt_of_le hp (show _ ≤ bary y 0 * T.rt y / (T.rt y - bary y 0) + bary y 1 + bary y 2 by linarith [hFc y hy])
    obtain ⟨e0, -, -⟩ := bary_reb (hFc y hy) hτ
    refine reb_reb (hFc y hy) hτ ?_ fun h => div_pos (mul_pos (bary_pos h.ne 0) hr) (by linarith)
    rw [T.rt_reb (hFc y hy) hp, e0]
    set τ := bary y 0 * T.rt y / (T.rt y - bary y 0) + bary y 1 + bary y 2
    have hd : T.rt y - bary y 0 ≠ 0 := by linarith
    have hne := hτ.ne'
    have h0 : 0 < T.rt y / τ + bary y 0 * T.rt y / (T.rt y - bary y 0) / τ := add_pos_of_pos_of_nonneg (div_pos hr hτ) (div_nonneg (hFc y hy) hτ.le)
    rw [div_eq_iff h0.ne']
    have h1 := hr.ne'
    field_simp
    ring
  · obtain ⟨y, hy⟩ := y
    show F (G y) = y
    have hp := pos_of_ne hy
    have hr := T.rt_pos hp
    have hb := bary_nonneg y 0
    have hτ := lt_of_lt_of_le hp (show _ ≤ bary y 0 * T.rt y / (T.rt y + bary y 0) + bary y 1 + bary y 2 by linarith [hGc y hy])
    obtain ⟨e0, -, -⟩ := bary_reb (hGc y hy) hτ
    refine reb_reb (hGc y hy) hτ ?_ fun h => div_pos (mul_pos (bary_pos h.ne 0) hr) (by linarith)
    rw [T.rt_reb (hGc y hy) hp, e0]
    set τ := bary y 0 * T.rt y / (T.rt y + bary y 0) + bary y 1 + bary y 2
    have hd : T.rt y + bary y 0 ≠ 0 := by linarith
    have hne := hτ.ne'
    have h0 : 0 < T.rt y / τ - bary y 0 * T.rt y / (T.rt y + bary y 0) / τ := by
      rw [← sub_div]
      refine div_pos ?_ hτ
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      nlinarith
    rw [div_eq_iff h0.ne']
    have h1 := hr.ne'
    field_simp
    ring
  · refine Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 (continuousOn_reb (S := T.H) ?_ hFc (fun y _ h => by rw [h, zero_mul, zero_div]) ?_)) _
    · exact (((continuous_bary 0).mul T.continuous_rt).continuousOn).div (T.continuous_rt.sub (continuous_bary 0)).continuousOn fun y hy =>
        (sub_pos.2 ((T.mem_H_iff (T.pos_of_mem_H hy)).1 hy)).ne'
    · intro y hy; linarith [hFc y hy, T.pos_of_mem_H hy]
  · refine Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 (continuousOn_reb (S := {vertex 0}ᶜ) ?_ hGc (fun y _ h => by rw [h, zero_mul, zero_div]) ?_)) _
    · exact (((continuous_bary 0).mul T.continuous_rt).continuousOn).div (T.continuous_rt.add (continuous_bary 0)).continuousOn fun y hy =>
        (by linarith [T.rt_pos (pos_of_ne hy), bary_nonneg y 0] : (0 : ℝ) < _).ne'
    · intro y hy; linarith [hGc y hy, pos_of_ne hy]

end HoleTriangle

section PartE

open GX.LeafExtended (sTwo)
open GX.HyphypNonPositive
open GX.CycleReturn (HasHolonomyAt)
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.ExtLeafProduct (IsBTZOfSign isBTZLikeAt_iff)
open GX.Thierry (HolePicture)

/-! ## 6. The double is a closed, causal, positive HS-sphere, in the situation (2) of the classification -/

namespace HoleTriangle

variable (T : HoleTriangle)

theorem hyp_unit {i : Fin 3} (hi : i ≠ 0) : Causal.Flat.minkQ (T.v i) = -1 := by
  fin_cases i
  · exact absurd rfl hi
  · exact T.v₁_unit
  · exact T.v₂_unit

theorem hyp_past {i : Fin 3} (hi : i ≠ 0) : (T.v i).1 < 0 := by
  fin_cases i
  · exact absurd rfl hi
  · exact T.past₁
  · exact T.past₂

theorem angle_mem {i : Fin 3} (hi : i ≠ 0) : T.angle i ∈ Ioo 0 π := T.toSideTriangle.angle_mem (T.hyp_unit hi)

/-- **`v₁` and `v₂` are elliptic points of `ℍ²₋(Σ)`**, two particles, of cone angle twice the angle of the triangle. -/
theorem isApexLink {i : Fin 3} (hi : i ≠ 0) (hF : Fact (0 < 2 * T.angle i)) : T.double.IsApexLink (vertex i) (ellLink false (2 * T.angle i)) :=
  T.toSideTriangle.isApexLink_vertex (b := false) (T.hyp_unit hi) (T.hyp_past hi)

theorem fact {i : Fin 3} (hi : i ≠ 0) : Fact (0 < 2 * T.angle i) := ⟨by linarith [(T.angle_mem hi).1]⟩

theorem vertex_mem_hyp {i : Fin 3} (hi : i ≠ 0) : vertex i ∈ T.double.singPiece (hypPiece false) := by
  haveI := T.fact hi
  exact ⟨_, inferInstance, _, T.isApexLink hi inferInstance, ellLink_pt_mem _ _⟩

theorem vertex_zero_mem : vertex 0 ∈ T.double.singPiece .deSitter := by
  obtain ⟨L, _, C, hC, ht⟩ := T.btzFuture
  exact ⟨L, inferInstance, C, hC, (GammaLinkCircle.btz_data (Or.inr ht)).1⟩

theorem isSingularHSSurface : IsSingularHSSurface Dbl T.double := by
  refine ⟨isTopologicalSurface_dbl, ?_, ?_⟩
  · have : T.double.sing.Finite := finite_range _
    haveI := this.to_subtype
    infer_instance
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi
      obtain ⟨L, _, C, ⟨Δ, φ, h1, h2, -⟩, -⟩ := T.btzFuture
      exact ⟨L, inferInstance, C, Δ, φ, h1, h2⟩
    · haveI := T.fact hi
      obtain ⟨Δ, φ, h1, h2, -⟩ := T.isApexLink hi inferInstance
      exact ⟨_, inferInstance, _, Δ, φ, h1, h2⟩

theorem isBTZLikeAt_zero : T.double.IsBTZLikeAt (vertex 0) := isBTZLikeAt_iff.2 ⟨_, T.btzFuture⟩

/-- **Positive**, in the two conventions. -/
theorem isPositiveGlue : T.double.IsPositiveGlue := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 0
  · subst hi
    obtain ⟨L, _, C, hC, ht⟩ := T.btzFuture
    exact ⟨L, inferInstance, C, hC, GammaLinkCircle.btz_isPositiveGlue (Or.inr ht)⟩
  · haveI := T.fact hi
    exact ⟨_, inferInstance, _, T.isApexLink hi inferInstance,
      (GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike (minkQ_ellLink _ _)).2
        (ellLink_isPositive _ _ (by linarith [(T.angle_mem hi).2]))⟩

theorem isPositive : T.double.IsPositive := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 0
  · subst hi
    obtain ⟨L, _, C, hC, ht⟩ := T.btzFuture
    exact ⟨L, inferInstance, C, hC, GammaLinkCircle.btz_isPositive (Or.inr ht)⟩
  · haveI := T.fact hi
    exact ⟨_, inferInstance, _, T.isApexLink hi inferInstance, ellLink_isPositive _ _ (by linarith [(T.angle_mem hi).2])⟩

theorem no_highDegree (x : Dbl) (hx : x ∈ T.double.sing) : ¬ T.double.HasHighDegreeAt x := by
  obtain ⟨i, rfl⟩ := hx
  rintro ⟨L, _, C, hC, hd⟩
  by_cases hi : i = 0
  · subst hi
    obtain ⟨L', _, C', hC', ht⟩ := T.btzFuture
    rw [hC'.linkType_eq hC, GammaLinkCircle.hasType_iff.1 ht] at hd
    exact hd
  · haveI := T.fact hi
    obtain ⟨c, hc⟩ := GammaLinkCircle.exists_linkType_eq_timelike (minkQ_ellLink false (2 * T.angle i))
    rw [(T.isApexLink hi inferInstance).linkType_eq hC, hc] at hd
    simp [LinkType.IsHighDegree] at hd

/-- **Causal.** -/
theorem isCausal : T.double.IsCausal := ⟨T.no_highDegree, no_ccc_double T.toSideTriangle⟩

theorem surface : IsClosedCausalHSSurface T.double := Thierry.surface_of_sphere T.isSingularHSSurface T.isCausal ⟨homeoSph2⟩

/-- There is no point of degree `2`, no tachyon. -/
theorem sTwo_eq : sTwo T.double = ∅ := Thierry.sTwo_eq_empty fun x hx hd => by
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i = 0
  · subst hi; exact T.isBTZLikeAt_zero
  · exact absurd hd (Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart false) (Or.inr (T.vertex_mem_hyp hi)))

theorem holonomy : ∀ x ∈ sTwo T.double, HasHolonomyAt T.double x := fun x hx => by
  rw [T.sTwo_eq] at hx; exact absurd hx (notMem_empty x)

/-! ### The parts of the double, read on the fold -/

theorem minkQ_devK {k : Fin 3} {y : Dbl} (hy : y ∈ U k) : ∃ c > 0, Causal.Flat.minkQ (T.devK k y : 𝕄) = c * Causal.Flat.minkQ (T.foldV y) := by
  have hc : 0 < ‖T.devV k y‖⁻¹ ^ 2 := pow_pos (inv_pos.2 (norm_pos_iff.2 (T.devV_ne_zero k y))) 2
  refine ⟨_, hc, ?_⟩
  rw [T.devK_apply hy, T.coe_devRay, Causal.Flat.minkQ_smul]
  congr 1
  unfold SideTriangle.devV
  split_ifs
  · rfl
  · exact minkQ_minkRefl _ _

/-- A causal value in a chart is past. -/
theorem devK_past {k : Fin 3} {y : Dbl} (hy : y ∈ U k) (h : Causal.Flat.minkQ (T.foldV y) ≤ 0) : IsFutureCausal (-(T.devK k y : 𝕄)) := by
  have h1 : IsFutureCausal (-T.foldV y) := ⟨by rw [Prod.fst_neg]; linarith [T.foldV_past h], by rw [Causal.Flat.minkQ_neg]; exact h⟩
  have h2 : IsFutureCausal (-T.devV k y) := by
    unfold SideTriangle.devV
    split_ifs
    · exact h1
    · rw [← map_neg]; exact isFutureCausal_minkRefl (T.unit k) h1
  have hc : 0 < ‖T.devV k y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (T.devV_ne_zero k y))
  rw [T.devK_apply hy, T.coe_devRay, ← smul_neg]
  exact ⟨by rw [Prod.smul_fst, smul_eq_mul]; exact mul_nonneg hc.le h2.1, by rw [Causal.Flat.minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2.2⟩

theorem foldV_vertex_hyp {i : Fin 3} (hi : i ≠ 0) : vertex i ∈ T.H := by
  show Causal.Flat.minkQ (T.foldV _) < 0
  rw [T.foldV_vertex, T.hyp_unit hi]; norm_num

theorem mem_regPiece {k : Fin 3} {y : Dbl} (hy : y ∈ U k) (P : HSPiece) : y ∈ T.double.regPiece P ↔ T.devK k y ∈ HS.piece 2 P := by
  have he : T.devK k ∈ T.double.atlas := ⟨k, rfl⟩
  have hs : y ∈ (T.devK k).source := by rw [T.devK_source]; exact hy
  exact ⟨fun h => (SingularHSStructure.mem_regPiece_iff.1 h).2 _ he hs, fun h => ⟨_, he, hs, h⟩⟩

/-- **`ℍ²₋(Σ)` is the past time-like part of the double**, `v₁` and `v₂` included. -/
theorem hypPart_false : T.double.hypPart false = T.H := by
  ext y
  by_cases hs : y ∈ range vertex
  · obtain ⟨i, rfl⟩ := hs
    by_cases hi : i = 0
    · subst hi
      refine iff_of_false (fun h => ?_) fun h => ?_
      · exact Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart false) h (Or.inr T.vertex_zero_mem)
      · have h' : Causal.Flat.minkQ (T.foldV (vertex 0)) < 0 := h
        rw [T.foldV_vertex, T.v₀_unit] at h'; norm_num at h'
    · exact iff_of_true (Or.inr (T.vertex_mem_hyp hi)) (T.foldV_vertex_hyp hi)
  · obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
    have h1 : y ∈ T.double.hypPart false ↔ y ∈ T.double.regPiece (hypPiece false) :=
      or_iff_left fun h => hs (T.double.singPiece_subset_sing _ h)
    rw [h1, T.mem_regPiece hk]
    obtain ⟨c, hc, e⟩ := T.minkQ_devK hk
    constructor
    · intro h
      have := minkQ_lt_zero_of_mem_hypPiece h
      rw [e] at this
      show Causal.Flat.minkQ (T.foldV y) < 0
      exact neg_of_mul_neg_right this hc.le
    · intro h
      have h' : Causal.Flat.minkQ (T.foldV y) < 0 := h
      have h2 := T.devK_past hk h'.le
      have h3 : Causal.Flat.minkQ (-(T.devK k y : 𝕄)) < 0 := by rw [Causal.Flat.minkQ_neg, e]; exact mul_neg_of_pos_of_neg hc h'
      exact ⟨h2.1.lt_of_ne fun h0 => by
        have := minkQ_nonneg_of_fst_eq_zero h0.symm
        linarith, h3⟩

/-- **There is no future hyperbolic region.** -/
theorem hypPart_true : T.double.hypPart true = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  rcases hy with h | h
  · have hs : y ∉ range vertex := (SingularHSStructure.mem_regPiece_iff.1 h).1
    obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
    have h' : IsFutureTimelike (T.devK k y : 𝕄) := (T.mem_regPiece hk _).1 h
    obtain ⟨c, hc, e⟩ := T.minkQ_devK hk
    have h2 := h'.2
    rw [e] at h2
    have := (T.devK_past hk (neg_of_mul_neg_right h2 hc.le).le).1
    rw [Prod.fst_neg] at this
    linarith [h'.1]
  · obtain ⟨i, rfl⟩ := T.double.singPiece_subset_sing _ h
    by_cases hi : i = 0
    · subst hi
      exact Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart true) (Or.inr h) (Or.inr T.vertex_zero_mem)
    · obtain ⟨L, _, C, hC, hp⟩ := h
      have h2 := (SingularHSStructure.mem_singPiece_hypPiece_iff.1 (T.vertex_mem_hyp hi)).2 L inferInstance C hC
      have a := (show IsFutureTimelike (C.pt : 𝕄) from hp).1
      have b := (show IsFutureTimelike (-(C.pt : 𝕄)) from h2).1
      rw [Prod.fst_neg] at b; linarith

theorem isPreconnected_H : IsPreconnected T.H := by
  obtain ⟨-, ⟨e⟩⟩ := T.isOpenDisk_H
  haveI : PreconnectedSpace T.H := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- **One past hyperbolic region, the open disc `T.H`, and no future one.** -/
theorem hypRegions_eq : T.double.hypRegions false = {T.H} ∧ T.double.hypRegions true = ∅ := by
  have h1 : vertex 1 ∈ T.H := T.foldV_vertex_hyp (by decide)
  constructor
  · ext V
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [T.hypPart_false] at hx ⊢
      exact T.isPreconnected_H.connectedComponentIn hx
    · rintro rfl
      exact ⟨vertex 1, by rw [T.hypPart_false]; exact h1, by rw [T.hypPart_false]; exact (T.isPreconnected_H.connectedComponentIn h1).symm⟩
  · refine eq_empty_of_forall_notMem fun V ⟨x, hx, _⟩ => ?_
    rw [T.hypPart_true] at hx; exact hx

theorem mem_dsRegions : connectedComponentIn T.double.dsPart (vertex 0) ∈ T.double.dsRegions := ⟨_, Or.inr T.vertex_zero_mem, rfl⟩

/-- **The double is in the situation (2) of `bbsthm:thierry`**, black holes. -/
theorem thierryHoles : T.double.ThierryHoles := by
  obtain ⟨-, i, hi, -⟩ := Thierry.thierry T.surface T.isPositiveGlue T.holonomy
  obtain ⟨h1, h2⟩ := T.hypRegions_eq
  fin_cases i
  · obtain ⟨_, _, Vp, -, -, h, -⟩ := (show T.double.ThierryRegular from hi)
    rw [h2] at h; exact absurd (mem_singleton Vp) (h ▸ notMem_empty _)
  · exact hi
  · obtain ⟨_, h, -⟩ := (show T.double.ThierryBigBang from hi)
    have := T.mem_dsRegions; rw [h] at this; exact absurd this (notMem_empty _)
  · obtain ⟨-, h, -⟩ := (show ThierryAssembly.ThierryWhiteBlackOne T.double from hi)
    rw [h1] at h; exact absurd (mem_singleton T.H) (h ▸ notMem_empty _)

theorem notMem_photonPart {i : Fin 3} : vertex i ∉ T.double.photonPart := fun h => by
  by_cases hi : i = 0
  · subst hi; exact h (Or.inr (Or.inr T.vertex_zero_mem))
  · exact h (Or.inl (Or.inr (Or.inr (T.vertex_mem_hyp hi))))

/-- **One de Sitter region, an open disc that contains `v₀`, its only BTZ-like point.** -/
theorem picture : ∃ C, T.double.dsRegions = {connectedComponentIn T.double.dsPart (vertex 0)} ∧
    HolePicture T.double false (connectedComponentIn T.double.dsPart (vertex 0)) T.H C ∧
      IsOpenDisk (connectedComponentIn T.double.dsPart (vertex 0)) ∧ frontier (connectedComponentIn T.double.dsPart (vertex 0)) = C := by
  obtain ⟨-, d2, -, -⟩ := Thierry.situations_described T.surface T.isPositiveGlue T.holonomy
  obtain ⟨b, K, h1, h2, -, h4⟩ := d2 T.thierryHoles
  obtain ⟨e1, e2⟩ := T.hypRegions_eq
  obtain rfl : b = false := by
    cases b
    · rfl
    · rw [e2] at h1; exact absurd (mem_singleton K) (h1 ▸ notMem_empty _)
  obtain rfl : T.H = K := by rw [e1] at h1; exact singleton_injective h1
  have key : ∀ V ∈ T.double.dsRegions, ∀ C, HolePicture T.double false V T.H C →
      IsOpenDisk V ∧ frontier V = C ∧ V = connectedComponentIn T.double.dsPart (vertex 0) := by
    intro V hV C hC
    rcases hC.hole with ⟨a1, a2, ⟨x, ⟨hx, hb⟩, -⟩, -⟩ | ⟨-, -, x, -, -, -, -, L, _, K, hK, ht⟩
    · refine ⟨a1, a2, ?_⟩
      have hxd := PhotonSides.dsRegions_subset hV hx
      obtain ⟨L, _, K, hK, -⟩ := id hb
      obtain ⟨i, rfl⟩ := hK.mem_sing
      by_cases hi : i = 0
      · subst hi
        obtain ⟨z, hz, rfl⟩ := hV
        exact connectedComponentIn_eq hx
      · exact absurd hxd (Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart false) (Or.inr (T.vertex_mem_hyp hi)))
    · have hp := ThierryAssembly.mem_photonPart_of_isExtremeBTZLikeAt ⟨L, inferInstance, K, hK, _, ht⟩
      obtain ⟨i, rfl⟩ := hK.mem_sing
      exact absurd hp T.notMem_photonPart
  obtain ⟨C, hC⟩ := h4 _ T.mem_dsRegions
  obtain ⟨a1, a2, -⟩ := key _ T.mem_dsRegions C hC
  refine ⟨C, ?_, hC, a1, a2⟩
  ext V
  constructor
  · intro hV
    obtain ⟨C', hC'⟩ := h4 V hV
    exact (key V hV C' hC').2.2
  · rintro rfl; exact T.mem_dsRegions

end HoleTriangle

end PartE

section PartF

open GX.HypExpDisc (bdPt continuous_bdPt bdPt_eq_iff)
open GX.ConeRecutCircle (lor bdPt_apply lor_mul lor_inv)
open GX.LiteralSphere (bG lor_bG bG_apply)

/-! ## 7. The circle of photons in normal position: an explicit developing pair, and its holonomy, a boost -/

/-- The photons of `∂ℍ²₋` between the two fixed points of the boost that fixes `(0, 1, 0)`, on the side of `(0, 1, 0)`. -/
def nv (r : ℝ) : 𝕄 := mink3 (-cosh r) 1 (sinh r)

theorem nv_ne (r : ℝ) : nv r ≠ 0 := fun h => by
  have := congrArg (fun w : 𝕄 => w.2 0) h
  simp [nv] at this

theorem continuous_nv : Continuous nv := by
  have : Continuous fun r : ℝ => ((-cosh r, !₂[(1 : ℝ), sinh r]) : 𝕄) := by fun_prop
  exact this

theorem minkQ_nv (r : ℝ) : Causal.Flat.minkQ (nv r) = 0 := by
  rw [nv, minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith [cosh_sq_sub_sinh_sq r]

/-- A lift to `ℝP̃¹` of `r ↦ [nv r]`; its values are in `]1/4, 3/4[`. -/
def dg (r : ℝ) : ℝ := (2 * arctan (exp r) + π / 2) / (2 * π)

theorem continuous_dg : Continuous dg := by unfold dg; fun_prop

theorem dg_mem (r : ℝ) : dg r ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have h1 := arctan_pos.2 (exp_pos r)
  have h2 := arctan_lt_pi_div_two (exp r)
  have hp := pi_pos
  constructor
  · rw [dg, lt_div_iff₀ (by positivity)]; linarith
  · rw [dg, div_lt_iff₀ (by positivity)]; linarith

theorem bdPt_dg (r : ℝ) : bdPt false (dg r) = DSTriangle.ray (nv r) := by
  have hc := cosh_pos r
  have hb : (bdPt false (dg r) : 𝕄) = (cosh r)⁻¹ • nv r := by
    show ((-(PosposLeaf.bdPt (dg r) : HS 2) : HS 2) : 𝕄) = _
    rw [coe_neg_hs, PosposLeaf.coe_bdPt]
    have hp : 2 * π * dg r = 2 * arctan (exp r) + π / 2 := by rw [dg]; field_simp
    have he := exp_pos r
    have h1 : cos (2 * π * dg r) = -(cosh r)⁻¹ := by
      rw [hp, cos_add_pi_div_two, sin_two_mul, sin_arctan, cos_arctan, cosh_eq, exp_neg]
      have : √(1 + exp r ^ 2) ^ 2 = 1 + exp r ^ 2 := Real.sq_sqrt (by positivity)
      have h0 : 0 < √(1 + exp r ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
      rw [this]; ring
    have h2 : sin (2 * π * dg r) = -(sinh r * (cosh r)⁻¹) := by
      rw [hp, sin_add_pi_div_two, cos_two_mul, cos_sq_arctan, cosh_eq, sinh_eq, exp_neg]
      field_simp
      ring
    rw [h1, h2, nv]
    apply mink3_ext
    · simp; field_simp
    · simp
    · simp; ring
  refine DSTriangle.hs_eq_of_eq_smul (c := (cosh r)⁻¹ * ‖nv r‖) (mul_pos (inv_pos.2 hc) (norm_pos_iff.2 (nv_ne r))) ?_
  rw [hb, DSTriangle.coe_ray (nv_ne r), smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (nv_ne r)), mul_one]

theorem boost_nv (ζ r : ℝ) : (HS.boost (d := 2) 1 ζ : 𝕄 ≃ₗ[ℝ] 𝕄) (nv r) = nv (r - ζ) := by
  rw [HS.boost_apply, nv, nv, cosh_sub, sinh_sub]
  apply mink3_ext
  · simp; ring
  · simp
  · simp; ring

theorem boost_ray (ζ r : ℝ) : HS.boost (d := 2) 1 ζ • DSTriangle.ray (nv r) = DSTriangle.ray (nv (r - ζ)) := by
  rw [hs_smul_def, DSTriangle.linRaySmul_ray _ (nv_ne r), boost_nv]

/-- **The lifted holonomy**: the lift of the boost of rapidity `ζ` with fixed points. -/
theorem bG_dg (ζ r : ℝ) : bG ζ (dg r) = dg (r - ζ) := by
  have h1 : bdPt false (bG ζ (dg r)) = bdPt false (dg (r - ζ)) := by
    rw [bdPt_apply, lor_bG, bdPt_dg, bdPt_dg, boost_ray]
  obtain ⟨n, hn⟩ := bdPt_eq_iff.1 h1
  have hq : bG ζ (1 / 4) = 1 / 4 := (PosposCausal.bL_spec ζ).2
  have hq' : bG ζ (1 / 4 + 1) = 1 / 4 + 1 := by
    show PosposCausal.bL ζ _ = _
    rw [(PosposCausal.bL_spec ζ).1.add_one, (PosposCausal.bL_spec ζ).2]
  have a := dg_mem r
  have b := dg_mem (r - ζ)
  have c1 := GTilde.strictMono (bG ζ) a.1
  have c2 := GTilde.strictMono (bG ζ) (show dg r < 1 / 4 + 1 by linarith [a.2])
  rw [hq] at c1
  rw [hq'] at c2
  have h0 : n = 0 := by
    have h2 : (n : ℝ) < 1 := by rw [← hn]; linarith [b.1]
    have h3 : (-1 : ℝ) < n := by rw [← hn]; linarith [b.2]
    have h2' : n < 1 := by exact_mod_cast h2
    have h3' : -1 < n := by exact_mod_cast h3
    omega
  rw [h0, Int.cast_zero] at hn
  linarith

theorem bG_fixed (ζ : ℝ) : ∃ y, bG ζ y = y := ⟨1 / 4, (PosposCausal.bL_spec ζ).2⟩

theorem isHyperbolic_bG {ζ : ℝ} (hζ : ζ ≠ 0) : GTilde.IsHyperbolic (bG ζ) := by
  show 4 < PSL2.trSq (GTilde.toPSL (bG ζ))
  rw [bG, GTilde.toPSL_ofLift]
  have e : PSL2.trSq (pslMk (PosposLeaf.boostSL1 ζ)) = (2 * cosh (ζ / 2)) ^ 2 := by
    rw [PSL2.trSq_mk, Matrix.trace_fin_two]
    simp [PosposLeaf.boostSL1]; ring
  refine lt_of_lt_of_eq ?_ e.symm
  have := one_lt_cosh.2 (show ζ / 2 ≠ 0 by simpa using hζ)
  nlinarith

section Normal

variable {T : HoleTriangle} {j j' : Fin 3} {ℓ : ℝ} (h : IsNormal T.toSideTriangle j j' ℓ)
include h

theorem IsNormal.fact : Fact (0 < 2 * ℓ) := ⟨by linarith [h.pos]⟩

theorem IsNormal.minkB_nj (r : ℝ) : minkB (T.n j) (nv r) = sinh (ℓ - r) := by
  rw [h.nj, nv, minkB_coords, sinh_sub]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring

theorem IsNormal.minkB_nj' (r : ℝ) : minkB (T.n j') (nv r) = sinh r := by
  rw [h.nj', nv, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring

/-- The reflections in the two sides, on the photons. -/
theorem IsNormal.σj' (r : ℝ) : T.σ j' (nv r) = nv (-r) := by
  rw [T.σ_apply, h.minkB_nj', h.nj', nv, nv, cosh_neg, sinh_neg]
  apply mink3_ext
  · simp
  · simp
  · simp; ring

theorem IsNormal.σj (r : ℝ) : T.σ j (nv r) = nv (2 * ℓ - r) := by
  have hcs := cosh_sq_sub_sinh_sq ℓ
  rw [T.σ_apply, h.minkB_nj, h.nj, nv, nv]
  have e1 : cosh (2 * ℓ - r) = cosh r + 2 * sinh (ℓ - r) * sinh ℓ := by
    rw [cosh_sub, cosh_two_mul, sinh_two_mul, sinh_sub]; linear_combination (cosh r) * hcs
  have e2 : sinh (2 * ℓ - r) = sinh r + 2 * sinh (ℓ - r) * cosh ℓ := by
    rw [sinh_sub, cosh_two_mul, sinh_two_mul, sinh_sub]; linear_combination (sinh r) * hcs
  rw [e1, e2]
  apply mink3_ext
  · simp; ring
  · simp
  · simp

/-- **The product of the two reflections is the boost of rapidity `2ℓ`** that fixes `v₀`. -/
theorem IsNormal.σ_σ : (T.chg j' j : 𝕄 ≃ₗ[ℝ] 𝕄) = (HS.boost (d := 2) 1 (-(2 * ℓ)) : 𝕄 ≃ₗ[ℝ] 𝕄) := by
  have hcs := cosh_sq_sub_sinh_sq ℓ
  refine LinearEquiv.ext fun v => ?_
  show T.σ j (T.σ j' v) = _
  rw [T.σ_apply j', T.σ_apply j, h.nj, h.nj', HS.boost_apply, cosh_neg, sinh_neg, cosh_two_mul, sinh_two_mul]
  simp only [minkB_coords]
  apply mink3_ext
  · simp; linear_combination -(v.1) * hcs
  · simp
  · simp; linear_combination (v.2 1) * hcs

/-- The photons `nv r`, `0 ≤ r ≤ ℓ`, are in the triangle, off the side `[v₁, v₂]`. -/
theorem IsNormal.μ_zero_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ ℓ) : 0 < T.μ 0 (nv r) := by
  by_contra hc
  push Not at hc
  have m1 : 0 ≤ T.μ j (nv r) := T.μ_nonneg_iff.2 (by rw [h.minkB_nj]; exact sinh_nonneg_iff.2 (by linarith))
  have m2 : 0 ≤ T.μ j' (nv r) := T.μ_nonneg_iff.2 (by rw [h.minkB_nj']; exact sinh_nonneg_iff.2 h0)
  have m : 0 ≤ T.μ 1 (nv r) ∧ 0 ≤ T.μ 2 (nv r) := by
    constructor
    · rcases side_or h.hj h.hj' h.hjj' 1 with e | e | e
      · exact absurd e (by decide)
      · rw [e]; exact m1
      · rw [e]; exact m2
    · rcases side_or h.hj h.hj' h.hjj' 2 with e | e | e
      · exact absurd e (by decide)
      · rw [e]; exact m1
      · rw [e]; exact m2
  have e := T.eq_sum (nv r)
  rw [Fin.sum_univ_three, add_assoc] at e
  set p := T.μ 1 (nv r) • T.v 1 + T.μ 2 (nv r) • T.v 2 with hp
  set a := T.μ 0 (nv r)
  have hv : minkB (T.v 0) (T.v 0) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₀_unit
  have hB : minkB (T.v 0) (nv r) = 1 := by
    rw [h.v₀, nv, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
  have hB2 : a + minkB (T.v 0) p = 1 := by
    rw [e, minkB_add_right, minkB_smul_right, hv, mul_one] at hB; exact hB
  have hQ := minkQ_nv r
  rw [e, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, T.v₀_unit, minkB_smul_left] at hQ
  have hs : 0 < T.μ 1 (nv r) + T.μ 2 (nv r) := by
    refine (add_nonneg m.1 m.2).lt_of_ne fun h0 => ?_
    have z1 : T.μ 1 (nv r) = 0 := by linarith [m.1, m.2]
    have z2 : T.μ 2 (nv r) = 0 := by linarith [m.1, m.2]
    have : p = 0 := by rw [hp, z1, z2, zero_smul, zero_smul, add_zero]
    rw [this, minkB_zero_right] at hB2
    linarith
  have h2 := (T.ft_comb m.1 m.2 hs).2
  rw [Causal.Flat.minkQ_neg] at h2
  have : minkB (T.v 0) p = 1 - a := by linarith
  rw [this] at hQ
  nlinarith

theorem IsNormal.nv_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ ℓ) : nv r ∈ T.T :=
  (forall_iff h.hj h.hj' h.hjj').2 ⟨(h.μ_zero_pos h0 h1).le, T.μ_nonneg_iff.2 (by rw [h.minkB_nj]; exact sinh_nonneg_iff.2 (by linarith)),
    T.μ_nonneg_iff.2 (by rw [h.minkB_nj']; exact sinh_nonneg_iff.2 h0)⟩

end Normal

/-- **The circle of photons**, run at unit rapidity: `r ∈ [0, ℓ]` on the upper copy, `r ∈ [−ℓ, 0]` on the lower one, of period `2ℓ`. -/
def ec (t : SideTriangle) (ℓ : ℝ) [Fact (0 < 2 * ℓ)] (r : ℝ) : Dbl := mkD (t.nrm (nv ‖(r : AddCircle (2 * ℓ))‖)) (sgC (r : AddCircle (2 * ℓ)))

section Circ

variable {T : HoleTriangle} {j j' : Fin 3} {ℓ : ℝ} [hF : Fact (0 < 2 * ℓ)] (h : IsNormal T.toSideTriangle j j' ℓ)

theorem norm_mem (r : ℝ) : ‖(r : AddCircle (2 * ℓ))‖ ∈ Icc 0 ℓ := ⟨norm_nonneg _, by
  have := AddCircle.norm_le_half_period (2 * ℓ) (x := (r : AddCircle (2 * ℓ))) hF.out.ne'
  rwa [abs_of_pos hF.out, mul_div_cancel_left₀ _ (two_ne_zero)] at this⟩

theorem exists_rep (r : ℝ) : ∃ s ∈ Ioc (-ℓ) ℓ, ∃ n : ℤ, r = s + n * (2 * ℓ) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc hF.out r (-ℓ)
  refine ⟨r + n • (2 * ℓ), ⟨hn.1, by have := hn.2; linarith⟩, -n, ?_⟩
  rw [zsmul_eq_mul]; push_cast; ring

omit hF in
theorem coe_rep (s : ℝ) (n : ℤ) : ((s + n * (2 * ℓ) : ℝ) : AddCircle (2 * ℓ)) = s := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem ec_add (t : SideTriangle) (s : ℝ) (n : ℤ) : ec t ℓ (s + n * (2 * ℓ)) = ec t ℓ s := by
  unfold ec; rw [coe_rep]

include h

theorem IsNormal.nrm_mem (r : ℝ) : T.nrm (nv ‖(r : AddCircle (2 * ℓ))‖) ∈ K := T.nrm_mem (h.nv_mem (norm_mem r).1 (norm_mem r).2) (nv_ne _)

theorem IsNormal.foldV_ec (r : ℝ) : ∃ c : ℝ, 0 < c ∧ T.foldV (ec T.toSideTriangle ℓ r) = c • nv ‖(r : AddCircle (2 * ℓ))‖ := by
  have hm := h.nv_mem (norm_mem (ℓ := ℓ) r).1 (norm_mem r).2
  refine ⟨_, inv_pos.2 (T.tot_pos hm (nv_ne _)), T.ext_μ fun l => ?_⟩
  rw [T.μ_foldV, ec, bary_mkD (h.nrm_mem r), T.bc_nrm hm (nv_ne _), T.μ_smul, div_eq_inv_mul]

theorem IsNormal.bary_ec (r : ℝ) (l : Fin 3) : 0 < bary (ec T.toSideTriangle ℓ r) l ↔ 0 < T.μ l (nv ‖(r : AddCircle (2 * ℓ))‖) := by
  rw [ec, bary_mkD (h.nrm_mem r), T.bc_nrm_pos_iff (h.nv_mem (norm_mem r).1 (norm_mem r).2) (nv_ne _)]

theorem IsNormal.continuous_ec : Continuous (ec T.toSideTriangle ℓ) := by
  have hn : Continuous fun r : ℝ => ‖(r : AddCircle (2 * ℓ))‖ := continuous_norm.comp (AddCircle.continuous_mk' _)
  rw [← continuousOn_univ]
  refine continuousOn_mkD (T.continuousOn_nrm (continuous_nv.comp hn).continuousOn (fun r _ => h.nv_mem (norm_mem r).1 (norm_mem r).2) fun r _ => nv_ne _)
    (continuous_sgC.comp (AddCircle.continuous_mk' _)).continuousOn (fun r _ => h.nrm_mem r) fun r _ h0 => ?_
  obtain ⟨s, hs, n, rfl⟩ := exists_rep (ℓ := ℓ) r
  replace h0 : sgC ((s + n * (2 * ℓ) : ℝ) : AddCircle (2 * ℓ)) = 0 := h0
  rw [coe_rep] at h0
  have hm := h.nv_mem (norm_mem (ℓ := ℓ) s).1 (norm_mem s).2
  rw [coe_rep]
  rcases lt_trichotomy s 0 with h1 | h1 | h1
  · exact absurd h0 (sgC_neg h1 hs.1).ne
  · refine ⟨j', ?_⟩
    rw [T.bc_nrm_eq_zero_iff hm (nv_ne _), T.μ_eq_zero_iff, h.minkB_nj', h1, AddCircle.coe_zero, norm_zero, sinh_zero]
  · rcases hs.2.lt_or_eq with h2 | h2
    · exact absurd h0 (sgC_pos h1 h2).ne'
    · refine ⟨j, ?_⟩
      rw [T.bc_nrm_eq_zero_iff hm (nv_ne _), T.μ_eq_zero_iff, h.minkB_nj, norm_coe_of_abs_le (by rw [abs_of_pos h1]; exact hs.2), abs_of_pos h1, h2, sub_self, sinh_zero]

/-- The sign of the height is that of `sgC`, off the sides. -/
theorem IsNormal.height_ec_neg {s : ℝ} (hs : s ∈ Ioo (-ℓ) 0) : height (ec T.toSideTriangle ℓ s) < 0 := by
  have hm := h.nv_mem (norm_mem (ℓ := ℓ) s).1 (norm_mem s).2
  have hn : ‖(s : AddCircle (2 * ℓ))‖ = -s := by rw [norm_coe_of_abs_le (abs_le.2 ⟨hs.1.le, by linarith [hs.1, hs.2]⟩), abs_of_neg hs.2]
  refine height_mkD_neg (fun l => ?_) (sgC_neg hs.2 hs.1)
  rw [T.bc_nrm_pos_iff hm (nv_ne _), hn]
  revert l
  refine (forall_iff h.hj h.hj' h.hjj').2 ⟨h.μ_zero_pos (by linarith [hs.2]) (by linarith [hs.1]), T.μ_pos_iff.2 ?_, T.μ_pos_iff.2 ?_⟩
  · rw [h.minkB_nj]; exact sinh_pos_iff.2 (by linarith [hs.1])
  · rw [h.minkB_nj']; exact sinh_pos_iff.2 (by linarith [hs.2])

theorem IsNormal.height_ec_nonneg {s : ℝ} (hs : s ∈ Icc 0 ℓ) : 0 ≤ height (ec T.toSideTriangle ℓ s) := by
  refine height_mkD_nonneg (h.nrm_mem s) ?_
  rcases hs.1.lt_or_eq with h1 | h1
  · rcases hs.2.lt_or_eq with h2 | h2
    · exact (sgC_pos h1 h2).le
    · rw [sgC_coe, h2, mul_div_cancel_right₀ _ h.pos.ne', sin_pi]
  · rw [sgC_coe, ← h1]; simp

/-- **`E` reads `r ↦ [nv r]` in the chart of the side `j'`**, around `[−ℓ, ℓ]`. -/
theorem IsNormal.read_j' {r : ℝ} (hr : r ∈ Ioo (-ℓ) ℓ) : ec T.toSideTriangle ℓ r ∈ U j' ∧ T.devK j' (ec T.toSideTriangle ℓ r) = DSTriangle.ray (nv r) := by
  have hn : ‖(r : AddCircle (2 * ℓ))‖ = |r| := norm_coe_of_abs_le (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  have habs : |r| < ℓ := abs_lt.2 hr
  have hU : ec T.toSideTriangle ℓ r ∈ U j' := fun l hl => by
    rw [h.bary_ec, hn]
    rcases side_or h.hj h.hj' h.hjj' l with rfl | rfl | rfl
    · exact h.μ_zero_pos (abs_nonneg _) habs.le
    · rw [T.μ_pos_iff, h.minkB_nj]; exact sinh_pos_iff.2 (by linarith)
    · exact absurd rfl hl
  refine ⟨hU, ?_⟩
  obtain ⟨c, hc, hf⟩ := h.foldV_ec r
  rw [T.devK_apply hU, SideTriangle.devRay, SideTriangle.devV, hf, hn]
  rcases lt_or_ge r 0 with h0 | h0
  · rw [if_neg (not_le.2 (h.height_ec_neg ⟨hr.1, h0⟩)), map_smul, h.σj', SideTriangle.ray_smul hc, abs_of_neg h0, neg_neg]
  · rw [if_pos (h.height_ec_nonneg ⟨h0, hr.2.le⟩), SideTriangle.ray_smul hc, abs_of_nonneg h0]

/-- **`E` reads `r ↦ [nv r]` in the chart of the side `j`**, around `[0, 2ℓ]`. -/
theorem IsNormal.read_j {r : ℝ} (hr : r ∈ Ioo 0 (2 * ℓ)) : ec T.toSideTriangle ℓ r ∈ U j ∧ T.devK j (ec T.toSideTriangle ℓ r) = DSTriangle.ray (nv r) := by
  obtain ⟨m, hm, hm0, hmr⟩ : ∃ m, ‖(r : AddCircle (2 * ℓ))‖ = m ∧ 0 < m ∧ ((r ≤ ℓ ∧ m = r) ∨ (ℓ < r ∧ m = 2 * ℓ - r)) := by
    rcases le_or_gt r ℓ with h1 | h1
    · exact ⟨r, by rw [norm_coe_of_abs_le (by rw [abs_of_pos hr.1]; exact h1), abs_of_pos hr.1], hr.1, Or.inl ⟨h1, rfl⟩⟩
    · have h2 : |2 * ℓ - r| = 2 * ℓ - r := abs_of_pos (by linarith [hr.2])
      exact ⟨2 * ℓ - r, by rw [norm_coe_reflect (by rw [h2]; linarith), h2], by linarith [hr.2], Or.inr ⟨h1, rfl⟩⟩
  have hml : m ≤ ℓ := by rcases hmr with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  have hU : ec T.toSideTriangle ℓ r ∈ U j := fun l hl => by
    rw [h.bary_ec, hm]
    rcases side_or h.hj h.hj' h.hjj' l with rfl | rfl | rfl
    · exact h.μ_zero_pos hm0.le hml
    · exact absurd rfl hl
    · rw [T.μ_pos_iff, h.minkB_nj']; exact sinh_pos_iff.2 hm0
  refine ⟨hU, ?_⟩
  obtain ⟨c, hc, hf⟩ := h.foldV_ec r
  rw [T.devK_apply hU, SideTriangle.devRay, SideTriangle.devV, hf, hm]
  rcases hmr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [if_pos (h.height_ec_nonneg ⟨hr.1.le, h1⟩), SideTriangle.ray_smul hc]
  · have e : ec T.toSideTriangle ℓ r = ec T.toSideTriangle ℓ (r - 2 * ℓ) := by
      have := ec_add (ℓ := ℓ) T.toSideTriangle (r - 2 * ℓ) 1
      rw [Int.cast_one, one_mul, sub_add_cancel] at this; exact this
    have hh : height (ec T.toSideTriangle ℓ r) < 0 := by rw [e]; exact h.height_ec_neg ⟨by linarith, by linarith [hr.2]⟩
    rw [if_neg (not_le.2 hh), map_smul, h.σj, SideTriangle.ray_smul hc, sub_sub_cancel]

/-- **`E` is developed by `r ↦ [nv r]`**: near every point, in one of the charts of the double, up to one boost. -/
theorem IsNormal.reads (a : ℝ) : ∃ e ∈ T.double.atlas, ec T.toSideTriangle ℓ a ∈ e.source ∧ ∃ G : Causal.Flat.lorentz 2,
    ∀ᶠ a' in 𝓝 a, e (ec T.toSideTriangle ℓ a') = G • bdPt false (dg a') := by
  obtain ⟨s, hs, n, rfl⟩ := exists_rep (ℓ := ℓ) a
  have key : ∀ (k : Fin 3) (I : Set ℝ), IsOpen I → s ∈ I → (∀ r ∈ I, ec T.toSideTriangle ℓ r ∈ U k ∧ T.devK k (ec T.toSideTriangle ℓ r) = DSTriangle.ray (nv r)) →
      ∃ e ∈ T.double.atlas, ec T.toSideTriangle ℓ (s + n * (2 * ℓ)) ∈ e.source ∧ ∃ G : Causal.Flat.lorentz 2,
        ∀ᶠ a' in 𝓝 (s + n * (2 * ℓ)), e (ec T.toSideTriangle ℓ a') = G • bdPt false (dg a') := by
    intro k I hI hsI hr
    refine ⟨T.devK k, ⟨k, rfl⟩, by rw [T.devK_source, ec_add]; exact (hr s hsI).1, HS.boost (d := 2) 1 (n * (2 * ℓ)), ?_⟩
    have hc : ContinuousAt (fun a' : ℝ => a' - n * (2 * ℓ)) (s + n * (2 * ℓ)) := by fun_prop
    have hsI' : I ∈ 𝓝 (s + n * (2 * ℓ) - n * (2 * ℓ)) := by rw [add_sub_cancel_right]; exact hI.mem_nhds hsI
    filter_upwards [hc.preimage_mem_nhds hsI'] with a' ha'
    have e : ec T.toSideTriangle ℓ a' = ec T.toSideTriangle ℓ (a' - n * (2 * ℓ)) := by
      rw [← ec_add T.toSideTriangle (a' - n * (2 * ℓ)) n, sub_add_cancel]
    rw [e, (hr _ ha').2, bdPt_dg, boost_ray]
  rcases hs.2.lt_or_eq with h1 | h1
  · exact key j' _ isOpen_Ioo ⟨hs.1, h1⟩ fun r hr => h.read_j' hr
  · exact key j _ isOpen_Ioo ⟨by rw [h1]; exact h.pos, by rw [h1]; linarith [h.pos]⟩ fun r hr => h.read_j hr

theorem IsNormal.minkQ_ec (r : ℝ) : Causal.Flat.minkQ (T.foldV (ec T.toSideTriangle ℓ r)) = 0 := by
  obtain ⟨c, -, hf⟩ := h.foldV_ec r
  rw [hf, Causal.Flat.minkQ_smul, minkQ_nv, mul_zero]

/-- **The range of `E` is the set of all the photons of the double.** -/
theorem IsNormal.range_ec : range (ec T.toSideTriangle ℓ) = {y | Causal.Flat.minkQ (T.foldV y) = 0} := by
  ext y
  constructor
  · rintro ⟨r, rfl⟩; exact h.minkQ_ec r
  · intro hy
    have hy' : Causal.Flat.minkQ (T.foldV y) = 0 := hy
    set z := T.foldV y with hz
    have hb0 := T.bary_zero_pos (y := y) hy'.ge
    have hzp := T.foldV_past (y := y) hy'.le
    have hv0 : minkB (T.v 0) z = z.2 0 := by rw [h.v₀, minkB_coords]; simp
    have hx : 0 < z.2 0 := by
      rw [← hv0]
      have e : z = bary y 0 • T.v 0 + T.w y := T.foldV_eq y
      have hw : Causal.Flat.minkQ (T.w y) ≤ 0 := by
        rcases (add_nonneg (bary_nonneg y 1) (bary_nonneg y 2)).lt_or_eq with h3 | h3
        · exact (T.w_past h3).le
        · have a1 : bary y 1 = 0 := by linarith [bary_nonneg y 1, bary_nonneg y 2]
          have a2 : bary y 2 = 0 := by linarith [bary_nonneg y 1, bary_nonneg y 2]
          rw [HoleTriangle.w, a1, a2, zero_smul, zero_smul, add_zero]; simp
      have hv : minkB (T.v 0) (T.v 0) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₀_unit
      have hQ := hy'
      rw [e, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, T.v₀_unit, minkB_smul_left] at hQ
      rw [e, minkB_add_right, minkB_smul_right, hv]
      by_contra hc
      push Not at hc
      nlinarith
    -- the parameter
    set r := arsinh (z.2 1 / z.2 0) with hr
    have hsr : sinh r = z.2 1 / z.2 0 := sinh_arsinh _
    have hz1 : z.2 1 = z.2 0 * sinh r := by rw [hsr]; field_simp
    have hzc : z = z.2 0 • nv r := by
      have hq := hy'
      rw [minkQ_coords] at hq
      have h2 : z.1 ^ 2 = (z.2 0 * cosh r) ^ 2 := by
        have := cosh_sq_sub_sinh_sq r
        rw [hz1] at hq
        linear_combination -hq - (z.2 0) ^ 2 * this
      have h3 : z.1 = -(z.2 0 * cosh r) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h4 | h4
        · have := mul_pos hx (cosh_pos r); linarith
        · exact h4
      apply mink3_ext
      · simp [nv]; linarith
      · simp [nv]
      · simp [nv]; exact hz1
    have hr0 : 0 ≤ r := by
      have := T.μ_nonneg_iff.1 (T.foldV_mem y j')
      rw [← hz, hzc, minkB_smul_right, h.minkB_nj'] at this
      exact sinh_nonneg_iff.1 (nonneg_of_mul_nonneg_right this hx)
    have hrℓ : r ≤ ℓ := by
      have := T.μ_nonneg_iff.1 (T.foldV_mem y j)
      rw [← hz, hzc, minkB_smul_right, h.minkB_nj] at this
      linarith [sinh_nonneg_iff.1 (nonneg_of_mul_nonneg_right this hx)]
    have hpt : T.nrm (nv r) = pt y := by rw [← T.nrm_foldV y, ← hz, hzc, T.nrm_smul hx.ne']
    have hn1 : ‖(r : AddCircle (2 * ℓ))‖ = r := by rw [norm_coe_of_abs_le (by rw [abs_of_nonneg hr0]; exact hrℓ), abs_of_nonneg hr0]
    have hn2 : ‖((-r : ℝ) : AddCircle (2 * ℓ))‖ = r := by rw [AddCircle.coe_neg, norm_neg, hn1]
    have hint : height y ≠ 0 → 0 < r ∧ r < ℓ := fun hh => by
      have b1 := T.minkB_n_foldV_pos hh j'
      have b2 := T.minkB_n_foldV_pos hh j
      rw [← hz, hzc, minkB_smul_right, h.minkB_nj'] at b1
      rw [← hz, hzc, minkB_smul_right, h.minkB_nj] at b2
      exact ⟨sinh_pos_iff.1 (pos_of_mul_pos_right b1 hx.le), by linarith [sinh_pos_iff.1 (pos_of_mul_pos_right b2 hx.le)]⟩
    rcases lt_or_ge (height y) 0 with hh | hh
    · refine ⟨-r, ?_⟩
      obtain ⟨p1, p2⟩ := hint hh.ne
      rw [ec, hn2, hpt]
      exact mkD_eq (fun h' => absurd h' (not_lt.2 hh.le)) fun _ => sgC_neg (by linarith) (by linarith)
    · refine ⟨r, ?_⟩
      rw [ec, hn1, hpt]
      exact mkD_eq (fun h' => (sgC_pos (hint h'.ne').1 (hint h'.ne').2).le) fun h' => absurd h' (not_lt.2 hh)

/-- **`E` is injective modulo its period.** -/
theorem IsNormal.ec_eq_iff (a b : ℝ) : ec T.toSideTriangle ℓ a = ec T.toSideTriangle ℓ b ↔ ∃ n : ℤ, a - b = n * (2 * ℓ) := by
  constructor
  · intro hab
    obtain ⟨s, hs, n, rfl⟩ := exists_rep (ℓ := ℓ) a
    obtain ⟨s', hs', n', rfl⟩ := exists_rep (ℓ := ℓ) b
    rw [ec_add, ec_add] at hab
    suffices hss : s = s' from ⟨n - n', by rw [hss]; push_cast; ring⟩
    have hn : ‖(s : AddCircle (2 * ℓ))‖ = |s| := norm_coe_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2⟩)
    have hn' : ‖(s' : AddCircle (2 * ℓ))‖ = |s'| := norm_coe_of_abs_le (abs_le.2 ⟨hs'.1.le, hs'.2⟩)
    obtain ⟨c, hc, hf⟩ := h.foldV_ec s
    obtain ⟨c', hc', hf'⟩ := h.foldV_ec s'
    have e : c • nv |s| = c' • nv |s'| := by rw [← hn, ← hn', ← hf, ← hf', hab]
    have e0 := congrArg (fun w : 𝕄 => w.2 0) e
    have e1 := congrArg (fun w : 𝕄 => w.2 1) e
    simp [nv] at e0 e1
    subst e0
    have he : |s| = |s'| := sinh_injective (mul_left_cancel₀ hc.ne' e1)
    rcases abs_eq_abs.1 he with h1 | h1
    · exact h1
    · rcases lt_trichotomy s 0 with h2 | h2 | h2
      · have a1 := h.height_ec_neg ⟨hs.1, h2⟩
        have a2 := h.height_ec_nonneg (s := s') ⟨by linarith, hs'.2⟩
        rw [hab] at a1; linarith
      · linarith
      · have a1 := h.height_ec_neg (s := s') ⟨hs'.1, by linarith⟩
        have a2 := h.height_ec_nonneg (s := s) ⟨h2.le, hs.2⟩
        rw [hab] at a2; linarith
  · rintro ⟨n, hn⟩
    rw [show a = b + n * (2 * ℓ) by linarith, ec_add]

end Circ

end PartF

section PartG

open GX.LeafExtended (sTwo)
open GX.HyphypNonPositive
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.ExtLeafProduct (IsBTZOfSign isBTZLikeAt_iff)
open GX.Thierry (HolePicture)
open GX.HypExpDisc (bdPt IsHypSidePair)
open GX.ConeRecutCircle (lor lor_inv)
open GX.LiteralSphere (bG lor_bG)

/-! ## 8. The circle of photons of the double, from the side of the two particles -/

/-- A continuous map of `ℝ`, of period `1` and injective modulo `1`, is a periodic covering of its range. -/
theorem isPeriodicCover_of {X : Type*} [TopologicalSpace X] [T2Space X] {E : ℝ → X} (hE : Continuous E) (hs : Function.Surjective E)
    (hf : ∀ s t, E s = E t ↔ ∃ n : ℤ, s - t = n) : IsPeriodicCover E := by
  have hq : IsQuotientMap RP1.proj := RP1.isOpenMap_proj.isQuotientMap RP1.continuous_proj RP1.proj_surjective
  have hfac : ∀ s t, RP1.proj s = RP1.proj t ↔ E s = E t := fun s t => by
    rw [RP1.proj_eq_proj_iff, hf]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩
  set g : RP1 → X := fun x => E (Function.surjInv RP1.proj_surjective x) with hg
  have hgE : g ∘ RP1.proj = E := funext fun s => (hfac _ _).1 (Function.surjInv_eq RP1.proj_surjective _)
  have hgc : Continuous g := hq.continuous_iff.2 (by rw [hgE]; exact hE)
  have hgb : Function.Bijective g := by
    constructor
    · intro x y hxy
      have h1 := (hfac _ _).2 hxy
      have h2 := Function.surjInv_eq RP1.proj_surjective
      rwa [h2 x, h2 y] at h1
    · intro z
      obtain ⟨s, rfl⟩ := hs z
      exact ⟨RP1.proj s, congrFun hgE s⟩
  haveI : CompactSpace RP1 := inferInstanceAs (CompactSpace Circle)
  set φ : RP1 ≃ₜ X := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) with hφ
  have h1 : IsPeriodicCover (φ.symm.symm ∘ RP1.proj) := isPeriodicCover_of_homeomorph φ.symm
  have h2 : (φ.symm.symm ∘ RP1.proj : ℝ → X) = E := hgE
  rwa [h2] at h1

namespace HoleTriangle

variable (T : HoleTriangle)

/-- **The photons of the double**: the points over the null vectors of the triangle. -/
def photons : Set Dbl := {y | Causal.Flat.minkQ (T.foldV y) = 0}

theorem photonPart_eq : T.double.photonPart = T.photons := by
  ext y
  have h0 : y ∈ T.double.photonPart ↔ y ∉ T.H ∧ y ∉ T.double.dsPart := by
    rw [SingularHSStructure.photonPart, T.hypPart_true, T.hypPart_false, empty_union, mem_compl_iff, mem_union, not_or]
  rw [h0]
  by_cases hs : y ∈ range vertex
  · obtain ⟨i, rfl⟩ := hs
    refine iff_of_false (fun h => T.notMem_photonPart (h0.2 h)) fun h => ?_
    have h' : Causal.Flat.minkQ (T.foldV (vertex i)) = 0 := h
    rw [T.foldV_vertex] at h'
    by_cases hi : i = 0
    · subst hi; rw [T.v₀_unit] at h'; norm_num at h'
    · rw [T.hyp_unit hi] at h'; norm_num at h'
  · obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
    obtain ⟨c, hc, e⟩ := T.minkQ_devK hk
    have h1 : y ∈ T.double.dsPart ↔ 0 < Causal.Flat.minkQ (T.foldV y) := by
      have : y ∈ T.double.dsPart ↔ y ∈ T.double.regPiece .deSitter := or_iff_left fun h => hs (T.double.singPiece_subset_sing _ h)
      rw [this, T.mem_regPiece hk]
      show 0 < Causal.Flat.minkQ (T.devK k y : 𝕄) ↔ _
      rw [e, mul_pos_iff_of_pos_left hc]
    rw [h1]
    show ¬ (Causal.Flat.minkQ (T.foldV y) < 0) ∧ _ ↔ Causal.Flat.minkQ (T.foldV y) = 0
    rw [not_lt, not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem photons_map (g : Causal.Flat.lorentz 2) : (T.map g).photons = T.photons := by
  ext y
  show Causal.Flat.minkQ ((T.toSideTriangle.map g).foldV y) = 0 ↔ _
  rw [SideTriangle.foldV_map, g.2.1]; rfl

theorem isPreconnected_photons : IsPreconnected T.photons := by
  obtain ⟨g, j, j', h⟩ := T.exists_isNormal
  haveI := h.fact
  rw [← T.photons_map g, photons, ← h.range_ec]
  exact isPreconnected_range h.continuous_ec

/-- **The de Sitter region** of the double. -/
def D : Set Dbl := connectedComponentIn T.double.dsPart (vertex 0)

/-- **The parts of the double**: `H` the only hyperbolic region, `D` the only de Sitter one, the photons a circle, the common boundary, and `v₀` the only BTZ-like point. -/
theorem picture' : T.double.dsRegions = {T.D} ∧ HolePicture T.double false T.D T.H T.photons ∧ IsOpenDisk T.D ∧ frontier T.D = T.photons := by
  obtain ⟨C, h1, h2, h3, h4⟩ := T.picture
  obtain rfl : C = T.photons := by
    obtain ⟨x, hx, hC⟩ := h2.adj.component
    rw [T.photonPart_eq] at hx hC
    rw [hC]; exact T.isPreconnected_photons.connectedComponentIn hx
  exact ⟨h1, h2, h3, h4⟩

/-- The reflections of the triangle moved by `g`. -/
theorem chg_map (g : Causal.Flat.lorentz 2) (k l : Fin 3) : (T.map g).chg k l = g * T.chg k l * g⁻¹ := by
  have key : ∀ (k : Fin 3) (x : 𝕄), (T.map g).σ k ((g : 𝕄 ≃ₗ[ℝ] 𝕄) x) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.σ k x) := fun k x =>
    minkRefl_map _ (fun x y => minkB_map g.2.1 x y) (T.unit k) _ _
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := (g : 𝕄 ≃ₗ[ℝ] 𝕄).surjective x
  show (T.map g).σ l ((T.map g).σ k ((g : 𝕄 ≃ₗ[ℝ] 𝕄) x)) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.σ l (T.σ k ((g : 𝕄 ≃ₗ[ℝ] 𝕄).symm ((g : 𝕄 ≃ₗ[ℝ] 𝕄) x))))
  rw [key, key, LinearEquiv.symm_apply_apply]

theorem chg_inv (k l : Fin 3) : (T.chg k l)⁻¹ = T.chg l k := by
  rw [inv_eq_iff_mul_eq_one]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  show T.σ l (T.σ k (T.σ k (T.σ l x))) = x
  rw [T.σ_σ, T.σ_σ]

/-- **The circle of photons, from the side of the two particles**: an explicit hyperbolic-side pair `(E, D)` whose image is an arc between two fixed points of its lifted holonomy `f`; `f` is hyperbolic with a fixed point, `D` is not onto `ℝP̃¹`;
and `f` is conjugate to the product `σ₁σ₂` of the reflections in the two sides through `v₀`. -/
theorem exists_pair : ∃ (E : ℝ → Dbl) (D : ℝ → ℝ) (f : GTilde) (g : Causal.Flat.lorentz 2), IsHypSidePair T.double T.photons T.H false E D ∧
    (∀ s, D (s + 1) = f (D s)) ∧ ¬ Function.Surjective D ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f ∧ lor f = g * T.chg 2 1 * g⁻¹ := by
  obtain ⟨g, j, j', h⟩ := T.exists_isNormal
  haveI := h.fact
  set ℓ := T.rap
  have hℓ : 0 < 2 * ℓ := by linarith [h.pos]
  let E₀ : ℝ → Dbl := fun s => ec (T.map g).toSideTriangle ℓ (2 * ℓ * s)
  let D₀ : ℝ → ℝ := fun s => dg (2 * ℓ * s)
  have hE₀ : Continuous E₀ := h.continuous_ec.comp (by fun_prop)
  have hr : range E₀ = T.photons := by
    rw [← T.photons_map g, photons, ← h.range_ec]
    ext y
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r / (2 * ℓ), by show ec _ ℓ (2 * ℓ * (r / (2 * ℓ))) = _; rw [mul_div_cancel₀ _ hℓ.ne']⟩
  have hfib : ∀ s t, E₀ s = E₀ t ↔ ∃ n : ℤ, s - t = n := fun s t => by
    rw [h.ec_eq_iff]
    refine exists_congr fun n => ⟨fun h' => ?_, fun h' => ?_⟩
    · have : 2 * ℓ * (s - t - n) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hℓ.ne'
      · linarith
    · rw [← mul_sub, h', mul_comm]
  obtain ⟨-, hP, -, -⟩ := T.picture'
  obtain ⟨z₀, hz₀, hC⟩ := hP.adj.component
  have hcirc := hP.adj.circle
  have hZH : T.photons ⊆ closure T.H := fun z hz => (hP.adj.subset hz).2
  have hns : ∀ z ∈ T.photons, z ∉ T.double.sing := by
    rintro z hz ⟨i, rfl⟩
    rw [← T.photonPart_eq] at hz
    exact T.notMem_photonPart hz
  have hHr : T.H ∈ T.double.hypRegions false := by rw [T.hypRegions_eq.1]; rfl
  have hreg : T.photons ⊆ T.double.regPiece (bdPiece false) := fun z hz =>
    (hP.sign hz).resolve_right fun h' => hns z hz (T.double.singPiece_subset_sing _ h')
  have hpair : IsHypSidePair T.double T.photons T.H false E₀ D₀ := by
    rw [hC] at hcirc hns hZH hreg hr ⊢
    have hmem : ∀ s, E₀ s ∈ connectedComponentIn T.double.photonPart z₀ := fun s => hr ▸ mem_range_self s
    let E₁ : ℝ → connectedComponentIn T.double.photonPart z₀ := fun s => ⟨E₀ s, hmem s⟩
    have hE₁ : IsPeriodicCover E₁ := isPeriodicCover_of (hE₀.subtype_mk _) (fun ⟨z, hz⟩ => by
      rw [← hr] at hz
      obtain ⟨s, rfl⟩ := hz
      exact ⟨s, rfl⟩) fun s t => by rw [Subtype.ext_iff]; exact hfib s t
    have hE₂ := EndsProjective.isPeriodicCover_homeomorph_comp (AnnulusFullTurn.regSetHomeo hns).symm hE₁
    refine (HypDegreeZero.isDev_iff_isHypSidePair T.isSingularHSSurface hHr hz₀ hcirc hns hZH (E := (AnnulusFullTurn.regSetHomeo hns).symm ∘ E₁) (D := D₀)).1 ?_
    refine (AnnulusFullTurn.isDev_iff (AnnulusFullTurn.isPhotonCircle hcirc hns) hreg).2 ⟨hE₂, continuous_dg.comp (by fun_prop), fun e he a hae => ?_⟩
    obtain ⟨e', he', hae', G, hG⟩ := h.reads (2 * ℓ * a)
    obtain ⟨g₁, hg₁⟩ := (T.toSideTriangle.isIso_map g).2 (E₀ a) trivial (hns _ (hmem a)) e he hae e' he' hae'
    refine ⟨g₁⁻¹ * G, ?_⟩
    have c1 : ContinuousAt (fun s : ℝ => 2 * ℓ * s) a := by fun_prop
    filter_upwards [hE₀.continuousAt.eventually hg₁, c1.eventually hG] with s h1 h2
    show e (E₀ s) = (g₁⁻¹ * G) • bdPt false (D₀ s)
    rw [mul_smul, ← h2, eq_inv_smul_iff]
    exact h1.symm
  have hshift : ∀ s, D₀ (s + 1) = bG (-(2 * ℓ)) (D₀ s) := fun s => by
    show dg _ = _
    rw [bG_dg]; congr 1; ring
  have hnot : ¬ Function.Surjective D₀ := fun hs => by
    obtain ⟨s, hs⟩ := hs 0
    have := (dg_mem (2 * ℓ * s)).1
    rw [show dg (2 * ℓ * s) = D₀ s from rfl, hs] at this
    norm_num at this
  have hne : -(2 * ℓ) ≠ 0 := by linarith
  have hlor : lor (bG (-(2 * ℓ))) = g * T.chg j' j * g⁻¹ := by
    rw [lor_bG, ← chg_map]; exact (Subtype.ext h.σ_σ).symm
  have hcase : (j' = 2 ∧ j = 1) ∨ (j' = 1 ∧ j = 2) := by
    have a := h.hj; have b := h.hj'; have c := h.hjj'
    clear_value ℓ; clear * - a b c
    revert a b c; revert j j'; decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨E₀, D₀, _, g, hpair, hshift, hnot, bG_fixed _, isHyperbolic_bG hne, hlor⟩
  · refine ⟨fun s => E₀ (-s), fun s => D₀ (-s), (bG (-(2 * ℓ)))⁻¹, g, ConeRecutCircle.isHypSidePair_reverse hpair, fun s => ?_,
      fun hs => hnot (ConeRecutCircle.surjective_reverse_iff.1 hs), ?_, ?_, ?_⟩
    · have := hshift (-s - 1)
      rw [sub_add_cancel] at this
      show D₀ (-(s + 1)) = (bG (-(2 * ℓ)))⁻¹ (D₀ (-s))
      rw [this, GTilde.inv_apply_apply, neg_add, sub_eq_add_neg]
    · obtain ⟨y, hy⟩ := bG_fixed (-(2 * ℓ))
      refine ⟨y, ?_⟩
      conv_lhs => rw [← hy]
      exact GTilde.inv_apply_apply _ _
    · show 4 < PSL2.trSq (GTilde.toPSL (bG (-(2 * ℓ)))⁻¹)
      rw [map_inv, GTilde.trSq_inv]; exact isHyperbolic_bG hne
    · rw [lor_inv, hlor, mul_inv_rev, mul_inv_rev, inv_inv, T.chg_inv, mul_assoc]

/-- **All the hypotheses of `GX.BlackHole.black_hole` and `whole_surface` at once, `H` being an open disc** (N5, N75 § 1). -/
theorem black_hole : ∃ f : GTilde, BlackHole.Example T.double false T.D T.H T.photons f ∧ GTilde.IsHyperbolic f ∧
    (∃ g : Causal.Flat.lorentz 2, lor f = g * T.chg 2 1 * g⁻¹) ∧ IsOpenDisk T.H ∧ IsOpenDisk T.D ∧
    HyphypConcl T.double T.D T.photons ∧ HolePicture T.double false T.D T.H T.photons ∧
    (∀ b', ∀ H' ∈ T.double.hypRegions b', (closure T.D ∩ closure H').Nonempty → b' = false ∧ H' = T.H) ∧
    ∀ H' C', IsAdjacentAlong T.double T.D H' C' → C' = T.photons := by
  obtain ⟨E, D, f, g, h1, h2, h3, h4, h5, h6⟩ := T.exists_pair
  obtain ⟨p1, p2, p3, -⟩ := T.picture'
  have hD : T.D ∈ T.double.dsRegions := by rw [p1]; rfl
  have hH : T.H ∈ T.double.hypRegions false := by rw [T.hypRegions_eq.1]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := BlackHole.black_hole_of_fixed T.surface T.isPositiveGlue hD (fun x hx => T.holonomy x hx.2) hH p2.adj h1 h2 h4
  exact ⟨f, ⟨T.surface, T.isPositiveGlue, T.holonomy, hD, hH, p2.adj, ⟨E, D, h1, h2, h3⟩, h4⟩, h5, ⟨g, h6⟩, T.isOpenDisk_H, p3, c1, c2, c3, c4⟩

end HoleTriangle

end PartG

section PartH

open GX.GottPair (sig tau)
open GX.FlatHalfCone (mvec)
open GX.HSTri.HSTriangle (cross minkB_cross)

/-! ## 9. The momenta, the angles, and Gott's condition -/

namespace HoleTriangle

variable (T : HoleTriangle)

/-- **The total momentum is the product of the two momenta**: `σ₁σ₂ = (σ₁σ₀)(σ₀σ₂)`. `σ₀σ₂` fixes `v₁`, `σ₁σ₀` fixes `v₂`, and the product fixes `v₀`. -/
theorem momentum : T.chg 2 1 = T.chg 0 1 * T.chg 2 0 ∧ (T.chg 2 0 : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 1) = T.v 1 ∧ (T.chg 0 1 : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 2) = T.v 2 ∧
    (T.chg 2 1 : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 0) = T.v 0 := by
  have f : ∀ k i, k ≠ i → T.σ k (T.v i) = T.v i := fun k i h => T.σ_of_minkB_eq_zero (T.orth i k h)
  refine ⟨Subtype.ext (LinearEquiv.ext fun x => ?_), ?_, ?_, ?_⟩
  · show T.σ 1 (T.σ 2 x) = T.σ 1 (T.σ 0 (T.σ 0 (T.σ 2 x)))
    rw [T.σ_σ]
  · show T.σ 0 (T.σ 2 (T.v 1)) = _
    rw [f 2 1 (by decide), f 0 1 (by decide)]
  · show T.σ 1 (T.σ 0 (T.v 2)) = _
    rw [f 0 2 (by decide), f 1 2 (by decide)]
  · show T.σ 1 (T.σ 2 (T.v 0)) = _
    rw [f 2 0 (by decide), f 1 0 (by decide)]

/-- `halfRot` turns a boost into its inverse. -/
theorem halfRot_boost (ζ : ℝ) : (FlatHalfCone.halfRot * HS.boost (d := 2) 1 ζ * FlatHalfCone.halfRot⁻¹ : Causal.Flat.lorentz 2) = HS.boost (d := 2) 1 (-ζ) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  show (FlatHalfCone.halfRot : 𝕄 ≃ₗ[ℝ] 𝕄) ((HS.boost (d := 2) 1 ζ : 𝕄 ≃ₗ[ℝ] 𝕄) x) = (HS.boost (d := 2) 1 (-ζ) : 𝕄 ≃ₗ[ℝ] 𝕄) ((FlatHalfCone.halfRot : 𝕄 ≃ₗ[ℝ] 𝕄) x)
  rw [HS.boost_apply, HS.boost_apply, FlatHalfCone.halfRot_apply, FlatHalfCone.halfRot_apply, cosh_neg, sinh_neg]
  apply mink3_ext
  · simp
  · simp
  · simp; ring

/-- **The total momentum is a boost of rapidity `2ℓ`**, a translation of length `2ℓ` of `ℍ²`. -/
theorem momentum_boost : ∃ g : Causal.Flat.lorentz 2, T.chg 2 1 = g * HS.boost (d := 2) 1 (2 * T.rap) * g⁻¹ := by
  obtain ⟨g, j, j', h⟩ := T.exists_isNormal
  have e : g * T.chg j' j * g⁻¹ = HS.boost (d := 2) 1 (-(2 * T.rap)) := by rw [← T.chg_map]; exact Subtype.ext h.σ_σ
  have e1 : T.chg j' j = g⁻¹ * HS.boost (d := 2) 1 (-(2 * T.rap)) * g := by rw [← e]; group
  have hcase : (j' = 2 ∧ j = 1) ∨ (j' = 1 ∧ j = 2) := by
    have a := h.hj; have b := h.hj'; have c := h.hjj'
    clear * - a b c
    revert a b c; revert j j'; decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨g⁻¹ * FlatHalfCone.halfRot, ?_⟩
    rw [e1, ← halfRot_boost]; group
  · refine ⟨g⁻¹, ?_⟩
    have hb : (HS.boost (d := 2) 1 (-(2 * T.rap)))⁻¹ = HS.boost (d := 2) 1 (2 * T.rap) := by
      rw [inv_eq_iff_mul_eq_one]
      refine Subtype.ext (LinearEquiv.ext fun x => ?_)
      show (HS.boost (d := 2) 1 (-(2 * T.rap)) : 𝕄 ≃ₗ[ℝ] 𝕄) ((HS.boost (d := 2) 1 (2 * T.rap) : 𝕄 ≃ₗ[ℝ] 𝕄) x) = x
      have hcs := cosh_sq_sub_sinh_sq (2 * T.rap)
      rw [HS.boost_apply, HS.boost_apply, cosh_neg, sinh_neg]
      apply mink3_ext
      · simp; linear_combination x.1 * hcs
      · simp
      · simp; linear_combination x.2 1 * hcs
    rw [← T.chg_inv, e1, ← hb]; group

/-- **The law of cosines**: `cosh ℓ = cosh η sin α₁ sin α₂ − cos α₁ cos α₂`, `α₁`, `α₂` the angles at `v₁`, `v₂`, half of the cone angles of the two particles, and `cosh η = −⟨v₁, v₂⟩`, `η` their relative rapidity. -/
theorem cosh_rap_eq : cosh T.rap = -minkB (T.v 1) (T.v 2) * (sin (T.angle 1) * sin (T.angle 2)) - cos (T.angle 1) * cos (T.angle 2) := by
  have c1 : cos (T.angle 1) = -minkB (T.n 0) (T.n 2) := T.toSideTriangle.cos_angle T.v₁_unit (by decide) (by decide) (by decide)
  have c2 : cos (T.angle 2) = -minkB (T.n 0) (T.n 1) := T.toSideTriangle.cos_angle T.v₂_unit (by decide) (by decide) (by decide)
  have s1 := sin_pos_of_mem_Ioo (T.angle_mem (i := 1) (by decide))
  have s2 := sin_pos_of_mem_Ioo (T.angle_mem (i := 2) (by decide))
  have q1 := sin_sq_add_cos_sq (T.angle 1)
  have q2 := sin_sq_add_cos_sq (T.angle 2)
  set α := T.angle 1
  set β := T.angle 2
  have u : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
  have w1 : minkB (T.v 1) (T.v 1) = -1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₁_unit
  have w2 : minkB (T.v 2) (T.v 2) = -1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₂_unit
  set κ := minkB (T.v 1) (T.v 2) with hκ
  have hκ0 : κ < 0 := by
    have := minkB_neg_of_future (z := -T.v 1) ⟨T.ft₁.1.le, T.ft₁.2.le⟩ (fun h => by have := T.ft₁.1; rw [h] at this; exact lt_irrefl _ this) T.ft₂
    rwa [minkB_neg_neg] at this
  set a := minkB (T.n 2) (T.v 2) with ha
  set b := minkB (T.n 1) (T.v 1) with hb
  have ha0 : 0 < a := T.inside 2
  have hb0 : 0 < b := T.inside 1
  -- `n₂ + cos α₁ n₀` and `n₁ + cos α₂ n₀` are in the plane of `v₁`, `v₂`
  set x := T.n 2 + cos α • T.n 0 with hx
  set y := T.n 1 + cos β • T.n 0 with hy
  have x0 : minkB (T.n 0) x = 0 := by rw [hx, minkB_add_right, minkB_smul_right, u, c1]; ring
  have y0 : minkB (T.n 0) y = 0 := by rw [hy, minkB_add_right, minkB_smul_right, u, c2]; ring
  have x1 : minkB x (T.v 1) = 0 := by rw [hx, minkB_add_left, minkB_smul_left, T.orth 1 2 (by decide), T.orth 1 0 (by decide)]; ring
  have x2 : minkB x (T.v 2) = a := by rw [hx, minkB_add_left, minkB_smul_left, T.orth 2 0 (by decide)]; ring
  have y1 : minkB y (T.v 1) = b := by rw [hy, minkB_add_left, minkB_smul_left, T.orth 1 0 (by decide)]; ring
  have y2 : minkB y (T.v 2) = 0 := by rw [hy, minkB_add_left, minkB_smul_left, T.orth 2 1 (by decide), T.orth 2 0 (by decide)]; ring
  have xx : minkB x x = sin α ^ 2 := by
    rw [hx, minkB_add_left, minkB_add_right, minkB_add_right, minkB_smul_left, minkB_smul_left, minkB_smul_right, minkB_smul_right, u, u, minkB_comm (T.n 2) (T.n 0)]
    have : minkB (T.n 0) (T.n 2) = -cos α := by linarith
    rw [this]; linear_combination -q1
  have yy : minkB y y = sin β ^ 2 := by
    rw [hy, minkB_add_left, minkB_add_right, minkB_add_right, minkB_smul_left, minkB_smul_left, minkB_smul_right, minkB_smul_right, u, u, minkB_comm (T.n 1) (T.n 0)]
    have : minkB (T.n 0) (T.n 1) = -cos β := by linarith
    rw [this]; linear_combination -q2
  have xy : minkB x y = minkB (T.n 1) (T.n 2) - cos α * cos β := by
    rw [hx, hy, minkB_add_left, minkB_add_right, minkB_add_right, minkB_smul_left, minkB_smul_left, minkB_smul_right, minkB_smul_right, u, minkB_comm (T.n 2) (T.n 1), minkB_comm (T.n 2) (T.n 0)]
    have e1 : minkB (T.n 0) (T.n 2) = -cos α := by linarith
    have e2 : minkB (T.n 0) (T.n 1) = -cos β := by linarith
    rw [e1, e2]; ring
  have ex := T.eq_sum x
  have ey := T.eq_sum y
  rw [Fin.sum_univ_three, T.μ_eq_zero_iff.2 x0, zero_smul, zero_add] at ex
  rw [Fin.sum_univ_three, T.μ_eq_zero_iff.2 y0, zero_smul, zero_add] at ey
  set p := T.μ 1 x
  set q := T.μ 2 x
  set r := T.μ 1 y
  set s := T.μ 2 y
  have k1 : -p + q * κ = 0 := by
    rw [← x1, ex, minkB_add_left, minkB_smul_left, minkB_smul_left, w1, minkB_comm (T.v 2) (T.v 1), ← hκ]; ring
  have k2 : p * κ - q = a := by
    rw [← x2, ex, minkB_add_left, minkB_smul_left, minkB_smul_left, w2, ← hκ]; ring
  have k3 : -r + s * κ = b := by
    rw [← y1, ey, minkB_add_left, minkB_smul_left, minkB_smul_left, w1, minkB_comm (T.v 2) (T.v 1), ← hκ]; ring
  have k4 : r * κ - s = 0 := by
    rw [← y2, ey, minkB_add_left, minkB_smul_left, minkB_smul_left, w2, ← hκ]; ring
  have mxx : q * a = sin α ^ 2 := by
    rw [← xx]
    conv_rhs => rw [minkB_comm, ex]
    rw [minkB_add_left, minkB_smul_left, minkB_smul_left, ← ex, minkB_comm (T.v 1) x, x1, minkB_comm (T.v 2) x, x2]; ring
  have myy : r * b = sin β ^ 2 := by
    rw [← yy]
    conv_rhs => rw [minkB_comm, ey]
    rw [minkB_add_left, minkB_smul_left, minkB_smul_left, ← ey, minkB_comm (T.v 1) y, y1, minkB_comm (T.v 2) y, y2]; ring
  have mxy : minkB x y = p * b := by
    conv_lhs => rw [ex]
    rw [minkB_add_left, minkB_smul_left, minkB_smul_left, minkB_comm (T.v 1) y, y1, minkB_comm (T.v 2) y, y2]; ring
  have hp : p = q * κ := by linarith
  have hs' : s = r * κ := by linarith
  have ha' : a = q * (κ ^ 2 - 1) := by rw [← k2, hp]; ring
  have hb' : b = r * (κ ^ 2 - 1) := by rw [← k3, hs']; ring
  have hq0 : 0 < q := pos_of_mul_pos_left (by rw [mxx]; positivity) ha0.le
  have hr0 : 0 < r := pos_of_mul_pos_left (by rw [myy]; positivity) hb0.le
  have hK : 0 < κ ^ 2 - 1 := pos_of_mul_pos_right (by rw [← ha']; exact ha0) hq0.le
  -- `q b = sin α sin β`
  have hqb : q * b = sin α * sin β := by
    have h2 : (q * b) ^ 2 = (sin α * sin β) ^ 2 := by
      rw [mul_pow (sin α), ← mxx, ← myy, ha', hb']; ring
    exact (pow_left_inj₀ (mul_pos hq0 hb0).le (mul_pos s1 s2).le two_ne_zero).1 h2
  have hfin : minkB (T.n 1) (T.n 2) = κ * (sin α * sin β) + cos α * cos β := by
    have : minkB x y = κ * (sin α * sin β) := by rw [mxy, hp, ← hqb]; ring
    linarith
  rw [T.cosh_rap, hfin]; ring

/-- **Gott's condition is necessary.** -/
theorem gott_condition : 1 < -minkB (T.v 1) (T.v 2) * (sin (T.angle 1) * sin (T.angle 2)) - cos (T.angle 1) * cos (T.angle 2) := by
  rw [← T.cosh_rap_eq, T.cosh_rap]; linarith [T.gram_lt]

end HoleTriangle

/-- **Every three independent vectors `v₀ ∈ dS²`, `v₁, v₂ ∈ ℍ²₋` are the vertices of such a triangle.** -/
theorem exists_of_vertices (v : Fin 3 → 𝕄) (h0 : Causal.Flat.minkQ (v 0) = 1) (h1 : Causal.Flat.minkQ (v 1) = -1) (h2 : Causal.Flat.minkQ (v 2) = -1)
    (p1 : (v 1).1 < 0) (p2 : (v 2).1 < 0) (hvol : vol3 (v 0) (v 1) (v 2) ≠ 0) : ∃ T : HoleTriangle, T.v = v := by
  set d := vol3 (v 0) (v 1) (v 2) with hd
  let W : Fin 3 → 𝕄 := ![cross (v 1) (v 2), cross (v 2) (v 0), cross (v 0) (v 1)]
  have hWd : ∀ k, minkB (W k) (v k) = d := fun k => by
    fin_cases k
    · show minkB (cross (v 1) (v 2)) (v 0) = d
      rw [minkB_cross, vol3_cyc]
    · show minkB (cross (v 2) (v 0)) (v 1) = d
      rw [minkB_cross, vol3_cyc, vol3_cyc]
    · exact minkB_cross _ _ _
  have hW0 : ∀ i j, j ≠ i → minkB (W j) (v i) = 0 := fun i j hij => by
    have a : ∀ a b : 𝕄, minkB (cross a b) a = 0 := fun a b => by rw [minkB_cross, vol3_eq]; ring
    have b : ∀ a b : 𝕄, minkB (cross a b) b = 0 := fun a b => by rw [minkB_cross, vol3_eq]; ring
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact b (v 2) (v 0)
    · exact a (v 0) (v 1)
    · exact a (v 1) (v 2)
    · exact absurd rfl hij
    · exact b (v 0) (v 1)
    · exact b (v 1) (v 2)
    · exact a (v 2) (v 0)
    · exact absurd rfl hij
  have hWne : ∀ k, W k ≠ 0 := fun k h => hvol (by rw [← hWd k, h, minkB_zero_left])
  have hWQ : ∀ k, 0 < Causal.Flat.minkQ (W k) := fun k => by
    fin_cases k
    · exact minkQ_pos_of_orth h1 (hW0 1 0 (by decide)) (hWne 0)
    · exact minkQ_pos_of_orth h2 (hW0 2 1 (by decide)) (hWne 1)
    · exact minkQ_pos_of_orth h1 (hW0 1 2 (by decide)) (hWne 2)
  have hs0 : 0 < |d| := abs_pos.2 hvol
  let c : Fin 3 → ℝ := fun k => d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹
  have hc2 : ∀ k, c k ^ 2 * Causal.Flat.minkQ (W k) = 1 := fun k => by
    show (d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹) ^ 2 * _ = 1
    rw [mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hvol), one_mul, inv_pow,
      Real.sq_sqrt (hWQ k).le, inv_mul_cancel₀ (hWQ k).ne']
  exact ⟨{ n := fun k => c k • W k
           v := v
           unit := fun k => by rw [Causal.Flat.minkQ_smul]; exact hc2 k
           orth := fun i j h => by rw [minkB_smul_left, hW0 i j h, mul_zero]
           inside := fun k => by
             rw [minkB_smul_left, hWd]
             show 0 < d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ * d
             have : d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ * d = |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ := by
               field_simp
               rw [sq_abs]
             rw [this]
             exact mul_pos hs0 (inv_pos.2 (Real.sqrt_pos.2 (hWQ k)))
           v₀_unit := h0
           v₁_unit := h1
           v₂_unit := h2
           past₁ := p1
           past₂ := p2 }, rfl⟩

/-- **The pairs of particles that form a black hole**: for angles `β₁, β₂ ∈ ]0, π[` (cone angles `2β₁`, `2β₂`) and a relative rapidity `η > 0`, there is a triangle if and only if `cosh η sin β₁ sin β₂ − cos β₁ cos β₂ > 1`. -/
theorem exists_iff {β₁ β₂ η : ℝ} (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    (∃ T : HoleTriangle, T.angle 1 = β₁ ∧ T.angle 2 = β₂ ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔ 1 < cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ := by
  constructor
  · rintro ⟨T, rfl, rfl, h⟩
    have := T.gott_condition
    rwa [h, neg_neg] at this
  · intro hL
    have s1 := sin_pos_of_mem_Ioo h1
    have s2 := sin_pos_of_mem_Ioo h2
    have q1 := sin_sq_add_cos_sq β₁
    have q2 := sin_sq_add_cos_sq β₂
    have hs := sinh_pos_iff.2 hη
    have hcs := cosh_sq_sub_sinh_sq η
    set S := sinh η
    set C := cosh η
    -- the vertex `v₀`, before normalisation
    set X : ℝ := -(cos β₂ * sin β₁ + sin β₂ * cos β₁ * C) with hX
    let z : 𝕄 := mink3 X (sin β₂ * S * sin β₁) (sin β₂ * S * cos β₁)
    have hz : Causal.Flat.minkQ z = (C * (sin β₁ * sin β₂) - cos β₁ * cos β₂) ^ 2 - 1 := by
      show Causal.Flat.minkQ (mink3 _ _ _) = _
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, hX]
      have e : S ^ 2 = C ^ 2 - 1 := by linarith
      linear_combination (sin β₂ ^ 2 * (sin β₁ ^ 2 + cos β₁ ^ 2)) * e - (sin β₁ ^ 2 + cos β₁ ^ 2) * q2 - q1
    have hz0 : 0 < Causal.Flat.minkQ z := by rw [hz]; nlinarith
    set c : ℝ := (√(Causal.Flat.minkQ z))⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hz0)
    have hc2 : c ^ 2 * Causal.Flat.minkQ z = 1 := by rw [hc, inv_pow, Real.sq_sqrt hz0.le, inv_mul_cancel₀ hz0.ne']
    let T : HoleTriangle :=
      { n := ![mink3 0 1 0, mink3 (sin β₂ * S) (-cos β₂) (-(sin β₂ * C)), mink3 0 (-cos β₁) (sin β₁)]
        v := ![c • z, mink3 (-1) 0 0, mink3 (-C) 0 S]
        unit := fun k => by
          fin_cases k
          · show Causal.Flat.minkQ (mink3 0 1 0) = 1
            rw [minkQ_coords]; simp
          · show Causal.Flat.minkQ (mink3 _ _ _) = 1
            rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
            linear_combination q2 + sin β₂ ^ 2 * hcs
          · show Causal.Flat.minkQ (mink3 _ _ _) = 1
            rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
            linear_combination q1
        orth := fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · show minkB (mink3 _ _ _) (c • mink3 _ _ _) = 0
            rw [minkB_smul_right, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, hX]; ring
          · show minkB (mink3 _ _ _) (c • mink3 _ _ _) = 0
            rw [minkB_smul_right, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
          · show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
            rw [minkB_coords]; simp
          · exact absurd rfl hij
          · show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
            rw [minkB_coords]; simp
          · show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
            rw [minkB_coords]; simp
          · show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
            rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
          · exact absurd rfl hij
        inside := fun k => by
          fin_cases k
          · show 0 < minkB (mink3 _ _ _) (c • mink3 _ _ _)
            rw [minkB_smul_right, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
            have : 0 < sin β₂ * S * sin β₁ := by positivity
            nlinarith [mul_pos hc0 this]
          · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
            rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
            nlinarith [mul_pos s2 hs]
          · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
            rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
            nlinarith [mul_pos s1 hs]
        v₀_unit := by
          show Causal.Flat.minkQ (c • z) = 1
          rw [Causal.Flat.minkQ_smul]; exact hc2
        v₁_unit := by
          show Causal.Flat.minkQ (mink3 _ _ _) = _
          rw [minkQ_coords]; simp
        v₂_unit := by
          show Causal.Flat.minkQ (mink3 _ _ _) = _
          rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination -hcs
        past₁ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; norm_num
        past₂ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; linarith [cosh_pos η] }
    refine ⟨T, ?_, ?_, ?_⟩
    · show arccos (-minkB (mink3 _ _ _) (mink3 0 1 0)) = β₁
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      rw [show -(-(0 * 0) + -cos β₁ * 1 + sin β₁ * 0) = cos β₁ by ring]; exact arccos_cos h1.1.le h1.2.le
    · show arccos (-minkB (mink3 0 1 0) (mink3 _ _ _)) = β₂
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      rw [show -(-(0 * (sin β₂ * S)) + 1 * -cos β₂ + 0 * -(sin β₂ * C)) = cos β₂ by ring]; exact arccos_cos h2.1.le h2.2.le
    · show minkB (mink3 _ _ _) (mink3 _ _ _) = _
      rw [minkB_coords]; simp

/-- **Two particles of the same cone angle `2β`**: Gott's condition `sin β cosh (η/2) > 1`. -/
theorem exists_iff_equal {β η : ℝ} (h : β ∈ Ioo 0 π) (hη : 0 < η) :
    (∃ T : HoleTriangle, T.angle 1 = β ∧ T.angle 2 = β ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔ 1 < sin β * cosh (η / 2) := by
  rw [exists_iff h h hη]
  have s := sin_pos_of_mem_Ioo h
  have q := sin_sq_add_cos_sq β
  have hc := cosh_pos (η / 2)
  have e : cosh η = 2 * cosh (η / 2) ^ 2 - 1 := by
    have h1 := cosh_two_mul (η / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h1
    linarith [cosh_sq_sub_sinh_sq (η / 2)]
  have key : cosh η * (sin β * sin β) - cos β * cos β - 1 = 2 * ((sin β * cosh (η / 2)) ^ 2 - 1) := by
    rw [e]; linear_combination -q
  have hp := mul_pos s hc
  constructor
  · intro h1
    by_contra hle
    push Not at hle
    nlinarith
  · intro h1; nlinarith

end PartH

section PartI

open GX.GottPair (sig tau lin)
open GX.HyphypNonPositive
open GX.SurgeryExample (isInteraction_vertex_of_three)
open GX.SurgeryCorollary (ownLt)
open GX.ConeRecutCircle (lor)
open scoped NNReal

/-! ## 10. The collision `e(Σ)` -/

namespace HoleTriangle

variable (T : HoleTriangle)

/-- **`e(Σ)`: two particles collide and form a black hole.** For every triangle, `Σ` its double, every lifted structure `B` of `Σ`, `x` the vertex of `e(Σ)`:
the singular lines through `x` are the half-lines over `v₁`, `v₂`, two massive particles of cone angles `2α₁`, `2α₂ < 2π`, in the past of `x`, and the half-line over `v₀`, a future BTZ-like line; `x` is an interaction; nothing leaves it: `I⁺(x) = ∅`, `J⁺(x) = {x}`;
and there is no closed causal curve in the regular part. The BTZ-like line is space-like: it is neither in the causal future nor in the causal past of `x`. -/
theorem collision :
    (∃ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B) ∧
      ∀ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double → IsLiftedSingularHSSurface Dbl B →
        ∀ x ∈ (Susp.O : Set (Susp Dbl)),
          B.sing = range vertex ∧
          (∀ κ : ℝ, (∀ i, i ≠ 0 → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
              C.coneAngle = 2 * T.angle i ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ¬ C.IsRegular ∧
                ∀ r : ℝ≥0, 0 < r → (B.kSuspStructure κ).IsSingLinePointVia (Susp.mk (vertex i, r)) Δ) ∧
            (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType .btzFuture ∧
              ∀ r : ℝ≥0, 0 < r → (B.kSuspStructure κ).IsSingLinePointVia (Susp.mk (vertex 0, r)) Δ) ∧
            (B.kSuspStructure κ).IsInteraction x ∧ ¬ (B.kSuspStructure κ).HasRegCCC) ∧
          (∀ r : ℝ≥0, 0 < r → ownLt B (Susp.mk (vertex 1, r)) x ∧ ownLt B (Susp.mk (vertex 2, r)) x) ∧
          B.ownChronFuture (-1) x = ∅ ∧ B.ownCausalFuture (-1) x = {x} ∧
          (∀ r : ℝ≥0, 0 < r → Susp.mk (vertex 0, r) ∉ B.ownCausalFuture (-1) x ∪ B.ownCausalPast (-1) x) ∧
          Nonempty (Susp Dbl ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨T.isSingularHSSurface.exists_lifted, fun B hB hB' x hx => ?_⟩
  have hs : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  have hm : ∀ i, vertex i ∈ B.sing := fun i => hs ▸ mem_range_self i
  have hbd : ∀ b, B.causPart b = T.double.hypPart b ∪ PhotonSides.bdPart T.double b := fun b => by rw [← hB]; rfl
  have hc0 : ∀ b, vertex 0 ∉ B.causPart b := fun b h => by
    rw [hbd] at h
    rcases h with h | h
    · exact Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart b) h (Or.inr T.vertex_zero_mem)
    · exact T.notMem_photonPart (SurgerySlice.bdPart_subset_photonPart _ b h)
  have hc1 : B.causPart true = ∅ := by
    rw [hbd, T.hypPart_true, empty_union]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have h1 := SurgerySlice.bdPart_subset_photonPart _ true hy
    rw [T.photonPart_eq] at h1
    have h2 := T.picture'.2.1.sign h1
    exact absurd (PhotonSides.bdPart_sign_unique (SurgerySlice.bdPart_subset_photonPart _ true hy) hy h2) (by decide)
  have hO : ∀ (i : Fin 3) (r : ℝ≥0), 0 < r → Susp.mk (vertex i, r) ≠ x := fun i r hr h => by
    have h2 : Susp.mk (vertex i, r) ∈ (Susp.O : Set (Susp Dbl)) := h ▸ hx
    exact hr.ne' h2
  refine ⟨hs, fun κ => ⟨fun i hi => ?_, ?_, ?_, ?_⟩, fun r hr => ⟨?_, ?_⟩, ?_, ?_, fun r hr => ?_, ⟨suspHomeoR3 homeoSph2⟩⟩
  · haveI := T.fact hi
    obtain ⟨L, _, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB' κ (hm i)
    rw [hB] at h1
    have hq : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece
      ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 (T.vertex_mem_hyp hi)).2 L inferInstance C h1)
    have hang : C.coneAngle = 2 * T.angle i :=
      (h1.coneAngle_eq (T.isApexLink hi inferInstance) (minkQ_ellLink _ _)).trans (coneAngle_ellLink _ _)
    refine ⟨L, inferInstance, C, Δ, hang, hq, ?_, fun r hr => h2 _ ⟨(vertex i, r), ⟨rfl, hr⟩, rfl⟩⟩
    rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hq, hang]
    have := (T.angle_mem hi).2
    exact (by linarith : 2 * T.angle i < 2 * π).ne
  · obtain ⟨L, _, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB' κ (hm 0)
    rw [hB] at h1
    obtain ⟨L', _, C', hC', ht⟩ := T.btzFuture
    refine ⟨L, inferInstance, C, Δ, ?_, fun r hr => h2 _ ⟨(vertex 0, r), ⟨rfl, hr⟩, rfl⟩⟩
    rw [GammaLinkCircle.hasType_iff, hC'.linkType_eq h1]; exact GammaLinkCircle.hasType_iff.1 ht
  · exact isInteraction_vertex_of_three κ (hm 0) (hm 1) (hm 2) (vertex_injective.ne (by decide))
      (vertex_injective.ne (by decide)) (vertex_injective.ne (by decide)) hx
  · rw [LiftedSingularHSStructure.bbslem_CTC_iff_reg, hB]; exact no_ccc_double T.toSideTriangle
  · show _ ∈ B.ownChronPast (-1) x
    rw [LiftedSingularHSStructure.ownChronPast_vertex hB' hx, hB]
    exact ⟨(vertex 1, r), ⟨Or.inr (T.vertex_mem_hyp (by decide)), hr⟩, rfl⟩
  · show _ ∈ B.ownChronPast (-1) x
    rw [LiftedSingularHSStructure.ownChronPast_vertex hB' hx, hB]
    exact ⟨(vertex 2, r), ⟨Or.inr (T.vertex_mem_hyp (by decide)), hr⟩, rfl⟩
  · rw [LiftedSingularHSStructure.ownChronFuture_vertex hB' hx, hB, T.hypPart_true]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨_, ⟨h, -⟩, -⟩; exact h
  · rw [LiftedSingularHSStructure.ownCausalFuture_vertex hB' hx, hc1]
    ext y
    refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
    rintro ⟨_, ⟨h, -⟩, -⟩; exact h
  · rw [LiftedSingularHSStructure.ownCausalFuture_vertex hB' hx, LiftedSingularHSStructure.ownCausalPast_vertex hB' hx]
    have key : ∀ b, Susp.mk (vertex 0, r) ∉ insert x (suspCone (B.causPart b)) := fun b h => by
      rcases h with h | h
      · exact hO 0 r hr h
      · have h1 := (LiftedSingularHSStructure.mem_suspCone_iff.1 h).2
        rw [Susp.dir_mk_of_pos (q := (vertex 0, r)) hr] at h1
        exact hc0 b h1
    exact fun h => h.elim (key _) (key _)

end HoleTriangle

/-! ## 11. Gott's pair -/

/-- **The triangle of Gott's pair** (`GX.GottPair`): `−v₁`, `−v₂` the directions of the two lines of cone angle `π` and relative rapidity `η`, `v₀` the direction of their common perpendicular. -/
def gottTriangle (η : ℝ) (hη : 0 < η) : HoleTriangle where
  n := ![mink3 0 0 1, mink3 (sinh η) (cosh η) 0, mink3 0 (-1) 0]
  v := ![mink3 0 0 1, mink3 (-1) 0 0, mink3 (-cosh η) (-sinh η) 0]
  unit k := by
    fin_cases k
    · show Causal.Flat.minkQ (mink3 _ _ _) = 1
      rw [minkQ_coords]; simp
    · show Causal.Flat.minkQ (mink3 _ _ _) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination cosh_sq_sub_sinh_sq η
    · show Causal.Flat.minkQ (mink3 _ _ _) = 1
      rw [minkQ_coords]; simp
  orth i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
         rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring)
  inside k := by
    have := sinh_pos_iff.2 hη
    fin_cases k
    · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
      rw [minkB_coords]; simp
    · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
      rw [minkB_coords]; simpa using hη
    · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
      rw [minkB_coords]; simpa using hη
  v₀_unit := by
    show Causal.Flat.minkQ (mink3 _ _ _) = 1
    rw [minkQ_coords]; simp
  v₁_unit := by
    show Causal.Flat.minkQ (mink3 _ _ _) = -1
    rw [minkQ_coords]; simp
  v₂_unit := by
    show Causal.Flat.minkQ (mink3 _ _ _) = -1
    rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination -cosh_sq_sub_sinh_sq η
  past₁ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; norm_num
  past₂ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; linarith [cosh_pos η]

section Gott

variable {η : ℝ} (hη : 0 < η)

/-- The two cone angles are `π`, and the rapidity between the sides is the relative rapidity of the lines. -/
theorem gottTriangle_angles : (gottTriangle η hη).angle 1 = π / 2 ∧ (gottTriangle η hη).angle 2 = π / 2 ∧ (gottTriangle η hη).rap = η := by
  refine ⟨?_, ?_, ?_⟩
  · show arccos (-minkB (mink3 _ _ _) (mink3 _ _ _)) = _
    rw [minkB_coords]; simp
  · show arccos (-minkB (mink3 _ _ _) (mink3 _ _ _)) = _
    rw [minkB_coords]; simp
  · show arcosh (-minkB (mink3 _ _ _) (mink3 _ _ _)) = _
    rw [minkB_coords]; simpa using arcosh_cosh hη.le

/-- **The link with `GX.GottPair.gott_pair`, on the holonomy.** For every distance `a`: the lines `ℓ₀`, `ℓ₁` of Gott's pair have the directions `−v₁`, `−v₂`; the momenta of the two particles of `Σ` are the linear parts of the half-turns `σ₀`, `σ₁` about these lines;
and the total momentum, the holonomy of the circle of photons, is the linear part of `τ₁ = σ₁σ₀`, the boost of rapidity `2η`. -/
theorem gott_holonomy (a : ℝ) :
    (∀ s : ℝ, lin η a 0 s = lin η a 0 0 - s • (gottTriangle η hη).v 1) ∧ (∀ s : ℝ, lin η a 1 s = lin η a 1 0 - s • (gottTriangle η hη).v 2) ∧
    ∀ u w : 𝕄, ((gottTriangle η hη).chg 2 0 : 𝕄 ≃ₗ[ℝ] 𝕄) (u - w) = sig η a 0 u - sig η a 0 w ∧
      ((gottTriangle η hη).chg 0 1 : 𝕄 ≃ₗ[ℝ] 𝕄) (u - w) = sig η a 1 u - sig η a 1 w ∧
      ((gottTriangle η hη).chg 2 1 : 𝕄 ≃ₗ[ℝ] 𝕄) (u - w) = tau η a 1 u - tau η a 1 w ∧
      ((gottTriangle η hη).chg 2 1 : 𝕄 ≃ₗ[ℝ] 𝕄) (u - w) = (HS.boost (d := 2) 0 (2 * η) : 𝕄 ≃ₗ[ℝ] 𝕄) (u - w) := by
  have hm : ∀ t x y : ℝ, FlatHalfCone.mvec t x y = mink3 t x y := fun _ _ _ => rfl
  have hcs := cosh_sq_sub_sinh_sq η
  have h0 : ∀ z : 𝕄, (gottTriangle η hη).σ 0 z = mink3 z.1 (z.2 0) (-z.2 1) := fun z => by
    show z - (2 * minkB (mink3 0 0 1) z) • mink3 0 0 1 = _
    rw [minkB_coords]; apply mink3_ext <;> simp; ring
  have h2 : ∀ z : 𝕄, (gottTriangle η hη).σ 2 z = mink3 z.1 (-z.2 0) (z.2 1) := fun z => by
    show z - (2 * minkB (mink3 0 (-1) 0) z) • mink3 0 (-1) 0 = _
    rw [minkB_coords]; apply mink3_ext <;> simp; ring
  have h1 : ∀ z : 𝕄, (gottTriangle η hη).σ 1 z = mink3 (cosh (2 * η) * z.1 - sinh (2 * η) * z.2 0) (sinh (2 * η) * z.1 - cosh (2 * η) * z.2 0) (z.2 1) := fun z => by
    show z - (2 * minkB (mink3 (sinh η) (cosh η) 0) z) • mink3 (sinh η) (cosh η) 0 = _
    rw [minkB_coords, cosh_two_mul, sinh_two_mul]
    apply mink3_ext
    · simp; linear_combination -(z.1) * hcs
    · simp; linear_combination -(z.2 0) * hcs
    · simp
  have hsig : ∀ (k : ℤ) (u : 𝕄), sig η a k u = mink3 (cosh (2 * k * η) * u.1 - sinh (2 * k * η) * u.2 0) (sinh (2 * k * η) * u.1 - cosh (2 * k * η) * u.2 0) (2 * k * a - u.2 1) := fun k u => by
    conv_lhs => rw [← FlatHalfCone.mvec_eta u]
    exact GottPair.sig_mvec k _ _ _
  have htau : ∀ (k : ℤ) (u : 𝕄), tau η a k u = mink3 (cosh (2 * k * η) * u.1 + sinh (2 * k * η) * u.2 0) (sinh (2 * k * η) * u.1 + cosh (2 * k * η) * u.2 0) (u.2 1 + 2 * k * a) := fun k u => by
    conv_lhs => rw [← FlatHalfCone.mvec_eta u]
    exact GottPair.tau_mvec k _ _ _
  refine ⟨fun s => ?_, fun s => ?_, fun u w => ⟨?_, ?_, ?_, ?_⟩⟩
  · show lin η a 0 s = lin η a 0 0 - s • mink3 (-1) 0 0
    rw [lin, lin, hm, hm]; apply mink3_ext <;> simp
  · show lin η a 1 s = lin η a 1 0 - s • mink3 (-cosh η) (-sinh η) 0
    rw [lin, lin, hm, hm]; apply mink3_ext <;> simp
  · show (gottTriangle η hη).σ 0 ((gottTriangle η hη).σ 2 (u - w)) = _
    rw [h0, h2, hsig, hsig]; apply mink3_ext <;> simp <;> ring
  · show (gottTriangle η hη).σ 1 ((gottTriangle η hη).σ 0 (u - w)) = _
    rw [h1, h0, hsig, hsig]; apply mink3_ext <;> simp <;> ring
  · show (gottTriangle η hη).σ 1 ((gottTriangle η hη).σ 2 (u - w)) = _
    rw [h1, h2, htau, htau]; apply mink3_ext <;> simp <;> ring
  · show (gottTriangle η hη).σ 1 ((gottTriangle η hη).σ 2 (u - w)) = _
    rw [h1, h2, HS.boost_apply]; apply mink3_ext <;> simp <;> ring

end Gott

/-- **One threshold for the two phenomena.** Two particles of cone angle `π` and relative rapidity `η`. They are the two particles of a black hole of this file if and only if Gott's flat spacetime, for a given distance `a > 0` of the lines, whatever it is, has a closed causal curve. Each holds if and only if `η ≠ 0`, and this is the
proof: a common condition, no more; no map from one to the other is given. -/
theorem black_hole_iff_hasCCC {a : ℝ} (ha : 0 < a) (η : ℝ) :
    (∃ T : HoleTriangle, T.angle 1 = π / 2 ∧ T.angle 2 = π / 2 ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔ (GottPair.str η ha).HasCCC := by
  have h1 : (∃ T : HoleTriangle, T.angle 1 = π / 2 ∧ T.angle 2 = π / 2 ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔ η ≠ 0 := by
    constructor
    · rintro ⟨T, a1, a2, h⟩ rfl
      have := T.gott_condition
      rw [a1, a2, h] at this
      simp at this
    · intro h
      rw [← cosh_abs]
      refine (exists_iff_equal ⟨by positivity, by linarith [pi_pos]⟩ (abs_pos.2 h)).2 ?_
      rw [sin_pi_div_two, one_mul, one_lt_cosh]
      have := abs_pos.2 h; positivity
  rw [h1]
  constructor
  · exact fun h => GottPair.hasCCC_of_ne_zero ha h
  · rintro h rfl; exact GottPair.noCCC_at_rest ha h

/-- **Gott's pair forms a black hole**: every relative rapidity `η > 0`. All the hypotheses of `GX.BlackHole.black_hole` at once, `H` an open disc with two points of cone angle `π`, the holonomy of its circle of photons a boost of rapidity `2η`. -/
theorem gott_black_hole {η : ℝ} (hη : 0 < η) : let T := gottTriangle η hη
    T.angle 1 = π / 2 ∧ T.angle 2 = π / 2 ∧ ∃ f : GTilde, BlackHole.Example T.double false T.D T.H T.photons f ∧ GTilde.IsHyperbolic f ∧
      (∃ g : Causal.Flat.lorentz 2, lor f = g * HS.boost (d := 2) 1 (2 * η) * g⁻¹) ∧ IsOpenDisk T.H ∧ HyphypConcl T.double T.D T.photons := by
  intro T
  obtain ⟨a1, a2, a3⟩ := gottTriangle_angles hη
  obtain ⟨f, h1, h2, ⟨g, h3⟩, h4, -, h5, -⟩ := T.black_hole
  obtain ⟨g', h6⟩ := T.momentum_boost
  refine ⟨a1, a2, f, h1, h2, ⟨g * g', ?_⟩, h4, h5⟩
  rw [h3, h6, show T.rap = η from a3]; group

/-- **The symmetric form**: `v₀ = (0, 1, 0)`, `v_± = (−cosh s, 0, ± sinh s)`, `s > 0`. The angles at `v_±` are `π/2`, and the total holonomy is a translation of length `4s`. -/
theorem symmetric_case {s : ℝ} (hs : 0 < s) : ∃ T : HoleTriangle, T.v = ![mink3 0 1 0, mink3 (-cosh s) 0 (-sinh s), mink3 (-cosh s) 0 (sinh s)] ∧
    T.angle 1 = π / 2 ∧ T.angle 2 = π / 2 ∧ T.rap = 2 * s := by
  have hcs := cosh_sq_sub_sinh_sq s
  have h0 := sinh_pos_iff.2 hs
  let T : HoleTriangle :=
    { n := ![mink3 0 1 0, mink3 (sinh s) 0 (-cosh s), mink3 (sinh s) 0 (cosh s)]
      v := ![mink3 0 1 0, mink3 (-cosh s) 0 (-sinh s), mink3 (-cosh s) 0 (sinh s)]
      unit := fun k => by
        fin_cases k <;> (show Causal.Flat.minkQ (mink3 _ _ _) = 1; rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; nlinarith)
      orth := fun i j hij => by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | (show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
             rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring)
      inside := fun k => by
        have := mul_pos h0 (cosh_pos s)
        fin_cases k <;> (show 0 < minkB (mink3 _ _ _) (mink3 _ _ _); rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; nlinarith)
      v₀_unit := by show Causal.Flat.minkQ (mink3 _ _ _) = 1; rw [minkQ_coords]; simp
      v₁_unit := by show Causal.Flat.minkQ (mink3 _ _ _) = -1; rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination -hcs
      v₂_unit := by show Causal.Flat.minkQ (mink3 _ _ _) = -1; rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination -hcs
      past₁ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; linarith [cosh_pos s]
      past₂ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; linarith [cosh_pos s] }
  refine ⟨T, rfl, ?_, ?_, ?_⟩
  · show arccos (-minkB (mink3 _ _ _) (mink3 _ _ _)) = _
    rw [minkB_coords]; simp
  · show arccos (-minkB (mink3 _ _ _) (mink3 _ _ _)) = _
    rw [minkB_coords]; simp
  · show arcosh (-minkB (mink3 _ _ _) (mink3 _ _ _)) = _
    rw [← arcosh_cosh (show 0 ≤ 2 * s by linarith), minkB_coords, cosh_two_mul]
    congr 1
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring

end PartI

end GX.GottHole
