import GX.BBS.ScatterPairAngle
import GX.BBS.GottBlackHole

/-!
# Two particles: one number decides

Target `T-gx-two-particle-table` (research target, no ledger label). Source: `lectures/particles`, Chapter 6,
`thm:pair-table`; statements in `campaign/T-gx-two-particle-table/statements.lean`. 0 `sorry`, standard axioms only.

> Let Δ = cosh η sin β₁ sin β₂ − cos β₁ cos β₂. There is one triangle τ as above, up to isometry […]. (1) If Δ < 1 and
> β₁ + β₂ > π, v₀ is future and time-like: one massive particle leaves. Its angle is 2γ, with cos γ = Δ and 0 < γ < π.
> (2) If Δ < 1 and β₁ + β₂ < π, v₀ is past and time-like […] (3) If Δ > 1, v₀ is space-like […]. (4) If Δ = 1, v₀ is
> light-like […]. It is future if β₁ + β₂ > π, and past if β₁ + β₂ < π. If β₁ + β₂ = π, then Δ > 1.

`v₁`, `v₂` are past vectors with `⟨v_i | v_i⟩ = −1` and `⟨v₁ | v₂⟩ = −cosh η`, `η > 0`: two particles of angles `2β₁`,
`2β₂`, which arrive with the relative rapidity `η`. `β₁, β₂ ∈ ]0, π[`.

## Main declarations (namespace `GX.PairTable`, except where it is said)

* `IsPairTriangle T β₁ β₂ η`: the triangle `T` (`GX.HSTri.SideTriangle`) has these `v₁`, `v₂`, and the angles `β₁`, `β₂`
  there. Nothing is asked of `v₀`; only its half-line has a meaning.
* `isPairTriangle`, `IsPairTriangle.unique`: **there is one, and only one up to an isometry** of `ℝ^{1,2}`, for all `β₁`,
  `β₂`, `η`.
* `IsPairTriangle.table`, **the theorem**: the cases (1) to (4), on any such triangle, and `Δ > 1` if `β₁ + β₂ = π`.
* `pair_table`, **the same for given particles**: which of the four kinds of triangles exists. It contains
  `GX.HSTri.HSTriangle.exists_iff` (one particle leaves), `GX.HypTriangle.exists_iff` (three particles on one side),
  `GX.GottHole.exists_iff` (a black hole, already in the library) and `exists_lightlike_iff` (`Δ = 1`).
* `GX.HSTri.HSTriangle.cos_angle_zero`, `GX.HypTriangle.cos_angle_zero`: the third angle. `IsPairTriangle.gram`: the one
  formula behind them and behind `GX.GottHole.HoleTriangle.cosh_rap_eq`, `−⟨n₁ | n₂⟩ = Δ`, with no condition on `v₀`.
* `existsUnique_threshold`: if `β₁ + β₂ ≠ π`, `Δ = 1` for one rapidity `η₀`, `Δ < 1` below and `Δ > 1` above.
* `IsPairTriangle.angle_total`: in case (1), the real angle of the total momentum of the two particles is the cone angle
  `2γ` of the one which leaves.
* `example_lightlike`: `270°`, `270°`, and `90°`, `90°`, with `cosh η = 3`: the two kinds of case (4).

**The proof.** In the frame `(v₂, e, n₀)`, `v₁ = cosh η v₂ + sinh η e`, the normals have coordinates which depend on
`β₁`, `β₂`, `η` only, and `v₀`, orthogonal to `n₁` and `n₂`, is known up to a factor. Then `⟨v₀ | v₀⟩ = k (Δ² − 1)` and
`⟨v₀ | v₂⟩ = −k' (cosh η sin β₁ cos β₂ + cos β₁ sin β₂)` with `k, k' > 0`. The sign of the last number, for `Δ ≤ 1`, is
in `GX.BBS.ScatterPairAngle`.

## Hypothesis checklist

| the text | here |
|---|---|
| `β₁, β₂ ∈ ]0, π[`, `η > 0` | ✓; for a given triangle `β_i ∈ ]0, π[` is proved (`angles_mem`), and so is `η ≠ 0` (`exists_rapidity`) |
| « one triangle, up to isometry » | ✓ an isometry of `ℝ^{1,2}`, which sends `v₂`, past, to `v₂'`, past; it may reverse the orientation |
| `v₀` future, past, time-like, light-like, space-like | ✓ `(T.v 0).1`, `minkQ (T.v 0)` |
| « a boost of rapidity `2ℓ`, `cosh ℓ = Δ` » | ✓ the distance `ℓ` of the two sides; the boost is `GX.GottHole.HoleTriangle.momentum_boost` |
| « `v₀` is a light-like end », « `2τ` is causal and attracting », « nothing leaves » | ✗ not here, see SCOPE |

## SCOPE (disclosed)

* **(a) Triangles, not spheres.** The doubles are in the library in cases (1) (`GX.HSTri.HSTriangle.interaction`), (2)
  (`GX.Thierry.example_hypDouble_neg`) and (3) (`GX.GottHole.HoleTriangle.collision`). In case (4) `T.double` is a singular
  `HS²`-structure on the sphere with three singular points (`GX.HSTri.SideTriangle.double`, `ncard_sing`); that the link of
  the light-like vertex is an end (an extreme hole if it is future, a cusp if it is past) is not proved here.
* **(b)** That a sphere with these two incoming particles and one other singular point is the double of a triangle is
  not claimed.
* **(c)** In case (4) the total momentum is parabolic: `GX.Scatter.pair_parabolic`. That it is the product of the two
  symmetries of `τ` is by hand.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `pairTriangle` is the triangle of
`GX.GottHole.exists_iff`, reflected.
-/

noncomputable section

open Set Real
open GX.HSTri
open Causal.Flat (minkB IsFutureTimelike IsFutureCausal)

namespace GX.PairTable

local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The triangles of two particles -/

/-- **A triangle of two particles.** `T` is a triangle with its sides on time-like planes, whose vertices `v₁`, `v₂`
are past unit time-like vectors, with the angles `β₁`, `β₂` there, and `⟨v₁ | v₂⟩ = −cosh η`. Nothing is asked of the
third vertex `v₀`, whose length has no meaning: only its half-line is used. -/
structure IsPairTriangle (T : SideTriangle) (β₁ β₂ η : ℝ) : Prop where
  v₁_unit : Causal.Flat.minkQ (T.v 1) = -1
  v₂_unit : Causal.Flat.minkQ (T.v 2) = -1
  past₁ : (T.v 1).1 < 0
  past₂ : (T.v 2).1 < 0
  angle₁ : T.angle 1 = β₁
  angle₂ : T.angle 2 = β₂
  rapidity : minkB (T.v 1) (T.v 2) = -cosh η

/-- A non-zero causal vector is future iff its product with a past time-like vector is positive. -/
theorem time_sign {x v : 𝕄} (hx : x ≠ 0) (hQ : Causal.Flat.minkQ x ≤ 0) (hv : Causal.Flat.minkQ v = -1) (hv1 : v.1 < 0) :
    (0 < minkB x v → 0 < x.1) ∧ (minkB x v < 0 → x.1 < 0) := by
  have hF : IsFutureTimelike (-v) :=
    ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, hv]; norm_num⟩
  have hB : ∀ y : 𝕄, minkB y (-v) = -minkB y v := fun y => by
    rw [Causal.Flat.minkB_comm, Causal.Flat.minkB_neg_left, Causal.Flat.minkB_comm]
  have h1 : 0 ≤ x.1 → minkB x (-v) < 0 := fun h => Causal.Flat.minkB_neg_of_future ⟨h, hQ⟩ hx hF
  have h2 : x.1 ≤ 0 → minkB (-x) (-v) < 0 := fun h => Causal.Flat.minkB_neg_of_future
    ⟨by rw [Prod.fst_neg]; linarith, by rwa [Causal.Flat.minkQ_neg]⟩ (neg_ne_zero.2 hx) hF
  rw [hB] at h1
  rw [hB, Causal.Flat.minkB_neg_left, neg_neg] at h2
  exact ⟨fun h => by by_contra hc; linarith [h2 (not_lt.1 hc)], fun h => by by_contra hc; linarith [h1 (not_lt.1 hc)]⟩

namespace IsPairTriangle

variable {T T' : SideTriangle} {β₁ β₂ η : ℝ}

theorem angles_mem (h : IsPairTriangle T β₁ β₂ η) : β₁ ∈ Ioo 0 π ∧ β₂ ∈ Ioo 0 π :=
  ⟨h.angle₁ ▸ T.angle_mem h.v₁_unit, h.angle₂ ▸ T.angle_mem h.v₂_unit⟩

/-- **The frame** `(v₂, e, n₀)`, where `v₁ = cosh η v₂ + sinh η e`. -/
theorem frame (h : IsPairTriangle T β₁ β₂ η) (hη : 0 < η) :
    IsOrthoFrame2 (T.v 2) ((sinh η)⁻¹ • (T.v 1 - cosh η • T.v 2)) (T.n 0) := by
  have hS := (sinh_pos_iff.2 hη).ne'
  have hcs := cosh_sq_sub_sinh_sq η
  have u1 : minkB (T.v 1) (T.v 1) = -1 := by rw [← Causal.Flat.minkQ_eq_minkB, h.v₁_unit]
  have u2 : minkB (T.v 2) (T.v 2) = -1 := by rw [← Causal.Flat.minkQ_eq_minkB, h.v₂_unit]
  have k := h.rapidity
  have k' : minkB (T.v 2) (T.v 1) = -cosh η := by rw [Causal.Flat.minkB_comm]; exact k
  have o1 : minkB (T.v 1) (T.n 0) = 0 := by rw [Causal.Flat.minkB_comm]; exact T.orth 1 0 (by decide)
  have o2 : minkB (T.v 2) (T.n 0) = 0 := by rw [Causal.Flat.minkB_comm]; exact T.orth 2 0 (by decide)
  refine ⟨u2, ?_, by rw [← Causal.Flat.minkQ_eq_minkB, T.unit], ?_, o2, ?_⟩
  · simp only [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_sub_right, u1, u2, k, k']
    field_simp
    linear_combination hcs
  · simp only [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right, u2, k']; ring
  · simp only [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_sub_left, o1, o2]; ring

/-- **The coordinates in the frame** of the normals and of the third vertex, `c = ⟨n₀ | v₀⟩ > 0`. -/
theorem coordinates (h : IsPairTriangle T β₁ β₂ η) (hη : 0 < η) :
    let e := (sinh η)⁻¹ • (T.v 1 - cosh η • T.v 2)
    (minkB (T.n 1) (T.v 2) = 0 ∧ minkB (T.n 1) e = sin β₂ ∧ minkB (T.n 1) (T.n 0) = -cos β₂) ∧
    (minkB (T.n 2) (T.v 2) = sin β₁ * sinh η ∧ minkB (T.n 2) e = -(cosh η * sin β₁) ∧
      minkB (T.n 2) (T.n 0) = -cos β₁) ∧
    (sin β₂ * minkB (T.v 0) e = cos β₂ * minkB (T.n 0) (T.v 0) ∧
      sin β₁ * (sinh η * minkB (T.v 0) (T.v 2) + cosh η * minkB (T.v 0) e) = -cos β₁ * minkB (T.n 0) (T.v 0)) := by
  intro e
  obtain ⟨hβ₁, hβ₂⟩ := h.angles_mem
  have s1 := sin_pos_of_mem_Ioo hβ₁
  have s2 := sin_pos_of_mem_Ioo hβ₂
  have q1 := sin_sq_add_cos_sq β₁
  have q2 := sin_sq_add_cos_sq β₂
  have hS := sinh_pos_iff.2 hη
  have hcs := cosh_sq_sub_sinh_sq η
  have F := h.frame hη
  have c1 : minkB (T.n 2) (T.n 0) = -cos β₁ := by
    rw [← h.angle₁, T.cos_angle h.v₁_unit (j := 2) (j' := 0) (by decide) (by decide) (by decide), neg_neg]
  have c2 : minkB (T.n 1) (T.n 0) = -cos β₂ := by
    rw [← h.angle₂, T.cos_angle h.v₂_unit (j := 1) (j' := 0) (by decide) (by decide) (by decide), neg_neg]
  have o12 : minkB (T.n 1) (T.v 2) = 0 := T.orth 2 1 (by decide)
  have o21 : minkB (T.n 2) (T.v 1) = 0 := T.orth 1 2 (by decide)
  have o10 : minkB (T.n 1) (T.v 0) = 0 := T.orth 0 1 (by decide)
  have o20 : minkB (T.n 2) (T.v 0) = 0 := T.orth 0 2 (by decide)
  have u : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
  have e1 : minkB (T.n 1) e = (sinh η)⁻¹ * minkB (T.n 1) (T.v 1) := by
    simp only [e, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right, o12]; ring
  have e2 : minkB (T.n 2) e = -((sinh η)⁻¹ * cosh η * minkB (T.n 2) (T.v 2)) := by
    simp only [e, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right, o21]; ring
  have p1 : 0 < minkB (T.n 1) e := by rw [e1]; exact mul_pos (inv_pos.2 hS) (T.inside 1)
  have p2 := T.inside 2
  have g1 : minkB (T.n 1) e = sin β₂ := by
    have := F.minkB_eq (T.n 1) (T.n 1)
    rw [u, o12, c2] at this
    change 1 = _ + minkB (T.n 1) e * minkB (T.n 1) e + _ at this
    nlinarith
  have g2 : minkB (T.n 2) (T.v 2) = sin β₁ * sinh η := by
    have := F.minkB_eq (T.n 2) (T.n 2)
    rw [u, c1] at this
    change 1 = _ + minkB (T.n 2) e * minkB (T.n 2) e + _ at this
    rw [e2] at this
    have h3 : minkB (T.n 2) (T.v 2) ^ 2 = (sin β₁ * sinh η) ^ 2 := by
      have hS' := hS.ne'
      field_simp at this
      nlinarith
    exact (pow_left_inj₀ p2.le (mul_pos s1 hS).le two_ne_zero).1 h3
  have g3 : minkB (T.n 2) e = -(cosh η * sin β₁) := by rw [e2, g2]; field_simp
  refine ⟨⟨o12, g1, c2⟩, ⟨g2, g3, c1⟩, ?_, ?_⟩
  · have := F.minkB_eq (T.n 1) (T.v 0)
    rw [o10, o12, c2, Causal.Flat.minkB_comm (T.v 0) (T.n 0)] at this
    change 0 = _ + minkB (T.n 1) e * minkB (T.v 0) e + _ at this
    rw [g1] at this; linarith
  · have := F.minkB_eq (T.n 2) (T.v 0)
    rw [o20, g2, c1, Causal.Flat.minkB_comm (T.v 0) (T.n 0)] at this
    change 0 = _ + minkB (T.n 2) e * minkB (T.v 0) e + _ at this
    rw [g3] at this; linarith

/-- **The law of cosines**: `−⟨n₁ | n₂⟩ = Δ`, the number of the two particles. -/
theorem gram (h : IsPairTriangle T β₁ β₂ η) (hη : 0 < η) : -minkB (T.n 1) (T.n 2) = Scatter.Dl η β₁ β₂ := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, -⟩ := h.coordinates hη
  rw [(h.frame hη).minkB_eq, a1, a2, a3, b2, b3, Scatter.Dl]; ring

/-- **The third vertex**: its square and its time, up to positive factors. -/
theorem vertex (h : IsPairTriangle T β₁ β₂ η) (hη : 0 < η) :
    (∃ k, 0 < k ∧ Causal.Flat.minkQ (T.v 0) = k * (Scatter.Dl η β₁ β₂ ^ 2 - 1)) ∧
      ∃ k, 0 < k ∧ minkB (T.v 0) (T.v 2) = -(k * (cos β₂ * sin β₁ * cosh η + sin β₂ * cos β₁)) := by
  obtain ⟨-, -, d1, d2⟩ := h.coordinates hη
  obtain ⟨hβ₁, hβ₂⟩ := h.angles_mem
  have s1 := sin_pos_of_mem_Ioo hβ₁
  have s2 := sin_pos_of_mem_Ioo hβ₂
  have q1 := sin_sq_add_cos_sq β₁
  have q2 := sin_sq_add_cos_sq β₂
  have hS := sinh_pos_iff.2 hη
  have hcs := cosh_sq_sub_sinh_sq η
  have hc := T.inside 0
  have hQ := (h.frame hη).minkB_eq (T.v 0) (T.v 0)
  rw [← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm (T.v 0) (T.n 0)] at hQ
  set c := minkB (T.n 0) (T.v 0)
  set x := minkB (T.v 0) ((sinh η)⁻¹ • (T.v 1 - cosh η • T.v 2))
  set a := minkB (T.v 0) (T.v 2)
  have hx : x = cos β₂ * c / sin β₂ := by rw [eq_div_iff s2.ne']; linarith
  have ha : a = -(c / (sin β₁ * sin β₂ * sinh η) * (cos β₂ * sin β₁ * cosh η + sin β₂ * cos β₁)) := by
    rw [hx] at d2
    field_simp at d2 ⊢
    linarith
  refine ⟨⟨(c / (sin β₁ * sin β₂ * sinh η)) ^ 2, by positivity, ?_⟩, _, by positivity, ha⟩
  rw [hQ, ha, hx, Scatter.Dl]
  field_simp
  have e1 : sinh η ^ 2 = cosh η ^ 2 - 1 := by linarith
  have e2 : cos β₁ ^ 2 = 1 - sin β₁ ^ 2 := by linarith
  have e3 : cos β₂ ^ 2 = 1 - sin β₂ ^ 2 := by linarith
  ring_nf
  simp only [e1, e2, e3]
  ring

theorem v₀_ne (T : SideTriangle) : T.v 0 ≠ 0 := fun h => by
  have := T.inside 0
  rw [h, Causal.Flat.minkB_zero_right] at this
  exact lt_irrefl _ this

end IsPairTriangle

/-- Two past vertices of a triangle are at a distance `η > 0`. -/
theorem exists_rapidity (T : SideTriangle) (h1 : Causal.Flat.minkQ (T.v 1) = -1) (h2 : Causal.Flat.minkQ (T.v 2) = -1)
    (p1 : (T.v 1).1 < 0) (p2 : (T.v 2).1 < 0) : ∃ η, 0 < η ∧ minkB (T.v 1) (T.v 2) = -cosh η := by
  have u1 : minkB (T.v 1) (T.v 1) = -1 := by rw [← Causal.Flat.minkQ_eq_minkB, h1]
  have u2 : minkB (T.v 2) (T.v 2) = -1 := by rw [← Causal.Flat.minkQ_eq_minkB, h2]
  set κ := minkB (T.v 1) (T.v 2) with hκ
  have hκ0 : κ < 0 := by
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · linarith [(time_sign (fun h => by rw [h] at p1; exact lt_irrefl _ p1) (by rw [h1]; norm_num) h2 p2).1 hc]
    · have hF : IsFutureTimelike (-T.v 2) :=
        ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, h2]; norm_num⟩
      have := Causal.Flat.minkB_neg_of_future (z := -T.v 1) ⟨by rw [Prod.fst_neg]; linarith, by
        rw [Causal.Flat.minkQ_neg, h1]; norm_num⟩ (neg_ne_zero.2 fun h => by rw [h] at p1; exact lt_irrefl _ p1) hF
      rw [minkB_neg_neg, ← hκ, ← hc] at this
      exact lt_irrefl _ this
  have ho : minkB (T.v 1 + κ • T.v 2) (T.v 2) = 0 := by
    rw [Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, u2, ← hκ]; ring
  have hne : T.v 1 + κ • T.v 2 ≠ 0 := fun h => by
    have h3 := T.inside 1
    have h4 : minkB (T.n 1) (T.v 1 + κ • T.v 2) = minkB (T.n 1) (T.v 1) := by
      rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, T.orth 2 1 (by decide)]; ring
    rw [← h4, h, Causal.Flat.minkB_zero_right] at h3
    exact lt_irrefl _ h3
  have h5 := minkQ_pos_of_orth h2 ho hne
  rw [Causal.Flat.minkQ_eq_minkB] at h5
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, u1, u2, ← hκ, Causal.Flat.minkB_comm (T.v 2) (T.v 1)] at h5
  have h6 : 1 < -κ := by nlinarith
  exact ⟨arcosh (-κ), arcosh_pos h6, by rw [cosh_arcosh h6.le, neg_neg]⟩

/-! ## 2. The table -/

/-- For `β₁ + β₂ = π` and `η > 0`, `Δ > 1`. -/
theorem one_lt_of_sum_eq_pi {β₁ β₂ η : ℝ} (h1 : β₁ ∈ Ioo 0 π) (hη : 0 < η) (hs : β₁ + β₂ = π) :
    1 < Scatter.Dl η β₁ β₂ := by
  obtain rfl : β₂ = π - β₁ := by linarith
  have s1 := sin_pos_of_mem_Ioo h1
  rw [Scatter.Dl, sin_pi_sub, cos_pi_sub]
  nlinarith [sin_sq_add_cos_sq β₁, mul_pos (mul_pos s1 s1) (sub_pos.2 (one_lt_cosh.2 hη.ne'))]

theorem Dl_comm (η β₁ β₂ : ℝ) : Scatter.Dl η β₁ β₂ = Scatter.Dl η β₂ β₁ := by
  rw [Scatter.Dl, Scatter.Dl]; ring

/-- **The table of two particles.** Let `τ` be a triangle of two particles of half-angles `β₁`, `β₂` and relative
rapidity `η > 0`, let `v₀` be its third vertex, and `Δ = cosh η sin β₁ sin β₂ − cos β₁ cos β₂`. Then `Δ > −1`, and:
(1) if `Δ < 1` and `β₁ + β₂ > π`, `v₀` is time-like and future, and the angle `γ` there has `cos γ = Δ`, `0 < γ < π`;
(2) if `Δ < 1` and `β₁ + β₂ < π`, the same with `v₀` past;
(3) if `Δ > 1`, `v₀` is space-like, and the two sides which meet there are at the distance `ℓ > 0`, `cosh ℓ = Δ`;
(4) if `Δ = 1`, `v₀` is light-like, future if `β₁ + β₂ > π`, and past if `β₁ + β₂ < π`;
(5) if `β₁ + β₂ = π`, then `Δ > 1`. So every case is in the table. -/
theorem IsPairTriangle.table {T : SideTriangle} {β₁ β₂ η : ℝ} (h : IsPairTriangle T β₁ β₂ η) (hη : 0 < η) :
    -1 < Scatter.Dl η β₁ β₂ ∧
    (Scatter.Dl η β₁ β₂ < 1 → π < β₁ + β₂ → Causal.Flat.minkQ (T.v 0) < 0 ∧ 0 < (T.v 0).1 ∧
      T.angle 0 ∈ Ioo 0 π ∧ cos (T.angle 0) = Scatter.Dl η β₁ β₂) ∧
    (Scatter.Dl η β₁ β₂ < 1 → β₁ + β₂ < π → Causal.Flat.minkQ (T.v 0) < 0 ∧ (T.v 0).1 < 0 ∧
      T.angle 0 ∈ Ioo 0 π ∧ cos (T.angle 0) = Scatter.Dl η β₁ β₂) ∧
    (1 < Scatter.Dl η β₁ β₂ → 0 < Causal.Flat.minkQ (T.v 0) ∧
      ∃ ℓ, 0 < ℓ ∧ cosh ℓ = Scatter.Dl η β₁ β₂ ∧ -minkB (T.n 1) (T.n 2) = cosh ℓ) ∧
    (Scatter.Dl η β₁ β₂ = 1 → Causal.Flat.minkQ (T.v 0) = 0 ∧ (π < β₁ + β₂ → 0 < (T.v 0).1) ∧
      (β₁ + β₂ < π → (T.v 0).1 < 0)) ∧
    (β₁ + β₂ = π → 1 < Scatter.Dl η β₁ β₂) := by
  obtain ⟨hβ₁, hβ₂⟩ := h.angles_mem
  have hm := Scatter.neg_one_lt_Dl (η := η) hβ₁ hβ₂
  obtain ⟨⟨k, hk, hQ⟩, k', hk', hB⟩ := h.vertex hη
  have hg := h.gram hη
  have hne := IsPairTriangle.v₀_ne T
  have hfut : Scatter.Dl η β₁ β₂ ≤ 1 → Causal.Flat.minkQ (T.v 0) ≤ 0 → π < β₁ + β₂ → 0 < (T.v 0).1 :=
    fun hΔ hq hs => (time_sign hne hq h.v₂_unit h.past₂).1 (by
      have := Scatter.sign_neg hβ₂ hβ₁ (by linarith) (by rwa [Dl_comm])
      rw [hB]; nlinarith)
  have hpast : Scatter.Dl η β₁ β₂ ≤ 1 → Causal.Flat.minkQ (T.v 0) ≤ 0 → β₁ + β₂ < π → (T.v 0).1 < 0 :=
    fun hΔ hq hs => (time_sign hne hq h.v₂_unit h.past₂).2 (by
      have := Scatter.sign_pos hβ₂ hβ₁ (by linarith) (by rwa [Dl_comm])
      rw [hB]; nlinarith)
  have hneg : Scatter.Dl η β₁ β₂ < 1 → Causal.Flat.minkQ (T.v 0) < 0 := fun hΔ => by
    rw [hQ]; exact mul_neg_of_pos_of_neg hk (by nlinarith)
  have hang : Scatter.Dl η β₁ β₂ < 1 → T.angle 0 ∈ Ioo 0 π ∧ cos (T.angle 0) = Scatter.Dl η β₁ β₂ := fun hΔ => by
    have e : T.angle 0 = arccos (Scatter.Dl η β₁ β₂) := by rw [← hg]; rfl
    rw [e]
    exact ⟨⟨arccos_pos.2 hΔ, arccos_lt_pi.2 hm⟩, cos_arccos hm.le hΔ.le⟩
  refine ⟨hm, fun hΔ hs => ⟨hneg hΔ, hfut hΔ.le (hneg hΔ).le hs, hang hΔ⟩,
    fun hΔ hs => ⟨hneg hΔ, hpast hΔ.le (hneg hΔ).le hs, hang hΔ⟩, fun hΔ => ⟨by rw [hQ]; exact mul_pos hk (by nlinarith),
      arcosh (Scatter.Dl η β₁ β₂), arcosh_pos hΔ, cosh_arcosh hΔ.le, by rw [cosh_arcosh hΔ.le, hg]⟩, fun hΔ => ?_,
    one_lt_of_sum_eq_pi hβ₁ hη⟩
  have h0 : Causal.Flat.minkQ (T.v 0) = 0 := by rw [hQ, hΔ]; ring
  exact ⟨h0, hfut hΔ.le h0.le, hpast hΔ.le h0.le⟩

/-! ## 3. There is one triangle, up to an isometry -/

/-- The triangle of the two particles, in the frame of the first one. -/
def pairTriangle {β₁ β₂ η : ℝ} (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) : SideTriangle where
  n := ![mink3 0 1 0, mink3 (sin β₂ * sinh η) (-cos β₂) (sin β₂ * cosh η), mink3 0 (-cos β₁) (-sin β₁)]
  v := ![mink3 (-(cos β₂ * sin β₁ + sin β₂ * cos β₁ * cosh η)) (sin β₂ * sinh η * sin β₁) (-(sin β₂ * sinh η * cos β₁)),
    mink3 (-1) 0 0, mink3 (-cosh η) 0 (-sinh η)]
  unit k := by
    have q1 := sin_sq_add_cos_sq β₁
    have q2 := sin_sq_add_cos_sq β₂
    have hcs := cosh_sq_sub_sinh_sq η
    fin_cases k
    · show Causal.Flat.minkQ (mink3 0 1 0) = 1
      rw [minkQ_coords]; simp
    · show Causal.Flat.minkQ (mink3 _ _ _) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      linear_combination q2 + sin β₂ ^ 2 * hcs
    · show Causal.Flat.minkQ (mink3 _ _ _) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      linear_combination q1
  orth i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
    · show minkB (mink3 _ _ _) (mink3 _ _ _) = 0
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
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
  inside k := by
    have s1 := sin_pos_of_mem_Ioo h1
    have s2 := sin_pos_of_mem_Ioo h2
    have hS := sinh_pos_iff.2 hη
    fin_cases k
    · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      nlinarith [mul_pos (mul_pos s2 hS) s1]
    · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      nlinarith [mul_pos s2 hS]
    · show 0 < minkB (mink3 _ _ _) (mink3 _ _ _)
      rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      nlinarith [mul_pos s1 hS]

/-- **There is a triangle** for all the half-angles `β₁, β₂ ∈ ]0, π[` and every `η > 0`. -/
theorem isPairTriangle {β₁ β₂ η : ℝ} (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    IsPairTriangle (pairTriangle h1 h2 hη) β₁ β₂ η where
  v₁_unit := by
    show Causal.Flat.minkQ (mink3 _ _ _) = _
    rw [minkQ_coords]; simp
  v₂_unit := by
    show Causal.Flat.minkQ (mink3 _ _ _) = _
    rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    linear_combination -(cosh_sq_sub_sinh_sq η)
  past₁ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; norm_num
  past₂ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; linarith [cosh_pos η]
  angle₁ := by
    show arccos (-minkB (mink3 _ _ _) (mink3 0 1 0)) = β₁
    rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    rw [show -(-(0 * 0) + -cos β₁ * 1 + -sin β₁ * 0) = cos β₁ by ring]; exact arccos_cos h1.1.le h1.2.le
  angle₂ := by
    show arccos (-minkB (mink3 0 1 0) (mink3 _ _ _)) = β₂
    rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    rw [show -(-(0 * (sin β₂ * sinh η)) + 1 * -cos β₂ + 0 * (sin β₂ * cosh η)) = cos β₂ by ring]
    exact arccos_cos h2.1.le h2.2.le
  rapidity := by
    show minkB (mink3 _ _ _) (mink3 _ _ _) = _
    rw [minkB_coords]; simp

/-- **There is only one**: two triangles with the same `β₁`, `β₂`, `η` are sent one to the other by an isometry of
`ℝ^{1,2}`, vertex to vertex (for the third one, half-line to half-line) and side to side. The isometry may reverse
the orientation; it keeps the future, since it sends `v₂`, past, to `v₂'`, past. -/
theorem IsPairTriangle.unique {T T' : SideTriangle} {β₁ β₂ η : ℝ} (h : IsPairTriangle T β₁ β₂ η)
    (h' : IsPairTriangle T' β₁ β₂ η) (hη : 0 < η) :
    ∃ A : 𝕄 ≃ₗ[ℝ] 𝕄, (∀ x y, minkB (A x) (A y) = minkB x y) ∧ (∀ k, A (T.n k) = T'.n k) ∧
      A (T.v 1) = T'.v 1 ∧ A (T.v 2) = T'.v 2 ∧ ∃ c : ℝ, 0 < c ∧ A (T.v 0) = c • T'.v 0 := by
  have F := h.frame hη
  have F' := h'.frame hη
  have hS := (sinh_pos_iff.2 hη).ne'
  obtain ⟨hβ₁, hβ₂⟩ := h.angles_mem
  have s1 := (sin_pos_of_mem_Ioo hβ₁).ne'
  have s2 := (sin_pos_of_mem_Ioo hβ₂).ne'
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, d1, d2⟩ := h.coordinates hη
  obtain ⟨⟨a1', a2', a3'⟩, ⟨b1', b2', b3'⟩, d1', d2'⟩ := h'.coordinates hη
  have key : ∀ x x' : 𝕄, minkB x (T.v 2) = minkB x' (T'.v 2) →
      minkB x ((sinh η)⁻¹ • (T.v 1 - cosh η • T.v 2)) = minkB x' ((sinh η)⁻¹ • (T'.v 1 - cosh η • T'.v 2)) →
      minkB x (T.n 0) = minkB x' (T'.n 0) → (F.toLin.symm.trans F'.toLin) x = x' := fun x x' e1 e2 e3 => by
    have : F.toLin.symm x = F'.toLin.symm x' := by
      show mink3 _ _ _ = mink3 _ _ _
      rw [e1, e2, e3]
    rw [LinearEquiv.trans_apply, this, LinearEquiv.apply_symm_apply]
  have hv2 : (F.toLin.symm.trans F'.toLin) (T.v 2) = T'.v 2 :=
    key _ _ (F.aa.trans F'.aa.symm) (F.ae₁.trans F'.ae₁.symm) (F.ae₂.trans F'.ae₂.symm)
  have he := key _ _ (F.e₁a.trans F'.e₁a.symm) (F.e₁e₁.trans F'.e₁e₁.symm) (F.e₁e₂.trans F'.e₁e₂.symm)
  refine ⟨F.toLin.symm.trans F'.toLin, fun x y => ?_, fun k => ?_, ?_, hv2, ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, F'.minkB_toLin, ← F.minkB_toLin,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · fin_cases k
    · exact key _ _ (F.e₂a.trans F'.e₂a.symm) (F.e₂e₁.trans F'.e₂e₁.symm) (F.e₂e₂.trans F'.e₂e₂.symm)
    · exact key _ _ (a1.trans a1'.symm) (a2.trans a2'.symm) (a3.trans a3'.symm)
    · exact key _ _ (b1.trans b1'.symm) (b2.trans b2'.symm) (b3.trans b3'.symm)
  · rw [map_smul, map_sub, map_smul, hv2] at he
    exact sub_left_injective (smul_right_injective 𝕄 (inv_ne_zero hS) he)
  · have hc := T.inside 0
    have hc' := T'.inside 0
    refine ⟨minkB (T.n 0) (T.v 0) / minkB (T'.n 0) (T'.v 0), div_pos hc hc', ?_⟩
    set c := minkB (T.n 0) (T.v 0)
    set c' := minkB (T'.n 0) (T'.v 0)
    have x1 : minkB (T.v 0) ((sinh η)⁻¹ • (T.v 1 - cosh η • T.v 2)) = c / c' *
        minkB (T'.v 0) ((sinh η)⁻¹ • (T'.v 1 - cosh η • T'.v 2)) := by
      have e1 := eq_div_of_mul_eq s2 ((mul_comm _ _).trans d1)
      have e2 := eq_div_of_mul_eq s2 ((mul_comm _ _).trans d1')
      rw [e1, e2]; field_simp
    refine key _ _ ?_ (by rw [Causal.Flat.minkB_smul_left]; exact x1) ?_
    · rw [x1] at d2
      rw [Causal.Flat.minkB_smul_left]
      have e3 : sin β₁ * sinh η * minkB (T.v 0) (T.v 2) = sin β₁ * sinh η * (c / c' * minkB (T'.v 0) (T'.v 2)) := by
        have e4 : c / c' * c' = c := div_mul_cancel₀ _ hc'.ne'
        linear_combination d2 - c / c' * d2' + cos β₁ * e4
      exact mul_left_cancel₀ (mul_ne_zero s1 hS) e3
    · rw [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_comm (T'.v 0), Causal.Flat.minkB_comm (T.v 0)]
      exact (div_mul_cancel₀ _ hc'.ne').symm

/-! ## 4. The four kinds of triangles -/

/-- The third vertex may be replaced by a vector of the same half-line. -/
def scale (T : SideTriangle) {c : ℝ} (hc : 0 < c) : SideTriangle where
  n := T.n
  v := ![c • T.v 0, T.v 1, T.v 2]
  unit := T.unit
  orth i j hij := by
    fin_cases i
    · show minkB (T.n j) (c • T.v 0) = 0
      rw [Causal.Flat.minkB_smul_right, T.orth 0 j hij, mul_zero]
    · exact T.orth 1 j hij
    · exact T.orth 2 j hij
  inside i := by
    fin_cases i
    · show 0 < minkB (T.n 0) (c • T.v 0)
      rw [Causal.Flat.minkB_smul_right]; exact mul_pos hc (T.inside 0)
    · exact T.inside 1
    · exact T.inside 2

/-- A time-like vector can be made a unit one. -/
theorem exists_unit {x : 𝕄} (hx : Causal.Flat.minkQ x < 0) : ∃ c : ℝ, 0 < c ∧ Causal.Flat.minkQ (c • x) = -1 := by
  have h : 0 < -Causal.Flat.minkQ x := by linarith
  refine ⟨(√(-Causal.Flat.minkQ x))⁻¹, inv_pos.2 (sqrt_pos.2 h), ?_⟩
  rw [Causal.Flat.minkQ_smul, inv_pow, sq_sqrt h.le, inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]

section Kinds

variable {β₁ β₂ η : ℝ}

/-- **One particle leaves.** For `β₁, β₂ ∈ ]0, π[` and `η > 0`, there is a triangle of `HS²` with one future time-like
vertex and two past ones, with the angles `β₁`, `β₂` at the last two, which are at the distance `η`, iff
`β₁ + β₂ > π` and `Δ < 1`. -/
theorem _root_.GX.HSTri.HSTriangle.exists_iff (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    (∃ T : HSTriangle, T.angle 1 = β₁ ∧ T.angle 2 = β₂ ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔
      π < β₁ + β₂ ∧ cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ < 1 := by
  have eD : cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ = Scatter.Dl η β₁ β₂ := by rw [Scatter.Dl]; ring
  rw [eD]
  constructor
  · rintro ⟨T, e1, e2, e3⟩
    have h : IsPairTriangle T.toSideTriangle β₁ β₂ η := ⟨T.v_unit 1, T.v_unit 2, T.past₁, T.past₂, e1, e2, e3⟩
    obtain ⟨hm, -, t2, t3, t4, t5⟩ := h.table hη
    have q := T.v_unit 0
    have f := T.future
    have hΔ : Scatter.Dl η β₁ β₂ < 1 := by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hc | hc
      · linarith [(t3 hc).1]
      · linarith [(t4 hc.symm).1]
    refine ⟨?_, hΔ⟩
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · linarith [(t2 hΔ hc).2.1]
    · linarith [t5 hc]
  · rintro ⟨hs, hΔ⟩
    have h := isPairTriangle h1 h2 hη
    obtain ⟨q, f, -⟩ := (h.table hη).2.1 hΔ hs
    obtain ⟨c, hc, hu⟩ := exists_unit q
    exact ⟨{ toSideTriangle := scale (pairTriangle h1 h2 hη) hc
             v_unit := fun i => by
              fin_cases i
              · exact hu
              · exact h.v₁_unit
              · exact h.v₂_unit
             future := by
              show 0 < (c • (pairTriangle h1 h2 hη).v 0).1
              exact mul_pos hc f
             past₁ := h.past₁
             past₂ := h.past₂ }, h.angle₁, h.angle₂, h.rapidity⟩

/-- **The third angle** of such a triangle. -/
theorem _root_.GX.HSTri.HSTriangle.cos_angle_zero (T : HSTriangle) :
    cos (T.angle 0) = -minkB (T.v 1) (T.v 2) * (sin (T.angle 1) * sin (T.angle 2)) - cos (T.angle 1) * cos (T.angle 2) := by
  obtain ⟨η, hη, e⟩ : ∃ η, 0 < η ∧ minkB (T.v 1) (T.v 2) = -cosh η := exists_rapidity T.toSideTriangle
    (T.v_unit 1) (T.v_unit 2) T.past₁ T.past₂
  have h : IsPairTriangle T.toSideTriangle (T.angle 1) (T.angle 2) η :=
    ⟨T.v_unit 1, T.v_unit 2, T.past₁, T.past₂, rfl, rfl, e⟩
  rw [T.cos_angle (T.v_unit 0) (j := 1) (j' := 2) (by decide) (by decide) (by decide), h.gram hη, e, Scatter.Dl]; ring

/-- The antipodal triangle of a hyperbolic triangle, whose three vertices are past. -/
def negHyp (t : HypTriangle) : SideTriangle where
  n k := -t.n k
  v k := -t.v k
  unit k := by rw [Causal.Flat.minkQ_neg]; exact t.unit k
  orth i j h := by rw [minkB_neg_neg]; exact t.n_v i j h
  inside i := by rw [minkB_neg_neg]; exact t.v_inside i

theorem negHyp_angle (t : HypTriangle) (i : Fin 3) : (negHyp t).angle i = t.α i := by
  show arccos (-minkB (-t.n (i + 1)) (-t.n (i + 2))) = _
  rw [minkB_neg_neg, t.gram i, neg_neg, arccos_cos (t.α_pos i).le (t.α_lt_pi i).le]

theorem negHyp_isPairTriangle (t : HypTriangle) (e : minkB (t.v 1) (t.v 2) = -cosh η) :
    IsPairTriangle (negHyp t) (t.α 1) (t.α 2) η where
  v₁_unit := (Causal.Flat.minkQ_neg _).trans (t.v_unit 1)
  v₂_unit := (Causal.Flat.minkQ_neg _).trans (t.v_unit 2)
  past₁ := by show (-t.v 1).1 < 0; rw [Prod.fst_neg]; linarith [t.v_fst_pos 1]
  past₂ := by show (-t.v 2).1 < 0; rw [Prod.fst_neg]; linarith [t.v_fst_pos 2]
  angle₁ := negHyp_angle t 1
  angle₂ := negHyp_angle t 2
  rapidity := (minkB_neg_neg _ _).trans e

/-- **Three particles on one side.** For `β₁, β₂ ∈ ]0, π[` and `η > 0`, there is a triangle of `ℍ²` with the angles
`β₁`, `β₂` at two vertices which are at the distance `η`, iff `β₁ + β₂ < π` and `Δ < 1`. -/
theorem _root_.GX.HypTriangle.exists_iff (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    (∃ t : HypTriangle, t.α 1 = β₁ ∧ t.α 2 = β₂ ∧ minkB (t.v 1) (t.v 2) = -cosh η) ↔
      β₁ + β₂ < π ∧ cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ < 1 := by
  have eD : cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ = Scatter.Dl η β₁ β₂ := by rw [Scatter.Dl]; ring
  rw [eD]
  constructor
  · rintro ⟨t, rfl, rfl, e⟩
    obtain ⟨hm, t1, -, t3, t4, t5⟩ := (negHyp_isPairTriangle t e).table hη
    have q : Causal.Flat.minkQ ((negHyp t).v 0) = -1 := (Causal.Flat.minkQ_neg _).trans (t.v_unit 0)
    have f : ((negHyp t).v 0).1 < 0 := by show (-t.v 0).1 < 0; rw [Prod.fst_neg]; linarith [t.v_fst_pos 0]
    have hΔ : Scatter.Dl η (t.α 1) (t.α 2) < 1 := by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hc | hc
      · linarith [(t3 hc).1]
      · linarith [(t4 hc.symm).1]
    refine ⟨?_, hΔ⟩
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · linarith [(t1 hΔ hc).2.1]
    · linarith [t5 hc.symm]
  · rintro ⟨hs, hΔ⟩
    have h := isPairTriangle h1 h2 hη
    obtain ⟨q, f, hang, -⟩ := (h.table hη).2.2.1 hΔ hs
    obtain ⟨c, hc, hu⟩ := exists_unit q
    set T := scale (pairTriangle h1 h2 hη) hc with hT
    have u : ∀ i, Causal.Flat.minkQ (T.v i) = -1 := fun i => by
      fin_cases i
      · exact hu
      · exact h.v₁_unit
      · exact h.v₂_unit
    have hp : ∀ i, (T.v i).1 < 0 := fun i => by
      fin_cases i
      · show (c • (pairTriangle h1 h2 hη).v 0).1 < 0
        exact mul_neg_of_pos_of_neg hc f
      · exact h.past₁
      · exact h.past₂
    have s1 := sin_pos_of_mem_Ioo h1
    have s2 := sin_pos_of_mem_Ioo h2
    have hS := sinh_pos_iff.2 hη
    refine ⟨{ α := T.angle
              n := fun k => -T.n k
              v := fun k => -T.v k
              α_pos := fun i => (T.angle_mem (u i)).1
              α_lt_pi := fun i => (T.angle_mem (u i)).2
              unit := fun k => by rw [Causal.Flat.minkQ_neg]; exact T.unit k
              gram := fun i => by
                rw [minkB_neg_neg, T.cos_angle (u i) (j := i + 1) (j' := i + 2) (by revert i; decide)
                  (by revert i; decide) (by revert i; decide), neg_neg]
              v_unit := fun i => by rw [Causal.Flat.minkQ_neg]; exact u i
              v_fst_pos := fun i => by rw [Prod.fst_neg]; linarith [hp i]
              v_orth₁ := fun i => by rw [minkB_neg_neg]; exact T.orth i (i + 1) (by revert i; decide)
              v_orth₂ := fun i => by rw [minkB_neg_neg]; exact T.orth i (i + 2) (by revert i; decide)
              v_inside := fun i => by rw [minkB_neg_neg]; exact T.inside i
              orient := ?_ }, h.angle₁, h.angle₂, (minkB_neg_neg _ _).trans h.rapidity⟩
    show vol3 (-mink3 0 1 0) (-mink3 (sin β₂ * sinh η) (-cos β₂) (sin β₂ * cosh η)) (-mink3 0 (-cos β₁) (-sin β₁)) < 0
    rw [vol3_eq]
    simp only [Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply, mink3_fst, mink3_snd_zero, mink3_snd_one]
    nlinarith [mul_pos (mul_pos s1 s2) hS]

/-- **The third angle** of a hyperbolic triangle, from two angles and the side between them. -/
theorem _root_.GX.HypTriangle.cos_angle_zero (t : HypTriangle) :
    cos (t.α 0) = -minkB (t.v 1) (t.v 2) * (sin (t.α 1) * sin (t.α 2)) - cos (t.α 1) * cos (t.α 2) := by
  have hp : ∀ i, (-t.v i).1 < 0 := fun i => by rw [Prod.fst_neg]; linarith [t.v_fst_pos i]
  obtain ⟨η, hη, e⟩ : ∃ η, 0 < η ∧ minkB (-t.v 1) (-t.v 2) = -cosh η := exists_rapidity (negHyp t)
    ((Causal.Flat.minkQ_neg _).trans (t.v_unit 1)) ((Causal.Flat.minkQ_neg _).trans (t.v_unit 2)) (hp 1) (hp 2)
  rw [minkB_neg_neg] at e
  have h := (negHyp_isPairTriangle t e).gram hη
  have h' : minkB ((negHyp t).n 1) ((negHyp t).n 2) = minkB (t.n 1) (t.n 2) := minkB_neg_neg _ _
  have g : minkB (t.n 1) (t.n 2) = -cos (t.α 0) := t.gram 0
  rw [h', g, neg_neg] at h
  rw [h, e, Scatter.Dl]; ring

/-- **The third vertex on a circle of light.** There is a triangle of the two particles whose third vertex is light-like
and future iff `β₁ + β₂ > π` and `Δ = 1`, and one whose third vertex is light-like and past iff `β₁ + β₂ < π` and `Δ = 1`. -/
theorem exists_lightlike_iff (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    ((∃ T, IsPairTriangle T β₁ β₂ η ∧ Causal.Flat.minkQ (T.v 0) = 0 ∧ 0 < (T.v 0).1) ↔
      π < β₁ + β₂ ∧ cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ = 1) ∧
    ((∃ T, IsPairTriangle T β₁ β₂ η ∧ Causal.Flat.minkQ (T.v 0) = 0 ∧ (T.v 0).1 < 0) ↔
      β₁ + β₂ < π ∧ cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ = 1) := by
  have eD : cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ = Scatter.Dl η β₁ β₂ := by rw [Scatter.Dl]; ring
  rw [eD]
  have key : ∀ T, IsPairTriangle T β₁ β₂ η → Causal.Flat.minkQ (T.v 0) = 0 → Scatter.Dl η β₁ β₂ = 1 := fun T h q => by
    obtain ⟨hm, t1, t2, t3, -, t5⟩ := h.table hη
    rcases lt_trichotomy (Scatter.Dl η β₁ β₂) 1 with hc | hc | hc
    · rcases lt_trichotomy (β₁ + β₂) π with hs | hs | hs
      · linarith [(t2 hc hs).1]
      · linarith [t5 hs]
      · linarith [(t1 hc hs).1]
    · exact hc
    · linarith [(t3 hc).1]
  have hT := isPairTriangle h1 h2 hη
  refine ⟨⟨fun ⟨T, h, q, f⟩ => ?_, fun ⟨hs, hΔ⟩ => ?_⟩, ⟨fun ⟨T, h, q, f⟩ => ?_, fun ⟨hs, hΔ⟩ => ?_⟩⟩
  · have hΔ := key T h q
    obtain ⟨-, -, -, -, t4, t5⟩ := h.table hη
    refine ⟨?_, hΔ⟩
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · linarith [(t4 hΔ).2.2 hc]
    · linarith [t5 hc]
  · obtain ⟨-, -, -, -, t4, -⟩ := hT.table hη
    exact ⟨_, hT, (t4 hΔ).1, (t4 hΔ).2.1 hs⟩
  · have hΔ := key T h q
    obtain ⟨-, -, -, -, t4, t5⟩ := h.table hη
    refine ⟨?_, hΔ⟩
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · linarith [(t4 hΔ).2.1 hc]
    · linarith [t5 hc.symm]
  · obtain ⟨-, -, -, -, t4, -⟩ := hT.table hη
    exact ⟨_, hT, (t4 hΔ).1, (t4 hΔ).2.2 hs⟩

/-- **The threshold.** If `β₁ + β₂ ≠ π`, `Δ = 1` for one and only one `η₀ > 0`; `Δ < 1` iff `η < η₀`, so `Δ > 1` iff
`η > η₀`. -/
theorem existsUnique_threshold (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hs : β₁ + β₂ ≠ π) :
    ∃! η₀, 0 < η₀ ∧ ∀ η, 0 < η → (Scatter.Dl η β₁ β₂ < 1 ↔ η < η₀) ∧ (Scatter.Dl η β₁ β₂ = 1 ↔ η = η₀) := by
  have s1 := sin_pos_of_mem_Ioo h1
  have s2 := sin_pos_of_mem_Ioo h2
  have hp := mul_pos s1 s2
  have hc : 1 < (1 + cos β₁ * cos β₂) / (sin β₁ * sin β₂) := by
    rw [lt_div_iff₀ hp]
    have h3 : cos (β₁ + β₂) ≠ -1 := fun h => by
      have h4 : cos (β₁ + β₂ - π) = 1 := by rw [cos_sub_pi, h, neg_neg]
      have h5 := (cos_eq_one_iff_of_lt_of_lt (by linarith [h1.1, h2.1, pi_pos]) (by linarith [h1.2, h2.2, pi_pos])).1 h4
      exact hs (by linarith)
    have h6 := lt_of_le_of_ne (neg_one_le_cos (β₁ + β₂)) h3.symm
    rw [cos_add] at h6; linarith
  set η₀ := arcosh ((1 + cos β₁ * cos β₂) / (sin β₁ * sin β₂)) with hη₀
  have h0 : 0 < η₀ := arcosh_pos hc
  have e0 : cosh η₀ * (sin β₁ * sin β₂) = 1 + cos β₁ * cos β₂ := by
    rw [hη₀, cosh_arcosh hc.le, div_mul_cancel₀ _ hp.ne']
  have hD : ∀ η, Scatter.Dl η β₁ β₂ - 1 = (cosh η - cosh η₀) * (sin β₁ * sin β₂) := fun η => by
    rw [Scatter.Dl]; linear_combination e0
  have hlt : ∀ η, 0 < η → (Scatter.Dl η β₁ β₂ < 1 ↔ η < η₀) := fun η hη => by
    have h3 : (cosh η - cosh η₀) * (sin β₁ * sin β₂) < 0 ↔ cosh η - cosh η₀ < 0 :=
      ⟨fun h => neg_of_mul_neg_left h hp.le, fun h => mul_neg_of_neg_of_pos h hp⟩
    rw [← sub_neg, hD, h3, sub_neg, cosh_lt_cosh, abs_of_pos hη, abs_of_pos h0]
  have heq : ∀ η, 0 < η → (Scatter.Dl η β₁ β₂ = 1 ↔ η = η₀) := fun η hη => by
    rw [← sub_eq_zero, hD, mul_eq_zero, or_iff_left hp.ne', sub_eq_zero]
    exact ⟨fun h => cosh_strictMonoOn.injOn hη.le h0.le h, fun h => by rw [h]⟩
  refine ⟨η₀, ⟨h0, fun η hη => ⟨hlt η hη, heq η hη⟩⟩, fun η' ⟨h', H⟩ => ?_⟩
  exact (heq η' h').1 ((H η' h').2.2 rfl)

/-- **The table, for given particles.** Let `β₁, β₂ ∈ ]0, π[`, `η > 0`, and `Δ = cosh η sin β₁ sin β₂ − cos β₁ cos β₂`.
There is a triangle with the angles `β₁`, `β₂` at two past vertices at the distance `η`, and
(1) a future time-like third vertex iff `Δ < 1` and `β₁ + β₂ > π`: one particle leaves;
(2) a past time-like third vertex iff `Δ < 1` and `β₁ + β₂ < π`: a third particle arrives (the triangle of `ℍ²` is the
antipodal one);
(3) a space-like third vertex iff `Δ > 1`: a black hole;
(4) a light-like third vertex, future iff `Δ = 1` and `β₁ + β₂ > π`, past iff `Δ = 1` and `β₁ + β₂ < π`.
For every `β₁`, `β₂`, `η` one and only one of these five conditions holds. -/
theorem pair_table (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    let Δ := cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂
    ((∃ T : HSTriangle, T.angle 1 = β₁ ∧ T.angle 2 = β₂ ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔ π < β₁ + β₂ ∧ Δ < 1) ∧
    ((∃ t : HypTriangle, t.α 1 = β₁ ∧ t.α 2 = β₂ ∧ minkB (t.v 1) (t.v 2) = -cosh η) ↔ β₁ + β₂ < π ∧ Δ < 1) ∧
    ((∃ T : GottHole.HoleTriangle, T.angle 1 = β₁ ∧ T.angle 2 = β₂ ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔ 1 < Δ) ∧
    ((∃ T, IsPairTriangle T β₁ β₂ η ∧ Causal.Flat.minkQ (T.v 0) = 0 ∧ 0 < (T.v 0).1) ↔ π < β₁ + β₂ ∧ Δ = 1) ∧
    ((∃ T, IsPairTriangle T β₁ β₂ η ∧ Causal.Flat.minkQ (T.v 0) = 0 ∧ (T.v 0).1 < 0) ↔ β₁ + β₂ < π ∧ Δ = 1) ∧
    (1 < Δ ∨ (β₁ + β₂ ≠ π ∧ Δ ≤ 1)) := by
  intro Δ
  refine ⟨HSTriangle.exists_iff h1 h2 hη, HypTriangle.exists_iff h1 h2 hη, GottHole.exists_iff h1 h2 hη,
    (exists_lightlike_iff h1 h2 hη).1, (exists_lightlike_iff h1 h2 hη).2, ?_⟩
  rcases lt_or_ge 1 Δ with h | h
  · exact Or.inl h
  · refine Or.inr ⟨fun hs => ?_, h⟩
    have h3 := one_lt_of_sum_eq_pi h1 hη hs
    have eD : Δ = Scatter.Dl η β₁ β₂ := by rw [Scatter.Dl]; ring
    rw [← eD] at h3
    exact absurd h3 (not_lt.2 h)

/-- **The particle which leaves has the total momentum of the two which arrive**: in case (1), the real angle of
`δ⁻¹ P̃₁ P̃₂`, where `P̃_i` is the lift of the turn of angle `2β_i` around `−v_i`, is twice the angle of the triangle at `v₀`. -/
theorem IsPairTriangle.angle_total {T : SideTriangle} (h : IsPairTriangle T β₁ β₂ η) (hη : 0 < η)
    (hs : π < β₁ + β₂) (hΔ : Scatter.Dl η β₁ β₂ < 1) {P₁ P₂ : GTilde}
    (hP₁ : Scatter.IsTurnLift (-T.v 1) (2 * β₁) P₁) (hP₂ : Scatter.IsTurnLift (-T.v 2) (2 * β₂) P₂) :
    GTilde.angle (Scatter.total [P₁, P₂]) = 2 * T.angle 0 := by
  obtain ⟨hβ₁, hβ₂⟩ := h.angles_mem
  rw [(Scatter.pair_elliptic (by rw [minkB_neg_neg, h.rapidity, neg_neg]) hP₁ hP₂ hβ₁ hβ₂ hs hΔ).2.2.1, ← h.gram hη]
  rfl

/-- **Instances.** Two particles of angle `270°` and `cosh η = 3`: the third vertex is light-like and future. Two
particles of angle `90°`, `cosh η = 3`: it is light-like and past. -/
theorem example_lightlike :
    (∃ T, IsPairTriangle T (3 * π / 4) (3 * π / 4) (arcosh 3) ∧ Causal.Flat.minkQ (T.v 0) = 0 ∧ 0 < (T.v 0).1) ∧
    ∃ T, IsPairTriangle T (π / 4) (π / 4) (arcosh 3) ∧ Causal.Flat.minkQ (T.v 0) = 0 ∧ (T.v 0).1 < 0 := by
  have h0 : (0 : ℝ) < arcosh 3 := arcosh_pos (by norm_num)
  have hc : cosh (arcosh 3) = 3 := cosh_arcosh (by norm_num)
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hm := Scatter.three_quarters_mem
  have hm' : π / 4 ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  refine ⟨(exists_lightlike_iff hm hm h0).1.2 ⟨by linarith [pi_pos], ?_⟩,
    (exists_lightlike_iff hm' hm' h0).2.2 ⟨by linarith [pi_pos], ?_⟩⟩
  · rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four, hc]
    linear_combination h2 / 2
  · rw [sin_pi_div_four, cos_pi_div_four, hc]
    linear_combination h2 / 2

end Kinds

end GX.PairTable
