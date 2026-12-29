import GX.BBS.PhotonCircles
import GX.BTZ.Holonomy
import Causal.Flat.Achronal
import Causal.Flat.Cosmological

/-!
# The signed count of triangles of the hyperbolic plane

Target `T-btz-surj-signed-count` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 8). A step towards the
surjectivity of `papers/btz/legacy/labeled/BTZ_1.tex` § 4.2 (`btzprop:surjective`), which is not proved here. It prepares a proof without citation of

> The marked representation $\rho_L : \Gamma\rightarrow \GG$ is thus the holonomy of a unique marked finite volume complete hyperbolic surface with exactly
> $s$ cusps (l.1159)

and takes the place of the « ideal triangulation of $\rho_L\backslash \mathbb K$ » of l.1190. The text has no such statement: this is a lemma of the plan.

A point of `ℋ` is a vector of `𝕄`, an ideal point is a light-like vector, a triangle is the cone over it (`triCone v`, `v : Fin 3 → 𝕄`), and its orientation is
the sign of `det(v 0, v 1, v 2)` (`GX.vol3`).

* **The count**, `count_eq`. Let `V : ι → Fin 3 → 𝕄` be a family of triangles, the vertices in the closed future cone and not zero (`Vertices`), locally
  finite in `ℋ` (`LocFin`), whose oriented sides cancel in pairs (`Cancels V τ`). For `x, y ∈ ℋ` on no side of the family (`OffSides`),
  `count V x = count V y`, where `count V x = ∑ᶠ i, cnt (V i) x`, `cnt = ±1` over the triangle and `0` elsewhere. `exists_degree`: the constant.
* **The covering**, `exists_mem_triCone`: if the count is not `0` at one point, the triangles cover `ℋ`. `count_ne_zero_of_sign`: it is not `0` when all the
  triangles have one orientation.
* **Points on no side** are dense in `ℋ`: `exists_offSides`, `exists_offSides_of_countable`.
* **A group**, `exists_degree_orbit`: `Γ → SO₀(1, 2)`, the triangles `γ·W t`, `(γ, t) ∈ Γ × T`, and for each side `e` of a `W t` an element `g e` that sends it,
  reversed, to the side `σ e` (`SidePairing`), `σ` a permutation of the sides: if the family is locally finite there is a degree `d`, and if `d ≠ 0` the translates cover `ℋ`.
* **Locally finite**: `locFin_orbit` (one triangle at a time, `T` finite), and `locFin_of_proper`: for `Γ` proper on `ℋ`, it is enough that the orbit of each
  ideal vertex, as a light-like vector, stays away from `0`. No stabilizer and no horoball is used.
* **Near an ideal vertex**, `strip_count`: `A ≠ 1` fixes the light-like `u`, `o ∈ ℋ`; in a small horoball of `u`, over a point on no side, the triangles `(Aⁿo, Aⁿ⁺ᵏo, u)`, `n ∈ ℤ`, are
  `k·sign det(u, o, Ao)`. `count_comp`: the count over `x` is that of a part of the family that has all the triangles over `x`.

## The proof

The crossing number of the side `(a, b)` with the segment `[x, y]` is the difference of `[det(x, y, b) > 0]` and `[det(x, y, a) > 0]` if `x`, `y` are on two
sides of the plane of `a`, `b`, and `0` if not. It changes its sign with the side, asks nothing of the vertices, and is `0` if the side does not meet
the segment (`exists_mem_of_crossing_ne_zero`). For one triangle, `cnt y − cnt x = −∑ crossings` (`cnt_sub_cnt`), a finite check on signs. Finitely many triangles meet
`[x, y]`; `x`, `y` are moved off the planes of their sides, and the sum of the crossings is its own opposite by `τ`. Flat triangles are allowed.

## Hypothesis checklist

| the title | here |
|---|---|
| locally finite | ✓ `LocFin`, in `ℋ` only, nothing at the ideal points |
| geodesic triangles, ideal vertices | ✓ `Vertices`; ⚠ weakened: a vertex in `I⁺(0)` is any vector of the ray, and flat triangles are allowed, two vertices may be equal |
| the oriented edges cancel in pairs | ✓ `Cancels`; ⚠ weakened: up to a positive factor at each end (an ideal vertex is a ray), and `τ` is any permutation, not an involution |
| « generic »: off countably many planes | ⚠ weakened: on no side. The planes of the sides are not excluded |
| constant | ✓ `count_eq`, `exists_degree` |

## Instances

* `Farey.instance_farey`: `SL₂(ℤ)` and one triangle, two ideal vertices and one in `I⁺(0)`, that is a third of the ideal triangle `0, 1, ∞`. The ideal side is paired with itself, the two others
  with each other. All the hypotheses hold, `d ≠ 0`, and the translates cover `ℋ`. By hand, `d = −2`, for `−1` acts as `1`.
* `Farey.instance_strip`: `strip_count` for `(1 1; 0 1)`, for each `k`: there are points of `ℋ` where the count is `−k`.

## SCOPE (disclosed)

* (a) Nothing is said here of an admissible `ρ`. The bound below of the orbits of the `uⱼ`, for `locFin_of_proper`, is for `T-btz-surj-cusp-orbits`; the polygon of the relator, its
  `SidePairing`, and that near `uⱼ` only the triangles `(cⱼⁿo, cⱼⁿ⁻¹o, uⱼ)` count, for `count_comp`, are for `T-btz-surj-cusp-cover`.
* (b) `count` is a `finsum`: under `LocFin` it is a finite sum at each point of `ℋ` (`LocFin.finite_mem`); without it its value may mean nothing.
* (c) On a side the count is not constant: the triangles are closed. The points on a side are excluded, not treated.
* (d) `exists_mem_triCone` may give a flat triangle.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology
open Function hiding graph mem_graph
open Causal.Flat
open scoped MatrixGroups

namespace SignedCount

/-! ## § 1 Triangles, their sides, their signed count -/

/-- The cone over the triangle of vertices `v 0`, `v 1`, `v 2`: the combinations with coefficients `≥ 0`. -/
def triCone (v : Fin 3 → Causal.Minkowski 2) : Set (Causal.Minkowski 2) :=
  {z | ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ z = r • v 0 + s • v 1 + t • v 2}

/-- The cone over the side `[a, b]`. -/
def sideCone (a b : Causal.Minkowski 2) : Set (Causal.Minkowski 2) :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • a + t • b}

/-- **One triangle over the point `x`**, counted with its orientation: `1` or `−1`, the sign of `det(v 0, v 1, v 2)`, if `x` is over the triangle, `0` if it is
not. A flat triangle counts for `0`. -/
noncomputable def cnt (v : Fin 3 → Causal.Minkowski 2) (x : Causal.Minkowski 2) : ℤ :=
  open Classical in if x ∈ triCone v then (SignType.sign (vol3 (v 0) (v 1) (v 2)) : ℤ) else 0

variable {ι : Type*}

/-- **The signed count** of the triangles of the family over `x`. -/
noncomputable def count (V : ι → Fin 3 → Causal.Minkowski 2) (x : Causal.Minkowski 2) : ℤ := ∑ᶠ i, cnt (V i) x

/-- `x` is on no side of the family. -/
def OffSides (V : ι → Fin 3 → Causal.Minkowski 2) (x : Causal.Minkowski 2) : Prop :=
  ∀ i k, x ∉ sideCone (V i k) (V i (k + 1))

/-- The vertices are points of `ℋ`, or ideal points: vectors of the closed future cone, not zero. -/
def Vertices (V : ι → Fin 3 → Causal.Minkowski 2) : Prop := ∀ i k, V i k ≠ 0 ∧ IsFutureCausal (V i k)

/-- **Locally finite in `ℋ`**: each point of `ℋ` has a neighbourhood in `ℋ` that meets finitely many triangles. Nothing is asked at the ideal points. -/
def LocFin (V : ι → Fin 3 → Causal.Minkowski 2) : Prop :=
  ∀ x ∈ graph (hyperboloid 2), ∃ U ∈ 𝓝 x, {i | (triCone (V i) ∩ (U ∩ graph (hyperboloid 2))).Nonempty}.Finite

/-- **The oriented sides cancel in pairs**, `τ` being the pairing: the side `τ e` is the side `e` with the opposite orientation, as a side of rays. The side
`(i, k)` goes from `V i k` to `V i (k + 1)`. -/
def Cancels (V : ι → Fin 3 → Causal.Minkowski 2) (τ : Equiv.Perm (ι × Fin 3)) : Prop :=
  ∀ e, (∃ r : ℝ, 0 < r ∧ V (τ e).1 (τ e).2 = r • V e.1 (e.2 + 1)) ∧ ∃ s : ℝ, 0 < s ∧ V (τ e).1 ((τ e).2 + 1) = s • V e.1 e.2

/-! ## § 2 The determinant -/

section Det

variable (a b c x y : Causal.Minkowski 2) (r s : ℝ)

theorem vol3_cycle : vol3 a b c = vol3 b c a := by rw [vol3_eq, vol3_eq]; ring
theorem vol3_swap : vol3 b a c = -vol3 a b c := by rw [vol3_eq, vol3_eq]; ring
theorem vol3_smul_mid : vol3 a (r • b) c = r * vol3 a b c := by rw [vol3_eq, vol3_eq]; simp; ring
theorem vol3_smul_right : vol3 a b (r • c) = r * vol3 a b c := by rw [vol3_eq, vol3_eq]; simp; ring
theorem vol3_add_right : vol3 a b (x + y) = vol3 a b x + vol3 a b y := by simp only [vol3_eq, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
theorem vol3_self_left : vol3 a a c = 0 := by rw [vol3_eq]; ring
theorem vol3_self_right : vol3 a b b = 0 := by rw [vol3_eq]; ring
theorem vol3_self_outer : vol3 a b a = 0 := by rw [vol3_eq]; ring

/-- Cramer's rule. -/
theorem cramer : vol3 a b c • x = vol3 b c x • a + vol3 c a x • b + vol3 a b x • c := by
  apply mink3_ext <;> simp [vol3_eq] <;> ring

/-- The intersection of the plane of `x`, `y` and of the plane of `a`, `b`, computed in two ways. -/
theorem cross_cross : vol3 x y b • a - vol3 x y a • b = vol3 a b x • y - vol3 a b y • x := by
  apply mink3_ext <;> simp [vol3_eq] <;> ring

theorem vol3_mul_vol3 : vol3 a b c * vol3 x y a = vol3 c a x * vol3 a b y - vol3 a b x * vol3 c a y := by
  simp only [vol3_eq]; ring

theorem continuous_vol3 : Continuous fun z => vol3 a b z := by
  simp only [vol3_eq]; fun_prop

variable {a b c x y}

/-- The coordinates of a combination. -/
theorem vol3_comb {r s t : ℝ} (h : x = r • a + s • b + t • c) :
    vol3 b c x = r * vol3 a b c ∧ vol3 c a x = s * vol3 a b c ∧ vol3 a b x = t * vol3 a b c := by
  subst h
  refine ⟨?_, ?_, ?_⟩ <;> simp [vol3_eq] <;> ring

end Det

/-- `x` is over a triangle that is not flat when its three coordinates are `≥ 0`. -/
theorem mem_triCone_iff {v : Fin 3 → Causal.Minkowski 2} (hD : vol3 (v 0) (v 1) (v 2) ≠ 0) {x : Causal.Minkowski 2} :
    x ∈ triCone v ↔ 0 ≤ vol3 (v 1) (v 2) x / vol3 (v 0) (v 1) (v 2) ∧ 0 ≤ vol3 (v 2) (v 0) x / vol3 (v 0) (v 1) (v 2) ∧
      0 ≤ vol3 (v 0) (v 1) x / vol3 (v 0) (v 1) (v 2) := by
  constructor
  · rintro ⟨r, s, t, hr, hs, ht, h⟩
    obtain ⟨h1, h2, h3⟩ := vol3_comb h
    rw [h1, h2, h3, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD]
    exact ⟨hr, hs, ht⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, _, _, h1, h2, h3, ?_⟩
    have h := cramer (v 0) (v 1) (v 2) x
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← h, inv_smul_smul₀ hD]

theorem sideCone_subset (v : Fin 3 → Causal.Minkowski 2) (k : Fin 3) : sideCone (v k) (v (k + 1)) ⊆ triCone v := by
  rintro z ⟨s, t, hs, ht, rfl⟩
  fin_cases k
  · exact ⟨s, t, 0, hs, ht, le_rfl, by simp⟩
  · exact ⟨0, s, t, le_rfl, hs, ht, by simp⟩
  · exact ⟨t, 0, s, ht, le_rfl, hs, by simp [add_comm]⟩

theorem cnt_of_notMem {v : Fin 3 → Causal.Minkowski 2} {x : Causal.Minkowski 2} (h : x ∉ triCone v) : cnt v x = 0 := if_neg h

theorem cnt_of_mem {v : Fin 3 → Causal.Minkowski 2} {x : Causal.Minkowski 2} (h : x ∈ triCone v) :
    cnt v x = (SignType.sign (vol3 (v 0) (v 1) (v 2)) : ℤ) := if_pos h

theorem cnt_of_flat {v : Fin 3 → Causal.Minkowski 2} (hD : vol3 (v 0) (v 1) (v 2) = 0) (x : Causal.Minkowski 2) : cnt v x = 0 := by
  rw [cnt, hD]; simp

/-- Off the sides, the signed count of one triangle is locally constant. -/
theorem cnt_eventually_eq {v : Fin 3 → Causal.Minkowski 2} {x : Causal.Minkowski 2} (hx : ∀ k, x ∉ sideCone (v k) (v (k + 1))) :
    ∀ᶠ z in 𝓝 x, cnt v z = cnt v x := by
  by_cases hD : vol3 (v 0) (v 1) (v 2) = 0
  · exact Eventually.of_forall fun z => by rw [cnt_of_flat hD, cnt_of_flat hD]
  have hc : ∀ a b, ContinuousAt (fun z => vol3 a b z / vol3 (v 0) (v 1) (v 2)) x := fun a b =>
    ((continuous_vol3 a b).div_const _).continuousAt
  by_cases h : x ∈ triCone v
  · obtain ⟨r, s, t, hr, hs, ht, he⟩ := h
    obtain ⟨h1, h2, h3⟩ := vol3_comb he
    have hr' : 0 < r := hr.lt_of_ne fun h0 => hx 1 ⟨s, t, hs, ht, by rw [he, ← h0]; simp⟩
    have hs' : 0 < s := hs.lt_of_ne fun h0 => hx 2 ⟨t, r, ht, hr, by rw [he, ← h0]; simp [add_comm]⟩
    have ht' : 0 < t := ht.lt_of_ne fun h0 => hx 0 ⟨r, s, hr, hs, by rw [he, ← h0]; simp⟩
    have p1 : 0 < vol3 (v 1) (v 2) x / vol3 (v 0) (v 1) (v 2) := by rwa [h1, mul_div_cancel_right₀ _ hD]
    have p2 : 0 < vol3 (v 2) (v 0) x / vol3 (v 0) (v 1) (v 2) := by rwa [h2, mul_div_cancel_right₀ _ hD]
    have p3 : 0 < vol3 (v 0) (v 1) x / vol3 (v 0) (v 1) (v 2) := by rwa [h3, mul_div_cancel_right₀ _ hD]
    filter_upwards [(hc _ _).eventually_const_lt p1, (hc _ _).eventually_const_lt p2, (hc _ _).eventually_const_lt p3] with z q1 q2 q3
    rw [cnt_of_mem ((mem_triCone_iff hD).2 ⟨q1.le, q2.le, q3.le⟩), cnt_of_mem ⟨r, s, t, hr, hs, ht, he⟩]
  · have h' := h
    rw [mem_triCone_iff hD, not_and_or, not_and_or, not_le, not_le, not_le] at h'
    have key : ∀ᶠ z in 𝓝 x, z ∉ triCone v := by
      rcases h' with h' | h' | h' <;>
      · filter_upwards [(hc _ _).eventually_lt_const h'] with z hz hmem
        have := (mem_triCone_iff hD).1 hmem
        linarith [this.1, this.2.1, this.2.2]
    filter_upwards [key] with z hz
    rw [cnt_of_notMem hz, cnt_of_notMem h]

/-! ## § 3 The crossing number, and one triangle -/

/-- `1` for `t > 0`, `0` for `t ≤ 0`. -/
noncomputable def pos (t : ℝ) : ℤ := if 0 < t then 1 else 0

/-- **The crossing number** of the side from `a` to `b` with the segment from `x` to `y`. The plane of `x`, `y` is counted with its negative side, so that nothing is asked of the
vertices; the points `x`, `y` are to be off the plane of `a`, `b`. -/
noncomputable def crossing (a b x y : Causal.Minkowski 2) : ℤ :=
  (pos (vol3 x y b) - pos (vol3 x y a)) * if vol3 a b x * vol3 a b y < 0 then 1 else 0

theorem crossing_swap (a b x y : Causal.Minkowski 2) : crossing b a x y = -crossing a b x y := by
  rw [crossing, crossing, vol3_swap a b x, vol3_swap a b y, neg_mul_neg]; ring

theorem pos_mul {r : ℝ} (hr : 0 < r) (t : ℝ) : pos (r * t) = pos t := by
  rw [pos, pos]; simp only [mul_pos_iff_of_pos_left hr]

theorem crossing_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (a b x y : Causal.Minkowski 2) : crossing (r • a) (s • b) x y = crossing a b x y := by
  have h : vol3 (r • a) (s • b) x * vol3 (r • a) (s • b) y = (r * s) ^ 2 * (vol3 a b x * vol3 a b y) := by
    simp only [vol3_smul_left, vol3_smul_mid]; ring
  have h' : (r * s) ^ 2 * (vol3 a b x * vol3 a b y) < 0 ↔ vol3 a b x * vol3 a b y < 0 :=
    ⟨fun h0 => by by_contra h1; exact absurd h0 (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 h1))),
      fun h0 => mul_neg_of_pos_of_neg (by positivity) h0⟩
  rw [crossing, crossing, vol3_smul_right, vol3_smul_right, pos_mul hr, pos_mul hs, h]
  simp only [h']

/-- **A side that has a crossing number meets the segment.** -/
theorem exists_mem_of_crossing_ne_zero {a b x y : Causal.Minkowski 2} (ha : 0 < a.1) (hb : 0 < b.1) (hx : 0 < x.1) (hy : 0 < y.1)
    (h : crossing a b x y ≠ 0) : ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ sideCone a b := by
  wlog hd : 0 < vol3 a b x generalizing a b
  · have h2 : vol3 a b x * vol3 a b y < 0 := by
      by_contra h0; exact h (by rw [crossing, if_neg h0, mul_zero])
    have h3 : vol3 a b x ≠ 0 := by intro h0; rw [h0, zero_mul] at h2; exact lt_irrefl _ h2
    obtain ⟨t, ht, r, s, hr, hs, he⟩ := this hb ha (by rwa [crossing_swap, neg_ne_zero])
      (by rw [vol3_swap a b x]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hd) h3))
    exact ⟨t, ht, s, r, hs, hr, by rw [he, add_comm]⟩
  have h2 : vol3 a b x * vol3 a b y < 0 := by
    by_contra h0; exact h (by rw [crossing, if_neg h0, mul_zero])
  have hd' : vol3 a b y < 0 := by
    by_contra h0; exact absurd h2 (not_lt.2 (mul_nonneg hd.le (not_lt.1 h0)))
  have h1 : pos (vol3 x y b) ≠ pos (vol3 x y a) := by
    intro h0; exact h (by rw [crossing, h0, sub_self, zero_mul])
  have hcc := cross_cross a b x y
  have h0 := congrArg Prod.fst hcc
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h0
  have hR : 0 < vol3 a b x * y.1 - vol3 a b y * x.1 := by nlinarith [mul_pos hd hy, mul_pos (neg_pos.2 hd') hx]
  have hAB : 0 ≤ vol3 x y b ∧ vol3 x y a ≤ 0 := by
    rw [pos, pos] at h1
    by_cases hB : 0 < vol3 x y b <;> by_cases hA : 0 < vol3 x y a
    · simp [hA, hB] at h1
    · exact ⟨hB.le, not_lt.1 hA⟩
    · exfalso
      nlinarith [mul_pos hA hb, mul_nonneg (neg_nonneg.2 (not_lt.1 hB)) ha.le]
    · simp [hA, hB] at h1
  set N := vol3 a b x - vol3 a b y with hN
  have hN0 : 0 < N := by linarith
  refine ⟨vol3 a b x / N, ⟨(div_pos hd hN0).le, (div_le_one hN0).2 (by linarith)⟩, vol3 x y b / N, -vol3 x y a / N,
    div_nonneg hAB.1 hN0.le, div_nonneg (neg_nonneg.2 hAB.2) hN0.le, ?_⟩
  have e1 : 1 - vol3 a b x / N = N⁻¹ * -vol3 a b y := by field_simp; rw [hN]; ring
  have e2 : (1 - vol3 a b x / N) • x + (vol3 a b x / N) • y = N⁻¹ • (vol3 a b x • y - vol3 a b y • x) := by
    rw [e1, div_eq_inv_mul]; module
  rw [e2, ← hcc, div_eq_inv_mul, div_eq_inv_mul]; module

set_option linter.unusedSimpArgs false in
/-- The combinatorics of one triangle, in the coordinates of its vertices: `x`, `y` are given by their signs. -/
theorem sum_crossing_real {a b c x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x₁ * a + x₂ * b + x₃ * c) (hy : 0 < y₁ * a + y₂ * b + y₃ * c)
    (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0) (h3 : x₃ ≠ 0) (h1' : y₁ ≠ 0) (h2' : y₂ ≠ 0) (h3' : y₃ ≠ 0) :
    ((if 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 ≤ y₃ then 1 else 0) - (if 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ then 1 else 0) : ℤ) =
      -((pos (x₃ * y₁ - x₁ * y₃) - pos (x₂ * y₃ - x₃ * y₂)) * (if x₃ * y₃ < 0 then 1 else 0) +
        (pos (x₁ * y₂ - x₂ * y₁) - pos (x₃ * y₁ - x₁ * y₃)) * (if x₁ * y₁ < 0 then 1 else 0) +
        (pos (x₂ * y₃ - x₃ * y₂) - pos (x₁ * y₂ - x₂ * y₁)) * (if x₂ * y₂ < 0 then 1 else 0)) := by
  have hx' : ¬(x₁ < 0 ∧ x₂ < 0 ∧ x₃ < 0) := fun ⟨p, q, r⟩ => by
    linarith [mul_neg_of_neg_of_pos p ha, mul_neg_of_neg_of_pos q hb, mul_neg_of_neg_of_pos r hc]
  have hy' : ¬(y₁ < 0 ∧ y₂ < 0 ∧ y₃ < 0) := fun ⟨p, q, r⟩ => by
    linarith [mul_neg_of_neg_of_pos p ha, mul_neg_of_neg_of_pos q hb, mul_neg_of_neg_of_pos r hc]
  clear hx hy ha hb hc
  rcases lt_or_gt_of_ne h1 with p1 | p1 <;> rcases lt_or_gt_of_ne h2 with p2 | p2 <;> rcases lt_or_gt_of_ne h3 with p3 | p3 <;>
  rcases lt_or_gt_of_ne h1' with q1 | q1 <;> rcases lt_or_gt_of_ne h2' with q2 | q2 <;> rcases lt_or_gt_of_ne h3' with q3 | q3 <;>
  simp only [p1, p2, p3, q1, q2, q3, p1.not_gt, p2.not_gt, p3.not_gt, q1.not_gt, q2.not_gt, q3.not_gt, and_true, and_false, not_true, not_false_eq_true] at hx' hy' <;>
  clear h1 h2 h3 h1' h2' h3' <;>
  simp only [mul_neg_iff, p1, p2, p3, q1, q2, q3, p1.le, p2.le, p3.le, q1.le, q2.le, q3.le, p1.not_gt, p2.not_gt, p3.not_gt, q1.not_gt, q2.not_gt,
    q3.not_gt, p1.not_ge, p2.not_ge, p3.not_ge, q1.not_ge, q2.not_ge, q3.not_ge, and_true, and_false, or_false, false_or, if_true, if_false, and_self, or_self,
    mul_one, mul_zero, add_zero, zero_add, sub_self, neg_zero, sub_zero, zero_sub, true_and, false_and, or_true, true_or, pos] <;>
  (try split_ifs) <;> (first | norm_num; done | skip)
  all_goals exfalso; nlinarith

/-- The same for a flat triangle: `Xᵢ`, `Yᵢ` are proportional. -/
theorem sum_crossing_real_flat {a b c X₁ X₂ X₃ Y₁ Y₂ Y₃ A B C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : X₁ * a + X₂ * b + X₃ * c = 0) (h1 : X₂ * Y₃ = X₃ * Y₂) (h2 : X₃ * Y₁ = X₁ * Y₃) (h3 : X₁ * Y₂ = X₂ * Y₁)
    (hA : X₁ * A + X₂ * B + X₃ * C = 0) :
    (pos B - pos A) * (if X₃ * Y₃ < 0 then 1 else 0) + (pos C - pos B) * (if X₁ * Y₁ < 0 then 1 else 0) +
      (pos A - pos C) * (if X₂ * Y₂ < 0 then 1 else 0) = 0 := by
  -- the two vectors are proportional
  have hl : (X₁ = 0 ∧ X₂ = 0 ∧ X₃ = 0) ∨ ∃ l : ℝ, Y₁ = l * X₁ ∧ Y₂ = l * X₂ ∧ Y₃ = l * X₃ := by
    by_cases k1 : X₁ = 0
    · by_cases k2 : X₂ = 0
      · by_cases k3 : X₃ = 0
        · exact .inl ⟨k1, k2, k3⟩
        · exact .inr ⟨Y₃ / X₃, by field_simp; linarith, by field_simp; linarith, by field_simp⟩
      · exact .inr ⟨Y₂ / X₂, by field_simp; linarith, by field_simp, by field_simp; linarith⟩
    · exact .inr ⟨Y₁ / X₁, by field_simp, by field_simp; linarith, by field_simp; linarith⟩
  rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨l, rfl, rfl, rfl⟩
  · simp
  have hs : ∀ X : ℝ, X * (l * X) < 0 ↔ l < 0 ∧ X ≠ 0 := fun X => by
    constructor
    · intro h
      refine ⟨?_, fun h0 => by simp [h0] at h⟩
      by_contra h0; nlinarith [mul_nonneg (not_lt.1 h0) (mul_self_nonneg X)]
    · rintro ⟨h, h0⟩
      nlinarith [mul_neg_of_neg_of_pos h (mul_self_pos.2 h0)]
  simp only [hs]
  -- two coordinates that are opposite give two vertices on the same side
  have opp : ∀ {u v p q P Q : ℝ}, 0 < p → 0 < q → u ≠ 0 → u * p + v * q = 0 → u * P + v * Q = 0 → pos P = pos Q := by
    intro u v p q P Q hp hq hu e1 e2
    have h0 : u * (P * q - p * Q) = 0 := by linear_combination q * e2 - Q * e1
    have hP : P = p / q * Q := by
      have := (mul_eq_zero.1 h0).resolve_left hu
      field_simp; linarith
    rw [hP, pos_mul (div_pos hp hq)]
  by_cases hl0 : l < 0
  swap
  · simp [hl0]
  by_cases k1 : X₁ = 0
  · by_cases k2 : X₂ = 0
    · have k3 : X₃ = 0 := by
        rw [k1, k2] at hX; simpa [hc.ne'] using hX
      simp [k1, k2, k3]
    · have k3 : X₃ ≠ 0 := by
        intro h0; rw [k1, h0] at hX; simp [k2, hb.ne'] at hX
      rw [opp hb hc k2 (by rw [k1] at hX; linarith) (by rw [k1] at hA; linarith : X₂ * B + X₃ * C = 0)]
      simp [k1, k2, k3, hl0]
  · by_cases k2 : X₂ = 0
    · have k3 : X₃ ≠ 0 := by
        intro h0; rw [k2, h0] at hX; simp [k1, ha.ne'] at hX
      rw [opp ha hc k1 (by rw [k2] at hX; linarith) (by rw [k2] at hA; linarith : X₁ * A + X₃ * C = 0)]
      simp [k1, k2, k3, hl0]
    · by_cases k3 : X₃ = 0
      · rw [opp ha hb k1 (by rw [k3] at hX; linarith) (by rw [k3] at hA; linarith : X₁ * A + X₂ * B = 0)]
        simp [k1, k2, k3, hl0]
      · simp [k1, k2, k3, hl0]

theorem vol3_fst (a b c x : Causal.Minkowski 2) : vol3 b c x * a.1 + vol3 c a x * b.1 + vol3 a b x * c.1 = vol3 a b c * x.1 := by
  have h := congrArg Prod.fst (cramer a b c x)
  simpa [mul_comm] using h.symm

/-- **One triangle**: from `x` to `y`, its signed count varies by the sum of the crossing numbers of its three sides. A flat triangle is allowed. -/
theorem cnt_sub_cnt {v : Fin 3 → Causal.Minkowski 2} (hv : ∀ k, 0 < (v k).1) {x y : Causal.Minkowski 2} (hx : 0 < x.1) (hy : 0 < y.1)
    (gx : vol3 (v 0) (v 1) (v 2) ≠ 0 → ∀ k, vol3 (v k) (v (k + 1)) x ≠ 0) (gy : vol3 (v 0) (v 1) (v 2) ≠ 0 → ∀ k, vol3 (v k) (v (k + 1)) y ≠ 0) :
    cnt v y - cnt v x = -∑ k, crossing (v k) (v (k + 1)) x y := by
  rw [Fin.sum_univ_three]
  show _ = -(crossing (v 0) (v 1) x y + crossing (v 1) (v 2) x y + crossing (v 2) (v 0) x y)
  have e1 := vol3_mul_vol3 (v 0) (v 1) (v 2) x y
  have e2 := vol3_mul_vol3 (v 1) (v 2) (v 0) x y
  have e3 := vol3_mul_vol3 (v 2) (v 0) (v 1) x y
  rw [← vol3_cycle (v 0) (v 1) (v 2)] at e2
  rw [vol3_cycle (v 2) (v 0) (v 1)] at e3
  have fx := vol3_fst (v 0) (v 1) (v 2) x
  have fy := vol3_fst (v 0) (v 1) (v 2) y
  by_cases hD : vol3 (v 0) (v 1) (v 2) = 0
  · rw [cnt_of_flat hD, cnt_of_flat hD, sub_self, eq_comm, neg_eq_zero]
    rw [hD, zero_mul] at e1 e2 e3 fx
    have hA : vol3 (v 1) (v 2) x * vol3 x y (v 0) + vol3 (v 2) (v 0) x * vol3 x y (v 1) + vol3 (v 0) (v 1) x * vol3 x y (v 2) = 0 := by
      rw [← vol3_smul_right, ← vol3_smul_right, ← vol3_smul_right, ← vol3_add_right, ← vol3_add_right, ← cramer, hD, zero_smul]
      simp [vol3_eq]
    exact sum_crossing_real_flat (hv 0) (hv 1) (hv 2) fx (by linarith) (by linarith) (by linarith) hA
  · set D := vol3 (v 0) (v 1) (v 2) with hDdef
    have hD2 : 0 < D * D := mul_self_pos.2 hD
    have mem : ∀ z, cnt v z = (SignType.sign D : ℤ) * if 0 ≤ vol3 (v 1) (v 2) z / D ∧ 0 ≤ vol3 (v 2) (v 0) z / D ∧ 0 ≤ vol3 (v 0) (v 1) z / D then 1 else 0 := by
      intro z
      by_cases h : z ∈ triCone v
      · rw [cnt_of_mem h, if_pos ((mem_triCone_iff hD).1 h), mul_one]
      · rw [cnt_of_notMem h, if_neg fun h' => h ((mem_triCone_iff hD).2 h'), mul_zero]
    have posX : ∀ z : Causal.Minkowski 2, 0 < z.1 → vol3 (v 1) (v 2) z * (v 0).1 + vol3 (v 2) (v 0) z * (v 1).1 + vol3 (v 0) (v 1) z * (v 2).1 = D * z.1 →
        0 < vol3 (v 1) (v 2) z / D * (v 0).1 + vol3 (v 2) (v 0) z / D * (v 1).1 + vol3 (v 0) (v 1) z / D * (v 2).1 := by
      intro z hz h
      have : vol3 (v 1) (v 2) z / D * (v 0).1 + vol3 (v 2) (v 0) z / D * (v 1).1 + vol3 (v 0) (v 1) z / D * (v 2).1 = z.1 := by
        field_simp; linarith
      rwa [this]
    have sep : ∀ p q : ℝ, (p / D) * (q / D) < 0 ↔ p * q < 0 := fun p q => by
      rw [div_mul_div_comm, div_neg_iff]; simp [hD2, hD2.not_gt]
    have px := posX x hx fx
    have py := posX y hy fy
    have g0 := fun k => div_ne_zero (gx hD k) hD
    have g1 := fun k => div_ne_zero (gy hD k) hD
    have n1 : ∀ p q r s : ℝ, p / D * (q / D) - r / D * (s / D) = (p * q - r * s) / (D * D) := fun p q r s => by
      field_simp
    rw [mem, mem, ← mul_sub]
    have hσ : ∀ P Q R S E : ℝ, P * Q - R * S = |D| * E → pos (P / D * (Q / D) - R / D * (S / D)) = pos E := by
      intro P Q R S E h
      rw [n1, h, show |D| * E / (D * D) = |D| / (D * D) * E by ring, pos_mul (div_pos (abs_pos.2 hD) hD2)]
    unfold crossing
    rcases lt_or_gt_of_ne hD with hneg | hpos'
    · have H := sum_crossing_real (hv 0) (hv 1) (hv 2) py px (g1 1) (g1 2) (g1 0) (g0 1) (g0 2) (g0 0)
      rw [hσ _ _ _ _ (vol3 x y (v 1)) (by rw [abs_of_neg hneg]; linarith), hσ _ _ _ _ (vol3 x y (v 0)) (by rw [abs_of_neg hneg]; linarith),
        hσ _ _ _ _ (vol3 x y (v 2)) (by rw [abs_of_neg hneg]; linarith)] at H
      simp only [sep, mul_comm (vol3 _ _ y) (vol3 _ _ x)] at H
      rw [sign_neg hneg, SignType.coe_neg_one, ← H]; ring
    · have H := sum_crossing_real (hv 0) (hv 1) (hv 2) px py (g0 1) (g0 2) (g0 0) (g1 1) (g1 2) (g1 0)
      rw [hσ _ _ _ _ (vol3 x y (v 1)) (by rw [abs_of_pos hpos']; linarith), hσ _ _ _ _ (vol3 x y (v 0)) (by rw [abs_of_pos hpos']; linarith),
        hσ _ _ _ _ (vol3 x y (v 2)) (by rw [abs_of_pos hpos']; linarith)] at H
      simp only [sep] at H
      rw [sign_pos hpos', SignType.coe_one, one_mul, H]

/-! ## § 4 The finite sum along a segment -/

section Global

variable {V : ι → Fin 3 → Causal.Minkowski 2}

theorem Vertices.pos (hV : Vertices V) (i : ι) (k : Fin 3) : 0 < (V i k).1 :=
  (hV i k).2.1.lt_of_ne fun h => (hV i k).1 (eq_zero_of_fst_eq_zero h.symm (hV i k).2.2)

theorem smul_mem_triCone {v : Fin 3 → Causal.Minkowski 2} {x : Causal.Minkowski 2} {r : ℝ} (hr : 0 ≤ r) (h : x ∈ triCone v) : r • x ∈ triCone v := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h
  exact ⟨r * a, r * b, r * c, by positivity, by positivity, by positivity, by module⟩

theorem smul_mem_sideCone {a b x : Causal.Minkowski 2} {r : ℝ} (hr : 0 ≤ r) (h : x ∈ sideCone a b) : r • x ∈ sideCone a b := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact ⟨r * s, r * t, by positivity, by positivity, by module⟩

/-- The point of `ℋ` on the ray of a future time-like vector. -/
noncomputable def toH (z : Causal.Minkowski 2) : Causal.Minkowski 2 := (√(-Causal.Flat.minkQ z))⁻¹ • z

theorem toH_mem {z : Causal.Minkowski 2} (hz : IsFutureTimelike z) : toH z ∈ graph (hyperboloid 2) := by
  have h : 0 < √(-Causal.Flat.minkQ z) := Real.sqrt_pos.2 (by linarith [hz.2])
  rw [graph_hyperboloid]
  refine ⟨?_, mul_pos (inv_pos.2 h) hz.1⟩
  rw [toH, minkQ_smul, inv_pow, Real.sq_sqrt (by linarith [hz.2])]
  have := hz.2.ne
  field_simp

theorem toH_eq {z : Causal.Minkowski 2} (hz : z ∈ graph (hyperboloid 2)) : toH z = z := by
  rw [graph_hyperboloid] at hz
  rw [toH, hz.1]; simp

theorem continuousAt_toH {z : Causal.Minkowski 2} (hz : IsFutureTimelike z) : ContinuousAt toH z := by
  have h : √(-Causal.Flat.minkQ z) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hz.2])).ne'
  exact (((Real.continuous_sqrt.comp continuous_minkQ.neg).continuousAt).inv₀ h).smul continuousAt_id

theorem isOpen_future : IsOpen {z : Causal.Minkowski 2 | IsFutureTimelike z} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_minkQ continuous_const)

theorem future_of_mem {x : Causal.Minkowski 2} (hx : x ∈ graph (hyperboloid 2)) : IsFutureTimelike x := by
  rw [graph_hyperboloid] at hx; exact ⟨hx.2, by rw [hx.1]; norm_num⟩

/-- Locally finite in the open future cone. -/
theorem LocFin.future (h : LocFin V) {x : Causal.Minkowski 2} (hx : IsFutureTimelike x) : ∃ U, IsOpen U ∧ x ∈ U ∧ {i | (triCone (V i) ∩ U).Nonempty}.Finite := by
  obtain ⟨U, hU, hf⟩ := h _ (toH_mem hx)
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem ((continuousAt_toH hx).preimage_mem_nhds hU) (isOpen_future.mem_nhds hx))
  refine ⟨O, hOo, hxO, hf.subset ?_⟩
  rintro i ⟨z, hz, hzO⟩
  exact ⟨toH z, smul_mem_triCone (by positivity) hz, (hO hzO).1, toH_mem (hO hzO).2⟩

theorem LocFin.compact (h : LocFin V) {K : Set (Causal.Minkowski 2)} (hK : IsCompact K) (hKf : ∀ x ∈ K, IsFutureTimelike x) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ {i | (triCone (V i) ∩ U).Nonempty}.Finite := by
  choose! U hUo hxU hf using fun x (hx : x ∈ K) => h.future (hKf x hx)
  obtain ⟨t, ht, hsub⟩ := hK.elim_nhds_subcover U fun x hx => (hUo x hx).mem_nhds (hxU x hx)
  refine ⟨⋃ x ∈ t, U x, isOpen_biUnion fun x hx => hUo x (ht x hx), hsub, ?_⟩
  refine (t.finite_toSet.biUnion fun x hx => hf x (ht x hx)).subset ?_
  rintro i ⟨z, hz, hzU⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzU
  exact mem_iUnion₂.2 ⟨x, hx, z, hz, hzx⟩

/-- A plane has a dense open complement. -/
theorem plane_compl (a b : Causal.Minkowski 2) : IsOpen ((Submodule.span ℝ {a, b} : Set (Causal.Minkowski 2))ᶜ) ∧
    Dense ((Submodule.span ℝ {a, b} : Set (Causal.Minkowski 2))ᶜ) := by
  refine ⟨(Submodule.closed_of_finiteDimensional _).isOpen_compl, interior_eq_empty_iff_dense_compl.1 ?_⟩
  by_contra h
  have h1 := Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 h)
  have h2 : Module.finrank ℝ (Submodule.span ℝ {a, b} : Submodule ℝ (Causal.Minkowski 2)) ≤ 2 := by
    have := finrank_span_le_card (R := ℝ) ({a, b} : Set (Causal.Minkowski 2))
    refine this.trans ?_
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact (Set.ncard_insert_le a {b}).trans (by simp)
  rw [h1, finrank_top] at h2
  simp at h2

/-- Off countably many planes there are points near `x`. -/
theorem exists_off_planes {F : Set ι} (hF : F.Countable) (V : ι → Fin 3 → Causal.Minkowski 2) {x : Causal.Minkowski 2} {p : Causal.Minkowski 2 → Prop} (hp : ∀ᶠ z in 𝓝 x, p z) :
    ∃ z, p z ∧ ∀ i ∈ F, ∀ k, z ∉ Submodule.span ℝ {V i k, V i (k + 1)} := by
  have h : Dense (⋂ e ∈ F ×ˢ (univ : Set (Fin 3)), ((Submodule.span ℝ {V e.1 e.2, V e.1 (e.2 + 1)} : Set (Causal.Minkowski 2))ᶜ)) :=
    dense_biInter_of_isOpen (fun e _ => (plane_compl _ _).1) (hF.prod (countable_univ (α := Fin 3))) fun e _ => (plane_compl _ _).2
  obtain ⟨z, hz, hz'⟩ := h.inter_nhds_nonempty hp
  exact ⟨z, hz', fun i hi k => (mem_iInter₂.1 hz) (i, k) ⟨hi, mem_univ _⟩⟩

theorem sideCone_subset_span (a b : Causal.Minkowski 2) : sideCone a b ⊆ (Submodule.span ℝ {a, b} : Set (Causal.Minkowski 2)) := by
  rintro z ⟨s, t, -, -, rfl⟩
  exact Submodule.mem_span_pair.2 ⟨s, t, rfl⟩

/-- For a triangle that is not flat, off the span of a side is off its plane. -/
theorem vol3_ne_zero_of_notMem {v : Fin 3 → Causal.Minkowski 2} (hD : vol3 (v 0) (v 1) (v 2) ≠ 0) {x : Causal.Minkowski 2} (k : Fin 3)
    (hx : x ∉ Submodule.span ℝ {v k, v (k + 1)}) : vol3 (v k) (v (k + 1)) x ≠ 0 := by
  have main : ∀ a b c : Causal.Minkowski 2, vol3 a b c ≠ 0 → x ∉ Submodule.span ℝ {a, b} → vol3 a b x ≠ 0 := by
    intro a b c h hx h0
    refine hx (Submodule.mem_span_pair.2 ⟨(vol3 a b c)⁻¹ * vol3 b c x, (vol3 a b c)⁻¹ * vol3 c a x, ?_⟩)
    have := cramer a b c x
    rw [h0, zero_smul, add_zero] at this
    rw [mul_smul, mul_smul, ← smul_add, ← this, inv_smul_smul₀ h]
  fin_cases k
  · exact main _ _ _ hD hx
  · exact main _ _ (v 0) (by rwa [← vol3_cycle]) hx
  · exact main _ _ (v 1) (by rwa [vol3_cycle]) hx

theorem crossing_cancels {τ : Equiv.Perm (ι × Fin 3)} (hτ : Cancels V τ) (x y : Causal.Minkowski 2) (e : ι × Fin 3) :
    crossing (V (τ e).1 (τ e).2) (V (τ e).1 ((τ e).2 + 1)) x y = -crossing (V e.1 e.2) (V e.1 (e.2 + 1)) x y := by
  obtain ⟨⟨r, hr, h1⟩, s, hs, h2⟩ := hτ e
  rw [h1, h2, crossing_smul hr hs, crossing_swap]

/-- **The signed count is constant in the open future cone**, off the sides. -/
theorem count_eq_of_future (hV : Vertices V) (hfin : LocFin V) {τ : Equiv.Perm (ι × Fin 3)} (hτ : Cancels V τ) {x y : Causal.Minkowski 2}
    (hx : IsFutureTimelike x) (hy : IsFutureTimelike y) (gx : OffSides V x) (gy : OffSides V y) : count V x = count V y := by
  have hconv : ∀ {p q : Causal.Minkowski 2}, IsFutureTimelike p → IsFutureTimelike q → ∀ t ∈ Icc (0 : ℝ) 1, IsFutureTimelike ((1 - t) • p + t • q) := by
    intro p q hp hq t ht
    have hsm : ∀ {r : ℝ} {z : Causal.Minkowski 2}, 0 < r → IsFutureTimelike z → IsFutureTimelike (r • z) := fun hr hz =>
      ⟨mul_pos hr hz.1, by rw [minkQ_smul]; exact mul_neg_of_pos_of_neg (by positivity) hz.2⟩
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simpa using hp
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h']; simpa using hq
    · exact (hsm (sub_pos.2 h') hp).add (hsm h hq)
  have hcont : Continuous fun q : (Causal.Minkowski 2 × Causal.Minkowski 2) × ℝ => (1 - q.2) • q.1.1 + q.2 • q.1.2 := by fun_prop
  obtain ⟨O, hO, hKO, hF⟩ := hfin.compact (K := (fun t : ℝ => (1 - t) • x + t • y) '' Icc 0 1)
    (isCompact_Icc.image (by fun_prop)) (by rintro _ ⟨t, ht, rfl⟩; exact hconv hx hy t ht)
  set F := {i | (triCone (V i) ∩ O).Nonempty} with hFdef
  have hseg : ∀ᶠ q in 𝓝 (x, y), ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q.1 + t • q.2 ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      hcont.continuousAt.eventually (hO.mem_nhds (hKO ⟨t, ht, rfl⟩))
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := x) (y := y) ▸ hseg)
  -- near `x`, off the planes of the sides of the finitely many triangles, with the same count
  have near : ∀ {z : Causal.Minkowski 2} {r : Causal.Minkowski 2 → Prop}, IsFutureTimelike z → OffSides V z → z ∈ O → (∀ᶠ w in 𝓝 z, r w) →
      ∃ w, r w ∧ IsFutureTimelike w ∧ (∀ i ∈ F, ∀ k, w ∉ Submodule.span ℝ {V i k, V i (k + 1)}) ∧ ∀ i, cnt (V i) w = cnt (V i) z := by
    intro z r hz gz hzO hr
    have h1 : ∀ᶠ w in 𝓝 z, ∀ i ∈ F, cnt (V i) w = cnt (V i) z := (eventually_all_finite hF).2 fun i _ => cnt_eventually_eq (gz i)
    obtain ⟨w, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := exists_off_planes hF.countable V (((h1.and hr).and (isOpen_future.mem_nhds hz)).and (hO.mem_nhds hzO))
    refine ⟨w, h2, h3, h5, fun i => ?_⟩
    by_cases hi : i ∈ F
    · exact h1 i hi
    · rw [cnt_of_notMem fun h => hi ⟨w, h, h4⟩, cnt_of_notMem fun h => hi ⟨z, h, hzO⟩]
  obtain ⟨x', px, fx, ox, cx⟩ := near hx gx (hKO ⟨0, by simp, by simp⟩) hp
  obtain ⟨y', py, fy, oy, cy⟩ := near hy gy (hKO ⟨1, by simp, by simp⟩) hq
  have hsegO := hpq px py
  have e1 : count V x = count V x' := finsum_congr fun i => (cx i).symm
  have e2 : count V y = count V y' := finsum_congr fun i => (cy i).symm
  rw [e1, e2]
  -- the crossing numbers: a finite sum, zero
  set f : ι × Fin 3 → ℤ := fun e => crossing (V e.1 e.2) (V e.1 (e.2 + 1)) x' y' with hf
  have hf0 : ∑ᶠ e, f e = 0 := by
    have h1 := finsum_comp_equiv τ (f := f)
    have h2 : ∑ᶠ e, f (τ e) = -∑ᶠ e, f e := by
      rw [← finsum_neg_distrib]; exact finsum_congr fun e => crossing_cancels hτ x' y' e
    omega
  have hsupp : Function.support f ⊆ ((hF.toFinset ×ˢ Finset.univ : Finset (ι × Fin 3)) : Set (ι × Fin 3)) := by
    rintro ⟨i, k⟩ hik
    obtain ⟨t, ht, hm⟩ := exists_mem_of_crossing_ne_zero (hV.pos i k) (hV.pos i (k + 1)) fx.1 fy.1 hik
    simp only [Finset.coe_product, Finset.coe_univ, mem_prod, mem_univ, and_true, Finite.coe_toFinset]
    exact ⟨_, sideCone_subset _ _ hm, hsegO t ht⟩
  rw [finsum_eq_sum_of_support_subset f hsupp, Finset.sum_product] at hf0
  have hx'O : x' ∈ O := by simpa using hsegO 0 (by simp)
  have hy'O : y' ∈ O := by simpa using hsegO 1 (by simp)
  have hs : ∀ {z}, z ∈ O → (Function.support fun i => cnt (V i) z) ⊆ (hF.toFinset : Set ι) := fun {z} hz i hi => by
    rw [Finite.coe_toFinset]
    by_contra h; exact hi (cnt_of_notMem fun hm => h ⟨z, hm, hz⟩)
  rw [count, count, finsum_eq_sum_of_support_subset _ (hs hx'O), finsum_eq_sum_of_support_subset _ (hs hy'O), ← sub_eq_zero, ← neg_eq_zero, neg_sub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i hi => cnt_sub_cnt (hV.pos i) fx.1 fy.1
    (fun hD k => vol3_ne_zero_of_notMem hD k (ox i (hF.mem_toFinset.1 hi) k)) (fun hD k => vol3_ne_zero_of_notMem hD k (oy i (hF.mem_toFinset.1 hi) k)),
    Finset.sum_neg_distrib, hf0, neg_zero]

/-- **The signed count is constant.** A family of triangles of `ℋ`, ideal vertices allowed, locally finite in `ℋ`, whose oriented sides cancel in pairs: the
number of triangles over a point of `ℋ` that is on no side, counted with orientation, does not depend on the point. -/
theorem count_eq (hV : Vertices V) (hfin : LocFin V) {τ : Equiv.Perm (ι × Fin 3)} (hτ : Cancels V τ) {x y : Causal.Minkowski 2}
    (hx : x ∈ graph (hyperboloid 2)) (hy : y ∈ graph (hyperboloid 2)) (gx : OffSides V x) (gy : OffSides V y) : count V x = count V y :=
  count_eq_of_future hV hfin hτ (future_of_mem hx) (future_of_mem hy) gx gy

/-- **The triangles cover `ℋ`** if the count is not zero at one point. -/
theorem exists_mem_triCone (hV : Vertices V) (hfin : LocFin V) {τ : Equiv.Perm (ι × Fin 3)} (hτ : Cancels V τ) {x₀ : Causal.Minkowski 2}
    (hx₀ : x₀ ∈ graph (hyperboloid 2)) (g₀ : OffSides V x₀) (h₀ : count V x₀ ≠ 0) {x : Causal.Minkowski 2} (hx : x ∈ graph (hyperboloid 2)) :
    ∃ i, x ∈ triCone (V i) := by
  by_contra! h
  refine h₀ ?_
  rw [count_eq hV hfin hτ hx₀ hx g₀ fun i k hk => h i (sideCone_subset _ _ hk), count]
  exact finsum_eq_zero_of_forall_eq_zero fun i => cnt_of_notMem (h i)

/-- **There are points on no side near each point of `ℋ`.** -/
theorem exists_offSides (hfin : LocFin V) {x : Causal.Minkowski 2} (hx : x ∈ graph (hyperboloid 2)) {U : Set (Causal.Minkowski 2)} (hU : U ∈ 𝓝 x) :
    ∃ z ∈ U ∩ graph (hyperboloid 2), OffSides V z := by
  have hx' := future_of_mem hx
  obtain ⟨O, hO, hxO, hF⟩ := hfin.future hx'
  have hU' : toH ⁻¹' U ∈ 𝓝 x := (continuousAt_toH hx').preimage_mem_nhds (by rwa [toH_eq hx])
  obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := exists_off_planes hF.countable V (((eventually_mem_set.2 hU').and (hO.mem_nhds hxO)).and (isOpen_future.mem_nhds hx'))
  refine ⟨toH z, ⟨h1, toH_mem h3⟩, fun i k hk => ?_⟩
  have hs : 0 < √(-Causal.Flat.minkQ z) := Real.sqrt_pos.2 (by linarith [h3.2])
  have hz : z ∈ sideCone (V i k) (V i (k + 1)) := by
    have := smul_mem_sideCone hs.le hk
    rwa [toH, smul_inv_smul₀ hs.ne'] at this
  exact h4 i ⟨z, sideCone_subset _ _ hz, h2⟩ k (sideCone_subset_span _ _ hz)

/-- The same for a countable family, locally finite or not. -/
theorem exists_offSides_of_countable [Countable ι] (V : ι → Fin 3 → Causal.Minkowski 2) {x : Causal.Minkowski 2} (hx : x ∈ graph (hyperboloid 2))
    {U : Set (Causal.Minkowski 2)} (hU : U ∈ 𝓝 x) : ∃ z ∈ U ∩ graph (hyperboloid 2), OffSides V z := by
  have hx' := future_of_mem hx
  have hU' : toH ⁻¹' U ∈ 𝓝 x := (continuousAt_toH hx').preimage_mem_nhds (by rwa [toH_eq hx])
  obtain ⟨z, ⟨h1, h3⟩, h4⟩ := exists_off_planes (countable_univ (α := ι)) V ((eventually_mem_set.2 hU').and (isOpen_future.mem_nhds hx'))
  refine ⟨toH z, ⟨h1, toH_mem h3⟩, fun i k hk => ?_⟩
  have hs : 0 < √(-Causal.Flat.minkQ z) := Real.sqrt_pos.2 (by linarith [h3.2])
  have hz : z ∈ sideCone (V i k) (V i (k + 1)) := by
    have := smul_mem_sideCone hs.le hk
    rwa [toH, smul_inv_smul₀ hs.ne'] at this
  exact h4 i (mem_univ _) k (sideCone_subset_span _ _ hz)

/-- Finitely many triangles are over a point of `ℋ`. -/
theorem LocFin.finite_mem (hfin : LocFin V) {x : Causal.Minkowski 2} (hx : x ∈ graph (hyperboloid 2)) : {i | x ∈ triCone (V i)}.Finite := by
  obtain ⟨U, hU, hf⟩ := hfin x hx
  exact hf.subset fun i hi => ⟨x, hi, mem_of_mem_nhds hU, hx⟩

/-- The count over `x` is that of a part of the family, if the triangles over `x` are in this part. -/
theorem count_comp {κ : Type*} {i : κ → ι} (hi : Function.Injective i) {x : Causal.Minkowski 2} (h : ∀ j, x ∈ triCone (V j) → j ∈ range i) :
    count (V ∘ i) x = count V x := by
  have h1 : ∑ᶠ j ∈ range i, cnt (V j) x = ∑ᶠ l, cnt (V (i l)) x := finsum_mem_range hi
  have h2 : ∑ᶠ j ∈ range i, cnt (V j) x = ∑ᶠ j, cnt (V j) x := by
    refine finsum_congr fun j => ?_
    by_cases hj : j ∈ range i
    · simp only [hj, finsum_true]
    · simp only [hj, finsum_false, cnt_of_notMem fun hm => hj (h j hm)]
  exact h1.symm.trans h2

/-- **There is a constant**, the degree of the family. -/
theorem exists_degree (hV : Vertices V) (hfin : LocFin V) {τ : Equiv.Perm (ι × Fin 3)} (hτ : Cancels V τ) :
    ∃ d : ℤ, ∀ x ∈ graph (hyperboloid 2), OffSides V x → count V x = d := by
  by_cases h : ∃ x ∈ graph (hyperboloid 2), OffSides V x
  · obtain ⟨x, hx, gx⟩ := h
    exact ⟨count V x, fun y hy gy => count_eq hV hfin hτ hy hx gy gx⟩
  · push Not at h
    exact ⟨0, fun x hx gx => absurd gx (h x hx)⟩

/-- If all the triangles have the same orientation, the count is not zero over a triangle. -/
theorem count_ne_zero_of_sign (hfin : LocFin V) {σ : SignType} (hσ : σ ≠ 0) (h : ∀ i, SignType.sign (vol3 (V i 0) (V i 1) (V i 2)) = σ)
    {x : Causal.Minkowski 2} (hx : x ∈ graph (hyperboloid 2)) {i : ι} (hi : x ∈ triCone (V i)) : count V x ≠ 0 := by
  have hf := hfin.finite_mem hx
  have h1 : count V x = ∑ j ∈ hf.toFinset, (σ : ℤ) := by
    rw [count, finsum_eq_sum_of_support_subset (s := hf.toFinset)]
    · exact Finset.sum_congr rfl fun j hj => by rw [cnt_of_mem (hf.mem_toFinset.1 hj), h]
    · intro j hj
      rw [Finite.coe_toFinset]
      by_contra h0; exact hj (cnt_of_notMem h0)
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have : hf.toFinset.card ≠ 0 := Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 hi)
  refine mul_ne_zero (by exact_mod_cast this) ?_
  revert hσ; cases σ <;> decide

end Global

/-! ## § 5 A group and finitely many triangles whose sides are paired -/

section Action

variable {Γ T : Type*} [Group Γ]

/-- The family `Γ × T`: the triangle `(γ, t)` is the image by `L(γ)` of the triangle `W t`. -/
noncomputable def orbit (L : Γ →* lorentz 2) (W : T → Fin 3 → Causal.Minkowski 2) : Γ × T → Fin 3 → Causal.Minkowski 2 :=
  fun i k => (L i.1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W i.2 k)

/-- **The sides of the triangles `W t` cancel modulo `Γ`**: `g e` sends the side `e`, with the opposite orientation, to the side `σ e`. -/
def SidePairing (L : Γ →* lorentz 2) (W : T → Fin 3 → Causal.Minkowski 2) (σ : Equiv.Perm (T × Fin 3)) (g : T × Fin 3 → Γ) : Prop :=
  ∀ e, (∃ r : ℝ, 0 < r ∧ W (σ e).1 (σ e).2 = r • (L (g e) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W e.1 (e.2 + 1))) ∧
    ∃ s : ℝ, 0 < s ∧ W (σ e).1 ((σ e).2 + 1) = s • (L (g e) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W e.1 e.2)

/-- The pairing of the sides of the family `Γ × T`: `(γ, e) ↦ (γ (g e)⁻¹, σ e)`. -/
def pairing (σ : Equiv.Perm (T × Fin 3)) (g : T × Fin 3 → Γ) : Equiv.Perm ((Γ × T) × Fin 3) where
  toFun e := ((e.1.1 * (g (e.1.2, e.2))⁻¹, (σ (e.1.2, e.2)).1), (σ (e.1.2, e.2)).2)
  invFun e := ((e.1.1 * g (σ.symm (e.1.2, e.2)), (σ.symm (e.1.2, e.2)).1), (σ.symm (e.1.2, e.2)).2)
  left_inv e := by simp
  right_inv e := by simp

variable {L : Γ →* lorentz 2} {W : T → Fin 3 → Causal.Minkowski 2}

theorem SidePairing.cancels {σ : Equiv.Perm (T × Fin 3)} {g : T × Fin 3 → Γ} (h : SidePairing L W σ g) : Cancels (orbit L W) (pairing σ g) := by
  rintro ⟨⟨γ, t⟩, k⟩
  obtain ⟨⟨r, hr, h1⟩, s, hs, h2⟩ := h (t, k)
  have key : ∀ z, (L (γ * (g (t, k))⁻¹) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L (g (t, k)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z) =
      (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z := fun z => by
    rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, ← map_mul, inv_mul_cancel_right]
  refine ⟨⟨r, hr, ?_⟩, s, hs, ?_⟩
  · show (L (γ * (g (t, k))⁻¹) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W (σ (t, k)).1 (σ (t, k)).2) = _
    rw [h1, map_smul, key]; rfl
  · show (L (γ * (g (t, k))⁻¹) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W (σ (t, k)).1 ((σ (t, k)).2 + 1)) = _
    rw [h2, map_smul, key]; rfl

theorem Vertices.orbit (hW : Vertices W) (L : Γ →* lorentz 2) : Vertices (orbit L W) := fun i k =>
  ⟨fun h => (hW i.2 k).1 ((L i.1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2).map_eq_zero_iff.1 h), (L i.1).2.2.1 _ (hW i.2 k).2⟩

/-- For finitely many triangles, one looks at one triangle at a time. -/
theorem locFin_orbit [Finite T] (h : ∀ t, LocFin fun γ : Γ => orbit L W (γ, t)) : LocFin (orbit L W) := by
  intro x hx
  choose U hU hf using fun t => h t x hx
  refine ⟨⋂ t, U t, iInter_mem.2 hU, (finite_iUnion fun t => (hf t).image fun γ => (γ, t)).subset ?_⟩
  rintro ⟨γ, t⟩ ⟨z, hz, hzU, hzH⟩
  exact mem_iUnion.2 ⟨t, γ, ⟨z, hz, mem_iInter.1 hzU t, hzH⟩, rfl⟩

theorem isClosed_H : IsClosed (graph (hyperboloid 2)) := by
  have : graph (hyperboloid 2) = {z : Causal.Minkowski 2 | Causal.Flat.minkQ z = -1 ∧ 0 ≤ z.1} := by
    rw [graph_hyperboloid]; ext z
    refine ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.lt_of_ne fun h0 => ?_⟩⟩
    have := minkQ_nonneg_of_fst_eq_zero h0.symm
    rw [h.1] at this; norm_num at this
  rw [this]
  exact (isClosed_eq continuous_minkQ continuous_const).inter (isClosed_le continuous_const continuous_fst)

/-- Locally finite, read on the compact parts of `ℋ`. -/
theorem locFin_of_isCompact {ι : Type*} {V : ι → Fin 3 → Causal.Minkowski 2}
    (h : ∀ K ⊆ graph (hyperboloid 2), IsCompact K → {i | (triCone (V i) ∩ K).Nonempty}.Finite) : LocFin V := by
  intro x _
  exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    h _ inter_subset_right ((isCompact_closedBall x 1).inter_right isClosed_H)⟩

/-- The coefficient of a vertex `v` in a point `y` of `ℋ` such that `L(γ)y` has height `≤ C` is bounded, uniformly in `γ`: at once if `v` is time-like; if `v` is light-like, when the
heights of the `L(γ)v` are bounded below. The constant depends on `C`: it does not bound the coefficients on a whole triangle with an ideal vertex. -/
theorem exists_coeff_bound {L : Γ →* lorentz 2} {v : Causal.Minkowski 2} (hv : IsFutureCausal v)
    (ha : Causal.Flat.minkQ v = 0 → ∃ m > 0, ∀ γ, m ≤ ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v).1) (C : ℝ) :
    ∃ B : ℝ, ∀ (γ : Γ) (r : ℝ) (w y : Causal.Minkowski 2), 0 ≤ r → IsFutureCausal w → y = r • v + w → y ∈ graph (hyperboloid 2) →
      ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) y).1 ≤ C → r ≤ B := by
  by_cases hq : Causal.Flat.minkQ v = 0
  · obtain ⟨m, hm, h⟩ := ha hq
    refine ⟨C / m, fun γ r w y hr hw hy _ hC => (le_div_iff₀ hm).2 ?_⟩
    have h1 : ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) y).1 = r * ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v).1 +
        ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) w).1 := by rw [hy, map_add, map_smul]; rfl
    have h2 := ((L γ).2.2.1 w hw).1
    have h3 := mul_le_mul_of_nonneg_left (h γ) hr
    linarith
  · have hq' : 0 < -Causal.Flat.minkQ v := by have := hv.2.lt_of_ne hq; linarith
    refine ⟨1 / -Causal.Flat.minkQ v + 1, fun γ r w y hr hw hy hyH _ => ?_⟩
    rw [graph_hyperboloid] at hyH
    have h1 : Causal.Flat.minkQ y = r ^ 2 * Causal.Flat.minkQ v + 2 * r * minkB v w + Causal.Flat.minkQ w := by
      rw [hy, minkQ_eq_minkB, minkQ_eq_minkB, minkQ_eq_minkB]
      simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, minkB_comm w v]; ring
    rw [hyH.1] at h1
    have h2 := mul_nonneg hr (neg_nonneg.2 (minkB_nonpos_of_isFutureCausal hv hw))
    have h3 : r ^ 2 * -Causal.Flat.minkQ v ≤ 1 := by linarith [hw.2]
    by_contra! hB
    have h4 : 1 / -Causal.Flat.minkQ v < r := by linarith
    have h5 : 1 < r * -Causal.Flat.minkQ v := (div_lt_iff₀ hq').1 h4
    have h6 : 1 < r := by have : 0 < 1 / -Causal.Flat.minkQ v := by positivity
                          linarith
    nlinarith

/-- **The translates of one triangle are locally finite**, for `Γ` proper on `ℋ`, if the orbit of each ideal vertex, as a light-like vector, stays away from `0`. The ideal vertices
need not be parabolic fixed points. -/
theorem locFin_of_proper (hW : Vertices W) (hprop : ∀ K ⊆ graph (hyperboloid 2), IsCompact K →
      {γ : Γ | ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) '' K ∩ K).Nonempty}.Finite) (t : T)
    (haway : ∀ k, Causal.Flat.minkQ (W t k) = 0 → ∃ m > 0, ∀ γ, m ≤ ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W t k)).1) :
    LocFin fun γ : Γ => orbit L W (γ, t) := by
  refine locFin_of_isCompact fun K hK hKc => ?_
  obtain ⟨C, hC⟩ := (hKc.image (continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin 2)))).bddAbove
  choose B hB using fun k => exists_coeff_bound (hW t k).2 (haway k) C
  -- the part of the triangle whose translates can meet `K`
  let P : ℝ × ℝ × ℝ → Causal.Minkowski 2 := fun c => c.1 • W t 0 + c.2.1 • W t 1 + c.2.2 • W t 2
  have hP : Continuous P := by fun_prop
  have hK' : IsCompact (P '' (Icc 0 (B 0) ×ˢ Icc 0 (B 1) ×ˢ Icc 0 (B 2)) ∩ graph (hyperboloid 2)) :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hP).inter_right isClosed_H
  refine (hprop (K ∪ _) (union_subset hK inter_subset_right) (hKc.union hK')).subset ?_
  rintro γ ⟨z, ⟨r, s, u, hr, hs, hu, hz⟩, hzK⟩
  set y := P (r, s, u) with hy
  have hzy : (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) y = z := by
    rw [hz, hy]; simp only [P, map_add, map_smul]; rfl
  have c0 := isFutureCausal_smul hr (hW t 0).2
  have c1 := isFutureCausal_smul hs (hW t 1).2
  have c2 := isFutureCausal_smul hu (hW t 2).2
  have hyC : IsFutureCausal y := isFutureCausal_add (isFutureCausal_add c0 c1) c2
  have hyH : y ∈ graph (hyperboloid 2) := by
    have hzH := hK hzK
    rw [graph_hyperboloid] at hzH ⊢
    have h1 : Causal.Flat.minkQ y = -1 := by rw [← hzH.1, ← hzy, (L γ).2.1]
    refine ⟨h1, hyC.1.lt_of_ne fun h0 => ?_⟩
    have := minkQ_nonneg_of_fst_eq_zero h0.symm
    rw [h1] at this; norm_num at this
  have hzC : ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) y).1 ≤ C := by rw [hzy]; exact hC ⟨z, hzK, rfl⟩
  have b0 := hB 0 γ r _ y hr (isFutureCausal_add c1 c2) (by rw [hy]; simp only [P]; abel) hyH hzC
  have b1 := hB 1 γ s _ y hs (isFutureCausal_add c0 c2) (by rw [hy]; simp only [P]; abel) hyH hzC
  have b2 := hB 2 γ u _ y hu (isFutureCausal_add c0 c1) (by rw [hy]; simp only [P]; abel) hyH hzC
  exact ⟨z, ⟨y, .inr ⟨⟨(r, s, u), ⟨⟨hr, b0⟩, ⟨hs, b1⟩, ⟨hu, b2⟩⟩, rfl⟩, hyH⟩, hzy⟩, .inl hzK⟩

/-- **The degree of a family `Γ × T` with paired sides**: there is one number `d` such that the triangles over each point of `ℋ` that is on no side, counted
with orientation, are `d`; and if `d ≠ 0`, each point of `ℋ` is over a translate of a triangle. -/
theorem exists_degree_orbit (hW : Vertices W) (hfin : LocFin (orbit L W)) {σ : Equiv.Perm (T × Fin 3)} {g : T × Fin 3 → Γ} (h : SidePairing L W σ g) :
    ∃ d : ℤ, (∀ x ∈ graph (hyperboloid 2), OffSides (orbit L W) x → count (orbit L W) x = d) ∧
      (d ≠ 0 → ∀ x ∈ graph (hyperboloid 2), ∃ (γ : Γ) (t : T), x ∈ triCone fun k => (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W t k)) := by
  obtain ⟨d, hd⟩ := exists_degree (hW.orbit L) hfin h.cancels
  refine ⟨d, hd, fun h0 x hx => ?_⟩
  obtain ⟨z, ⟨-, hz⟩, gz⟩ := exists_offSides hfin hx univ_mem
  obtain ⟨⟨γ, t⟩, hi⟩ := exists_mem_triCone (hW.orbit L) hfin h.cancels hz gz (by rwa [hd z hz gz]) hx
  exact ⟨γ, t, hi⟩

end Action

/-! ## § 6 Near an ideal vertex -/

/-- **The count of a triangle with an ideal vertex `v 2`**, over a point that is on the side of `v 2` of the plane of `v 0`, `v 1`: it is a difference of two terms, one for each of
the two other sides. -/
theorem cnt_ideal {v : Fin 3 → Causal.Minkowski 2} (hv : ∀ k, IsFutureCausal (v k)) (hq : Causal.Flat.minkQ (v 2) = 0) {x : Causal.Minkowski 2}
    (hx : IsFutureTimelike x) (h1 : vol3 (v 1) (v 2) x ≠ 0) (h0 : vol3 (v 0) (v 2) x ≠ 0) (hd : 0 < vol3 (v 0) (v 1) x * vol3 (v 0) (v 1) (v 2)) :
    cnt v x = pos (vol3 (v 1) (v 2) x) - pos (vol3 (v 0) (v 2) x) := by
  set D := vol3 (v 0) (v 1) (v 2) with hD
  have hD0 : D ≠ 0 := by rintro h; rw [h, mul_zero] at hd; exact lt_irrefl _ hd
  have h2 : vol3 (v 2) (v 0) x = -vol3 (v 0) (v 2) x := vol3_swap _ _ _
  have hz : 0 < vol3 (v 0) (v 1) x / D := by
    rw [div_eq_mul_inv]; have := mul_pos hd (mul_self_pos.2 (inv_ne_zero hD0)); field_simp at this ⊢; exact this
  -- `x` is not behind the ideal vertex
  have hb : ¬(vol3 (v 1) (v 2) x / D < 0 ∧ vol3 (v 2) (v 0) x / D < 0) := by
    rintro ⟨p, q⟩
    have hc := cramer (v 0) (v 1) (v 2) x
    have hc' : x + ((-(vol3 (v 1) (v 2) x / D)) • v 0 + (-(vol3 (v 2) (v 0) x / D)) • v 1) = (vol3 (v 0) (v 1) x / D) • v 2 := by
      have : x = D⁻¹ • (vol3 (v 1) (v 2) x • v 0 + vol3 (v 2) (v 0) x • v 1 + vol3 (v 0) (v 1) x • v 2) := by rw [← hc, inv_smul_smul₀ hD0]
      generalize vol3 (v 1) (v 2) x = X₁ at this ⊢
      generalize vol3 (v 2) (v 0) x = X₂ at this ⊢
      generalize vol3 (v 0) (v 1) x = X₃ at this ⊢
      rw [this]; simp only [div_eq_inv_mul]; module
    have hs : ∀ {r : ℝ} {z : Causal.Minkowski 2}, 0 ≤ r → IsFutureCausal z → IsFutureCausal (r • z) := fun hr hz =>
      ⟨mul_nonneg hr hz.1, by rw [minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz.2⟩
    have hf := isFutureTimelike_add hx (isFutureCausal_add (hs (neg_nonneg.2 p.le) (hv 0)) (hs (neg_nonneg.2 q.le) (hv 1)))
    have := hf.2
    rw [hc', minkQ_smul, hq, mul_zero] at this; exact lt_irrefl _ this
  have hmem := mem_triCone_iff hD0 (x := x)
  rw [← hD] at hmem
  rcases lt_or_gt_of_ne hD0 with n | n
  · rw [div_neg_iff, div_neg_iff] at hb
    rw [h2] at hb hmem
    simp only [div_nonneg_iff] at hmem
    have hz' : vol3 (v 0) (v 1) x < 0 := by
      rcases div_pos_iff.1 hz with h | h
      · exact absurd n h.2.not_gt
      · exact h.1
    rcases lt_or_gt_of_ne h1 with p | p <;> rcases lt_or_gt_of_ne h0 with q | q
    · rw [cnt_of_notMem (by rw [hmem]; simp only [n.not_ge, and_false, false_or, n.le, and_true]; rintro ⟨-, h, -⟩; linarith), pos, pos, if_neg p.not_gt, if_neg q.not_gt]; rfl
    · rw [cnt_of_mem (hmem.2 ⟨.inr ⟨p.le, n.le⟩, .inr ⟨by linarith, n.le⟩, .inr ⟨hz'.le, n.le⟩⟩), pos, pos, if_neg p.not_gt, if_pos q, ← hD, sign_neg n]; rfl
    · exact absurd ⟨.inl ⟨p, n⟩, .inl ⟨by linarith, n⟩⟩ hb
    · rw [cnt_of_notMem (by rw [hmem]; simp only [n.not_ge, and_false, false_or, n.le, and_true]; rintro ⟨h, -⟩; linarith), pos, pos, if_pos p, if_pos q]; rfl
  · rw [div_neg_iff, div_neg_iff] at hb
    rw [h2] at hb hmem
    simp only [div_nonneg_iff] at hmem
    have hz' : 0 < vol3 (v 0) (v 1) x := by
      rcases div_pos_iff.1 hz with h | h
      · exact h.1
      · exact absurd n h.2.not_gt
    rcases lt_or_gt_of_ne h1 with p | p <;> rcases lt_or_gt_of_ne h0 with q | q
    · rw [cnt_of_notMem (by rw [hmem]; simp only [n.not_ge, and_false, or_false, n.le, and_true]; rintro ⟨h, -⟩; linarith), pos, pos, if_neg p.not_gt, if_neg q.not_gt]; rfl
    · exact absurd ⟨.inr ⟨p, n⟩, .inr ⟨by linarith, n⟩⟩ hb
    · rw [cnt_of_mem (hmem.2 ⟨.inl ⟨p.le, n.le⟩, .inl ⟨by linarith, n.le⟩, .inl ⟨hz'.le, n.le⟩⟩), pos, pos, if_pos p, if_neg q.not_gt, ← hD, sign_pos n]; rfl
    · rw [cnt_of_notMem (by rw [hmem]; simp only [n.not_ge, and_false, or_false, n.le, and_true]; rintro ⟨-, h, -⟩; linarith), pos, pos, if_pos p, if_pos q]; rfl

/-- A sum that telescopes over `ℤ`, with a step `k`. -/
theorem finsum_shift_sub (A : ℤ → ℤ) {a b : ℤ} {M : ℕ} (hlo : ∀ n : ℤ, n ≤ -M → A n = a) (hhi : ∀ n : ℤ, M ≤ n → A n = b) (k : ℤ) :
    ∑ᶠ n : ℤ, (A (n + k) - A n) = k * (b - a) := by
  have hfin : ∀ k : ℤ, (Function.support fun n : ℤ => A (n + k) - A n).Finite := fun k => by
    refine (Set.finite_Icc (-(M : ℤ) - |k|) (M + |k|)).subset fun n hn => ?_
    by_contra h
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    refine hn ?_
    have h1 := le_abs_self k
    have h2 := neg_abs_le k
    rcases h with h | h
    · show A (n + k) - A n = 0
      rw [hlo _ (by omega), hlo _ (by have := abs_nonneg k; omega), sub_self]
    · show A (n + k) - A n = 0
      rw [hhi _ (by omega), hhi _ (by have := abs_nonneg k; omega), sub_self]
  have h1 : ∑ᶠ n : ℤ, (A (n + 1) - A n) = b - a := by
    have hinj : Set.InjOn (fun i : ℕ => (i : ℤ) - M) ((Finset.range (2 * M) : Finset ℕ) : Set ℕ) := fun i _ j _ h => by simpa using h
    rw [finsum_eq_sum_of_support_subset (s := (Finset.range (2 * M)).image fun i : ℕ => (i : ℤ) - M), Finset.sum_image hinj]
    · have := Finset.sum_range_sub (fun i : ℕ => A ((i : ℤ) - M)) (2 * M)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_sub] at this
      rw [hhi _ (by omega), hlo _ (by omega)] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [show (i : ℤ) - M + 1 = i + 1 - M by ring]
    · intro n hn
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      by_contra h
      refine hn ?_
      show A (n + 1) - A n = 0
      by_cases c : n < -M
      · rw [hlo _ (by omega), hlo _ (by omega), sub_self]
      · by_cases c' : (M : ℤ) ≤ n
        · rw [hhi _ (by omega), hhi _ (by omega), sub_self]
        · exact absurd ⟨(n + M).toNat, by omega, by omega⟩ h
  have step : ∀ k : ℤ, ∑ᶠ n : ℤ, (A (n + (k + 1)) - A n) = ∑ᶠ n : ℤ, (A (n + k) - A n) + (b - a) := fun k => by
    have h2 : ∑ᶠ n : ℤ, (A (n + k + 1) - A (n + k)) = b - a := by
      rw [← h1]; exact finsum_comp_equiv (Equiv.addRight k) (f := fun n => A (n + 1) - A n)
    have hf2 : (Function.support fun n : ℤ => A (n + k + 1) - A (n + k)).Finite :=
      (hfin 1).preimage (f := fun n : ℤ => n + k) (add_left_injective k).injOn
    rw [← h2, ← finsum_add_distrib (hfin k) hf2]
    exact finsum_congr fun n => by rw [← add_assoc]; ring
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]; ring
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-- The same for the signs of an arithmetic progression. -/
theorem finsum_pos_sub {f : ℤ → ℝ} {β : ℝ} (hβ : β ≠ 0) (hf : ∀ n, f (n + 1) = f n + β) (k : ℤ) :
    ∑ᶠ n : ℤ, (pos (f (n + k)) - pos (f n)) = k * (SignType.sign β : ℤ) := by
  have hf' : ∀ n : ℤ, f n = f 0 + n * β := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hf, ih]; push_cast; ring
    | pred i ih =>
      have := hf (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      push_cast at this ⊢; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (|f 0| / |β|)
  rw [div_lt_iff₀ (abs_pos.2 hβ)] at hM
  have big : ∀ n : ℤ, (M : ℤ) ≤ n → |f 0| < n * |β| := fun n hn => by
    have : (M : ℝ) ≤ n := by exact_mod_cast hn
    exact hM.trans_le (mul_le_mul_of_nonneg_right this (abs_nonneg _))
  have big' : ∀ n : ℤ, n ≤ -(M : ℤ) → |f 0| < -n * |β| := fun n hn => by
    have := big (-n) (by omega); push_cast at this; exact this
  have a1 := le_abs_self (f 0)
  have a2 := neg_abs_le (f 0)
  rcases lt_or_gt_of_ne hβ with h | h
  · rw [abs_of_neg h] at big big'
    rw [finsum_shift_sub (fun n => pos (f n)) (a := 1) (b := 0) (M := M) (fun n hn => if_pos (by rw [hf']; linarith [big' n hn]))
      (fun n hn => if_neg (by rw [hf']; linarith [big n hn])), sign_neg h]; rfl
  · rw [abs_of_pos h] at big big'
    rw [finsum_shift_sub (fun n => pos (f n)) (a := 0) (b := 1) (M := M) (fun n hn => if_neg (by rw [hf']; linarith [big' n hn]))
      (fun n hn => if_pos (by rw [hf']; linarith [big n hn])), sign_pos h]; rfl

section Strip

variable {A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2} {u o x : Causal.Minkowski 2}

/-- One step of `A` that fixes the light-like `u`: the plane of `Ay`, `u` turns by an amount that `y` gives by `⟨y, u⟩` only. -/
theorem vol3_step (hA : A ∈ lorentz 2) (hu0 : u ≠ 0) (hq : Causal.Flat.minkQ u = 0) (hAu : A u = u) (y x : Causal.Minkowski 2) :
    minkB y u * (vol3 (A y) u x - vol3 y u x) = minkB x u * vol3 u y (A y) := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have N := F.isNullRot2_of_fix hA hAu
  set a := -minkB (A e) w
  have hy := F.expand y
  have hx := F.expand x
  set α := -minkB y w
  set β := minkB y e
  set γ := -minkB y u with hγ
  set γ' := -minkB x u with hγ'
  have hAy : A y = (α + β * a + γ * (a ^ 2 / 2)) • u + (β + γ * a) • e + γ • w := by
    conv_lhs => rw [hy]
    rw [map_add, map_add, map_smul, map_smul, map_smul, N.hu, N.he, N.hw]; module
  rw [show minkB y u = -γ by rw [hγ, neg_neg], show minkB x u = -γ' by rw [hγ', neg_neg], hAy]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hy]
  simp only [vol3_eq, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vol3_fix_ne_zero (hA : A ∈ lorentz 2) (hA1 : A ≠ 1) (hu0 : u ≠ 0) (hq : Causal.Flat.minkQ u = 0) (hAu : A u = u) (ho : minkB o u ≠ 0) :
    vol3 u o (A o) ≠ 0 := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have N := F.isNullRot2_of_fix hA hAu
  set a := -minkB (A e) w
  have ha0 : a ≠ 0 := fun h0 => hA1 (by rw [h0] at N; exact N.eq_one F)
  have hv : vol3 u e w ≠ 0 := by
    have h1 := (basis3.isUnit_det F.basis).ne_zero
    have h2 : (F.basis : Fin 3 → Causal.Minkowski 2) = ![u, e, w] := funext F.basis_apply
    rwa [h2, ← vol3_eq_det] at h1
  have hy := F.expand o
  set α := -minkB o w
  set β := minkB o e
  set γ := -minkB o u with hγ
  have hAy : A o = (α + β * a + γ * (a ^ 2 / 2)) • u + (β + γ * a) • e + γ • w := by
    conv_lhs => rw [hy]
    rw [map_add, map_add, map_smul, map_smul, map_smul, N.hu, N.he, N.hw]; module
  have : vol3 u o (A o) = -(γ ^ 2 * a * vol3 u e w) := by
    rw [hAy]; conv_lhs => rw [hy]
    simp only [vol3_eq, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [this, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.2 ho)) ha0) hv

/-- In a small horoball of the ideal point `u`, all the points are on the side of `u` of the plane of `o`, `p`. -/
theorem exists_deep (hu0 : u ≠ 0) (hu : IsFutureCausal u) (hq : Causal.Flat.minkQ u = 0) {o p : Causal.Minkowski 2} (hU : vol3 o p u ≠ 0) :
    ∃ ε > 0, ∀ y ∈ graph (hyperboloid 2), -minkB y u < ε → 0 < vol3 o p y * vol3 o p u := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  set U := vol3 o p u
  set P := vol3 o p e
  set W := vol3 o p w
  have hU2 : 0 < U ^ 2 := by positivity
  have hK : 0 < |P * U| + 2 * |W * U| + 1 := by positivity
  refine ⟨min 1 (U ^ 2 / (|P * U| + 2 * |W * U| + 1)), lt_min one_pos (div_pos hU2 hK), fun y hy hh => ?_⟩
  have hyF := future_of_mem hy
  have hyQ : Causal.Flat.minkQ y = -1 := by rw [graph_hyperboloid] at hy; exact hy.1
  have he := F.expand y
  have hB := F.minkB_eq y y
  rw [← minkQ_eq_minkB, hyQ] at hB
  have hh0 : 0 < -minkB y u := neg_pos.2 (minkB_neg_of_isFutureTimelike hyF hu hu0)
  set α := -minkB y w with hα
  set β := minkB y e
  set h := -minkB y u with hh'
  have hB' : 2 * h * α = 1 + β ^ 2 := by rw [hα, hh']; linarith
  have hvol : vol3 o p y = α * U + β * P + h * W := by
    conv_lhs => rw [he]
    rw [vol3_add_right, vol3_add_right, vol3_smul_right, vol3_smul_right, vol3_smul_right]
  have h1 : h < 1 := hh.trans_le (min_le_left _ _)
  have h2 : h * (|P * U| + 2 * |W * U| + 1) < U ^ 2 := (lt_div_iff₀ hK).1 (hh.trans_le (min_le_right _ _))
  have key : 0 < 2 * h * (vol3 o p y * U) := by
    have e1 : 2 * h * (vol3 o p y * U) = (1 + β ^ 2) * U ^ 2 + 2 * h * (β * (P * U)) + 2 * h * (h * (W * U)) := by
      rw [hvol, ← hB']; ring
    have b1 : -((1 + β ^ 2) * |P * U|) ≤ 2 * (β * (P * U)) := by
      have : |2 * (β * (P * U))| ≤ (1 + β ^ 2) * |P * U| := by
        rw [abs_mul, abs_mul, abs_two, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        nlinarith [sq_nonneg (|β| - 1), sq_abs β]
      linarith [neg_abs_le (2 * (β * (P * U)))]
    have b2 : -((1 + β ^ 2) * |W * U|) ≤ h * (W * U) := by
      have : |h * (W * U)| ≤ (1 + β ^ 2) * |W * U| := by
        rw [abs_mul, abs_of_pos hh0]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg β]) (abs_nonneg _)
      linarith [neg_abs_le (h * (W * U))]
    have b3 : (1 + β ^ 2) * (h * (|P * U| + 2 * |W * U| + 1)) < (1 + β ^ 2) * U ^ 2 := mul_lt_mul_of_pos_left h2 (by positivity)
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left b1 hh0.le, mul_le_mul_of_nonneg_left b2 hh0.le, mul_pos (show 0 < 1 + β ^ 2 by positivity) hh0]
  exact (mul_pos_iff_of_pos_left (by positivity)).1 key

/-- In a small horoball of `u`, a point of the plane of `o`, `u` is on the side `[o, u]`. -/
theorem mem_side_of_deep (hu0 : u ≠ 0) (hu : IsFutureCausal u) (hq : Causal.Flat.minkQ u = 0) (ho : o ∈ graph (hyperboloid 2)) (hx : x ∈ graph (hyperboloid 2))
    (h : -minkB x u ≤ -minkB o u) (h0 : vol3 o u x = 0) : x ∈ sideCone o u := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have hxu := minkB_neg_of_isFutureTimelike (future_of_mem hx) hu hu0
  have hou := minkB_neg_of_isFutureTimelike (future_of_mem ho) hu hu0
  have hxQ : Causal.Flat.minkQ x = -1 := by rw [graph_hyperboloid] at hx; exact hx.1
  have hoQ : Causal.Flat.minkQ o = -1 := by rw [graph_hyperboloid] at ho; exact ho.1
  set s := minkB x u / minkB o u with hs
  have hs0 : 0 < s := div_pos_of_neg_of_neg hxu hou
  have hs1 : s ≤ 1 := by rw [hs, div_le_one_of_neg hou]; linarith
  have hz := F.expand (x - s • o)
  have hzu : minkB (x - s • o) u = 0 := by
    rw [minkB_sub_left, minkB_smul_left, hs, div_mul_cancel₀ _ hou.ne, sub_self]
  rw [hzu, neg_zero, zero_smul, add_zero] at hz
  set t := -minkB (x - s • o) w
  set β := minkB (x - s • o) e
  have hv : vol3 u e w ≠ 0 := by
    have h1 := (basis3.isUnit_det F.basis).ne_zero
    have h2 : (F.basis : Fin 3 → Causal.Minkowski 2) = ![u, e, w] := funext F.basis_apply
    rwa [h2, ← vol3_eq_det] at h1
  have hx' : x = s • o + (t • u + β • e) := by rw [← hz]; abel
  have hβ : β = 0 := by
    have e1 : vol3 o u x = β * vol3 o u e := by
      rw [hx', vol3_add_right, vol3_add_right, vol3_smul_right, vol3_smul_right, vol3_smul_right, vol3_self_outer, vol3_self_right]; ring
    have e2 : vol3 o u e = -minkB o u * vol3 u e w := by
      conv_lhs => rw [F.expand o]
      simp only [vol3_eq, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h0, e2] at e1
    exact (mul_eq_zero.1 e1.symm).resolve_right (mul_ne_zero (neg_ne_zero.2 hou.ne) hv)
  rw [hβ, zero_smul, add_zero] at hx'
  refine ⟨s, t, hs0.le, ?_, hx'⟩
  have hQ : Causal.Flat.minkQ x = -s ^ 2 + 2 * (s * t) * minkB o u := by
    rw [hx', minkQ_eq_minkB]
    simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, minkB_comm u o]
    rw [← minkQ_eq_minkB, ← minkQ_eq_minkB, hoQ, hq]; ring
  by_contra ht
  rw [hxQ] at hQ
  nlinarith [mul_pos (mul_pos hs0 (neg_pos.2 (not_le.1 ht))) (neg_pos.2 hou)]

/-- **The count near an ideal vertex.** `A ≠ 1` in `SO₀(1, 2)` fixes the light-like `u`, `o ∈ ℋ`. The triangles `(Aⁿo, Aⁿ⁺ᵏo, u)`, `n ∈ ℤ`, the translates by the powers of
`A` of the triangle `(o, Aᵏo, u)`, over a point of a small horoball of `u` that is on none of their sides, are `k` or `−k`, the sign being that of `det(u, o, Ao)`. -/
theorem strip_count (hA : A ∈ lorentz 2) (hA1 : A ≠ 1) (hu0 : u ≠ 0) (hu : IsFutureCausal u) (hq : Causal.Flat.minkQ u = 0) (hAu : A u = u)
    (ho : o ∈ graph (hyperboloid 2)) (k : ℤ) :
    ∃ ε > 0, ∀ x ∈ graph (hyperboloid 2), -minkB x u < ε → OffSides (fun n : ℤ => ![(A ^ n) o, (A ^ (n + k)) o, u]) x →
      count (fun n : ℤ => ![(A ^ n) o, (A ^ (n + k)) o, u]) x = k * (SignType.sign (vol3 u o (A o)) : ℤ) := by
  have hou := minkB_neg_of_isFutureTimelike (future_of_mem ho) hu hu0
  have hmem : ∀ n : ℤ, A ^ n ∈ lorentz 2 := fun n => (lorentz 2).zpow_mem hA n
  have hAinv : (A⁻¹) u = u := by
    conv_lhs => rw [← hAu]
    exact A.symm_apply_apply u
  have hfix : ∀ n : ℤ, (A ^ n) u = u := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [zpow_add_one, LinearEquiv.mul_apply, hAu, ih]
    | pred i ih => rw [zpow_sub_one, LinearEquiv.mul_apply, hAinv, ih]
  have hBn : ∀ (n : ℤ) y, minkB ((A ^ n) y) u = minkB y u := fun n y => by
    conv_lhs => rw [← hfix n]
    exact lorentz.minkB_apply (hmem n) y u
  have hVn : ∀ (n : ℤ) a b c, vol3 ((A ^ n) a) ((A ^ n) b) ((A ^ n) c) = vol3 a b c := fun n a b c => vol3_lorentz ⟨A ^ n, hmem n⟩ a b c
  have hHn : ∀ (n : ℤ) {y}, y ∈ graph (hyperboloid 2) → (A ^ n) y ∈ graph (hyperboloid 2) := fun n {y} hy => by
    rw [graph_hyperboloid] at hy ⊢
    have h1 := (hmem n).2.1 y ⟨hy.2.le, by rw [hy.1]; norm_num⟩
    have h2 : Causal.Flat.minkQ ((A ^ n) y) = -1 := by rw [(hmem n).1, hy.1]
    refine ⟨h2, h1.1.lt_of_ne fun h0 => ?_⟩
    have := minkQ_nonneg_of_fst_eq_zero h0.symm
    rw [h2] at this; norm_num at this
  have hsucc : ∀ (n : ℤ) y, (A ^ (n + 1)) y = A ((A ^ n) y) := fun n y => by rw [add_comm, zpow_one_add]; rfl
  set κ := vol3 u o (A o) with hκ
  have hκ0 : κ ≠ 0 := vol3_fix_ne_zero hA hA1 hu0 hq hAu hou.ne
  -- the planes of `Aⁿo`, `u` turn at a constant speed
  have hstep : ∀ (x : Causal.Minkowski 2) (n : ℤ), vol3 ((A ^ (n + 1)) o) u x = vol3 ((A ^ n) o) u x + minkB x u / minkB o u * κ := fun x n => by
    have h := vol3_step hA hu0 hq hAu ((A ^ n) o) x
    have h2 : vol3 u ((A ^ n) o) (A ((A ^ n) o)) = κ := by
      have h3 : A ((A ^ n) o) = (A ^ n) (A o) := by rw [← hsucc, zpow_add_one]; rfl
      rw [h3]; conv_lhs => rw [← hfix n]
      exact hVn n _ _ _
    rw [hBn, h2, ← hsucc] at h
    have := hou.ne
    field_simp; linarith
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, one_pos, fun x _ _ _ => ?_⟩
    rw [count, zero_mul]
    refine finsum_eq_zero_of_forall_eq_zero fun n => cnt_of_flat ?_ x
    show vol3 ((A ^ n) o) ((A ^ (n + 0)) o) u = 0
    rw [add_zero, vol3_self_left]
  have hU : vol3 o ((A ^ k) o) u ≠ 0 := by
    have h : ∀ n : ℤ, vol3 ((A ^ n) o) u o = n * κ := fun n => by
      induction n using Int.induction_on with
      | zero => simp [vol3_self_outer]
      | succ i ih => rw [hstep, ih, div_self hou.ne]; push_cast; ring
      | pred i ih =>
        have h1 := hstep o (-(i : ℤ) - 1)
        rw [sub_add_cancel, ih, div_self hou.ne] at h1
        push_cast at h1 ⊢; linarith
    rw [vol3_cycle, h]
    exact mul_ne_zero (by exact_mod_cast hk) hκ0
  obtain ⟨ε, hε, hdeep⟩ := exists_deep hu0 hu hq hU
  refine ⟨min ε (-minkB o u), lt_min hε (neg_pos.2 hou), fun x hx hxu gx => ?_⟩
  have hxu1 := hxu.trans_le (min_le_left _ _)
  have hxu2 := hxu.trans_le (min_le_right _ _)
  have hxneg := minkB_neg_of_isFutureTimelike (future_of_mem hx) hu hu0
  have hoff : ∀ n : ℤ, vol3 ((A ^ n) o) u x ≠ 0 := fun n h0 => by
    obtain ⟨s, t, hs, ht, he⟩ := mem_side_of_deep hu0 hu hq (hHn n ho) hx (by rw [hBn]; exact hxu2.le) h0
    exact gx n 2 ⟨t, s, ht, hs, by rw [he, add_comm]; rfl⟩
  have hD : ∀ n : ℤ, 0 < vol3 ((A ^ n) o) ((A ^ (n + k)) o) x * vol3 ((A ^ n) o) ((A ^ (n + k)) o) u := fun n => by
    have e1 : ∀ y, vol3 ((A ^ n) o) ((A ^ (n + k)) o) y = vol3 o ((A ^ k) o) ((A ^ (-n)) y) := fun y => by
      have h1 : (A ^ n) ((A ^ (-n)) y) = y := by rw [← LinearEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
      rw [← hVn n o, h1, zpow_add]; rfl
    rw [e1, e1, hfix]
    exact hdeep _ (hHn _ hx) (by rw [hBn]; exact hxu1)
  have hcnt : ∀ n : ℤ, cnt ![(A ^ n) o, (A ^ (n + k)) o, u] x = pos (vol3 ((A ^ (n + k)) o) u x) - pos (vol3 ((A ^ n) o) u x) := fun n =>
    cnt_ideal (v := ![(A ^ n) o, (A ^ (n + k)) o, u])
      (by
        intro i; fin_cases i
        · exact (future_of_mem (hHn n ho)).isFutureCausal
        · exact (future_of_mem (hHn (n + k) ho)).isFutureCausal
        · exact hu) hq (future_of_mem hx) (hoff (n + k)) (hoff n) (hD n)
  have hr : 0 < minkB x u / minkB o u := div_pos_of_neg_of_neg hxneg hou
  rw [count, finsum_congr hcnt, finsum_pos_sub (f := fun n => vol3 ((A ^ n) o) u x) (mul_ne_zero hr.ne' hκ0) (hstep x), sign_mul, sign_pos hr, one_mul]

end Strip

/-! ## § 7 An instance: the modular group and one triangle with two ideal vertices -/

namespace Farey

open Matrix.SpecialLinearGroup in
/-- `SL₂(ℤ) → SO₀(1, 2)`. -/
noncomputable def L : SL(2, ℤ) →* lorentz 2 := spinLorentz.comp (map (Int.castRingHom ℝ))

/-- The triangle: two ideal vertices, and one in `ℋ`, a third of the ideal triangle `0, 1, ∞`. -/
def W : Unit → Fin 3 → Causal.Minkowski 2 := fun _ => ![mink3 1 1 0, mink3 1 (-1) 0, mink3 4 0 2]

theorem L_apply (g : SL(2, ℤ)) (v : Causal.Minkowski 2) :
    (L g : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v = spinL (g 0 0) (g 0 1) (g 1 0) (g 1 1) v := rfl

/-- `(0 −1; 1 0)` turns the ideal side over; `(−1 1; −1 0)`, of order `3`, sends one of the two other sides to the other. -/
def g : Unit × Fin 3 → SL(2, ℤ) := fun e =>
  ![⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, ⟨!![-1, 1; -1, 0], by simp [Matrix.det_fin_two]⟩, ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two]⟩] e.2

def σ : Equiv.Perm (Unit × Fin 3) := Equiv.prodCongr (Equiv.refl _) (Equiv.swap 1 2)

theorem sidePairing : SidePairing L W σ g := by
  rintro ⟨⟨⟩, k⟩
  refine ⟨⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;> rw [one_smul, L_apply, spinL_apply] <;> fin_cases k <;>
    apply mink3_ext <;> simp [σ, g, W, Equiv.swap_apply_def] <;> norm_num

theorem vertices : Vertices W := by
  have h : ∀ {t x y : ℝ}, 0 < t → -t ^ 2 + x ^ 2 + y ^ 2 ≤ 0 → mink3 t x y ≠ 0 ∧ IsFutureCausal (mink3 t x y) := fun ht hq =>
    ⟨fun h0 => ht.ne' (congrArg Prod.fst h0), ht.le, by rw [minkQ_coords]; simpa using hq⟩
  rintro ⟨⟩ k
  fin_cases k
  · exact h one_pos (by norm_num)
  · exact h one_pos (by norm_num)
  · exact h (by norm_num) (by norm_num)

/-- The two bounds: `P`, `Q`, `R` are the heights of the three ideal vertices of a triangle of the Farey tessellation. -/
theorem bound {t₁ t₂ t₃ P Q R C : ℝ} (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hsum : t₁ * P + t₂ * Q + t₃ * R ≤ C)
    (hq : 1 ≤ 4 * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃)) (hPQR : P ≤ 2 * (Q + R)) : P ≤ 24 * C ^ 2 := by
  by_contra! hB
  have m1 := mul_nonneg h1 (zero_le_one.trans hP)
  have m2 := mul_nonneg h2 (zero_le_one.trans hQ)
  have m3 := mul_nonneg h3 (zero_le_one.trans hR)
  have a1 : t₁ * P ≤ C := by linarith
  have a2 : t₂ ≤ C := by nlinarith
  have a3 : t₃ ≤ C := by nlinarith
  have hC : 0 ≤ C := h2.trans a2
  have hP0 : 0 < P := by linarith
  -- one of `Q`, `R` is at least a quarter of `P`
  have main : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s ≤ C → t ≤ C → s * P ≤ 4 * C → 1 ≤ 4 * (t₁ * s + t₁ * t + s * t) → False := by
    intro s t hs ht hs' ht' hsP hq
    have b1 : t₁ * P * s ≤ C * C := mul_le_mul a1 hs' hs hC
    have b2 : t₁ * P * t ≤ C * C := mul_le_mul a1 ht' ht hC
    have b3 : s * P * t ≤ 4 * C * C := mul_le_mul hsP ht' ht (by linarith)
    nlinarith
  by_cases hQ4 : P ≤ 4 * Q
  · exact main h2 h3 a2 a3 (by nlinarith) hq
  · exact main h3 h2 a3 a2 (by nlinarith) (by linarith)

theorem locFin : LocFin (orbit L W) := by
  refine locFin_orbit fun ⟨⟩ x _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (24 * (x.1 + 1) ^ 2)
  refine ⟨{z | z.1 < x.1 + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds (by simp), ?_⟩
  have hfin : {M : Matrix (Fin 2) (Fin 2) ℤ | ∀ i j, M i j ∈ Set.Icc (-(n : ℤ)) n}.Finite :=
    Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : SL(2, ℤ) => (γ : Matrix (Fin 2) (Fin 2) ℤ)) Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨z, ⟨r, s, t, hr, hs, ht, hz⟩, hzU, hzH⟩
  rw [graph_hyperboloid] at hzH
  have hdet : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by have := γ.2; rwa [Matrix.det_fin_two] at this
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set d := γ 1 1
  have hdet' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have e1 : z.1 = (r + t) * ((a : ℝ) ^ 2 + c ^ 2) + (s + t) * ((b : ℝ) ^ 2 + d ^ 2) + t * (((a : ℝ) + b) ^ 2 + (c + d) ^ 2) := by
    rw [hz]
    show (r • (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 1 0) + s • (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 (-1) 0) +
      t • (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 4 0 2)).1 = _
    simp only [L_apply, spinL_apply, Prod.fst_add, Prod.smul_fst, mink3_fst, mink3_snd_zero, mink3_snd_one, smul_eq_mul]; ring
  have e2 : 4 * ((r + t) * (s + t) + (r + t) * t + (s + t) * t) = 1 := by
    have h1 : z = (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (r • mink3 1 1 0 + s • mink3 1 (-1) 0 + t • mink3 4 0 2) := by
      rw [hz, map_add, map_add, map_smul, map_smul, map_smul]; rfl
    have h2 := hzH.1
    rw [h1, (L γ).2.1, minkQ_coords] at h2
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, mink3_fst, mink3_snd_zero, mink3_snd_one,
      smul_eq_mul] at h2
    linarith
  have one : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → (1 : ℝ) ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := fun p q h => by
    have : (1 : ℤ) ≤ p ^ 2 + q ^ 2 := by
      rcases h with h | h
      · nlinarith [sq_nonneg q, Int.one_le_abs h, sq_abs p, abs_nonneg p]
      · nlinarith [sq_nonneg p, Int.one_le_abs h, sq_abs q, abs_nonneg q]
    exact_mod_cast this
  have hP := one a c (by by_contra! h; rw [h.1, h.2] at hdet; simp at hdet)
  have hQ := one b d (by by_contra! h; rw [h.1, h.2] at hdet; simp at hdet)
  have hR := one (a + b) (c + d) (by
    by_contra! h
    have h3 : b = -a := by omega
    have h4 : d = -c := by omega
    rw [h3, h4] at hdet; ring_nf at hdet; omega)
  push_cast at hR
  have hC : z.1 ≤ x.1 + 1 := le_of_lt hzU
  rw [e1] at hC
  have bP := bound (by linarith) (by linarith) ht hP hQ hR hC (by linarith) (by nlinarith [sq_nonneg ((a : ℝ) + 2 * b), sq_nonneg ((c : ℝ) + 2 * d)])
  have bQ := bound (C := x.1 + 1) (t₁ := s + t) (t₂ := r + t) (by linarith) (by linarith) ht hQ hP hR (by linarith) (by linarith)
    (by nlinarith [sq_nonneg ((b : ℝ) + 2 * a), sq_nonneg ((d : ℝ) + 2 * c)])
  have ent : ∀ p : ℤ, (p : ℝ) ^ 2 < n → p ∈ Set.Icc (-(n : ℤ)) n := fun p hp => by
    have h : p ^ 2 < (n : ℤ) := by exact_mod_cast hp
    constructor <;> nlinarith [sq_nonneg (p - 1), sq_nonneg (p + 1), sq_nonneg p]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ent a (by nlinarith [sq_nonneg (c : ℝ)])
  · exact ent b (by nlinarith [sq_nonneg (d : ℝ)])
  · exact ent c (by nlinarith [sq_nonneg (a : ℝ)])
  · exact ent d (by nlinarith [sq_nonneg (b : ℝ)])

theorem vol3_W : vol3 (W () 0) (W () 1) (W () 2) = -4 := by
  rw [vol3_eq]; simp [W]; try norm_num

/-- **All the hypotheses hold at once**, for the infinite family `SL₂(ℤ) × {W}`, two of the three vertices being ideal; the degree is not zero, and the translates of the triangle cover
`ℋ`. -/
theorem instance_farey : Vertices W ∧ LocFin (orbit L W) ∧ SidePairing L W σ g ∧
    (∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ graph (hyperboloid 2), OffSides (orbit L W) x → count (orbit L W) x = d) ∧
    ∀ x ∈ graph (hyperboloid 2), ∃ γ : SL(2, ℤ), x ∈ triCone fun k => (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (W () k) := by
  obtain ⟨d, hd, hcov⟩ := exists_degree_orbit vertices locFin sidePairing
  have hd0 : d ≠ 0 := by
    have hp : IsFutureTimelike (mink3 6 0 2) := ⟨by simp, by rw [minkQ_coords]; simp; norm_num⟩
    have hD : vol3 (W () 0) (W () 1) (W () 2) ≠ 0 := by rw [vol3_W]; norm_num
    have hr : 0 < (√(-Causal.Flat.minkQ (mink3 6 0 2)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith [hp.2]))
    have hc : ∀ a b, ContinuousAt (fun z => vol3 a b z / vol3 (W () 0) (W () 1) (W () 2)) (toH (mink3 6 0 2)) := fun a b =>
      ((continuous_vol3 a b).div_const _).continuousAt
    have hpos : ∀ a b, vol3 a b (mink3 6 0 2) < 0 → 0 < vol3 a b (toH (mink3 6 0 2)) / vol3 (W () 0) (W () 1) (W () 2) := fun a b h => by
      rw [toH, vol3_smul_right, vol3_W]; exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr h) (by norm_num)
    have hev : ∀ᶠ z in 𝓝 (toH (mink3 6 0 2)), z ∈ triCone (W ()) := by
      filter_upwards [(hc (W () 1) (W () 2)).eventually_const_lt (hpos _ _ (by rw [vol3_eq]; simp [W]; norm_num)),
        (hc (W () 2) (W () 0)).eventually_const_lt (hpos _ _ (by rw [vol3_eq]; simp [W]; norm_num)),
        (hc (W () 0) (W () 1)).eventually_const_lt (hpos _ _ (by rw [vol3_eq]; simp [W]))] with z h1 h2 h3
      exact (mem_triCone_iff hD).2 ⟨h1.le, h2.le, h3.le⟩
    obtain ⟨z, ⟨hz, hzH⟩, gz⟩ := exists_offSides locFin (toH_mem hp) hev
    rw [← hd z hzH gz]
    refine count_ne_zero_of_sign locFin (σ := -1) (by decide) (fun i => ?_) hzH (i := (1, ())) ?_
    · show SignType.sign (vol3 ((L i.1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) _) ((L i.1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) _)
        ((L i.1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) _)) = -1
      rw [vol3_lorentz]
      exact sign_neg (by rw [show i.2 = () from rfl, vol3_W]; norm_num)
    · have : orbit L W (1, ()) = W () := by funext k; show (L 1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) _ = _; rw [map_one]; rfl
      rw [this]; exact hz
  exact ⟨vertices, locFin, sidePairing, ⟨d, hd0, hd⟩, fun x hx => let ⟨γ, _, h⟩ := hcov hd0 x hx; ⟨γ, h⟩⟩

/-- **An instance of `strip_count`**: `A` is the image of `(1 1; 0 1)`, `u = (1, 1, 0)`, `o = (1, 0, 0)`. For each `k` there are points of `ℋ` over which the triangles
`(Aⁿo, Aⁿ⁺ᵏo, u)` are `−k`. -/
theorem instance_strip (k : ℤ) : ∃ x ∈ graph (hyperboloid 2),
    count (fun n : ℤ => ![((L ModularGroup.T : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ^ n) (mink3 1 0 0),
      ((L ModularGroup.T : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ^ (n + k)) (mink3 1 0 0), mink3 1 1 0]) x = -k := by
  have hA : ∀ v, (L ModularGroup.T : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v = spinL 1 1 0 1 v := fun v => by
    rw [L_apply]; simp [ModularGroup.T]
  have hu : (L ModularGroup.T : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 1 0) = mink3 1 1 0 := by
    rw [hA, spinL_apply]; apply mink3_ext <;> simp <;> norm_num
  have hv : vol3 (mink3 1 1 0) (mink3 1 0 0) ((L ModularGroup.T : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)) = -1 := by
    rw [hA, spinL_apply, vol3_eq]; simp
  have hA1 : (L ModularGroup.T : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ≠ 1 := fun h => by
    rw [h] at hv
    have : vol3 (mink3 1 1 0) (mink3 1 0 0) (mink3 1 0 0) = -1 := hv
    rw [vol3_self_right] at this; norm_num at this
  have hH : ∀ s : ℝ, mink3 (Real.cosh s) (Real.sinh s) 0 ∈ graph (hyperboloid 2) := fun s => by
    rw [graph_hyperboloid]
    refine ⟨?_, Real.cosh_pos s⟩
    rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith [Real.cosh_sq_sub_sinh_sq s]
  obtain ⟨ε, hε, h⟩ := strip_count (L ModularGroup.T).2 hA1 (u := mink3 1 1 0) (o := mink3 1 0 0) (fun h0 => one_ne_zero (congrArg Prod.fst h0))
    ⟨zero_le_one, by rw [minkQ_coords]; simp⟩ (by rw [minkQ_coords]; simp) hu (by simpa using hH 0) k
  have hs : -minkB (mink3 (Real.cosh (|Real.log ε| + 1)) (Real.sinh (|Real.log ε| + 1)) 0) (mink3 1 1 0) < ε := by
    rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    have h1 : Real.exp (-(|Real.log ε| + 1)) < ε := by
      conv_rhs => rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.2 (by linarith [neg_abs_le (Real.log ε)])
    rw [← Real.cosh_sub_sinh] at h1; linarith
  have ho : IsOpen {x : Causal.Minkowski 2 | -minkB x (mink3 1 1 0) < ε} := by
    simp only [minkB_coords]
    exact isOpen_lt (by fun_prop) continuous_const
  obtain ⟨x, ⟨hx, hxH⟩, gx⟩ := exists_offSides_of_countable (ι := ℤ) _ (hH _) (ho.mem_nhds hs)
  exact ⟨x, hxH, by rw [h x hxH hx gx, hv, sign_neg (by norm_num)]; simp⟩

end Farey

end SignedCount

end GX
