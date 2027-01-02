import GX.BBS.PSL2NormalForms

/-!
# In a system of particles slower than light every part is slower than light

Research target `T-gx-scatter-subsystem` (`roadmap/roadmap.toml`), for Chapter 8 of `lectures/particles`.
Source: `lectures/particles/audit/dossier-5-scattering.md`, S4 and § 10, F1. No ledger label is claimed.
0 `sorry`.

> Let `D` be a disc in the elliptic case, and `c` a simple loop in `D` which surrounds some of its
> particles, at least one. Then the lifted holonomy around `c` is elliptic, of angle in `]0, 2π[`.
> (dossier 5, S4)

`G̃ = GX.GTilde` is the universal cover of `PSL(2,ℝ) = SO₀(1,2)`, acting on `ℝ` by increasing maps which
commute with `δ : x ↦ x + 1`. The momentum of a system whose particles have the lifted holonomies
`P̃₁, …, P̃_a` is `f = δ^{1−a} P̃₁ ⋯ P̃_a`, here `GX.Scatter.total`.

## Main declarations (namespace `GX.Scatter`)

* `IsSlow f`: `f` is elliptic and its real angle is in `]0, 2π[`. `isSlow_iff`: this is the same as
  `x < f x < δ x` for every `x`. `isSlow_iff_angle_pos`: for an `f` with `f x < δ x`, it is the same as
  `0 < angle f`. `GX.GTilde.IsRotLift.isSlow`: one particle of angle in `]0, 2π[` is slower than light.
* `lt_total_part`, **the inequality**: if `x < f x` for the whole, then `x < g x` for the part. The
  particles outside the part have only to satisfy `P̃ y ≤ δ y`; nothing is asked of the part.
* `isSlow_part`, **the theorem**: for a system written `A ++ S ++ B` with `S` not empty, every `P̃ y < δ y`,
  and a positive real angle of the whole: the whole and the part `S` are slower than light.
  `isSlow_part_of_isRotLift`: the same for massive particles, turns of angles in `]0, 2π[`.
* `angle_lt_of_part`: the angle of the whole is less than the angle of the part, if a particle is left out.
  In masses, `M = 1 − Θ/2π`: **a part is lighter than the whole**. This is not in the dossier.
* `example_three_at_rest`, `elliptic_without_sign`: an instance, and why the sign of the angle is needed.

## Hypothesis checklist

| dossier, S4 and F1 | here |
|---|---|
| `f = δ^{−k} P̃₁ ⋯ P̃_k g` | ✓ and more: the part may be anywhere in the product, `f = δ^{−k−l} A g B` |
| `P̃_i x < δ x` | ⚠ weakened to `≤` in `lt_total_part`; as in F1 in `isSlow_part`. An element with a fixed point satisfies it (`GX.GTilde.apply_lt_delta_of_fixed`), so a cusp of the disc is allowed. A photon is on the circle at infinity, not in the disc |
| `x < f x` for every `x` | ✓ in `lt_total_part`; ⚠ weakened in `isSlow_part` to `0 < angle f` |
| `g x < δ x` | proved, not assumed: `total_lt_delta`, for a part which is not empty |
| « elliptic, of angle in `]0, 2π[` » | ✓ `IsSlow`, with `GX.GTilde.angle` |
| « the disc is in the elliptic case » | ⚠ read: `0 < angle f`. The dossier has the sign too (S2: `Θ ∈ ]0, 2π[`; F1: `x < f x`). « Elliptic » without it is not enough, `elliptic_without_sign` |

## SCOPE (disclosed)

* **(a) Group theory only.** That the momentum of a disc is `δ^{1−a} P̃₁ ⋯ P̃_a`, relation (N), is not
  proved here; it is a hypothesis of N9 in the scaffold file `Interaction/FunnelGTilde`, target F8 of the dossier.
* **(b) The loop.** A simple loop which surrounds some of the particles is read as a block `S` of the
  product. That one can choose the arcs from the base point so that the particles inside follow each other
  is topology of the disc, not proved here.
* **(c)** `prod_le` and `prod_lt` are also in `FunnelGTilde` (`GX.GTilde.list_prod_apply_le`, `_lt`), which
  a strict file cannot import.
* **(d)** In `example_three_at_rest` the three centres are equal. An instance with three different centres
  is `GX.Scatter.example_three_moving`, in the file on pairs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.PSL2NormalForms`.
-/

noncomputable section

open Set Real

namespace GX.Scatter

/-- **The lifted holonomy of a system**: `δ^{1−a} P̃₁ ⋯ P̃_a` for the list `P̃₁, …, P̃_a` of the
lifted holonomies of its particles (the relation (N) of N9). -/
def total (l : List GTilde) : GTilde := GTilde.delta ^ (1 - (l.length : ℤ)) * l.prod

theorem total_apply (l : List GTilde) (x : ℝ) : total l x = l.prod x + 1 - l.length := by
  rw [total, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring

theorem total_singleton (P : GTilde) : total [P] = P := by simp [total]

/-- Each factor moves a point by less than one turn: so does a product of `l.length` of them,
up to `l.length` turns. -/
theorem prod_le {l : List GTilde} (hl : ∀ P ∈ l, ∀ y, P y ≤ GTilde.delta y) (x : ℝ) :
    l.prod x ≤ x + l.length := by
  induction l with
  | nil => simp
  | cons P l ih =>
    rw [List.prod_cons, GTilde.coe_mul_apply, List.length_cons]
    have h1 := ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
    have h2 := hl P List.mem_cons_self (l.prod x)
    rw [GTilde.delta_apply] at h2
    rw [Nat.cast_add, Nat.cast_one]; linarith

theorem prod_lt {l : List GTilde} (h0 : l ≠ []) (hl : ∀ P ∈ l, ∀ y, P y < GTilde.delta y) (x : ℝ) :
    l.prod x < x + l.length := by
  obtain ⟨P, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  rw [List.prod_cons, GTilde.coe_mul_apply, List.length_cons]
  have h1 := prod_le (fun Q hQ y => (hl Q (List.mem_cons_of_mem P hQ) y).le) x
  have h2 := hl P List.mem_cons_self (l.prod x)
  rw [GTilde.delta_apply] at h2
  rw [Nat.cast_add, Nat.cast_one]; linarith

/-- (F1) of N9: a system of at least one particle turns by less than one turn. -/
theorem total_lt_delta {l : List GTilde} (h0 : l ≠ []) (hl : ∀ P ∈ l, ∀ y, P y < GTilde.delta y)
    (x : ℝ) : total l x < GTilde.delta x := by
  rw [total_apply, GTilde.delta_apply]
  linarith [prod_lt h0 hl x]

/-! ### Slower than light -/

/-- **Slower than light**: elliptic, of real angle in `]0, 2π[`. -/
def IsSlow (f : GTilde) : Prop := GTilde.IsElliptic f ∧ 0 < GTilde.angle f ∧ GTilde.angle f < 2 * π

/-- An element between `1` and `δ` is elliptic, of angle in `]0, 2π[`; and conversely. -/
theorem isSlow_iff {f : GTilde} : IsSlow f ↔ ∀ x, x < f x ∧ f x < GTilde.delta x := by
  constructor
  · rintro ⟨he, h0, h2⟩ x
    obtain ⟨h, hf⟩ := GTilde.isRotLift_angle (Or.inl he)
    have h3 : 0 < GTilde.angle f / (2 * π) := by positivity
    have h4 : GTilde.angle f / (2 * π) < 1 := by rw [div_lt_one (by positivity)]; exact h2
    have e : f x = h (h⁻¹ x + GTilde.angle f / (2 * π)) := by
      conv_lhs => rw [hf]
      rfl
    rw [e, GTilde.delta_apply]
    constructor
    · calc x = h (h⁻¹ x) := (GTilde.apply_inv_apply h x).symm
        _ < _ := GTilde.strictMono h (by linarith)
    · calc h (h⁻¹ x + GTilde.angle f / (2 * π)) < h (h⁻¹ x + (1 : ℤ)) :=
            GTilde.strictMono h (by push_cast; linarith)
        _ = x + 1 := by rw [GTilde.map_add_int, GTilde.apply_inv_apply]; norm_num
  · intro h
    have hne : ∀ x, f x ≠ x := fun x => (h x).1.ne'
    have he : GTilde.IsElliptic f := by
      by_contra hn
      obtain ⟨k, f₀, ⟨x, hx⟩, rfl⟩ := GTilde.exists_delta_zpow_mul_of_not_isElliptic hn
      have := h x
      rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, hx, GTilde.delta_apply] at this
      have h1 : (0 : ℝ) < k := by linarith [this.1]
      have h2 : (k : ℝ) < 1 := by linarith [this.2]
      have h1' : 0 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    refine ⟨he, GTilde.angle_pos_of_forall_ne hne (h 0).1, ?_⟩
    have := CircleDeg1Lift.translationNumber_lt_of_forall_lt_add
      ((f : CircleDeg1Liftˣ) : CircleDeg1Lift) (GTilde.continuous f) (z := 1)
      fun x => by have := (h x).2; rwa [GTilde.delta_apply] at this
    rw [GTilde.angle]
    nlinarith [Real.pi_pos]

/-- For an element below `δ`, to be slower than light is to have a positive real angle. -/
theorem isSlow_iff_angle_pos {f : GTilde} (hf : ∀ x, f x < GTilde.delta x) :
    IsSlow f ↔ 0 < GTilde.angle f := by
  refine ⟨fun h => h.2.1, fun h => isSlow_iff.2 fun x => ⟨?_, hf x⟩⟩
  by_contra hx
  push Not at hx
  by_cases he : GTilde.IsElliptic f
  · have : ∀ y, f y < y := by
      intro y
      by_contra hy
      push Not at hy
      exact (GTilde.lt_apply_of_forall_ne he.apply_ne (lt_of_le_of_ne hy (he.apply_ne y).symm) x).not_ge hx
    have := CircleDeg1Lift.translationNumber_lt_of_forall_lt_add
      ((f : CircleDeg1Liftˣ) : CircleDeg1Lift) (GTilde.continuous f) (z := 0)
      fun y => by rw [add_zero]; exact this y
    rw [GTilde.angle] at h
    nlinarith [Real.pi_pos]
  · obtain ⟨k, f₀, ⟨y, hy⟩, rfl⟩ := GTilde.exists_delta_zpow_mul_of_not_isElliptic he
    rw [GTilde.angle_eq_of_delta_zpow_mul ⟨y, hy⟩ rfl] at h
    have h1 := hf y
    rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, hy, GTilde.delta_apply] at h1
    have h1 : (k : ℝ) < 1 := by linarith
    have h2 : (0 : ℝ) < k := by
      by_contra hk
      push Not at hk
      nlinarith [Real.pi_pos]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : 0 < k := by exact_mod_cast h2
    omega

/-- A particle of angle `θ ∈ ]0, 2π[` is slower than light, whatever its centre. -/
theorem _root_.GX.GTilde.IsRotLift.isSlow {θ : ℝ} {P : GTilde} (hP : GTilde.IsRotLift θ P) (h0 : 0 < θ)
    (h2 : θ < 2 * π) : IsSlow P := by
  obtain ⟨h, rfl⟩ := hP
  rw [isSlow_iff]
  intro x
  have h3 : 0 < θ / (2 * π) := by positivity
  have h4 : θ / (2 * π) < 1 := by rw [div_lt_one (by positivity)]; exact h2
  have e : (h * GTilde.rot θ * h⁻¹) x = h (h⁻¹ x + θ / (2 * π)) := rfl
  rw [e, GTilde.delta_apply]
  constructor
  · calc x = h (h⁻¹ x) := (GTilde.apply_inv_apply h x).symm
      _ < _ := GTilde.strictMono h (by linarith)
  · calc h (h⁻¹ x + θ / (2 * π)) < h (h⁻¹ x + (1 : ℤ)) :=
          GTilde.strictMono h (by push_cast; linarith)
      _ = x + 1 := by rw [GTilde.map_add_int, GTilde.apply_inv_apply]; norm_num

/-! ### A part of a system -/

theorem total_append (A S B : List GTilde) (x : ℝ) :
    total (A ++ S ++ B) x = A.prod (total S (B.prod x)) - A.length - B.length := by
  have e : A.prod (total S (B.prod x)) = A.prod (S.prod (B.prod x)) + 1 - S.length := by
    rw [total_apply, show S.prod (B.prod x) + 1 - (S.length : ℝ) =
      S.prod (B.prod x) + ((1 - S.length : ℤ) : ℝ) by push_cast; ring, GTilde.map_add_int]
    push_cast; ring
  rw [e, total_apply]
  simp only [List.prod_append, GTilde.coe_mul_apply, List.length_append]
  push_cast; ring

/-- **The inequality of S4.** If the whole system moves every point to the right, and no other
particle turns by more than one turn, the part moves every point to the right. The bound is on the
particles **outside** the part, and it may be an equality. -/
theorem lt_total_part {A S B : List GTilde} (hA : ∀ P ∈ A, ∀ y, P y ≤ GTilde.delta y)
    (hB : ∀ P ∈ B, ∀ y, P y ≤ GTilde.delta y) (h : ∀ x, x < total (A ++ S ++ B) x) (y : ℝ) :
    y < total S y := by
  by_contra hy
  push Not at hy
  have hx := h (B.prod⁻¹ y)
  rw [total_append, GTilde.apply_inv_apply] at hx
  have h1 := prod_le hB (B.prod⁻¹ y)
  rw [GTilde.apply_inv_apply] at h1
  have h2 := (GTilde.strictMono A.prod).monotone hy
  have h3 := prod_le hA y
  linarith

/-- **Every part of a system slower than light is slower than light.** `A`, `S`, `B` are the lists
of the lifted holonomies of the particles before, in, and after the part; each of them moves every
point by less than one turn (a turn of angle less than `2π`, or any element with a fixed point:
`GX.GTilde.apply_lt_delta_of_fixed`). If the real angle of the whole is positive, the whole and the
part `S`, which is not empty, are elliptic, of angles in `]0, 2π[`. -/
theorem isSlow_part {A S B : List GTilde} (hl : ∀ P ∈ A ++ S ++ B, ∀ y, P y < GTilde.delta y)
    (hS : S ≠ []) (h : 0 < GTilde.angle (total (A ++ S ++ B))) :
    IsSlow (total (A ++ S ++ B)) ∧ IsSlow (total S) := by
  have hw := (isSlow_iff_angle_pos (total_lt_delta (by simp [hS]) hl)).2 h
  refine ⟨hw, isSlow_iff.2 fun x => ⟨?_, ?_⟩⟩
  · refine lt_total_part (A := A) (B := B) (fun P hP y => (hl P ?_ y).le) (fun P hP y => (hl P ?_ y).le)
      (fun x => (isSlow_iff.1 hw x).1) x <;> simp [hP]
  · exact total_lt_delta hS (fun P hP => hl P (by simp [hP])) x

/-- **The mass of a part is less than the mass of the whole** (`M = 1 − Θ/2π`): the angle of the
whole is less than the angle of a part slower than light, if at least one particle is left out. -/
theorem angle_lt_of_part {A S B : List GTilde} (hl : ∀ P ∈ A ++ B, ∀ y, P y < GTilde.delta y)
    (hne : A ++ B ≠ []) (hS : GTilde.IsElliptic (total S)) :
    GTilde.angle (total (A ++ S ++ B)) < GTilde.angle (total S) := by
  obtain ⟨h, hg⟩ := GTilde.isRotLift_angle (Or.inl hS)
  set ψ := GTilde.angle (total S)
  -- read in the frame where the part turns around the base point, after a change of base point
  have e : GTilde.angle (total (A ++ S ++ B)) =
      GTilde.angle (h⁻¹ * (B.prod * total (A ++ S ++ B) * B.prod⁻¹) * h⁻¹⁻¹) := by
    rw [GTilde.angle_conj, GTilde.angle_conj]
  have hlt : ∀ x, (h⁻¹ * (B.prod * total (A ++ S ++ B) * B.prod⁻¹) * h⁻¹⁻¹) x < x + ψ / (2 * π) := by
    intro x
    have h1 : (h⁻¹ * (B.prod * total (A ++ S ++ B) * B.prod⁻¹) * h⁻¹⁻¹) x =
        h⁻¹ (B.prod (total (A ++ S ++ B) (B.prod⁻¹ (h x)))) := by
      rw [inv_inv]; rfl
    have h2 : total S (h x) = h (x + ψ / (2 * π)) := by
      conv_lhs => rw [hg]
      rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply, GTilde.rot_apply]
    have h3 : B.prod (A.prod (total S (h x)) - A.length - B.length) < total S (h x) := by
      have := prod_lt (l := B ++ A) (by simpa [and_comm] using hne)
        (fun P hP => hl P (by simpa [or_comm] using hP)) (total S (h x))
      rw [List.prod_append, GTilde.coe_mul_apply, List.length_append] at this
      rw [show A.prod (total S (h x)) - (A.length : ℝ) - B.length =
        A.prod (total S (h x)) + ((-A.length - B.length : ℤ) : ℝ) by push_cast; ring, GTilde.map_add_int]
      push_cast at this ⊢; linarith
    rw [h1, total_append, GTilde.apply_inv_apply]
    have := GTilde.strictMono h⁻¹ h3
    rw [h2, GTilde.inv_apply_apply] at this
    rwa [h2]
  have := CircleDeg1Lift.translationNumber_lt_of_forall_lt_add _ (GTilde.continuous _) hlt
  rw [e, GTilde.angle, mul_comm, ← lt_div_iff₀ (by positivity)]
  exact this

/-- **The theorem for massive particles**: `P̃_i` the lift of a turn of angle `θ_i ∈ ]0, 2π[` around
any point. If the lifted holonomy of the whole has a positive real angle, every part which is not
empty is elliptic, of angle in `]0, 2π[`, and at least the angle of the whole. -/
theorem isSlow_part_of_isRotLift {A S B : List GTilde}
    (hl : ∀ P ∈ A ++ S ++ B, ∃ θ, 0 < θ ∧ θ < 2 * π ∧ GTilde.IsRotLift θ P) (hS : S ≠ [])
    (h : 0 < GTilde.angle (total (A ++ S ++ B))) :
    IsSlow (total S) ∧ GTilde.angle (total (A ++ S ++ B)) ≤ GTilde.angle (total S) := by
  have hl' : ∀ P ∈ A ++ S ++ B, ∀ y, P y < GTilde.delta y := fun P hP y => by
    obtain ⟨θ, h0, h2, hθ⟩ := hl P hP
    exact (isSlow_iff.1 (hθ.isSlow h0 h2) y).2
  have hs := (isSlow_part hl' hS h).2
  refine ⟨hs, ?_⟩
  by_cases hne : A ++ B = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hne
    simp
  · exact (angle_lt_of_part (fun P hP => hl' P (by
      simp only [List.mem_append] at hP ⊢; tauto)) hne hs.1).le

/-! ### Instances -/

theorem total_rot (l : List ℝ) : total (l.map GTilde.rot) =
    GTilde.rot (l.sum - 2 * π * (l.length - 1)) := by
  have e : ∀ x, (l.map GTilde.rot).prod x = x + l.sum / (2 * π) := by
    induction l with
    | nil => intro x; simp
    | cons a l ih =>
      intro x
      rw [List.map_cons, List.prod_cons, GTilde.coe_mul_apply, ih, GTilde.rot_apply, List.sum_cons]; ring
  refine GTilde.ext' fun x => ?_
  rw [total_apply, e, GTilde.rot_apply, List.length_map]
  field_simp; ring

/-- **An instance**: three particles of angle `300°` at rest, total angle `180°`. All the hypotheses
hold, and the pair has the angle `240°`, strictly between the one of the whole and the one of a particle.
For centres which are not equal see `GX.Scatter.example_three_moving` in the file on pairs. -/
theorem example_three_at_rest :
    let P := GTilde.rot (5 * π / 3)
    (∀ Q ∈ [P] ++ [P, P] ++ [], ∃ θ, 0 < θ ∧ θ < 2 * π ∧ GTilde.IsRotLift θ Q) ∧
    GTilde.angle (total ([P] ++ [P, P] ++ [])) = π ∧ GTilde.angle (total [P, P]) = 4 * π / 3 ∧
    IsSlow (total [P, P]) := by
  intro P
  have h1 : ∀ Q ∈ [P] ++ [P, P] ++ [], ∃ θ, 0 < θ ∧ θ < 2 * π ∧ GTilde.IsRotLift θ Q := by
    intro Q hQ
    have : Q = P := by simpa using hQ
    exact ⟨5 * π / 3, by positivity, by linarith [Real.pi_pos], this ▸ GTilde.isRotLift_rot _⟩
  have h2 : GTilde.angle (total ([P] ++ [P, P] ++ [])) = π := by
    have := total_rot [5 * π / 3, 5 * π / 3, 5 * π / 3]
    rw [show [P] ++ [P, P] ++ [] = [5 * π / 3, 5 * π / 3, 5 * π / 3].map GTilde.rot from rfl, this,
      GTilde.angle_rot]
    simp; ring
  have h3 : GTilde.angle (total [P, P]) = 4 * π / 3 := by
    have := total_rot [5 * π / 3, 5 * π / 3]
    rw [show [P, P] = [5 * π / 3, 5 * π / 3].map GTilde.rot from rfl, this, GTilde.angle_rot]
    simp; ring
  exact ⟨h1, h2, h3, (isSlow_part_of_isRotLift h1 (by simp) (by rw [h2]; exact Real.pi_pos)).1⟩

/-- **« Elliptic » alone is not enough; the sign of the angle is needed.** Three turns of angle `90°`
around one point: the whole is elliptic, of real angle `−450°`, and the pair has the real angle `−180°`. It is not
the momentum of a disc, where the real angle is positive. -/
theorem elliptic_without_sign :
    let P := GTilde.rot (π / 2)
    GTilde.IsElliptic (total ([P] ++ [P, P] ++ [])) ∧ GTilde.angle (total ([P] ++ [P, P] ++ [])) = -(5 * π / 2) ∧
      GTilde.angle (total [P, P]) = -π ∧ ¬ IsSlow (total [P, P]) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := total_rot [π / 2, π / 2, π / 2]
    rw [show [P] ++ [P, P] ++ [] = [π / 2, π / 2, π / 2].map GTilde.rot from rfl, this]
    show PSL2.trSq _ < 4
    rw [GTilde.toPSL_rot, PSL2.trSq_mk, show ([π / 2, π / 2, π / 2].sum -
      2 * π * (([π / 2, π / 2, π / 2].length : ℝ) - 1)) / 2 = π * 3 / 4 - 2 * π by simp; ring]
    have h : Real.cos (π * 3 / 4) ^ 2 = 1 / 2 := by
      rw [show π * 3 / 4 = π - π / 4 by ring, Real.cos_pi_sub, neg_sq, Real.cos_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    simp only [slRot, Matrix.trace_fin_two_of, Real.cos_sub_two_pi]
    nlinarith
  · have := total_rot [π / 2, π / 2, π / 2]
    rw [show [P] ++ [P, P] ++ [] = [π / 2, π / 2, π / 2].map GTilde.rot from rfl, this, GTilde.angle_rot]
    simp; ring
  · have := total_rot [π / 2, π / 2]
    rw [show [P, P] = [π / 2, π / 2].map GTilde.rot from rfl, this, GTilde.angle_rot]
    simp; ring
  · intro h
    have := total_rot [π / 2, π / 2]
    have h1 := h.2.1
    rw [show [P, P] = [π / 2, π / 2].map GTilde.rot from rfl, this, GTilde.angle_rot] at h1
    simp at h1
    linarith [Real.pi_pos]

end GX.Scatter
