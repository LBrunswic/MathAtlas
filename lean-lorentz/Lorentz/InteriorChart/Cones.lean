import Lorentz.C0ConeSandwich
import Lorentz.SpacelikeDiameter

/-!
# The double cone of opening `6/7`, and a way down its boundary

Programme target T-loc-schw-interior-chart (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

« Elementary geometry » of the end of Step 1, `:1833–1849`, in `ℝ^{d+1}`.

* `mem_conePlus_67_iff`: `C⁺_{6/7} = {|x'| < (√13/6) x₀}`, `x'` the space part. `mem_conePlus_56_of_le`: `|x'| ≤ (33/50) x₀` is enough for `C⁺_{5/6}` (its slope is `√11/5 > 0.663`).
* **`doubleCone67 d h`**: `(x⁺ + C⁻_{6/7}) ∩ (x⁻ + C⁺_{6/7})`, `x^± = (±h, 0)` (`mem_doubleCone67_iff`). `closedDoubleCone67`, compact; a point of it outside `doubleCone67` is what the
  print calls a boundary point.
* **`exists_way_down`**: from a point of the boundary other than `x⁻`, a broken line of at most two segments, with directions in `C⁻_{5/6}`, goes down to `x⁻` and does not meet the open double cone
  (`:1834`, « this curve can be chosen to lie in the boundary »).

## Hypothesis checklist

| paper | here |
|---|---|
| `x^± = (±¾ε, 0)` | ⚠ weakened: `(±h, 0)`; `0 < h < ε` for the way down |
| `d ≥ 3` | ⚠ weakened: any `d`; `d ≥ 1` for the way down |

## SCOPE (disclosed)

* The cones are written by their slope, `|x′|` against `x₀`. No metric is in this file: that the directions in `C⁻_{5/6}` are timelike is `Lorentz.C0ConeSandwich`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology

noncomputable section

namespace Lorentz

variable {d : ℕ}

/-! ### Cones by the space part -/

theorem norm_sq_eq_spacePart (x : CoordSpace d) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖spacePart d x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [sq_abs]

/-- The slope `√13/6` of the cone of opening `6/7`. -/
def slope67 : ℝ := √13 / 6

theorem slope67_pos : 0 < slope67 := by unfold slope67; positivity

theorem slope67_sq : slope67 ^ 2 = 13 / 36 := by unfold slope67; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem slope67_lt : slope67 < 601 / 1000 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [slope67_sq]; norm_num

/-- `C⁺_{6/7} = {|x′| < (√13/6) x₀}`. -/
theorem mem_conePlus_67_iff {x : CoordSpace d} : x ∈ conePlus d (6 / 7) ↔ ‖spacePart d x‖ < slope67 * x 0 := by
  rw [mem_conePlus (by norm_num)]
  have h1 := norm_sq_eq_spacePart x
  have h2 := slope67_sq
  have h3 := slope67_pos
  constructor
  · intro h
    have h0 : 0 < x 0 := (by positivity : (0 : ℝ) ≤ 6 / 7 * ‖x‖).trans_lt h
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h4 : (6 / 7 * ‖x‖) ^ 2 < x 0 ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [mul_pow, h2]; rw [mul_pow, h1] at h4; linarith
  · intro h
    have h0 : 0 < x 0 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h) h3.le
    refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
    have h4 : ‖spacePart d x‖ ^ 2 < (slope67 * x 0) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [mul_pow, h1]; rw [mul_pow, h2] at h4; linarith

/-- `|x′| ≤ (33/50) x₀`, `x₀ > 0`, is enough for `C⁺_{5/6}`. -/
theorem mem_conePlus_56_of_le {x : CoordSpace d} (h0 : 0 < x 0) (h : ‖spacePart d x‖ ≤ 33 / 50 * x 0) : x ∈ conePlus d (5 / 6) := by
  rw [mem_conePlus (by norm_num)]
  refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
  have h4 : ‖spacePart d x‖ ^ 2 ≤ (33 / 50 * x 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h5 : 0 < x 0 ^ 2 := by positivity
  rw [mul_pow, norm_sq_eq_spacePart]; rw [mul_pow] at h4; linarith

/-! ### The open double cone -/

variable (d) in
/-- **The open double cone `(x⁺ + C⁻_{6/7}) ∩ (x⁻ + C⁺_{6/7})`**, `x^± = (±h, 0)` (`mem_doubleCone67_iff`), by the space part. -/
def doubleCone67 (h : ℝ) : Set (CoordSpace d) := {x | ‖spacePart d x‖ < slope67 * (h - x 0) ∧ ‖spacePart d x‖ < slope67 * (h + x 0)}

/-- It is the printed set (`:1606`, `:1763`). -/
theorem mem_doubleCone67_iff {h : ℝ} {x : CoordSpace d} : x ∈ doubleCone67 d h ↔ x - h • stdVec 0 ∈ coneMinus d (6 / 7) ∧ x - (-h) • stdVec 0 ∈ conePlus d (6 / 7) := by
  rw [← neg_mem_conePlus (by norm_num), mem_conePlus_67_iff, mem_conePlus_67_iff]
  have e1 : spacePart d (-(x - h • stdVec 0)) = -spacePart d x := by rw [map_neg, map_sub, map_smul, spacePart_stdVec_zero]; simp
  have e2 : spacePart d (x - (-h) • stdVec 0) = spacePart d x := by rw [map_sub, map_smul, spacePart_stdVec_zero]; simp
  rw [e1, e2, norm_neg]
  have e3 : (-(x - h • stdVec 0) : CoordSpace d) 0 = h - x 0 := by simp
  have e4 : (x - (-h) • stdVec 0 : CoordSpace d) 0 = h + x 0 := by simp; ring
  rw [e3, e4]; rfl

theorem isOpen_doubleCone67 (h : ℝ) : IsOpen (doubleCone67 d h) :=
  (isOpen_lt (f := fun x : CoordSpace d ↦ ‖spacePart d x‖) (g := fun x ↦ slope67 * (h - x 0)) (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (f := fun x : CoordSpace d ↦ ‖spacePart d x‖) (g := fun x ↦ slope67 * (h + x 0)) (by fun_prop) (by fun_prop))

/-- In the double cone the space part is less than `(√13/6) h`. -/
theorem norm_spacePart_lt {h : ℝ} {x : CoordSpace d} (hx : x ∈ doubleCone67 d h) : ‖spacePart d x‖ < slope67 * h := by
  have := hx.1; have := hx.2; linarith

variable (d) in
/-- The closed double cone. -/
def closedDoubleCone67 (h : ℝ) : Set (CoordSpace d) := {x | ‖spacePart d x‖ ≤ slope67 * (h - x 0) ∧ ‖spacePart d x‖ ≤ slope67 * (h + x 0)}

theorem doubleCone67_subset_closed (h : ℝ) : doubleCone67 d h ⊆ closedDoubleCone67 d h := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- The closed double cone is a compact subset of the box, for `h < ε`. -/
theorem isCompact_closedDoubleCone67 {h ε : ℝ} (hh : h < ε) : IsCompact (closedDoubleCone67 d h) ∧ closedDoubleCone67 d h ⊆ coordBox d ε := by
  have hk := slope67_pos
  have hb : ∀ x ∈ closedDoubleCone67 d h, |x 0| ≤ h ∧ ‖spacePart d x‖ ≤ slope67 * h := fun x hx ↦ by
    have h1 : 0 ≤ h - x 0 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx.1) hk
    have h2 : 0 ≤ h + x 0 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx.2) hk
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith [hx.1, hx.2]⟩
  constructor
  · refine _root_.Metric.isCompact_of_isClosed_isBounded 
      ((isClosed_le (f := fun x : CoordSpace d ↦ ‖spacePart d x‖) (g := fun x ↦ slope67 * (h - x 0)) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun x : CoordSpace d ↦ ‖spacePart d x‖) (g := fun x ↦ slope67 * (h + x 0)) (by fun_prop) (by fun_prop))) ?_
    refine (_root_.Metric.isBounded_closedBall (x := (0 : CoordSpace d)) (r := 2 * h)).subset fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := hb x hx
    have h0 : 0 ≤ h := (abs_nonneg _).trans h1
    rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (by linarith)
    have h3 : x 0 ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : ‖spacePart d x‖ ^ 2 ≤ (slope67 * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_sq_eq_spacePart]; rw [mul_pow, slope67_sq] at h4; nlinarith
  · intro x hx
    obtain ⟨h1, h2⟩ := hb x hx
    have h0 : 0 ≤ h := (abs_nonneg _).trans h1
    refine Fin.cases ?_ fun i ↦ ?_
    · have := abs_le.1 h1; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have h3 : |x i.succ| ≤ ‖spacePart d x‖ := by simpa using PiLp.norm_apply_le (spacePart d x) i
      have h4 : slope67 * h ≤ h := mul_le_of_le_one_left h0 (by linarith [slope67_lt])
      have := abs_le.1 (h3.trans (h2.trans h4))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- `(1 - t) x + t y`, by its time and its space part. -/
theorem seg_apply (x y : CoordSpace d) (t : ℝ) : (x + t • (y - x)) 0 = (1 - t) * x 0 + t * y 0 ∧ spacePart d (x + t • (y - x)) = (1 - t) • spacePart d x + t • spacePart d y := by
  constructor
  · simp; ring
  · rw [map_add, map_smul, map_sub]; module

/-- **The way down the boundary of the double cone** (`:1834`): from a point `y ≠ x⁻` of the boundary, there is a point `m` of the box with `y = m` or `y ∈ m + C⁺_{5/6}`, and `m ∈ x⁻ + C⁺_{5/6}`, such
that the segments `[m, y]` and `[x⁻, m]` do not meet the open double cone. For `y` on the lower cone `m = y`; for `y` on the upper one, `m` is on the edge `x₀ = 0`. -/
theorem exists_way_down (hd : 0 < d) {h ε : ℝ} (hh : 0 < h) (hhε : h < ε) {y : CoordSpace d} (hy : y ∈ closedDoubleCone67 d h) (hy' : y ∉ doubleCone67 d h) (hne : y ≠ (-h) • stdVec 0) :
    ∃ m ∈ coordBox d ε, (y = m ∨ y - m ∈ conePlus d (5 / 6) ∧ ∀ t ∈ Icc (0 : ℝ) 1, m + t • (y - m) ∉ doubleCone67 d h) ∧
      m - (-h) • stdVec 0 ∈ conePlus d (5 / 6) ∧ ∀ t ∈ Icc (0 : ℝ) 1, (-h) • stdVec 0 + t • (m - (-h) • stdVec 0) ∉ doubleCone67 d h := by
  have hk := slope67_pos
  have hk1 := slope67_lt
  have hbox := (isCompact_closedDoubleCone67 (d := d) hhε).2
  have ex0 : ((-h) • stdVec 0 : CoordSpace d) 0 = -h := by simp
  have exs : spacePart d ((-h) • stdVec 0 : CoordSpace d) = 0 := by rw [map_smul, spacePart_stdVec_zero, smul_zero]
  -- a point of the lower cone
  have low : ∀ m : CoordSpace d, ‖spacePart d m‖ = slope67 * (h + m 0) → 0 < h + m 0 → m - (-h) • stdVec 0 ∈ conePlus d (5 / 6) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (-h) • stdVec 0 + t • (m - (-h) • stdVec 0) ∉ doubleCone67 d h := fun m hm hm0 ↦ by
    constructor
    · have e1 : (m - (-h) • stdVec 0 : CoordSpace d) 0 = h + m 0 := by rw [PiLp.sub_apply, ex0]; ring
      refine mem_conePlus_56_of_le (by rw [e1]; exact hm0) ?_
      rw [map_sub, exs, sub_zero, e1, hm]; nlinarith
    · rintro t ht ⟨-, h2⟩
      obtain ⟨e1, e2⟩ := seg_apply ((-h) • stdVec 0) m t
      rw [e1, e2, exs, ex0, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht.1, hm] at h2
      exact absurd h2 (not_lt.2 (le_of_eq (by ring)))
  obtain ⟨h1, h2⟩ := hy
  by_cases hA : ‖spacePart d y‖ = slope67 * (h + y 0)
  · -- `y` on the lower cone
    have h0 : 0 < h + y 0 := by
      refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hA ▸ norm_nonneg _) hk) fun h0 ↦ hne ?_
      rw [← h0, mul_zero, norm_eq_zero] at hA
      rw [eq_smul_stdVec_of_spacePart_eq_zero hA]; congr 1; linarith
    exact ⟨y, hbox ⟨h1, h2⟩, .inl rfl, low y hA h0⟩
  · have hA' : ‖spacePart d y‖ < slope67 * (h + y 0) := lt_of_le_of_ne h2 hA
    have hB : ‖spacePart d y‖ = slope67 * (h - y 0) := by
      by_contra hB; exact hy' ⟨lt_of_le_of_ne h1 hB, hA'⟩
    have hy0 : 0 < y 0 := by
      rw [hB] at hA'
      have := lt_of_mul_lt_mul_left hA' hk.le
      linarith
    -- a unit direction `e` with `y′ = |y′| e`
    obtain ⟨e, he, hye⟩ : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧ spacePart d y = ‖spacePart d y‖ • e := by
      by_cases h3 : spacePart d y = 0
      · exact ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp [h3]⟩
      · exact ⟨‖spacePart d y‖⁻¹ • spacePart d y, norm_smul_inv_norm (𝕜 := ℝ) h3, by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h3), one_smul]⟩
    set m : CoordSpace d := flowPoint 0 ((slope67 * h) • e) with hm
    have em0 : m 0 = 0 := rfl
    have ems : spacePart d m = (slope67 * h) • e := spacePart_flowPoint _ _
    have emn : ‖spacePart d m‖ = slope67 * h := by rw [ems, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    refine ⟨m, hbox ⟨by rw [emn, em0]; linarith, by rw [emn, em0]; linarith⟩, .inr ⟨?_, fun t ht h3 ↦ ?_⟩, low m (by rw [emn, em0, add_zero]) (by rw [em0]; linarith)⟩
    · have e1 : (y - m) 0 = y 0 := by rw [PiLp.sub_apply, em0, sub_zero]
      refine mem_conePlus_56_of_le (by rw [e1]; exact hy0) ?_
      have e2 : spacePart d (y - m) = (-(slope67 * y 0)) • e := by
        rw [map_sub, ems, hye, hB, ← sub_smul]; congr 1; ring
      rw [e2, norm_smul, he, mul_one, norm_neg, Real.norm_of_nonneg (by positivity), e1]
      nlinarith
    · obtain ⟨e1, e2⟩ := seg_apply m y t
      have h4 := h3.1
      rw [e1, e2, em0, ems, hye, hB, smul_smul, smul_smul, ← add_smul, norm_smul, he, mul_one] at h4
      have h5 := (le_abs_self _).trans_lt h4
      nlinarith

end Lorentz
