import GX.BBS.SurfacePair

/-!
# The developing map of a compact hyperbolic surface with geodesic boundary is a closed embedding with a convex image (BBS § 7.3)

Target `T-bbs-s7-pp-convex` (`roadmap/roadmap.toml`, kind `research`), step 1 of `removal_plan` in
`campaign/T-bbs-s7-pp-surface/AUDIT-2.json`. It is Theorem 3.5.2 of B. Martelli, *An introduction to geometric topology* (arXiv
1610.02592v3), in dimension 2 and with an orientation, for the metrics `GX.GeodesicBoundaryStructure` of `GX.BBS.SurfacePair`, `S`
compact. It is the common ground of five of the six clauses of `GX.HyperbolicHolonomyInput`, which `bbsprop:pp` uses. No ledger label
is marked. 0 `sorry`, standard axioms only, no input.

> the universal cover is isometric, by a developing map, to an intersection of half-planes with disjoint boundaries.
> (Theorem 3.5.2, as cited in the docstring of `GX.HyperbolicHolonomyInput`)

## Main declarations

In `GX.GeodesicBoundaryStructure`, for `dev : UniversalCover S s₀ → ℍ` a developing map, `S` compact and Hausdorff:

* **The uniform `ε`**: `IsDevelopingMap.exists_pieces`: around every `x` a neighbourhood that `dev` sends homeomorphically onto the
  half-ball `B(dev x, ε) ∩ {0 ≤ Re (g z)}`, embedded in `S`. **`IsDevelopingMap.exists_halfBall`**: the image of `dev` in each ball of
  radius `ε` is a half-ball, and the preimage of the ball is embedded in `S`.
* **`IsDevelopingMap.lifts`**: the geodesic segment `[dev x, dev y]` lifts to a path from `x` to `y`.
* **`IsDevelopingMap.injective`**, **`IsDevelopingMap.isClosedEmbedding`**, **`IsDevelopingMap.geodConvex`**: `dev` is injective, a closed
  embedding, of geodesically convex image.
* **One side**: `IsDevelopingMap.exists_side`, `IsDevelopingMap.mem_bdry_iff_side`: a point is over the boundary iff through its image goes
  a line with all the image on one side. The line is unique (`line_unique`) and in the image (`exists_of_line`).
  **`IsDevelopingMap.exists_boundary_side`**: for a lift `w` of a boundary curve, `dev (w t) = g • i e^{f t}` and the image is in
  `{0 ≤ Re (g⁻¹ z)}`.
* **`IsDevelopingMap.range_eq`**: the image is the intersection of the half-planes bounded by its boundary lines; `ℍ` if there are none.
* **The action**: `eq_one_of_deck_fix`, `exists_deck` (free, transitive on the fibres); **`IsDevelopingMap.exists_le_dist`**: one `ε > 0`
  with `d(z, h(γ) z) ≥ ε` on the image for `γ ≠ 1`; **`IsDevelopingMap.exists_isCompact`**: a compact part of the image meets every orbit.
* **Segments of `ℍ`** (`GX.HypSeg`): `klein`, the coordinates `(Re z, |z|²)` where geodesics are affine lines; `seg`, `segPt`;
  **`mem_seg_iff`**: `z ∈ [a, b]` iff `d(a, z) + d(z, b) = d(a, b)`; balls and half-planes are convex; `GeodConvex`, `geodConvex_iff`.
* **The abstract form**: `GX.HypSeg.lifts`, `injective`, `isClosedEmbedding`, `geodConvex_range`: for `D : E → ℍ` continuous on a connected
  Hausdorff space, with pieces of one radius (`UniformPieces`).
* **An instance**: `GX.PantsSurface.exists_dev_pants`, a pair of pants; the image is not `ℍ`.

## The proof

*The pieces*: a chart after a sheet of the covering, and a finite cover of `S`. *Lifts*: say `R(x, y)` if `dev` has a continuous section
on `[dev x, dev y]` that joins `x` to `y`. `R` is open and closed in `E × E`, by induction on the length in steps of `ε / 2`; so `R(x, ·)`
is `E`, connected. A connected set that `dev` sends in the ball of a piece, and that meets the piece, is in it.
Closed (`lifts_of_frequently`): the first point of division of the nearby segments is in the piece of `x`, whose half-ball is closed in
the ball. Open (`eventually_lifts`): let `m` be over the first point of division. If `dev m` is off the boundary line of its piece there is
nothing to say. If it is on it, `[dev m, dev y']` lifts for `y'` near `y`, by the induction, so it starts in the half-plane of `m`,
and so `dev y'` is in this half-plane (`Lifts.re_nonneg`); as `dev x'` is too, the point of division of `[dev x', dev y']` is.
*Consequences*: if `dev x = dev y` the section has one value. A point of the image at a distance `< ε` of `dev x` comes from the piece
of `x`. *Boundary lines*: the points of the line in the image are open and closed in the line.

## Hypothesis checklist

| text | here |
|---|---|
| a hyperbolic manifold with geodesic boundary | ✓ dimension 2, with an orientation: `GX.GeodesicBoundaryStructure S` |
| complete | (!) `S` compact; `S` Hausdorff is said |
| connected | the universal cover is; `S` connected only in `exists_isCompact` |
| isometric to its image | ✓ `dev` is near each point a chart followed by an element of `PSL(2, ℝ)`, and an embedding |
| an intersection of half-planes | ✓ `range_eq` |
| with disjoint boundaries | ✓ `exists_of_line`, `line_unique` |

## SCOPE (disclosed)

* **(a)** `S` complete and not compact is in `GX.BBS.SurfaceComplete`; here the uniform `ε` is by compactness. `GX.HypSeg.lifts` asks only for the pieces.
* **(b)** No use of the double of `S`, nor of a length metric on the universal cover.
* **(c)** The parameter of `segPt` is that of the affine model, not the arc length.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace GX

/-! ## 1. Geodesic segments of the hyperbolic plane -/

namespace HypSeg

/-- The coordinates `(Re z, |z|²)`: the image of `ℍ` is the inside `x² < w` of a parabola, and the geodesics are the affine lines
(the model of Klein, in another affine chart). -/
def klein (z : ℍ) : ℝ × ℝ := (z.re, z.re ^ 2 + z.im ^ 2)

theorem klein_injective : Function.Injective klein := fun z w h => by
  have h1 : z.re = w.re := congrArg Prod.fst h
  have h2 : z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2 := congrArg Prod.snd h
  refine UpperHalfPlane.ext_re_im h1 ?_
  rw [h1] at h2
  have := z.im_pos; have := w.im_pos
  nlinarith

theorem continuous_klein : Continuous klein :=
  UpperHalfPlane.continuous_re.prodMk ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2))

theorem segPt_pos (a b : ℍ) (t : I) :
    0 < (1 - t : ℝ) * a.im ^ 2 + t * b.im ^ 2 + t * (1 - t) * (a.re - b.re) ^ 2 := by
  have ha := pow_pos a.im_pos 2
  have hb := pow_pos b.im_pos 2
  have h0 := t.2.1
  have h1 := t.2.2
  have h2 : 0 ≤ (t : ℝ) * (1 - t) * (a.re - b.re) ^ 2 := by
    have : 0 ≤ (1 - t : ℝ) := by linarith
    positivity
  rcases h0.eq_or_lt with h | h
  · rw [← h] at h2 ⊢; simpa using ha
  · have : 0 < (t : ℝ) * b.im ^ 2 := by positivity
    have : 0 ≤ (1 - t : ℝ) * a.im ^ 2 := mul_nonneg (by linarith) ha.le
    linarith

/-- The point of the geodesic segment from `a` to `b` at the affine parameter `t ∈ [0, 1]` of `GX.HypSeg.klein`. The
parameter is not proportional to the arc length. -/
def segPt (a b : ℍ) (t : I) : ℍ :=
  ⟨⟨(1 - t : ℝ) * a.re + t * b.re, √((1 - t : ℝ) * a.im ^ 2 + t * b.im ^ 2 + t * (1 - t) * (a.re - b.re) ^ 2)⟩,
    Real.sqrt_pos.2 (segPt_pos a b t)⟩

theorem segPt_re (a b : ℍ) (t : I) : (segPt a b t).re = (1 - t : ℝ) * a.re + t * b.re := rfl

theorem segPt_im_sq (a b : ℍ) (t : I) : (segPt a b t).im ^ 2 =
    (1 - t : ℝ) * a.im ^ 2 + t * b.im ^ 2 + t * (1 - t) * (a.re - b.re) ^ 2 := Real.sq_sqrt (segPt_pos a b t).le

theorem segPt_nsq (a b : ℍ) (t : I) : (segPt a b t).re ^ 2 + (segPt a b t).im ^ 2 =
    (1 - t : ℝ) * (a.re ^ 2 + a.im ^ 2) + t * (b.re ^ 2 + b.im ^ 2) := by
  rw [segPt_im_sq, segPt_re]; ring

theorem klein_segPt (a b : ℍ) (t : I) : klein (segPt a b t) = (1 - t : ℝ) • klein a + (t : ℝ) • klein b :=
  Prod.ext (by simp [klein, segPt_re]) (by simp only [klein, segPt_nsq]; simp)

@[simp] theorem segPt_zero (a b : ℍ) : segPt a b 0 = a := klein_injective (by rw [klein_segPt]; simp)
@[simp] theorem segPt_one (a b : ℍ) : segPt a b 1 = b := klein_injective (by rw [klein_segPt]; simp)
@[simp] theorem segPt_self (a : ℍ) (t : I) : segPt a a t = a :=
  klein_injective (by rw [klein_segPt, ← add_smul]; simp)

/-- The point `segPt a b t` depends continuously on `a`, `b`, `t`. -/
theorem continuous_segPt : Continuous fun p : (ℍ × ℍ) × I => segPt p.1.1 p.1.2 p.2 := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have h1 : Continuous fun p : (ℍ × ℍ) × I => p.1.1.re := UpperHalfPlane.continuous_re.comp (by fun_prop)
  have h2 : Continuous fun p : (ℍ × ℍ) × I => p.1.2.re := UpperHalfPlane.continuous_re.comp (by fun_prop)
  have h3 : Continuous fun p : (ℍ × ℍ) × I => p.1.1.im := UpperHalfPlane.continuous_im.comp (by fun_prop)
  have h4 : Continuous fun p : (ℍ × ℍ) × I => p.1.2.im := UpperHalfPlane.continuous_im.comp (by fun_prop)
  have h5 : Continuous fun p : (ℍ × ℍ) × I => (p.2 : ℝ) := by fun_prop
  have : (fun p : (ℍ × ℍ) × I => ((segPt p.1.1 p.1.2 p.2 : ℍ) : ℂ)) = fun p => (((1 - p.2 : ℝ) * p.1.1.re + p.2 * p.1.2.re : ℝ) : ℂ) +
      (√((1 - p.2 : ℝ) * p.1.1.im ^ 2 + p.2 * p.1.2.im ^ 2 + p.2 * (1 - p.2) * (p.1.1.re - p.1.2.re) ^ 2) : ℝ) * Complex.I := by
    funext p; exact Complex.mk_eq_add_mul_I _ _
  change Continuous fun p : (ℍ × ℍ) × I => ((segPt p.1.1 p.1.2 p.2 : ℍ) : ℂ)
  rw [this]
  fun_prop

/-- **The geodesic segment `[a, b]` of `ℍ`**: a segment of the affine model `GX.HypSeg.klein`; by the distance, `mem_seg_iff`. -/
def seg (a b : ℍ) : Set ℍ := {z | klein z ∈ segment ℝ (klein a) (klein b)}

theorem segPt_mem (a b : ℍ) (t : I) : segPt a b t ∈ seg a b :=
  ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, (klein_segPt a b t).symm⟩

theorem exists_segPt {a b z : ℍ} (h : z ∈ seg a b) : ∃ t : I, z = segPt a b t := by
  obtain ⟨u, v, hu, hv, huv, h⟩ := h
  refine ⟨⟨v, hv, by linarith⟩, klein_injective ?_⟩
  obtain rfl : u = 1 - v := by linarith
  rw [klein_segPt, ← h]

theorem seg_eq_range (a b : ℍ) : seg a b = range (segPt a b) :=
  subset_antisymm (fun _ h => (exists_segPt h).imp fun _ h => h.symm) (range_subset_iff.2 (segPt_mem a b))

theorem continuous_segPt_right (a b : ℍ) : Continuous (segPt a b) :=
  continuous_segPt.comp (f := fun t : I => ((a, b), t)) (by fun_prop)

theorem continuous_segPt_left (t : I) : Continuous fun p : ℍ × ℍ => segPt p.1 p.2 t :=
  continuous_segPt.comp (f := fun p : ℍ × ℍ => (p, t)) (by fun_prop)

theorem isCompact_seg (a b : ℍ) : IsCompact (seg a b) := by
  rw [seg_eq_range]; exact isCompact_range (continuous_segPt_right a b)

theorem isClosed_seg (a b : ℍ) : IsClosed (seg a b) := (isCompact_seg a b).isClosed

theorem isPreconnected_seg (a b : ℍ) : IsPreconnected (seg a b) := by
  rw [seg_eq_range]; exact isPreconnected_range (continuous_segPt_right a b)

theorem left_mem (a b : ℍ) : a ∈ seg a b := left_mem_segment ℝ _ _
theorem right_mem (a b : ℍ) : b ∈ seg a b := right_mem_segment ℝ _ _

theorem seg_symm (a b : ℍ) : seg a b = seg b a := by simp only [seg, segment_symm ℝ (klein a)]

/-- A part of a segment. -/
theorem seg_subset {a b c d : ℍ} (hc : c ∈ seg a b) (hd : d ∈ seg a b) : seg c d ⊆ seg a b :=
  fun _ hz => (convex_segment (klein a) (klein b)).segment_subset hc hd hz

/-- A segment cut at one of its points. -/
theorem seg_subset_union {a b z : ℍ} (hz : z ∈ seg a b) : seg a b ⊆ seg a z ∪ seg z b := by
  obtain ⟨t, rfl⟩ := exists_segPt hz
  intro w hw
  obtain ⟨u, rfl⟩ := exists_segPt hw
  have h0 := t.2.1; have h1 := t.2.2; have k0 := u.2.1; have k1 := u.2.2
  rcases le_total (u : ℝ) t with h | h
  · left
    rcases h0.eq_or_lt with h2 | h2
    · have : u = t := Subtype.ext (by linarith)
      rw [this]; exact right_mem _ _
    · refine ⟨1 - u / t, u / t, sub_nonneg.2 ((div_le_one h2).2 h), by positivity, by ring, ?_⟩
      rw [klein_segPt, klein_segPt]
      ext <;> simp <;> field_simp <;> ring
  · right
    rcases h1.eq_or_lt with h2 | h2
    · have : u = t := Subtype.ext (by linarith)
      rw [this]; exact left_mem _ _
    · have h3 : 0 < 1 - (t : ℝ) := by linarith
      refine ⟨(1 - u) / (1 - t), (u - t) / (1 - t), div_nonneg (by linarith) h3.le, div_nonneg (by linarith) h3.le, by field_simp; ring, ?_⟩
      rw [klein_segPt, klein_segPt]
      ext <;> simp <;> field_simp <;> ring

/-- Two parts of a segment meet at the point of division only. -/
theorem seg_inter {a b z w : ℍ} (hz : z ∈ seg a b) (h1 : w ∈ seg a z) (h2 : w ∈ seg z b) : w = z := by
  obtain ⟨t, rfl⟩ := exists_segPt hz
  obtain ⟨u, rfl⟩ := exists_segPt h1
  obtain ⟨v, hv⟩ := exists_segPt h2
  have h := congrArg klein hv
  simp only [klein_segPt] at h
  apply klein_injective
  simp only [klein_segPt]
  have e : ∀ x y : ℝ, (1 - (u : ℝ)) * x + u * ((1 - t) * x + t * y) = (1 - (v : ℝ)) * ((1 - t) * x + t * y) + v * y →
      (1 - (u : ℝ)) * x + u * ((1 - t) * x + t * y) = (1 - t) * x + t * y := by
    intro x y h
    have h3 : ((1 - (u : ℝ)) * t + v * (1 - t)) * (x - y) = 0 := by linear_combination h
    have k0 := t.2.1; have k1 := t.2.2; have k2 := u.2.1; have k3 := u.2.2; have k4 := v.2.1; have k5 := v.2.2
    rcases mul_eq_zero.1 h3 with h3 | h3
    · have a1 : 0 ≤ (1 - (u : ℝ)) * t := mul_nonneg (by linarith) k0
      have a2 : 0 ≤ (v : ℝ) * (1 - t) := mul_nonneg k4 (by linarith)
      have a3 : (1 - (u : ℝ)) * t = 0 := by linarith
      linear_combination a3 * (x - y)
    · have : x = y := by linarith
      rw [this]; ring
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  ext
  · exact e _ _ h1
  · exact e _ _ h2

/-- **The balls of `ℍ` are geodesically convex.** -/
theorem dist_le_of_mem_seg {a b c z : ℍ} {r : ℝ} (hz : z ∈ seg a b) (ha : dist c a ≤ r) (hb : dist c b ≤ r) : dist c z ≤ r := by
  have hr : 0 ≤ r := dist_nonneg.trans ha
  obtain ⟨t, rfl⟩ := exists_segPt hz
  have key : ∀ w : ℍ, dist c w ≤ r ↔ (w.re ^ 2 + w.im ^ 2) + (c.re ^ 2 + c.im ^ 2) - 2 * c.re * w.re ≤ 2 * Real.cosh r * c.im * w.im := by
    intro w
    rw [← abs_of_nonneg hr, ← abs_of_nonneg (dist_nonneg (x := c) (y := w)), ← Real.cosh_le_cosh, abs_of_nonneg hr,
      UpperHalfPlane.cosh_dist', div_le_iff₀ (by have := c.im_pos; have := w.im_pos; positivity)]
    constructor <;> intro h <;> nlinarith
  rw [key] at ha hb ⊢
  rw [segPt_nsq, segPt_re]
  have h0 := t.2.1; have h1 := t.2.2
  have h2 : (1 - t : ℝ) * a.im + t * b.im ≤ (segPt a b t).im := by
    refine (abs_le_of_sq_le_sq' ?_ (segPt a b t).im_pos.le).2
    rw [segPt_im_sq]
    have e1 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg h0 (by linarith)
    nlinarith [mul_nonneg e1 (sq_nonneg (a.im - b.im)), mul_nonneg e1 (sq_nonneg (a.re - b.re))]
  have h3 : 0 < 2 * Real.cosh r * c.im := by have := c.im_pos; have := Real.cosh_pos r; positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3.le
  have h5 := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 1 - t by linarith)
  have h6 := mul_le_mul_of_nonneg_left hb h0
  linarith

theorem seg_subset_ball {a b c : ℍ} {r : ℝ} (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r) : seg a b ⊆ Metric.ball c r := by
  intro z hz
  rw [Metric.mem_ball'] at ha hb ⊢
  exact (dist_le_of_mem_seg hz (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ha hb)

/-! ### The action of `PSL(2, ℝ)` -/

/-- An element of `PSL(2, ℝ)` in the coordinates `(Re z, |z|²)`: a projective map. -/
theorem exists_coords (g : PSL(2, ℝ)) : ∃ a b c d : ℝ, a * d - b * c = 1 ∧ ∀ z : ℍ,
    0 < c ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * c * d * z.re + d ^ 2 ∧
    (g • z).re * (c ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * c * d * z.re + d ^ 2) =
      a * c * (z.re ^ 2 + z.im ^ 2) + (a * d + b * c) * z.re + b * d ∧
    ((g • z).re ^ 2 + (g • z).im ^ 2) * (c ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * c * d * z.re + d ^ 2) =
      a ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * a * b * z.re + b ^ 2 := by
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, sl_det_entries g, fun z => ?_⟩
  have h1 := coe_sl_smul g z
  have h0 := Complex.normSq_pos.2 (sl_denom_ne g z)
  have h3 : Complex.normSq (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) =
      g 1 0 ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * g 1 0 * g 1 1 * z.re + g 1 1 ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have h4 : ∀ w : ℍ, w.re ^ 2 + w.im ^ 2 = Complex.normSq (w : ℂ) := fun w => by rw [Complex.normSq_apply]; simp; ring
  rw [h3] at h0
  refine ⟨h0, ?_, ?_⟩
  · change ((pslMk g • z : ℍ) : ℂ).re * _ = _
    rw [pslMk_smul_uhp, h1, Complex.div_re, h3, ← add_div, div_mul_cancel₀ _ h0.ne']
    simp; ring
  · rw [h4 (pslMk g • z), pslMk_smul_uhp, h1, Complex.normSq_div, h3, div_mul_cancel₀ _ h0.ne', Complex.normSq_apply]
    simp; ring

/-- An element of `PSL(2, ℝ)` along a segment. -/
theorem exists_weights (g : PSL(2, ℝ)) (a b : ℍ) (t : I) : ∃ x > 0, ∃ y > 0, ∃ z > 0, z = (1 - t : ℝ) * x + t * y ∧
    (g • segPt a b t).re * z = (1 - t : ℝ) * (x * (g • a).re) + t * (y * (g • b).re) ∧
    ((g • segPt a b t).re ^ 2 + (g • segPt a b t).im ^ 2) * z = (1 - t : ℝ) * (x * ((g • a).re ^ 2 + (g • a).im ^ 2)) +
      t * (y * ((g • b).re ^ 2 + (g • b).im ^ 2)) := by
  obtain ⟨p, q, r, s, -, h⟩ := exists_coords g
  obtain ⟨ha, ha1, ha2⟩ := h a
  obtain ⟨hb, hb1, hb2⟩ := h b
  obtain ⟨hc, hc1, hc2⟩ := h (segPt a b t)
  rw [segPt_nsq a b, segPt_re] at hc hc1 hc2
  refine ⟨_, ha, _, hb, _, hc, by ring, ?_, ?_⟩
  · linear_combination hc1 - (1 - t : ℝ) * ha1 - (t : ℝ) * hb1
  · linear_combination hc2 - (1 - t : ℝ) * ha2 - (t : ℝ) * hb2

/-- `Re (g z)` along a segment, up to positive factors: a half-plane bounded by a geodesic is an affine half-plane. -/
theorem re_segPt (g : PSL(2, ℝ)) (a b : ℍ) (t : I) : ∃ α > 0, ∃ β > 0,
    (g • segPt a b t).re = (1 - t : ℝ) * (α * (g • a).re) + t * (β * (g • b).re) := by
  obtain ⟨x, hx, y, hy, z, hz, -, h, -⟩ := exists_weights g a b t
  refine ⟨x / z, div_pos hx hz, y / z, div_pos hy hz, ?_⟩
  field_simp
  linear_combination h

/-- A half-plane bounded by a geodesic is geodesically convex. -/
theorem re_nonneg_of_mem_seg {g : PSL(2, ℝ)} {a b z : ℍ} (hz : z ∈ seg a b) (ha : 0 ≤ (g • a).re) (hb : 0 ≤ (g • b).re) :
    0 ≤ (g • z).re := by
  obtain ⟨t, rfl⟩ := exists_segPt hz
  obtain ⟨α, hα, β, hβ, h⟩ := re_segPt g a b t
  have h0 := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  rw [h]; positivity

theorem smul_seg (g : PSL(2, ℝ)) (a b : ℍ) (t : I) : g • segPt a b t ∈ seg (g • a) (g • b) := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, h1, h2⟩ := exists_weights g a b t
  have k0 := t.2.1
  have k1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  refine ⟨(1 - t) * x / z, t * y / z, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, ← hxy, div_self hz.ne']
  · ext
    · simp only [klein, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      linear_combination -h1
    · simp only [klein, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination -h2

/-- **The isometries of `ℍ` send segments on segments.** -/
theorem smul_mem_seg {g : PSL(2, ℝ)} {a b z : ℍ} : g • z ∈ seg (g • a) (g • b) ↔ z ∈ seg a b := by
  have key : ∀ (g : PSL(2, ℝ)) (a b z : ℍ), z ∈ seg a b → g • z ∈ seg (g • a) (g • b) := fun g a b z h => by
    obtain ⟨t, rfl⟩ := exists_segPt h
    exact smul_seg g a b t
  refine ⟨fun h => ?_, key g a b z⟩
  have := key g⁻¹ _ _ _ h
  rwa [inv_smul_smul, inv_smul_smul, inv_smul_smul] at this

/-- Two points of `ℍ` are on one geodesic. -/
theorem exists_axis (a b : ℍ) : ∃ (g : PSL(2, ℝ)) (s t : ℝ), a = g • imAxisPt s ∧ b = g • imAxisPt t := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) a UpperHalfPlane.I
  set w := g • b with hw
  -- a rotation around `i` that sends `w` on the imaginary axis
  obtain ⟨c, d, hcd, h⟩ : ∃ c d : ℝ, c ^ 2 + d ^ 2 = 1 ∧ c * d * (w.re ^ 2 + w.im ^ 2) + (d ^ 2 - c ^ 2) * w.re - c * d = 0 := by
    obtain ⟨u, v, huv, h⟩ : ∃ u v : ℝ, 0 < u ^ 2 + v ^ 2 ∧ u * v * (w.re ^ 2 + w.im ^ 2) + (v ^ 2 - u ^ 2) * w.re - u * v = 0 := by
      by_cases h0 : w.re = 0
      · exact ⟨0, 1, by norm_num, by rw [h0]; ring⟩
      · set B := w.re ^ 2 + w.im ^ 2 - 1
        refine ⟨1, (-B + √(B ^ 2 + 4 * w.re ^ 2)) / (2 * w.re), by positivity, ?_⟩
        have h1 : √(B ^ 2 + 4 * w.re ^ 2) ^ 2 = B ^ 2 + 4 * w.re ^ 2 := Real.sq_sqrt (by positivity)
        set R := √(B ^ 2 + 4 * w.re ^ 2)
        have h2 : (-B + R) / (2 * w.re) * B + (((-B + R) / (2 * w.re)) ^ 2 - 1) * w.re = 0 := by
          field_simp; linear_combination h1
        linear_combination h2
    have hr : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv.le
    have hr0 : √(u ^ 2 + v ^ 2) ≠ 0 := (Real.sqrt_pos.2 huv).ne'
    refine ⟨u / √(u ^ 2 + v ^ 2), v / √(u ^ 2 + v ^ 2), by rw [div_pow, div_pow, hr]; field_simp, ?_⟩
    have : ∀ r : ℝ, r ≠ 0 → u / r * (v / r) * (w.re ^ 2 + w.im ^ 2) + ((v / r) ^ 2 - (u / r) ^ 2) * w.re - u / r * (v / r) =
        (u * v * (w.re ^ 2 + w.im ^ 2) + (v ^ 2 - u ^ 2) * w.re - u * v) / r ^ 2 := fun r hr => by field_simp
    rw [this _ hr0, h, zero_div]
  let k : SL(2, ℝ) := ⟨!![d, -c; c, d], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hk : ∀ z : ℍ, (k • z).re * Complex.normSq ((c : ℂ) * z + d) = c * d * (z.re ^ 2 + z.im ^ 2) + (d ^ 2 - c ^ 2) * z.re - c * d := by
    intro z
    have h1 := coe_sl_smul k z
    have h2 := Complex.normSq_pos.2 (sl_denom_ne k z)
    simp only [k, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    change ((k • z : ℍ) : ℂ).re * _ = _
    rw [show k = ⟨!![d, -c; c, d], by rw [Matrix.det_fin_two_of]; linarith⟩ from rfl, h1,
      Complex.div_re, ← add_div, div_mul_cancel₀ _ h2.ne']
    simp; ring
  have hk0 : ∀ z : ℍ, c * d * (z.re ^ 2 + z.im ^ 2) + (d ^ 2 - c ^ 2) * z.re - c * d = 0 → (k • z).re = 0 := fun z hz => by
    rw [← hk] at hz
    exact (mul_eq_zero.1 hz).resolve_right (Complex.normSq_pos.2 (by simpa [k] using sl_denom_ne k z)).ne'
  have e1 := imAxisPt_log (hk0 UpperHalfPlane.I (by simp))
  have e2 := imAxisPt_log (hk0 w h)
  refine ⟨pslMk (k * g)⁻¹, Real.log (k • UpperHalfPlane.I).im, Real.log (k • w).im, ?_, ?_⟩
  · rw [e1, ← hg, ← mul_smul, pslMk_smul_uhp, inv_smul_smul]
  · rw [e2, hw, ← mul_smul, pslMk_smul_uhp, inv_smul_smul]

/-- A segment of the geodesic `{Re z = 0}`. -/
theorem mem_seg_axis {s t : ℝ} {z : ℍ} (hst : s ≤ t) :
    z ∈ seg (imAxisPt s) (imAxisPt t) ↔ z.re = 0 ∧ s ≤ Real.log z.im ∧ Real.log z.im ≤ t := by
  rw [Real.le_log_iff_exp_le z.im_pos, Real.log_le_iff_le_exp z.im_pos]
  have h0 : Real.exp s ≤ Real.exp t := Real.exp_le_exp.2 hst
  have hs := Real.exp_pos s
  have hz := z.im_pos
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := exists_segPt h
    have h1 := segPt_im_sq (imAxisPt s) (imAxisPt t) u
    simp only [imAxisPt_re, imAxisPt_im, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1
    have k0 := u.2.1; have k1 : 0 ≤ 1 - (u : ℝ) := by linarith [u.2.2]
    have k2 : 0 ≤ Real.exp t ^ 2 - Real.exp s ^ 2 := by nlinarith
    have k3 := mul_nonneg k0 k2
    have k4 := mul_nonneg k1 k2
    refine ⟨by rw [segPt_re]; simp, abs_le_of_sq_le_sq' ?_ hz.le |>.2, abs_le_of_sq_le_sq' ?_ (Real.exp_pos t).le |>.2⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    rcases hst.eq_or_lt with rfl | hlt
    · have : z = imAxisPt s := by
        rw [← imAxisPt_log h1]; congr 1
        rw [le_antisymm h3 h2, Real.log_exp]
      rw [this]; exact left_mem _ _
    · have h4 : 0 < Real.exp t ^ 2 - Real.exp s ^ 2 := by
        have := Real.exp_lt_exp.2 hlt; nlinarith
      refine ⟨1 - (z.im ^ 2 - Real.exp s ^ 2) / (Real.exp t ^ 2 - Real.exp s ^ 2),
        (z.im ^ 2 - Real.exp s ^ 2) / (Real.exp t ^ 2 - Real.exp s ^ 2),
        ?_, div_nonneg (by nlinarith) h4.le, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one h4]; nlinarith
      · ext
        · simp [klein, h1]
        · simp [klein, h1]; field_simp; ring

/-- **The segment `[a, b]` by the distance**: `z ∈ [a, b]` iff `d(a, z) + d(z, b) = d(a, b)`. -/
theorem mem_seg_iff {a b z : ℍ} : z ∈ seg a b ↔ dist a z + dist z b = dist a b := by
  obtain ⟨g, s, t, rfl, rfl⟩ := exists_axis a b
  wlog hst : s ≤ t generalizing s t with H
  · rw [seg_symm, H t s (by linarith), dist_comm (g • imAxisPt t) z, dist_comm z (g • imAxisPt s),
      add_comm, dist_comm (g • imAxisPt t) (g • imAxisPt s)]
  obtain ⟨w, rfl⟩ : ∃ w, z = g • w := ⟨g⁻¹ • z, by rw [smul_inv_smul]⟩
  rw [smul_mem_seg, dist_psl_smul, dist_psl_smul, dist_psl_smul, dist_imAxisPt, mem_seg_axis hst]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [← imAxisPt_log h1, dist_imAxisPt, dist_imAxisPt, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · intro h
    have k1 := UpperHalfPlane.dist_log_im_le (imAxisPt s) w
    have k2 := UpperHalfPlane.dist_log_im_le w (imAxisPt t)
    simp only [imAxisPt_im, Real.log_exp, Real.dist_eq] at k1 k2
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at h
    have k3 := neg_abs_le (s - Real.log w.im)
    have k4 := neg_abs_le (Real.log w.im - t)
    have k5 := le_abs_self (s - Real.log w.im)
    have k6 := le_abs_self (Real.log w.im - t)
    have k7 : dist (imAxisPt s) w = |s - Real.log w.im| := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have e := congrArg Real.cosh k7
      have e' : dist (imAxisPt s) (imAxisPt (Real.log w.im)) = |s - Real.log w.im| := dist_imAxisPt _ _
      rw [← e', UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at e
      simp only [imAxisPt_re, imAxisPt_im, Real.exp_log w.im_pos] at e
      have p1 := w.im_pos; have p2 := Real.exp_pos s
      rw [div_left_inj' (by positivity)] at e
      have : w.re ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · by_contra hc; push Not at hc
      have : dist (imAxisPt s) w = s - Real.log w.im := by rw [k7, abs_of_pos (by linarith)]
      linarith
    · by_contra hc; push Not at hc
      have : 0 < Real.log w.im - t := by linarith
      linarith

/-- A point of the segment at a given distance from its origin. -/
theorem exists_mem_seg {a b : ℍ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ dist a b) :
    ∃ t : I, dist a (segPt a b t) = r ∧ dist (segPt a b t) b = dist a b - r := by
  have hc : Continuous fun t => dist a (segPt a b t) := continuous_const.dist (continuous_segPt_right a b)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, by simpa using h0⟩ ⟨1, by simpa using h1⟩
  have := mem_seg_iff.1 (segPt_mem a b t)
  exact ⟨t, ht, by linarith [show dist a (segPt a b t) = r from ht]⟩

theorem eq_of_segPt_eq_left {a b : ℍ} {t : I} (h0 : 0 < (t : ℝ)) (h : segPt a b t = a) : a = b := by
  have h1 := congrArg klein h
  rw [klein_segPt] at h1
  have h2 : (t : ℝ) • (klein b - klein a) = 0 := by
    rw [smul_sub, sub_eq_zero]
    calc (t : ℝ) • klein b = ((1 - t : ℝ) • klein a + (t : ℝ) • klein b) - (1 - t : ℝ) • klein a := by abel
      _ = (t : ℝ) • klein a := by rw [h1, sub_smul, one_smul]; abel
  exact klein_injective (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left h0.ne')).symm

/-- What holds near the origin of a segment holds at a point after it. -/
theorem exists_pos_of_eventually {P : I → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ t : I, 0 < (t : ℝ) ∧ P t := by
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h
  have k0 : 0 < min (δ / 2) 1 := by positivity
  refine ⟨⟨min (δ / 2) 1, k0.le, min_le_right _ _⟩, k0, H ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  change |min (δ / 2) 1 - 0| < δ
  rw [sub_zero, abs_of_pos k0]
  linarith [min_le_left (δ / 2) 1]

end HypSeg

/-! ## 2. Uniform pieces, and the lift of a segment -/

namespace HypSeg

variable {E : Type*} [TopologicalSpace E] {D : E → ℍ}

/-- The part of the open ball of centre `c` and radius `ε` in the closed half-plane `{z | 0 ≤ Re (g z)}`. -/
def halfBall (g : PSL(2, ℝ)) (c : ℍ) (ε : ℝ) : Set ℍ := Metric.ball c ε ∩ {z | 0 ≤ (g • z).re}

theorem continuous_smul_re (g : PSL(2, ℝ)) : Continuous fun z : ℍ => (g • z).re :=
  UpperHalfPlane.continuous_re.comp (continuous_const_smul g)

theorem isClosed_half (g : PSL(2, ℝ)) : IsClosed {z : ℍ | 0 ≤ (g • z).re} :=
  isClosed_le continuous_const (continuous_smul_re g)

theorem seg_subset_halfBall {g : PSL(2, ℝ)} {c a b : ℍ} {ε : ℝ} (ha : a ∈ halfBall g c ε) (hb : b ∈ halfBall g c ε) :
    seg a b ⊆ halfBall g c ε := fun _ hz =>
  ⟨seg_subset_ball ha.1 hb.1 hz, re_nonneg_of_mem_seg hz ha.2 hb.2⟩

/-- **A piece of radius `ε` around `x`**: `τ` is a continuous section of `D` on the half-ball `B(D x, ε) ∩ {0 ≤ Re (g z)}`,
with `τ (D x) = x` and an open image. So `D` is a homeomorphism of the neighbourhood `τ '' halfBall` of `x` onto the
half-ball. If the ball is in the half-plane the half-ball is a ball. -/
structure Piece (D : E → ℍ) (x : E) (ε : ℝ) (g : PSL(2, ℝ)) (τ : ℍ → E) : Prop where
  pos : 0 < ε
  continuousOn : ContinuousOn τ (halfBall g (D x) ε)
  apply_section : ∀ z ∈ halfBall g (D x) ε, D (τ z) = z
  center : τ (D x) = x
  mem_half : 0 ≤ (g • D x).re
  isOpen : IsOpen (τ '' halfBall g (D x) ε)

/-- the neighbourhood of `x` in a piece -/
def nbh (D : E → ℍ) (x : E) (ε : ℝ) (g : PSL(2, ℝ)) (τ : ℍ → E) : Set E := τ '' halfBall g (D x) ε

namespace Piece

variable {x y y' : E} {ε : ℝ} {g : PSL(2, ℝ)} {τ : ℍ → E}

theorem center_mem (P : Piece D x ε g τ) : D x ∈ halfBall g (D x) ε := ⟨Metric.mem_ball_self P.pos, P.mem_half⟩

theorem self_mem (P : Piece D x ε g τ) : x ∈ nbh D x ε g τ := ⟨_, P.center_mem, P.center⟩

theorem nbh_mem_nhds (P : Piece D x ε g τ) (hy : y ∈ nbh D x ε g τ) : nbh D x ε g τ ∈ 𝓝 y := P.isOpen.mem_nhds hy

theorem apply_mem (P : Piece D x ε g τ) (hy : y ∈ nbh D x ε g τ) : D y ∈ halfBall g (D x) ε := by
  obtain ⟨z, hz, rfl⟩ := hy
  rwa [P.apply_section z hz]

theorem section_apply (P : Piece D x ε g τ) (hy : y ∈ nbh D x ε g τ) : τ (D y) = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [P.apply_section z hz]

theorem section_mem (_P : Piece D x ε g τ) {z : ℍ} (hz : z ∈ halfBall g (D x) ε) : τ z ∈ nbh D x ε g τ := ⟨z, hz, rfl⟩

theorem injOn (P : Piece D x ε g τ) : InjOn D (nbh D x ε g τ) := fun y hy y' hy' h => by
  rw [← P.section_apply hy, ← P.section_apply hy', h]

/-- `nbh` is closed in the preimage of the ball. -/
theorem mem_of_closure [T2Space E] (P : Piece D x ε g τ) (hD : Continuous D) (hy : y ∈ closure (nbh D x ε g τ))
    (hb : D y ∈ Metric.ball (D x) ε) : y ∈ nbh D x ε g τ := by
  have h1 : 0 ≤ (g • D y).re := by
    have : y ∈ closure (D ⁻¹' {z | 0 ≤ (g • z).re}) := closure_mono (fun z hz => (P.apply_mem hz).2) hy
    exact ((isClosed_half g).preimage hD).closure_subset this
  haveI : (𝓝[nbh D x ε g τ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have h2 : Tendsto (fun w => τ (D w)) (𝓝[nbh D x ε g τ] y) (𝓝 (τ (D y))) := by
    refine (P.continuousOn (D y) ⟨hb, h1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (hD.tendsto y).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using P.apply_mem hw
  have h3 : Tendsto (fun w => τ (D w)) (𝓝[nbh D x ε g τ] y) (𝓝 y) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw using (P.section_apply hw).symm
  exact ⟨D y, ⟨hb, h1⟩, tendsto_nhds_unique h2 h3⟩

/-- **A connected part of `E` that `D` sends in the ball, and that meets the piece, is in the piece.** -/
theorem subset_of_isPreconnected [T2Space E] (P : Piece D x ε g τ) (hD : Continuous D) {K : Set E} (hK : IsPreconnected K)
    (hb : ∀ y ∈ K, D y ∈ Metric.ball (D x) ε) (hy : y ∈ K) (hy' : y ∈ nbh D x ε g τ) : K ⊆ nbh D x ε g τ :=
  hK.subset_of_closure_inter_subset P.isOpen ⟨y, hy, hy'⟩ fun _ hz => P.mem_of_closure hD hz.1 (hb _ hz.2)

end Piece

/-- **The segment `[D x, D y]` lifts from `x` to `y`**: there is a continuous section `s` of `D` on it, with `s (D x) = x` and
`s (D y) = y`. -/
def Lifts (D : E → ℍ) (x y : E) : Prop :=
  ∃ s : ℍ → E, ContinuousOn s (seg (D x) (D y)) ∧ s (D x) = x ∧ s (D y) = y ∧ ∀ z ∈ seg (D x) (D y), D (s z) = z

theorem Piece.lifts {x y y' : E} {ε : ℝ} {g : PSL(2, ℝ)} {τ : ℍ → E} (P : Piece D x ε g τ) (hy : y ∈ nbh D x ε g τ)
    (hy' : y' ∈ nbh D x ε g τ) : Lifts D y y' :=
  have h := seg_subset_halfBall (P.apply_mem hy) (P.apply_mem hy')
  ⟨τ, P.continuousOn.mono h, P.section_apply hy, P.section_apply hy', fun z hz => P.apply_section z (h hz)⟩

namespace Lifts

variable {x y m : E}

theorem symm (h : Lifts D x y) : Lifts D y x := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  exact ⟨s, by rwa [seg_symm], h3, h2, by rwa [seg_symm]⟩

theorem split (h : Lifts D x y) {z : ℍ} (hz : z ∈ seg (D x) (D y)) : ∃ m, D m = z ∧ Lifts D x m ∧ Lifts D m y := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  have a := seg_subset (left_mem _ _) hz
  have b := seg_subset hz (right_mem _ _)
  refine ⟨s z, h4 z hz, ⟨s, ?_, h2, ?_, ?_⟩, ⟨s, ?_, ?_, h3, ?_⟩⟩ <;> rw [h4 z hz]
  · exact h1.mono a
  · exact fun w hw => h4 w (a hw)
  · exact h1.mono b
  · exact fun w hw => h4 w (b hw)

theorem trans (hz : D m ∈ seg (D x) (D y)) (h : Lifts D x m) (h' : Lifts D m y) : Lifts D x y := by
  classical
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  obtain ⟨s', h1', h2', h3', h4'⟩ := h'
  set f : ℍ → E := fun w => if w ∈ seg (D x) (D m) then s w else s' w with hf
  have e1 : ∀ w ∈ seg (D x) (D m), f w = s w := fun w hw => if_pos hw
  have e2 : ∀ w ∈ seg (D m) (D y), f w = s' w := fun w hw => by
    by_cases h : w ∈ seg (D x) (D m)
    · rw [e1 w h, seg_inter hz h hw, h3, h2']
    · exact if_neg h
  refine ⟨f, ?_, by rw [e1 _ (left_mem _ _), h2], by rw [e2 _ (right_mem _ _), h3'], fun w hw => ?_⟩
  · exact ((h1.congr e1).union_of_isClosed (h1'.congr e2) (isClosed_seg _ _) (isClosed_seg _ _)).mono (seg_subset_union hz)
  · rcases seg_subset_union hz hw with h | h
    · rw [e1 w h, h4 w h]
    · rw [e2 w h, h4' w h]

/-- If a segment lifts from a point of a piece and is in the ball of the piece, it ends in the piece. -/
theorem mem_nbh [T2Space E] {c : E} {ε : ℝ} {g : PSL(2, ℝ)} {τ : ℍ → E} (h : Lifts D x y) (hD : Continuous D)
    (P : Piece D c ε g τ) (hx : x ∈ nbh D c ε g τ) (hy : D y ∈ Metric.ball (D c) ε) : y ∈ nbh D c ε g τ := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  refine P.subset_of_isPreconnected hD ((isPreconnected_seg (D x) (D y)).image s h1) ?_ (y := x) ⟨_, left_mem _ _, h2⟩ hx
    ⟨_, right_mem _ _, h3⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [h4 z hz]
  exact seg_subset_ball (P.apply_mem hx).1 hy hz

/-- **A segment that lifts from a point on the boundary line of its piece stays on the good side of this line.** -/
theorem re_nonneg {ε : ℝ} {g : PSL(2, ℝ)} {τ : ℍ → E} (h : Lifts D m y) (P : Piece D m ε g τ) (h0 : (g • D m).re = 0) :
    0 ≤ (g • D y).re := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  have hc : Continuous fun t : I => s (segPt (D m) (D y) t) :=
    h1.comp_continuous (continuous_segPt_right _ _) (segPt_mem _ _)
  have h5 : ∀ᶠ t in 𝓝 (0 : I), s (segPt (D m) (D y) t) ∈ nbh D m ε g τ :=
    hc.continuousAt.eventually (P.nbh_mem_nhds (by change s (segPt _ _ 0) ∈ _; rw [segPt_zero, h2]; exact P.self_mem))
  obtain ⟨t, k0, h6'⟩ := exists_pos_of_eventually h5
  have h6 := P.apply_mem h6'
  rw [h4 _ (segPt_mem _ _ _)] at h6
  obtain ⟨α, hα, β, hβ, h7⟩ := re_segPt g (D m) (D y) t
  have h8 : 0 ≤ (g • segPt (D m) (D y) t).re := h6.2
  rw [h7, h0, mul_zero, mul_zero, zero_add] at h8
  have h9 : 0 < (t : ℝ) * β := mul_pos k0 hβ
  rw [← mul_assoc] at h8
  exact nonneg_of_mul_nonneg_right h8 h9

end Lifts

/-- **There are pieces of one radius `ε` around all the points.** -/
def UniformPieces (D : E → ℍ) (ε : ℝ) : Prop := ∀ x, ∃ g τ, Piece D x ε g τ

variable [T2Space E] {ε : ℝ}

/-- **The relation « `[D x, D y]` lifts from `x` to `y` » is open.** By induction on the length: `[D x, D y]` is cut at `D m`, at the
distance `ε / 2` from `D x`. If `D m` is on the boundary line of its piece, the ends of the nearby segments are on the good side
of this line, by the induction for `[D m, D y']`. -/
theorem eventually_lifts (hD : Continuous D) (H : UniformPieces D ε) (n : ℕ) : ∀ x y, Lifts D x y →
    dist (D x) (D y) ≤ n * (ε / 2) → ∀ᶠ p : E × E in 𝓝 (x, y), Lifts D p.1 p.2 := by
  have base : ∀ x y, Lifts D x y → dist (D x) (D y) ≤ ε / 2 → ∀ᶠ p : E × E in 𝓝 (x, y), Lifts D p.1 p.2 := by
    intro x y h hd
    obtain ⟨g, τ, P⟩ := H x
    have hε := P.pos
    have hy := h.mem_nbh hD P P.self_mem (Metric.mem_ball'.2 (by linarith))
    filter_upwards [prod_mem_nhds (P.nbh_mem_nhds P.self_mem) (P.nbh_mem_nhds hy)] with p hp
    exact P.lifts hp.1 hp.2
  induction n with
  | zero =>
    intro x y h hd
    obtain ⟨g, τ, P⟩ := H x
    exact base x y h (by have := P.pos; simp only [Nat.cast_zero, zero_mul] at hd; linarith)
  | succ n ih =>
    intro x y h hd
    have hε : 0 < ε := by obtain ⟨g, τ, P⟩ := H x; exact P.pos
    rcases le_total (dist (D x) (D y)) (ε / 2) with h1 | h1
    · exact base x y h h1
    obtain ⟨t, ht, ht'⟩ := exists_mem_seg (by linarith) h1
    obtain ⟨m, hm, hxm, hmy⟩ := h.split (segPt_mem (D x) (D y) t)
    rw [← hm] at ht ht'
    have hih := ih m y hmy (by push_cast at hd; linarith)
    obtain ⟨g, τ, P⟩ := H m
    have hx : x ∈ nbh D m ε g τ := hxm.symm.mem_nbh hD P P.self_mem (Metric.mem_ball.2 (by linarith))
    set ζ : E × E → ℍ := fun p => segPt (D p.1) (D p.2) t with hζ
    have hζc : Continuous ζ := (continuous_segPt_left t).comp ((hD.comp continuous_fst).prodMk (hD.comp continuous_snd))
    have hζ0 : ζ (x, y) = D m := hm.symm
    have hx' : ∀ᶠ p : E × E in 𝓝 (x, y), p.1 ∈ nbh D m ε g τ :=
      (continuous_fst.tendsto (x, y)).eventually (P.nbh_mem_nhds hx)
    -- the point of division is in the piece of `m`
    have h2 : ∀ᶠ p in 𝓝 (x, y), ζ p ∈ halfBall g (D m) ε := by
      refine Eventually.and ?_ ?_
      · exact hζc.continuousAt.eventually (by rw [hζ0]; exact Metric.ball_mem_nhds _ P.pos)
      · rcases P.mem_half.eq_or_lt with h0 | h0
        · have h3 : ∀ᶠ y' in 𝓝 y, Lifts D m y' := by
            have : Tendsto (fun y' => (m, y')) (𝓝 y) (𝓝 (m, y)) := (Continuous.prodMk_right m).tendsto y
            exact this.eventually hih
          filter_upwards [hx', (continuous_snd.tendsto (x, y)).eventually h3] with p h4 h5
          exact re_nonneg_of_mem_seg (segPt_mem _ _ t) (P.apply_mem h4).2 (h5.re_nonneg P h0.symm)
        · have h3 : ContinuousAt (fun p => (g • ζ p).re) (x, y) := ((continuous_smul_re g).comp hζc).continuousAt
          have := h3.eventually (lt_mem_nhds (show 0 < (g • ζ (x, y)).re by rw [hζ0]; exact h0))
          exact this.mono fun _ h => le_of_lt h
    have h3 : Tendsto (fun p : E × E => (τ (ζ p), p.2)) (𝓝 (x, y)) (𝓝 (m, y)) := by
      refine Tendsto.prodMk_nhds ?_ (continuous_snd.tendsto (x, y))
      have h4 := (P.continuousOn (D m) P.center_mem).tendsto
      rw [P.center] at h4
      refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨?_, h2⟩)
      have := hζc.tendsto (x, y)
      rwa [hζ0] at this
    filter_upwards [hx', h2, h3.eventually hih] with p h4 h5 h6
    exact Lifts.trans (by rw [P.apply_section _ h5]; exact segPt_mem _ _ t) (P.lifts h4 (P.section_mem h5)) h6

/-- **The relation « `[D x, D y]` lifts from `x` to `y` » is closed.** The same induction; the limits stay in the pieces, whose
half-balls are closed in the balls. -/
theorem lifts_of_frequently (hD : Continuous D) (H : UniformPieces D ε) (n : ℕ) : ∀ x y,
    dist (D x) (D y) ≤ n * (ε / 2) → (∃ᶠ p : E × E in 𝓝 (x, y), Lifts D p.1 p.2) → Lifts D x y := by
  have base : ∀ x y, dist (D x) (D y) ≤ ε / 2 → (∃ᶠ p : E × E in 𝓝 (x, y), Lifts D p.1 p.2) → Lifts D x y := by
    intro x y hd h
    obtain ⟨g, τ, P⟩ := H x
    have hε := P.pos
    have hyb : D y ∈ Metric.ball (D x) ε := Metric.mem_ball'.2 (by linarith)
    refine P.lifts P.self_mem (P.mem_of_closure hD ?_ hyb)
    rw [mem_closure_iff_frequently]
    have h1 : ∀ᶠ p : E × E in 𝓝 (x, y), p.1 ∈ nbh D x ε g τ ∧ D p.2 ∈ Metric.ball (D x) ε :=
      ((continuous_fst.tendsto (x, y)).eventually (P.nbh_mem_nhds P.self_mem)).and
        ((hD.comp continuous_snd).continuousAt.eventually (Metric.isOpen_ball.mem_nhds hyb))
    exact (continuous_snd.tendsto (x, y)).frequently ((h.and_eventually h1).mono fun p hp => hp.1.mem_nbh hD P hp.2.1 hp.2.2)
  induction n with
  | zero =>
    intro x y hd h
    obtain ⟨g, τ, P⟩ := H x
    exact base x y (by have := P.pos; simp only [Nat.cast_zero, zero_mul] at hd; linarith) h
  | succ n ih =>
    intro x y hd h
    obtain ⟨g, τ, P⟩ := H x
    have hε := P.pos
    rcases le_total (dist (D x) (D y)) (ε / 2) with h1 | h1
    · exact base x y h1 h
    obtain ⟨t, ht, ht'⟩ := exists_mem_seg (by linarith) h1
    set ζ : E × E → ℍ := fun p => segPt (D p.1) (D p.2) t with hζ
    have hζc : Continuous ζ := (continuous_segPt_left t).comp ((hD.comp continuous_fst).prodMk (hD.comp continuous_snd))
    have hzb : ζ (x, y) ∈ Metric.ball (D x) ε := Metric.mem_ball'.2 (by change dist (D x) (segPt (D x) (D y) t) < ε; linarith)
    have h2 : ∀ᶠ p : E × E in 𝓝 (x, y), p.1 ∈ nbh D x ε g τ ∧ ζ p ∈ Metric.ball (D x) ε :=
      ((continuous_fst.tendsto (x, y)).eventually (P.nbh_mem_nhds P.self_mem)).and
        (hζc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hzb))
    have h3 : ∃ᶠ p in 𝓝 (x, y), ζ p ∈ halfBall g (D x) ε ∧ Lifts D (τ (ζ p)) p.2 := by
      refine (h.and_eventually h2).mono fun p ⟨h4, h5, h6⟩ => ?_
      obtain ⟨m', hm', h7, h8⟩ := h4.split (segPt_mem (D p.1) (D p.2) t)
      have h9 : m' ∈ nbh D x ε g τ := h7.mem_nbh hD P h5 (by rw [hm']; exact h6)
      have h10 := P.apply_mem h9
      have h11 := P.section_apply h9
      rw [hm'] at h10 h11
      exact ⟨h10, by change Lifts D (τ (segPt (D p.1) (D p.2) t)) p.2; rwa [h11]⟩
    have hz : ζ (x, y) ∈ halfBall g (D x) ε := by
      refine ⟨hzb, ?_⟩
      have h4 : (x, y) ∈ closure (ζ ⁻¹' {z | 0 ≤ (g • z).re}) := mem_closure_iff_frequently.2 (h3.mono fun p hp => hp.1.2)
      exact ((isClosed_half g).preimage hζc).closure_subset h4
    set m := τ (ζ (x, y)) with hm
    have hDm : D m = segPt (D x) (D y) t := P.apply_section _ hz
    refine Lifts.trans (by rw [hDm]; exact segPt_mem _ _ t) (P.lifts P.self_mem (P.section_mem hz)) (ih m y ?_ ?_)
    · rw [hDm, ht']; push_cast at hd; linarith
    · have h4 : Tendsto (fun p : E × E => (τ (ζ p), p.2)) (𝓝 (x, y) ⊓ 𝓟 {p | ζ p ∈ halfBall g (D x) ε}) (𝓝 (m, y)) := by
        refine Tendsto.prodMk_nhds ?_ ((continuous_snd.tendsto (x, y)).mono_left inf_le_left)
        exact (P.continuousOn _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(hζc.tendsto (x, y)).mono_left inf_le_left, eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)⟩)
      refine h4.frequently ?_
      rw [frequently_inf_principal]
      exact h3

/-- **Every segment lifts**: for all `x`, `y` in `E`, connected, there is a continuous section of `D` on the geodesic segment
`[D x, D y]` that joins `x` to `y`. -/
theorem lifts [PreconnectedSpace E] (hD : Continuous D) (H : UniformPieces D ε) (x y : E) : Lifts D x y := by
  obtain ⟨g, τ, P⟩ := H x
  have hε := P.pos
  have hn : ∀ x y, ∃ n : ℕ, dist (D x) (D y) ≤ n * (ε / 2) := fun x y => by
    obtain ⟨n, hn⟩ := exists_nat_ge (dist (D x) (D y) / (ε / 2))
    exact ⟨n, (div_le_iff₀ (by linarith)).1 hn⟩
  have hopen : IsOpen {y | Lifts D x y} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨n, hn⟩ := hn x y
    exact ((Continuous.prodMk_right x).tendsto y).eventually (eventually_lifts hD H n x y hy hn)
  have hclosed : IsClosed {y | Lifts D x y} := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨n, hn⟩ := hn x y
    exact lifts_of_frequently hD H n x y hn (((Continuous.prodMk_right x).tendsto y).frequently (mem_closure_iff_frequently.1 hy))
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, P.lifts P.self_mem P.self_mem⟩
  exact eq_univ_iff_forall.1 this y

/-- A set of `ℍ` is geodesically convex if it contains the geodesic segments that join its points. -/
def GeodConvex (s : Set ℍ) : Prop := ∀ a ∈ s, ∀ b ∈ s, seg a b ⊆ s

theorem geodConvex_iff {s : Set ℍ} : GeodConvex s ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ z, dist a z + dist z b = dist a b → z ∈ s := by
  simp only [GeodConvex, subset_def, mem_seg_iff]

/-- In the model of Klein, geodesically convex is convex. -/
theorem geodConvex_iff_convex {s : Set ℍ} : GeodConvex s ↔ Convex ℝ (klein '' s) := by
  rw [convex_iff_segment_subset]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨u, v, hu, hv, huv, rfl⟩
    obtain rfl : u = 1 - v := by linarith
    refine ⟨segPt a b ⟨v, hv, by linarith⟩, h a ha b hb (segPt_mem _ _ _), ?_⟩
    rw [klein_segPt]
  · intro h a ha b hb z hz
    obtain ⟨w, hw, hwz⟩ := h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hz
    rwa [← klein_injective hwz]

section Global

variable [PreconnectedSpace E] (hD : Continuous D) (H : UniformPieces D ε)
include hD H

theorem injective : Function.Injective D := fun x y h => by
  obtain ⟨s, -, h2, h3, -⟩ := lifts hD H x y
  rw [← h2, ← h3, h]

theorem geodConvex_range : GeodConvex (range D) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
  obtain ⟨s, -, -, -, h⟩ := lifts hD H x y
  exact ⟨s z, h z hz⟩

/-- **The piece of `x` is all the preimage of its ball.** -/
theorem Piece.mem_nbh_of_dist {x y : E} {g : PSL(2, ℝ)} {τ : ℍ → E} (P : Piece D x ε g τ) (h : dist (D x) (D y) < ε) :
    y ∈ nbh D x ε g τ := (HypSeg.lifts hD H x y).mem_nbh hD P P.self_mem (Metric.mem_ball'.2 h)

/-- **In the ball of centre `D x` and radius `ε` the image of `D` is a half-ball.** -/
theorem Piece.range_inter_ball {x : E} {g : PSL(2, ℝ)} {τ : ℍ → E} (P : Piece D x ε g τ) :
    range D ∩ Metric.ball (D x) ε = halfBall g (D x) ε := by
  ext z
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact P.apply_mem (P.mem_nbh_of_dist hD H (Metric.mem_ball'.1 hy))
  · exact fun hz => ⟨⟨τ z, P.apply_section z hz⟩, hz.1⟩

theorem isClosed_range : IsClosed (range D) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨_, ⟨x₀, rfl⟩⟩ := closure_nonempty_iff.1 ⟨z, hz⟩
  have hε : 0 < ε := by obtain ⟨g, τ, P⟩ := H x₀; exact P.pos
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hz ε hε
  obtain ⟨g, τ, P⟩ := H x
  have h1 : z ∈ closure (range D ∩ Metric.ball (D x) ε) := by
    rw [inter_comm]
    exact Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball.2 hx, hz⟩
  rw [P.range_inter_ball hD H] at h1
  have h2 : z ∈ halfBall g (D x) ε := ⟨Metric.mem_ball.2 hx, (isClosed_half g).closure_subset_iff.2 inter_subset_right h1⟩
  exact ⟨τ z, P.apply_section z h2⟩

theorem isClosedEmbedding : IsClosedEmbedding D := by
  refine ⟨⟨isInducing_iff_nhds.2 fun x => le_antisymm (hD.tendsto x).le_comap fun U hU => ?_, injective hD H⟩, isClosed_range hD H⟩
  obtain ⟨g, τ, P⟩ := H x
  have h1 : τ ⁻¹' U ∈ 𝓝[halfBall g (D x) ε] (D x) := P.continuousOn (D x) P.center_mem (by rwa [P.center])
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  refine ⟨V ∩ Metric.ball (D x) ε, inter_mem hV (Metric.ball_mem_nhds _ P.pos), fun y hy => ?_⟩
  have h2 := P.mem_nbh_of_dist hD H (Metric.mem_ball'.1 hy.2)
  have h3 : τ (D y) ∈ U := hVU ⟨hy.1, P.apply_mem h2⟩
  rwa [P.section_apply h2] at h3

/-- **One side**: if `D x` is on the boundary line of its piece, the image of `D` is on the good side of this line. -/
theorem Piece.re_nonneg {x : E} {g : PSL(2, ℝ)} {τ : ℍ → E} (P : Piece D x ε g τ) (h : (g • D x).re = 0) (y : E) :
    0 ≤ (g • D y).re := (HypSeg.lifts hD H x y).re_nonneg P h

end Global

end HypSeg

/-! ## 3. The uniform pieces of a developing map -/

namespace GeodesicBoundaryStructure
universe u
variable {S : Type u} [TopologicalSpace S] {A : GeodesicBoundaryStructure S} {s₀ : S} {dev : UniversalCover S s₀ → ℍ}

open HypSeg

/-- A continuous map from a connected set of the half-plane to `ℍ` that is near each point an element of `PSL(2, ℝ)` is one element. -/
theorem exists_psl_of_local {B : Set HypHalf} (hB : IsOpen B) (hc : IsPreconnected B) (hne : B.Nonempty) {f : HypHalf → ℍ}
    (h : ∀ z ∈ B, ∃ g : PSL(2, ℝ), ∀ᶠ w in 𝓝 z, f w = g • w.1) : ∃ g : PSL(2, ℝ), ∀ z ∈ B, f z = g • z.1 := by
  haveI := isPreconnected_iff_preconnectedSpace.1 hc
  haveI := hne.to_subtype
  let L : LocalMaps PSL(2, ℝ) ℍ B :=
    { φ := fun _ z => z.1.1
      src := fun _ => univ
      isOpen_src := fun _ => isOpen_univ
      mem_src := fun _ => mem_univ _
      rigid := fun x y _ g g' H => by
        obtain ⟨_, ⟨w, hw, rfl⟩, hne⟩ := HypHalf.exists_ne (hB.isOpenMap_subtype_val.image_mem_nhds H)
        exact psl_eq_of_two hw H.self_of_nhds hne
      compat := fun _ _ _ _ _ => ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩ }
  have h1 : L.IsDev fun z : B => z.1.1 := fun _ => ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  have h2 : L.IsDev fun z : B => f z.1 := fun z => by
    obtain ⟨g, hg⟩ := h z.1 z.2
    exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩
  obtain ⟨g, hg⟩ := h1.exists_smul h2
  exact ⟨g, fun z hz => hg ⟨z, hz⟩⟩

theorem isPreconnected_ball_half (c : HypHalf) (r : ℝ) : IsPreconnected (Metric.ball c r) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have h : ∀ t, 0 ≤ (segPt x.1 y.1 t).re := fun t => by
    rw [segPt_re]
    have h0 := x.2; have h1 := y.2; have h2 := t.2.1; have h3 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    positivity
  refine ⟨range fun t => (⟨segPt x.1 y.1 t, h t⟩ : HypHalf), ?_, ⟨0, Subtype.ext (segPt_zero _ _)⟩, ⟨1, Subtype.ext (segPt_one _ _)⟩,
    isPreconnected_range ((continuous_segPt_right _ _).subtype_mk _)⟩
  rintro _ ⟨t, rfl⟩
  exact seg_subset_ball (c := c.1) hx hy (segPt_mem _ _ t)

/-- Around the points over a neighbourhood of `s` there are pieces of one radius `r`, and of all smaller radii. -/
theorem IsDevelopingMap.exists_local_pieces (hdev : A.IsDevelopingMap s₀ dev) (s : S) : ∃ r > 0, ∃ V ∈ 𝓝 s,
    ∀ x : UniversalCover S s₀, x.pt ∈ V → ∀ ε, 0 < ε → ε ≤ r → ∃ g τ, Piece dev x ε g τ ∧
      InjOn UniversalCover.pt (nbh dev x ε g τ) ∧ ∀ y ∈ nbh dev x ε g τ, y.pt ∈ A.bdry ↔ (g • dev y).re = 0 := by
  haveI := A.locPathConnectedSpace
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected
  obtain ⟨U, hU, hsU, Sh, hSo, hSi, hSm, hSs, -, hSc⟩ := GX.IsEvenlyCovered.exists_sheets (hcov s)
  have he := A.chart_mem s
  have hse := A.mem_chart s
  set e := A.chart s
  have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e s) := inter_mem (e.open_target.mem_nhds (e.map_source hse))
    (e.symm.continuousAt (e.map_source hse) (by rw [e.left_inv hse]; exact hU.mem_nhds hsU))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨R / 2, half_pos hR, e.source ∩ e ⁻¹' Metric.ball (e s) (R / 2), inter_mem (e.open_source.mem_nhds hse)
    (e.continuousAt hse (Metric.ball_mem_nhds _ (half_pos hR))), fun x ⟨hxe, hx⟩ ε hε hεR => ?_⟩
  set c := e x.pt with hc
  have hB : Metric.ball c ε ⊆ Metric.ball (e s) R := fun z hz => by
    rw [Metric.mem_ball] at hz ⊢
    have h2 : dist c (e s) < R / 2 := hx
    linarith [dist_triangle z c (e s)]
  have hcB : c ∈ Metric.ball c ε := Metric.mem_ball_self hε
  have hxU : x.pt ∈ U := by
    have := (hball (hB hcB)).2
    rwa [mem_preimage, hc, e.left_inv hxe] at this
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hSc hxU)
  -- the inverse of the projection on the sheet of `x`, after the chart
  haveI : Nonempty (UniversalCover S s₀) := ⟨x⟩
  let P := OpenPartialHomeomorph.ofContinuousOpen ((hSi i).toPartialEquiv _ _) UniversalCover.continuous_proj.continuousOn
    UniversalCover.isOpenMap_proj (hSo i)
  have hPs : P.source = Sh i := rfl
  have hPt : P.target = UniversalCover.proj S s₀ '' Sh i := rfl
  have hPa : ∀ y, P y = y.pt := fun y => rfl
  have hUt : U ⊆ P.target := by rw [hPt]; exact hSs i
  let F := P.trans e
  have hFa : ∀ y, F y = e y.pt := fun y => rfl
  have hFt : Metric.ball c ε ⊆ F.target := fun z hz => by
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨(hball (hB hz)).1, hUt (hball (hB hz)).2⟩
  have hxF : x ∈ F.source := by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨hi, hxe⟩
  have hFsrc : ∀ z ∈ Metric.ball c ε, F.symm z ∈ Sh i ∧ (F.symm z).pt ∈ e.source := fun z hz => by
    have := F.map_target (hFt hz)
    rw [OpenPartialHomeomorph.trans_source] at this
    exact this
  have hFr : ∀ z ∈ Metric.ball c ε, e (F.symm z).pt = z := fun z hz => F.right_inv (hFt hz)
  obtain ⟨g, hg⟩ := exists_psl_of_local (f := fun z => dev (F.symm z)) Metric.isOpen_ball (isPreconnected_ball_half c ε) ⟨c, hcB⟩
    fun z hz => by
      obtain ⟨g, hg⟩ := hdev e he (F.symm z) (hFsrc z hz).2
      refine ⟨g, ?_⟩
      filter_upwards [(F.symm.continuousAt (hFt hz)).eventually hg, Metric.isOpen_ball.mem_nhds hz] with w h1 h2
      rw [h1, hFr w h2]
  have hFx : F.symm c = x := F.left_inv hxF
  have hdx : dev x = g • c.1 := by rw [← hg c hcB, hFx]
  -- the half-ball is the image of the ball of the model
  have hW : ∀ z ∈ halfBall g⁻¹ (dev x) ε, ∃ h : 0 ≤ (g⁻¹ • z).re, (⟨g⁻¹ • z, h⟩ : HypHalf) ∈ Metric.ball c ε := fun z hz => by
    refine ⟨hz.2, ?_⟩
    have h2 := hz.1
    rw [Metric.mem_ball, hdx, ← dist_psl_smul g⁻¹, inv_smul_smul] at h2
    exact h2
  set τ : ℍ → UniversalCover S s₀ := fun z => if h : 0 ≤ (g⁻¹ • z).re then F.symm ⟨g⁻¹ • z, h⟩ else x with hτ
  have hτ' : ∀ z (h : 0 ≤ (g⁻¹ • z).re), τ z = F.symm ⟨g⁻¹ • z, h⟩ := fun z h => dif_pos h
  have himg : τ '' halfBall g⁻¹ (dev x) ε = F.symm '' Metric.ball c ε := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, h'⟩ := hW z hz
      exact ⟨_, h', (hτ' z h).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have h2 : 0 ≤ (g⁻¹ • g • w.1).re := by rw [inv_smul_smul]; exact w.2
      refine ⟨g • w.1, ⟨?_, h2⟩, ?_⟩
      · rw [Metric.mem_ball, hdx, dist_psl_smul]; exact hw
      · rw [hτ' _ h2]; congr 1; exact Subtype.ext (inv_smul_smul g w.1)
  refine ⟨g⁻¹, τ, ⟨hε, ?_, fun z hz => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have : (halfBall g⁻¹ (dev x) ε).restrict τ = fun z => F.symm ⟨g⁻¹ • z.1, z.2.2⟩ := funext fun z => hτ' z.1 z.2.2
    rw [this]
    refine F.symm.continuousOn.comp_continuous (Continuous.subtype_mk ((continuous_const_smul g⁻¹).comp continuous_subtype_val) _)
      fun z => hFt (hW z.1 z.2).2
  · obtain ⟨h, h'⟩ := hW z hz
    rw [hτ' z h]
    exact (hg _ h').trans (smul_inv_smul g z)
  · have h2 : 0 ≤ (g⁻¹ • dev x).re := by rw [hdx, inv_smul_smul]; exact c.2
    rw [hτ' _ h2]
    refine Eq.trans ?_ hFx
    congr 1; exact Subtype.ext (by simp only [hdx, inv_smul_smul])
  · rw [hdx, inv_smul_smul]; exact c.2
  · rw [himg]
    exact F.symm.isOpen_image_of_subset_source Metric.isOpen_ball hFt
  · rw [nbh, himg]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have h2 : (F.symm z).pt = (F.symm w).pt := h
    rw [← hFr z hz, ← hFr w hw, h2]
  · rw [nbh, himg]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_bdry_iff he (hFsrc z hz).2, hFr z hz, show dev (F.symm z) = g • z.1 from hg z hz, inv_smul_smul]

/-- **One `ε` for all the points** (`S` compact): every `x` in the universal cover has a neighbourhood that the developing map
sends homeomorphically onto the half-ball `B(dev x, ε) ∩ {0 ≤ Re (g z)}`; this neighbourhood is embedded in `S`, and its points
over the boundary of `S` are those of the line `Re (g z) = 0`. -/
theorem IsDevelopingMap.exists_pieces [CompactSpace S] (hdev : A.IsDevelopingMap s₀ dev) : ∃ ε > 0, ∀ x, ∃ g τ,
    Piece dev x ε g τ ∧ InjOn UniversalCover.pt (nbh dev x ε g τ) ∧
      ∀ y ∈ nbh dev x ε g τ, y.pt ∈ A.bdry ↔ (g • dev y).re = 0 := by
  choose r hr V hV H using hdev.exists_local_pieces
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V hV
  have hne : t.Nonempty := by
    have : s₀ ∈ ⋃ s ∈ t, V s := by rw [ht]; trivial
    obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 this
    exact ⟨s, hs⟩
  obtain ⟨m, -, hm⟩ := t.exists_min_image r hne
  refine ⟨r m, hr m, fun x => ?_⟩
  have : x.pt ∈ ⋃ s ∈ t, V s := by rw [ht]; trivial
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 this
  exact H s x hxs _ (hr m) (hm s hs)

variable (A s₀) in
include A in
theorem t2Space_cover [T2Space S] : T2Space (UniversalCover S s₀) := by
  haveI := A.locPathConnectedSpace
  have hs := (UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected).isSeparatedMap
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : x.pt = y.pt
  · exact hs x y h hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation h
    exact ⟨_, _, hU.preimage UniversalCover.continuous_proj, hV.preimage UniversalCover.continuous_proj, hx, hy, hd.preimage _⟩

/-! ## 4. The image of a developing map -/

section Compact

variable [CompactSpace S] [T2Space S]

/-- **The segments lift**: for `x`, `y` in the universal cover, a continuous section of the developing map on the geodesic
segment `[dev x, dev y]` joins `x` to `y`. -/
theorem IsDevelopingMap.lifts (hdev : A.IsDevelopingMap s₀ dev) (x y : UniversalCover S s₀) : Lifts dev x y := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, -, H⟩ := hdev.exists_pieces
  exact HypSeg.lifts hdev.continuous (fun x => (H x).imp fun g h => h.imp fun τ h => h.1) x y

/-- **The developing map is injective.** -/
theorem IsDevelopingMap.injective (hdev : A.IsDevelopingMap s₀ dev) : Function.Injective dev := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, -, H⟩ := hdev.exists_pieces
  exact HypSeg.injective hdev.continuous (fun x => (H x).imp fun g h => h.imp fun τ h => h.1)

/-- **The developing map is a closed embedding**: a homeomorphism of the universal cover onto a closed set of `ℍ`. -/
theorem IsDevelopingMap.isClosedEmbedding (hdev : A.IsDevelopingMap s₀ dev) : IsClosedEmbedding dev := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, -, H⟩ := hdev.exists_pieces
  exact HypSeg.isClosedEmbedding hdev.continuous (fun x => (H x).imp fun g h => h.imp fun τ h => h.1)

/-- **The image of the developing map is geodesically convex.** -/
theorem IsDevelopingMap.geodConvex (hdev : A.IsDevelopingMap s₀ dev) : GeodConvex (range dev) := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, -, H⟩ := hdev.exists_pieces
  exact HypSeg.geodConvex_range hdev.continuous (fun x => (H x).imp fun g h => h.imp fun τ h => h.1)

/-- **In the balls of one radius `ε` centred on its points, the image of the developing map is a half-ball**, bounded by a line
through the centre if and only if the centre is over the boundary; the preimage of the ball is embedded in `S`. -/
theorem IsDevelopingMap.exists_halfBall (hdev : A.IsDevelopingMap s₀ dev) : ∃ ε > 0, ∀ x, ∃ g : PSL(2, ℝ),
    range dev ∩ Metric.ball (dev x) ε = halfBall g (dev x) ε ∧ 0 ≤ (g • dev x).re ∧
    ((g • dev x).re = 0 → ∀ y, 0 ≤ (g • dev y).re) ∧ (∀ y, dist (dev x) (dev y) < ε → (y.pt ∈ A.bdry ↔ (g • dev y).re = 0)) ∧
    ∀ y y', dist (dev x) (dev y) < ε → dist (dev x) (dev y') < ε → y.pt = y'.pt → y = y' := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, hε, H⟩ := hdev.exists_pieces
  have H' : UniformPieces dev ε := fun x => (H x).imp fun g h => h.imp fun τ h => h.1
  refine ⟨ε, hε, fun x => ?_⟩
  obtain ⟨g, τ, P, h1, h2⟩ := H x
  exact ⟨g, P.range_inter_ball hdev.continuous H', P.mem_half, P.re_nonneg hdev.continuous H',
    fun y hy => h2 y (P.mem_nbh_of_dist hdev.continuous H' hy),
    fun y y' hy hy' h => h1 (P.mem_nbh_of_dist hdev.continuous H' hy) (P.mem_nbh_of_dist hdev.continuous H' hy') h⟩

/-- **One side**: through the image of a point over the boundary goes a line `Re (g z) = 0` with all the image on one side. -/
theorem IsDevelopingMap.exists_side (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} (hx : x.pt ∈ A.bdry) :
    ∃ g : PSL(2, ℝ), (g • dev x).re = 0 ∧ ∀ y, 0 ≤ (g • dev y).re := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, hε, H⟩ := hdev.exists_pieces
  obtain ⟨g, τ, P, -, h2⟩ := H x
  have h0 := (h2 x P.self_mem).1 hx
  exact ⟨g, h0, P.re_nonneg hdev.continuous (fun x => (H x).imp fun g h => h.imp fun τ h => h.1) h0⟩

/-- A half-plane that contains a neighbourhood of a point has it off its boundary line. -/
theorem _root_.GX.HypSeg.re_ne_zero_of_eventually {g : PSL(2, ℝ)} {p : ℍ} (h : ∀ᶠ z in 𝓝 p, 0 ≤ (g • z).re) : (g • p).re ≠ 0 := by
  intro h0
  have h1 : ∀ᶠ z in 𝓝 (g • p), 0 ≤ z.re := by
    have h2 : Tendsto (fun z : ℍ => g⁻¹ • z) (𝓝 (g • p)) (𝓝 p) := by
      have := (continuous_const_smul g⁻¹ : Continuous fun z : ℍ => g⁻¹ • z).tendsto (g • p)
      rwa [inv_smul_smul] at this
    filter_upwards [h2.eventually h] with z hz
    rwa [smul_inv_smul] at hz
  refine HypHalf.re_ne_zero_of_eventually (p := ((g • p : ℍ) : ℂ)) h0 ?_
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
  exact h1

/-- **The points over the boundary** are those through which goes a line with all the image on one side. -/
theorem IsDevelopingMap.mem_bdry_iff_side (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} :
    x.pt ∈ A.bdry ↔ ∃ g : PSL(2, ℝ), (g • dev x).re = 0 ∧ ∀ y, 0 ≤ (g • dev y).re := by
  refine ⟨hdev.exists_side, fun ⟨g, h0, h1⟩ => ?_⟩
  obtain ⟨ε, hε, H⟩ := hdev.exists_halfBall
  obtain ⟨g', h2, h3, -, h4, -⟩ := H x
  rw [h4 x (by simpa using hε)]
  by_contra h5
  have h6 : 0 < (g' • dev x).re := lt_of_le_of_ne h3 (Ne.symm h5)
  refine re_ne_zero_of_eventually (g := g) (p := dev x) ?_ h0
  filter_upwards [Metric.ball_mem_nhds _ hε, (continuous_smul_re g').continuousAt.eventually (lt_mem_nhds h6)] with z hz hz'
  obtain ⟨⟨y, rfl⟩, -⟩ : z ∈ range dev ∩ Metric.ball (dev x) ε := h2 ▸ ⟨hz, le_of_lt hz'⟩
  exact h1 y

/-- A point of a geodesic between two others is inside their segment. -/
theorem _root_.GX.HypSeg.exists_mid (k : PSL(2, ℝ)) {a u b : ℝ} (hau : a < u) (hub : u < b) :
    ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ k • imAxisPt u = segPt (k • imAxisPt a) (k • imAxisPt b) t := by
  have hu : imAxisPt u ∈ seg (imAxisPt a) (imAxisPt b) := (mem_seg_axis (by linarith)).2 ⟨rfl, by simp; linarith, by simp; linarith⟩
  obtain ⟨t, ht⟩ := exists_segPt (smul_mem_seg (g := k).2 hu)
  refine ⟨t, lt_of_le_of_ne t.2.1 fun h => ?_, lt_of_le_of_ne t.2.2 fun h => ?_, ht⟩
  · have : t = 0 := Subtype.ext h.symm
    rw [this, segPt_zero] at ht
    have := imAxisPt_injective (smul_left_cancel _ ht); linarith
  · have : t = 1 := Subtype.ext h
    rw [this, segPt_one] at ht
    have := imAxisPt_injective (smul_left_cancel _ ht); linarith

/-- Two lines through one point `k⁻¹ (i eᵘ)` are the same if one has a point on each side of `u` in the closed half-plane of the other. -/
theorem _root_.GX.HypSeg.line_eq {g k : PSL(2, ℝ)} {a u b : ℝ} (hau : a < u) (hub : u < b) (h0 : (g • k⁻¹ • imAxisPt u).re = 0)
    (hp : 0 ≤ (g • k⁻¹ • imAxisPt a).re) (hq : 0 ≤ (g • k⁻¹ • imAxisPt b).re) {z : ℍ} : (g • z).re = 0 ↔ (k • z).re = 0 := by
  obtain ⟨t, ht0, ht1, ht⟩ := exists_mid k⁻¹ hau hub
  set p := imAxisPt a
  set q := imAxisPt b
  obtain ⟨α, hα, β, hβ, h1⟩ := re_segPt g (k⁻¹ • p) (k⁻¹ • q) t
  rw [← ht, h0] at h1
  have a1 : 0 < (1 - (t : ℝ)) * α := mul_pos (by linarith) hα
  have a2 : 0 < (t : ℝ) * β := mul_pos ht0 hβ
  have b1 := mul_nonneg a1.le hp
  have b2 := mul_nonneg a2.le hq
  have c1 : (g • k⁻¹ • p).re = 0 := (mul_eq_zero.1 (show (1 - (t : ℝ)) * α * (g • k⁻¹ • p).re = 0 by linarith)).resolve_left a1.ne'
  have c2 : (g • k⁻¹ • q).re = 0 := (mul_eq_zero.1 (show (t : ℝ) * β * (g • k⁻¹ • q).re = 0 by linarith)).resolve_left a2.ne'
  have hk : ∀ s, ((g * k⁻¹) • imAxisPt s).re = 0 := by
    obtain ⟨K, hK⟩ := psl_axis (g * k⁻¹) (a := a) (b := b) (by linarith) (by rw [mul_smul]; exact c1) (by rw [mul_smul]; exact c2)
    intro s
    rcases hK with hK | hK
    · rw [hK.1]; rfl
    · rw [hK]; rfl
  have hk' : ∀ s, ((g * k⁻¹)⁻¹ • imAxisPt s).re = 0 := by
    obtain ⟨K, hK⟩ := psl_axis (g * k⁻¹) (a := a) (b := b) (by linarith) (by rw [mul_smul]; exact c1) (by rw [mul_smul]; exact c2)
    intro s
    rcases hK with hK | hK
    · rw [show imAxisPt s = (g * k⁻¹) • imAxisPt (s - K) by rw [hK.1, sub_add_cancel], inv_smul_smul]; rfl
    · rw [show imAxisPt s = (g * k⁻¹) • imAxisPt (-(s - K)) by rw [hK]; congr 1; ring, inv_smul_smul]; rfl
  constructor
  · intro hz
    have := hk' (Real.log (g • z).im)
    rwa [imAxisPt_log hz, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul] at this
  · intro hz
    have := hk (Real.log (k • z).im)
    rwa [imAxisPt_log hz, mul_smul, inv_smul_smul] at this

/-- **The boundary lines are in the image**: if the image is on one side of a line through the image of `x`, all the points of
this line are images of points over the boundary. -/
theorem IsDevelopingMap.exists_of_line (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} {g : PSL(2, ℝ)}
    (h0 : (g • dev x).re = 0) (h1 : ∀ y, 0 ≤ (g • dev y).re) {z : ℍ} (hz : (g • z).re = 0) : ∃ y, y.pt ∈ A.bdry ∧ dev y = z := by
  obtain ⟨ε, hε, H⟩ := hdev.exists_halfBall
  suffices h : {s | g⁻¹ • imAxisPt s ∈ range dev} = univ by
    have : Real.log (g • z).im ∈ {s | g⁻¹ • imAxisPt s ∈ range dev} := h ▸ mem_univ _
    rw [mem_setOf_eq, imAxisPt_log hz, inv_smul_smul] at this
    obtain ⟨y, rfl⟩ := this
    exact ⟨y, hdev.mem_bdry_iff_side.2 ⟨g, hz, h1⟩, rfl⟩
  have hc : Continuous fun s => g⁻¹ • imAxisPt s := (continuous_const_smul g⁻¹).comp continuous_imAxisPt
  refine IsClopen.eq_univ ⟨hdev.isClosedEmbedding.isClosed_range.preimage hc, ?_⟩
    ⟨Real.log (g • dev x).im, by rw [mem_setOf_eq, imAxisPt_log h0, inv_smul_smul]; exact mem_range_self x⟩
  rw [Metric.isOpen_iff]
  rintro s ⟨y, hy⟩
  have hgy : (g • dev y).re = 0 := by rw [hy, smul_inv_smul]; rfl
  obtain ⟨k, h2, h3, -, h4, -⟩ := H y
  have hky : (k • dev y).re = 0 := (h4 y (by simpa using hε)).1 (hdev.mem_bdry_iff_side.2 ⟨g, hgy, h1⟩)
  have h5 : ∀ z : ℍ, (g • z).re = 0 ↔ (k • z).re = 0 := fun z => by
    have h6 : ∀ s', |s' - Real.log (k • dev y).im| < ε → 0 ≤ (g • k⁻¹ • imAxisPt s').re := fun s' hs' => by
      have : k⁻¹ • imAxisPt s' ∈ range dev ∩ Metric.ball (dev y) ε := by
        rw [h2]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, ← dist_psl_smul k, smul_inv_smul, ← imAxisPt_log hky, dist_imAxisPt]; exact hs'
        · rw [mem_setOf_eq, smul_inv_smul]; exact le_rfl
      obtain ⟨⟨w, hw⟩, -⟩ := this
      rw [← hw]; exact h1 w
    exact line_eq (u := Real.log (k • dev y).im) (a := Real.log (k • dev y).im - ε / 2) (b := Real.log (k • dev y).im + ε / 2)
      (by linarith) (by linarith) (by rw [imAxisPt_log hky, inv_smul_smul]; exact hgy)
      (h6 _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)) (h6 _ (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith))
  refine ⟨ε, hε, fun s' hs' => ?_⟩
  have : g⁻¹ • imAxisPt s' ∈ range dev ∩ Metric.ball (dev y) ε := by
    rw [h2]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hy, dist_psl_smul, dist_imAxisPt]; exact hs'
    · exact ((h5 _).1 (by rw [smul_inv_smul]; rfl)).ge
  exact this.1

/-- **Two boundary lines with a common point are equal**: through the image of a point goes at most one line with all the image on
one side. -/
theorem IsDevelopingMap.line_unique (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} {g g' : PSL(2, ℝ)}
    (h0 : (g • dev x).re = 0) (h1 : ∀ y, 0 ≤ (g • dev y).re) (h0' : (g' • dev x).re = 0) (h1' : ∀ y, 0 ≤ (g' • dev y).re) {z : ℍ} :
    (g • z).re = 0 ↔ (g' • z).re = 0 := by
  have hr : ∀ s, 0 ≤ (g • g'⁻¹ • imAxisPt s).re := fun s => by
    obtain ⟨y, -, hy⟩ := hdev.exists_of_line h0' h1' (z := g'⁻¹ • imAxisPt s) (by rw [smul_inv_smul]; rfl)
    rw [← hy]; exact h1 y
  exact line_eq (a := Real.log (g' • dev x).im - 1) (u := Real.log (g' • dev x).im) (b := Real.log (g' • dev x).im + 1)
    (by linarith) (by linarith) (by rw [imAxisPt_log h0', inv_smul_smul]; exact h0) (hr _) (hr _)

/-- **Theorem 3.5.2 of Martelli, in dimension 2, with an orientation**: the image of the developing map is the intersection of
the half-planes bounded by its boundary lines. If `S` has no boundary, it is `ℍ`. -/
theorem IsDevelopingMap.range_eq (hdev : A.IsDevelopingMap s₀ dev) : range dev = {z | ∀ (x : UniversalCover S s₀) (g : PSL(2, ℝ)),
    x.pt ∈ A.bdry → (g • dev x).re = 0 → (∀ y, 0 ≤ (g • dev y).re) → 0 ≤ (g • z).re} := by
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, rfl⟩ x g - - h
    exact h y
  obtain ⟨ε, hε, H⟩ := hdev.exists_halfBall
  by_contra hzr
  -- the last point of the segment from `dev x₀` to `z` in the image
  set x₀ := UniversalCover.base s₀
  set T : Set I := {t | segPt (dev x₀) z t ∈ range dev} with hT
  have hTc : IsClosed T := hdev.isClosedEmbedding.isClosed_range.preimage (continuous_segPt_right _ _)
  obtain ⟨t, ht, hmax⟩ := hTc.isCompact.exists_isMaxOn ⟨0, by rw [hT, mem_setOf_eq, segPt_zero]; exact mem_range_self x₀⟩
    continuous_id.continuousOn
  obtain ⟨y, hy⟩ := ht
  obtain ⟨g, h2, h3, h7, h4, -⟩ := H y
  have hsub : ∀ w ∈ seg (dev y) z, w ∈ range dev → w = dev y := fun w hw hwr => by
    rw [hy] at hw ⊢
    have hw' := seg_subset (segPt_mem _ _ t) (right_mem _ _) hw
    obtain ⟨u, rfl⟩ := exists_segPt hw'
    have hut : u ≤ t := hmax hwr
    have h5 : segPt (dev x₀) z u ∈ seg (dev x₀) (segPt (dev x₀) z t) := by
      rcases (t.2.1).eq_or_lt with h | h
      · have : u = t := le_antisymm hut (by rw [show t = 0 from Subtype.ext h.symm]; exact u.2.1)
        rw [this]; exact right_mem _ _
      · refine ⟨1 - u / t, u / t, sub_nonneg.2 ((div_le_one h).2 hut), div_nonneg u.2.1 h.le, by ring, ?_⟩
        rw [klein_segPt, klein_segPt]
        ext <;> simp <;> field_simp <;> ring
    exact seg_inter (segPt_mem _ _ t) h5 hw
  -- near `dev y` the segment is in the image
  have h8 : ∀ᶠ u in 𝓝 (0 : I), segPt (dev y) z u ∈ halfBall g (dev y) ε := by
    have hc := (continuous_segPt_right (dev y) z).tendsto 0
    rw [segPt_zero] at hc
    refine (hc.eventually (Metric.ball_mem_nhds _ hε)).and ?_
    rcases h3.eq_or_lt with h0 | h0
    · have hyb : y.pt ∈ A.bdry := (h4 y (by simpa using hε)).2 h0.symm
      exact Eventually.of_forall fun u => re_nonneg_of_mem_seg (segPt_mem _ _ u) h3 (hz y g hyb h0.symm (h7 h0.symm))
    · exact (hc.eventually ((continuous_smul_re g).continuousAt.eventually (lt_mem_nhds h0))).mono fun _ h => le_of_lt h
  obtain ⟨u, hu, h9⟩ := exists_pos_of_eventually h8
  rw [← h2] at h9
  exact hzr (eq_of_segPt_eq_left hu (hsub _ (segPt_mem _ _ u) h9.1) ▸ mem_range_self y)

/-- **The line over a boundary component**: along a curve `w` over the boundary, injective near each point, the developing map
is `t ↦ g • i e^{f t}`, `f` continuous and injective, with the whole image on the side `Re (g⁻¹ z) ≥ 0` of the line. For the lift
`w` of a boundary loop (`GX.GeodesicBoundaryStructure.exists_lift`), `w (t + 1) = γ⁻¹ w t`. -/
theorem IsDevelopingMap.exists_boundary_side (hdev : A.IsDevelopingMap s₀ dev) {w : ℝ → UniversalCover S s₀} (hw : Continuous w)
    (hb : ∀ t, (w t).pt ∈ A.bdry) (hi : LocInj fun t => (w t).pt) : ∃ (g : PSL(2, ℝ)) (f : ℝ → ℝ), Continuous f ∧
      Function.Injective f ∧ (∀ t, dev (w t) = g • imAxisPt (f t)) ∧ ∀ y, 0 ≤ (g⁻¹ • dev y).re := by
  obtain ⟨g₀, f₀, hf, hfi, H⟩ := hdev.exists_boundary hw hb hi
  obtain ⟨k, h0, h1⟩ := hdev.exists_side (hb 0)
  have hk : ∀ t, 0 ≤ (k • g₀⁻¹⁻¹ • imAxisPt (f₀ t)).re := fun t => by rw [inv_inv, ← H]; exact h1 _
  have hk0 : (k • g₀⁻¹⁻¹ • imAxisPt (f₀ 0)).re = 0 := by rw [inv_inv, ← H]; exact h0
  have hline : ∀ z : ℍ, (k • z).re = 0 ↔ (g₀⁻¹ • z).re = 0 := fun z => by
    rcases hf.strictMono_of_inj hfi with hm | hm
    · exact line_eq (hm (show (-1 : ℝ) < 0 by norm_num)) (hm (show (0 : ℝ) < 1 by norm_num)) hk0 (hk _) (hk _)
    · exact line_eq (hm (show (0 : ℝ) < 1 by norm_num)) (hm (show (-1 : ℝ) < 0 by norm_num)) hk0 (hk _) (hk _)
  have h2 : ∀ t, (k • dev (w t)).re = 0 := fun t => (hline _).2 (by rw [H, inv_smul_smul]; rfl)
  have h3 : ∀ t, dev (w t) = k⁻¹ • imAxisPt (Real.log (k • dev (w t)).im) := fun t => by rw [imAxisPt_log (h2 t), inv_smul_smul]
  refine ⟨k⁻¹, fun t => Real.log (k • dev (w t)).im, ?_, fun t t' h => hfi (imAxisPt_injective (smul_left_cancel g₀ ?_)), h3,
    fun y => by rw [inv_inv]; exact h1 y⟩
  · exact (UpperHalfPlane.continuous_im.comp ((continuous_const_smul k).comp (hdev.continuous.comp hw))).log
      fun t => (k • dev (w t)).im_pos.ne'
  · rw [← H, ← H, h3 t, h3 t']
    exact congrArg (fun s => k⁻¹ • imAxisPt s) h

/-! ## 5. The action of `π₁(S)` on the image -/

omit [CompactSpace S] [T2Space S] in
include A in
/-- The deck transformations act freely. -/
theorem eq_one_of_deck_fix (x : UniversalCover S s₀) {γ : FundamentalGroup S s₀} (h : (UniversalCover.deckHom γ).1 x = x) : γ = 1 := by
  haveI := A.locPathConnectedSpace
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected
  refine UniversalCover.deckHom_injective (Subtype.ext (Homeomorph.ext fun y => ?_))
  rw [map_one]
  exact congrFun (hcov.eq_of_comp_eq (UniversalCover.deckHom γ).1.continuous continuous_id (UniversalCover.deckHom γ).2 x h) y

omit [CompactSpace S] [T2Space S] in
/-- The deck transformations are transitive on the points over one point. -/
theorem exists_deck {x y : UniversalCover S s₀} (h : x.pt = y.pt) : ∃ γ : FundamentalGroup S s₀, (UniversalCover.deckHom γ).1 x = y := by
  obtain ⟨p, c⟩ := x
  obtain ⟨q, d⟩ := y
  change p = q at h
  subst h
  refine ⟨(FundamentalGroup.fromPath (d.trans c.symm))⁻¹, ?_⟩
  rw [UniversalCover.deckHom_apply, inv_inv]
  change (⟨p, (d.trans c.symm).trans c⟩ : UniversalCover S s₀) = ⟨p, d⟩
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

variable {h : FundamentalGroup S s₀ →* PSL(2, ℝ)}

/-- **One lower bound for all the displacements**: `d(z, h(γ) z) ≥ ε` for `z` in the image and `γ ≠ 1`. -/
theorem IsDevelopingMap.exists_le_dist (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x) :
    ∃ ε > 0, ∀ γ, γ ≠ 1 → ∀ x, ε ≤ dist (dev x) (h γ • dev x) := by
  obtain ⟨ε, hε, H⟩ := hdev.exists_halfBall
  refine ⟨ε, hε, fun γ hγ x => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨g, -, -, -, -, h5⟩ := H x
  refine hγ (A.eq_one_of_deck_fix x (h5 _ _ (by rw [hh]; exact hlt) (by simpa using hε) ?_))
  exact congrFun (UniversalCover.deckHom γ).2 x

/-- **`π₁(S)` is cocompact on the image**: a compact part of the image meets every orbit. -/
theorem IsDevelopingMap.exists_isCompact [ConnectedSpace S] (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x) :
    ∃ Q : Set ℍ, IsCompact Q ∧ Q ⊆ range dev ∧ ∀ z ∈ range dev, ∃ γ, h γ • z ∈ Q := by
  haveI := A.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose x hx using UniversalCover.proj_surjective (Y := S) (y₀ := s₀)
  have hV : ∀ s, UniversalCover.proj S s₀ '' (dev ⁻¹' Metric.ball (dev (x s)) 1) ∈ 𝓝 s := fun s => by
    have := UniversalCover.isOpenMap_proj.image_mem_nhds
      ((Metric.isOpen_ball.preimage hdev.continuous).mem_nhds (Metric.mem_ball_self one_pos : dev (x s) ∈ Metric.ball (dev (x s)) 1))
    rwa [hx] at this
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hV
  refine ⟨⋃ s ∈ t, Metric.closedBall (dev (x s)) 1 ∩ range dev, t.isCompact_biUnion fun s _ =>
    (isCompact_closedBall _ _).inter_right hdev.isClosedEmbedding.isClosed_range, iUnion₂_subset fun _ _ => inter_subset_right, ?_⟩
  rintro _ ⟨y, rfl⟩
  have : y.pt ∈ ⋃ s ∈ t, UniversalCover.proj S s₀ '' (dev ⁻¹' Metric.ball (dev (x s)) 1) := by rw [ht]; trivial
  obtain ⟨s, hs, y', hy', hyy⟩ := mem_iUnion₂.1 this
  obtain ⟨γ, hγ⟩ := exists_deck (x := y) (y := y') hyy.symm
  exact ⟨γ, mem_iUnion₂.2 ⟨s, hs, by rw [← hh, hγ]; exact ⟨Metric.ball_subset_closedBall hy', mem_range_self _⟩⟩⟩

end Compact

end GeodesicBoundaryStructure

namespace PantsSurface

/-- **An instance**: the pair of pants `GX.PantsSurface.pants`, compact, Hausdorff, connected, with boundary, has a developing map;
it is a closed embedding with a geodesically convex image, which is not `ℍ`. -/
theorem exists_dev_pants (s₀ : pants) : ∃ dev, pantsStructure.IsDevelopingMap s₀ dev ∧ IsClosedEmbedding dev ∧
    HypSeg.GeodConvex (range dev) ∧ range dev ≠ univ := by
  haveI := pantsStructure.locPathConnectedSpace
  haveI : PathConnectedSpace pants := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨-, dev, hdev, -⟩ := pantsStructure.exists_isHolonomy s₀
  refine ⟨dev, hdev, hdev.isClosedEmbedding, hdev.geodConvex, fun h => ?_⟩
  obtain ⟨x, hx⟩ := UniversalCover.proj_surjective (y₀ := s₀) bdryPt
  obtain ⟨g, h0, h1⟩ := hdev.exists_side (x := x) (by rw [show x.pt = bdryPt from hx]; exact bdryPt_mem)
  refine HypSeg.re_ne_zero_of_eventually (g := g) (p := dev x) (Eventually.of_forall fun z => ?_) h0
  obtain ⟨y, rfl⟩ : z ∈ range dev := h ▸ mem_univ z
  exact h1 y

end PantsSurface
end GX
