import GX.BBS.VertexGermSuspension
import GX.BBS.ConeValue
import GX.BBS.GerochRegular
import GX.Singular.Compare

/-!
# The spacetime near a collision determines its sphere of directions, whatever the holonomy is

Target `T-gx-collision-determines-sphere` (`roadmap/roadmap.toml`; research target, no ledger label). Source:
`lectures/particles/06-sphere.tex`, `prop:sphere-known`. 0 `sorry`, standard axioms only.

> Let Σ and Σ' be surfaces of directions homeomorphic to the sphere. Suppose that no vector of ℝ^{1,2} other than 0
> is fixed by the whole holonomy of Reg(Σ). If a neighbourhood of the vertex of e(Σ) is isomorphic to a neighbourhood
> of the vertex of e(Σ'), by an isomorphism which sends vertex to vertex, then Σ and Σ' are isomorphic.

The statement is true, and the hypothesis on the holonomy is not needed: it is removed here, for every `κ`.

## Main declarations (namespace `GX.SphereOfCollision`)

* `vertex_germ_eq_scaledSusp`, **the theorem**: near the vertex the isomorphism is `[σ, r] ↦ [f σ, ρ(σ) r]`, where
  `f : Σ → Σ'` is a homeomorphism, `ρ > 0` is continuous, and `(f, ρ)` is an isomorphism of the lifted surfaces up to
  the factor `ρ` (`GX.LiftedSingularHSStructure.IsScaledLiftedIso`). For `Σ = 𝔢(L)` it is
  `GX.GammaLinkCircle.DevData.vertex_germ_eq_scaledSusp`; there `GX.not_vertexGerm_eq_suspMap` shows that the factor `ρ` is needed.
* `exists_iso_of_vertex_germ`: so `f` is an isomorphism of the singular HS-surfaces.
* `exists_iso_of_charts`: two identifications of the neighbourhoods of a point `x` of a spacetime with neighbourhoods of
  vertices, `x` to the vertex, give isomorphic surfaces. `exists_germ_iff`: the converse too, on the lifted surfaces.
* `Germ.base_eq`, `h p₀ = p₀` in every reading: for compact surfaces it answers the target `T-bbs-vertex-germ-rigidity-general`.
* `instance_link`: for every link `L`, where the whole holonomy of `Σ = 𝔢(L)` fixes a vector, an isomorphism which is not
  the identity and meets all the hypotheses.

## The proof

Near a regular point, `Ψ` is read in the charts of the two cones as one `h ∈ G_κ` (`Reads`), and `h p₀ = (x₀, w)`. The
text excludes `w ≠ 0` by the hypothesis on the holonomy. Here (`Germ.base_eq`):

* `w` does not depend on the chart of `Σ`, and is constant on a connected chart of `Σ'` (`Germ.exists_base`). Along a ray
  `r ↦ [σ, r]`, `x₀`, `Q(w)` and `β = ⟨w, u⟩`, `u` the vector part of `h(0, V(σ))`, are constant (`Germ.exists_numbers`).
  As `Σ'` is compact, the lifts are bounded near a limit of the directions, so `x₀ = 1` and `Q(w) = 0` (`Along.null`).
* `β < 0` is impossible (`Germ.not_neg`). Write `Ψ [σ, r] = [σ', r']`, `V'` the lift at `σ'`. Then
  `r' V' ≈ w + r u`, and `Q(V') < 0`, `⟨V', w⟩ → 0`: a limit of `V'` is `α w` with `α > 0`. Near the limit of `σ'`, one
  chart contains all the directions between that of `V'` and `[w]`: a ball if the limit is regular, and one page if it is
  singular (`exists_good`). So for all the smaller `r` the point stays in this chart (`Germ.continue_reads`), `V'` is
  bounded, `r' V' → 0`, and `w = 0`.
* `β > 0` is impossible: `β` changes its sign when `Ψ` and `Ψ⁻¹` are exchanged (`beta_inv`). And `β = 0` for all the
  directions of an open set gives `w = 0`.

Then `h` is linear, `r' V' = r A V`, so the direction `σ'` does not depend on `r` (`Germ.ray_const`); the singular
directions follow by density.

## Hypothesis checklist

| the text | here |
|---|---|
| `Σ`, `Σ'` surfaces of directions homeomorphic to the sphere | ⚠ weakened: `GX.IsLiftedSingularHSSurface`, compact. For a compact singular HS-surface a lift exists, `GX.IsSingularHSSurface.exists_lifted_of_compact`; any lift is allowed |
| « no vector is fixed by the whole holonomy » | removed |
| an isomorphism of neighbourhoods of the vertices, vertex to vertex | ✓ `IsIso` of the cones, on an open set which contains the vertex |
| `κ = 0` | ✓ every `κ` |
| `Σ` and `Σ'` are isomorphic | ✓ and more: the isomorphism is the given one, near the vertex |

## SCOPE (disclosed)

* **(a)** An isomorphism sends the declared singular points to the declared singular points, as in the whole library.
* **(b)** Compactness of both surfaces is used. Nothing is claimed for surfaces which are not compact.
* **(c)** Two lifts of one surface have isomorphic cones: this is not proved here. `exists_germ_iff` is about lifted surfaces.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; the scaled isomorphisms are those of
`GX.BBS.VertexGermSuspension`.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open Causal.Flat (minkB)

namespace GX.SphereOfCollision

local notation "𝕄" => Causal.Minkowski 2
local notation "𝔾" => Causal.Flat.lorentz 2
local notation "𝐐" => Causal.Flat.minkQ (d := 2)

/-! ## 1. The elements of `G_κ` whose translation part is light-like -/

section Algebra

variable {κ : ℝ}

/-- `h p₀`, its coordinate and its vector. -/
def tm (h : kGroup κ 2) : ℝ := (h.1 (kBase 2)).1
/-- The vector part of `h p₀`. -/
def wv (h : kGroup κ 2) : 𝕄 := (h.1 (kBase 2)).2
/-- The vector part of `h (0, m)`. -/
def uv (h : kGroup κ 2) (m : 𝕄) : 𝕄 := (h.1 ((0 : ℝ), m)).2

theorem polar_h (h : kGroup κ 2) (p q : KAmb 2) : kPolar κ (h.1 p) (h.1 q) = kPolar κ p q :=
  kPolar_map (g := (h.1 : KAmb 2 →ₗ[ℝ] KAmb 2)) h.2.1 p q

theorem kStraight_smul_eq (κ : ℝ) (r : ℝ) (V : 𝕄) : kStraight κ (r • V) =
    kStrX (κ * 𝐐 (r • V)) • kBase 2 + (kStrM (κ * 𝐐 (r • V)) * r) • ((0 : ℝ), V) := by
  refine Prod.ext ?_ ?_
  · simp [kStraight, kBase]
  · simp [kStraight, kBase, mul_smul]

/-- `h Ξ(r V) = X h p₀ + M r h(0, V)`. -/
theorem h_kStraight (h : kGroup κ 2) (r : ℝ) (V : 𝕄) : h.1 (kStraight κ (r • V)) =
    kStrX (κ * 𝐐 (r • V)) • h.1 (kBase 2) + (kStrM (κ * 𝐐 (r • V)) * r) • h.1 ((0 : ℝ), V) := by
  rw [kStraight_smul_eq, map_add, map_smul, map_smul]

/-- The first coordinate of `h (0, m)`, if `h p₀ = (1, w)`. -/
theorem fst_h (h : kGroup κ 2) (h1 : tm h = 1) (m : 𝕄) :
    (h.1 ((0 : ℝ), m)).1 = -(κ * minkB (wv h) (uv h m)) := by
  have := polar_h h (kBase 2) ((0 : ℝ), m)
  rw [kPolar_kBase] at this
  simp only [kPolar] at this
  change tm h * _ + κ * minkB (wv h) (uv h m) = 0 at this
  rw [h1] at this; linarith

/-- The square of the vector part of `h (0, m)`. -/
theorem minkQ_uv (h : kGroup κ 2) (h1 : tm h = 1) (m : 𝕄) :
    𝐐 (uv h m) = 𝐐 m - κ * minkB (wv h) (uv h m) ^ 2 := by
  have h2 := h.2.2.1 (kBase 2) (kBase_mem κ) ((0 : ℝ), m) (by rw [kPolar_kBase])
  simp only [kMetric] at h2
  rw [fst_h h h1] at h2
  change _ + 𝐐 (uv h m) = _ at h2
  rcases eq_or_ne κ 0 with rfl | hκ
  · simpa using h2
  · have : (-(κ * minkB (wv h) (uv h m))) ^ 2 / κ = κ * minkB (wv h) (uv h m) ^ 2 := by field_simp
    rw [this] at h2
    simp at h2; linarith

/-- The inverse: `h⁻¹ p₀ = (1, v)` too. -/
theorem tm_inv (h : kGroup κ 2) (h1 : tm h = 1) : tm h⁻¹ = 1 := by
  have := polar_h h (h⁻¹.1 (kBase 2)) (kBase 2)
  have e : h.1 (h⁻¹.1 (kBase 2)) = kBase 2 := h.1.apply_symm_apply _
  rw [e, kPolar_kBase] at this
  have h2 : kPolar κ (h⁻¹.1 (kBase 2)) (kBase 2) = tm h⁻¹ := by
    simp [kPolar, kBase, tm, Causal.Flat.minkB]
  rw [h2] at this
  rw [← this]; exact h1

theorem h_wv_inv (h : kGroup κ 2) (h1 : tm h = 1) : h.1 ((0 : ℝ), wv h⁻¹) = ((0 : ℝ), -wv h) := by
  have e : h.1 (h⁻¹.1 (kBase 2)) = kBase 2 := h.1.apply_symm_apply _
  have e1 : h⁻¹.1 (kBase 2) = kBase 2 + ((0 : ℝ), wv h⁻¹) := by
    refine Prod.ext ?_ ?_
    · have := tm_inv h h1; simpa [tm, kBase] using this
    · simp [kBase, wv]
  rw [e1, map_add] at e
  have e2 : h.1 (kBase 2) = ((1 : ℝ), wv h) := Prod.ext h1 rfl
  rw [e2] at e
  have e3 := eq_sub_of_add_eq' e
  rw [e3]
  refine Prod.ext ?_ ?_ <;> simp [kBase]

/-- **The number `β` changes its sign** from `h` to `h⁻¹`. -/
theorem beta_inv (h : kGroup κ 2) (h1 : tm h = 1) (m : 𝕄) :
    minkB (wv h⁻¹) (uv h⁻¹ m) = -minkB (wv h) m := by
  have e0 : h.1 (h⁻¹.1 ((0 : ℝ), m)) = ((0 : ℝ), m) := h.1.apply_symm_apply _
  have hw := h_wv_inv h h1
  rcases eq_or_ne κ 0 with rfl | hκ
  · have hf := fst_h h⁻¹ (tm_inv h h1) m
    rw [zero_mul, neg_zero] at hf
    have e1 : h⁻¹.1 ((0 : ℝ), m) = ((0 : ℝ), uv h⁻¹ m) := Prod.ext hf rfl
    have hQ : ∀ v : 𝕄, 𝐐 (uv h v) = 𝐐 v := fun v => by rw [minkQ_uv h h1]; ring
    have h2 := hQ (wv h⁻¹ + uv h⁻¹ m)
    have h3 := hQ (wv h⁻¹)
    have h4 := hQ (uv h⁻¹ m)
    have e2 : uv h (wv h⁻¹) = -wv h := congrArg Prod.snd hw
    have e3 : uv h (uv h⁻¹ m) = m := by
      have := congrArg Prod.snd e0; rw [e1] at this; exact this
    have e4 : uv h (wv h⁻¹ + uv h⁻¹ m) = -wv h + m := by
      have : ((0 : ℝ), wv h⁻¹ + uv h⁻¹ m) = ((0 : ℝ), wv h⁻¹) + ((0 : ℝ), uv h⁻¹ m) := by simp
      rw [uv, this, map_add, ← e1, e0, hw]; simp
    rw [e4] at h2; rw [e2] at h3; rw [e3] at h4
    rw [Causal.Flat.minkQ_add, Causal.Flat.minkQ_add, h3, h4, Causal.Flat.minkB_neg_left] at h2
    linarith
  · have := polar_h h ((0 : ℝ), wv h⁻¹) (h⁻¹.1 ((0 : ℝ), m))
    rw [e0, hw] at this
    simp only [kPolar, zero_mul, zero_add, Causal.Flat.minkB_neg_left] at this
    change κ * -minkB (wv h) m = κ * minkB (wv h⁻¹) (uv h⁻¹ m) at this
    exact (mul_left_cancel₀ hκ this).symm

theorem wv_inv_ne (h : kGroup κ 2) (h1 : tm h = 1) (hw : wv h ≠ 0) : wv h⁻¹ ≠ 0 := fun h0 => by
  have := h_wv_inv h h1
  rw [h0, show ((0 : ℝ), (0 : 𝕄)) = 0 from rfl, map_zero] at this
  exact hw (neg_eq_zero.1 (congrArg Prod.snd this).symm)

/-- The linear form `m ↦ β` is not zero. -/
theorem exists_beta_ne (h : kGroup κ 2) (h1 : tm h = 1) (hw : wv h ≠ 0) : ∃ m, minkB (wv h) (uv h m) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hl : ∀ m, (h.1 ((0 : ℝ), m)).1 = 0 := fun m => by rw [fst_h h h1, hc, mul_zero, neg_zero]
  refine hw (Causal.Flat.eq_zero_of_forall_minkB fun z => ?_)
  obtain ⟨⟨t, m⟩, hq⟩ := h.1.surjective ((0 : ℝ), z)
  have e : ((t, m) : KAmb 2) = t • kBase 2 + ((0 : ℝ), m) := by
    refine Prod.ext ?_ ?_ <;> simp [kBase]
  rw [e, map_add, map_smul] at hq
  have h3 := congrArg Prod.fst hq
  change t * tm h + (h.1 ((0 : ℝ), m)).1 = 0 at h3
  rw [h1, hl, mul_one, add_zero] at h3
  rw [h3, zero_smul, zero_add] at hq
  have h4 : uv h m = z := congrArg Prod.snd hq
  rw [Causal.Flat.minkB_comm, ← h4, hc]

/-- A vector orthogonal to a light-like `w ≠ 0`, and not space-like, is on the line of `w`. -/
theorem eq_smul_of_null {w x : 𝕄} (hw : w ≠ 0) (hQ : 𝐐 w = 0) (hB : minkB x w = 0) (hx : 𝐐 x ≤ 0) :
    ∃ a : ℝ, x = a • w ∧ w.1 ≠ 0 := by
  have hw1 : w.1 ≠ 0 := fun h0 => by
    have : ‖w.2‖ ^ 2 = 0 := by simpa [Causal.Flat.minkQ, h0] using hQ
    exact hw (Prod.ext h0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)))
  refine ⟨x.1 / w.1, ?_, hw1⟩
  have h2 : 𝐐 (x - (x.1 / w.1) • w) = 𝐐 x := by
    have := minkQ_smul_sub_smul 1 (x.1 / w.1) x w
    rw [one_smul, hB, hQ] at this; rw [this]; ring
  have h3 : (x - (x.1 / w.1) • w).1 = 0 := by simp [div_mul_cancel₀ _ hw1]
  have h4 : ‖(x - (x.1 / w.1) • w).2‖ ^ 2 ≤ 0 := by
    have h5 := h2.trans_le hx
    simpa [Causal.Flat.minkQ, h3] using h5
  have h5 : (x - (x.1 / w.1) • w).2 = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  exact sub_eq_zero.1 (Prod.ext h3 h5)

/-- A time-like vector whose product with a light-like `w` is negative has the same time orientation. -/
theorem same_time {w x : 𝕄} (hQ : 𝐐 w = 0) (hx : 𝐐 x < 0) (hB : minkB x w < 0) : 0 < x.1 * w.1 := by
  simp only [Causal.Flat.minkQ] at hQ hx
  simp only [Causal.Flat.minkB] at hB
  have h1 := abs_real_inner_le_norm x.2 w.2
  have h2 : ‖x.2‖ < |x.1| := by
    rw [← abs_of_nonneg (norm_nonneg x.2)]; exact sq_lt_sq.1 (by linarith)
  have h3 : ‖w.2‖ = |w.1| := by
    rw [← abs_of_nonneg (norm_nonneg w.2)]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
  have h4 : ‖x.2‖ * ‖w.2‖ ≤ |x.1| * |w.1| := by rw [h3]; exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
  rw [← abs_mul] at h4
  by_contra hc
  push Not at hc
  rw [abs_of_nonpos hc] at h4
  have := neg_abs_le (inner ℝ x.2 w.2)
  linarith

/-- `X/(M r)` decreases with `r`. -/
theorem straight_mono (κ : ℝ) (V : 𝕄) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    : kStrX (κ * 𝐐 (s • V)) * (kStrM (κ * 𝐐 (r • V)) * r) ≤
      kStrX (κ * 𝐐 (r • V)) * (kStrM (κ * 𝐐 (s • V)) * s) := by
  have hs := hr.trans_le hrs
  rw [Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul]
  set q := κ * 𝐐 V
  have e : ∀ t : ℝ, κ * (t ^ 2 * 𝐐 V) = t ^ 2 * q := fun t => by simp only [q]; ring
  rw [e, e]
  rcases le_or_gt q 0 with hq | hq
  · have n1 : r ^ 2 * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq
    have n2 : s ^ 2 * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq
    rw [kStrX_of_nonpos n1, kStrX_of_nonpos n2, kStrM_of_nonpos n1, kStrM_of_nonpos n2, one_mul, one_mul]
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_sq hs.le, ← Real.sqrt_mul (by nlinarith), ← Real.sqrt_mul (by nlinarith),
      Real.sq_sqrt (sq_nonneg _), Real.sq_sqrt (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.le hrs 2
    nlinarith
  · have n1 : 0 < r ^ 2 * q := by positivity
    have n2 : 0 < s ^ 2 * q := by positivity
    rw [kStrX_of_pos n1, kStrX_of_pos n2, kStrM_of_pos n1, kStrM_of_pos n2]
    have d1 : 0 < 4 + r ^ 2 * q := by positivity
    have d2 : 0 < 4 + s ^ 2 * q := by positivity
    rw [show (4 - s ^ 2 * q) / (4 + s ^ 2 * q) * (4 / (4 + r ^ 2 * q) * r) =
      (4 - s ^ 2 * q) * (4 * r) / ((4 + s ^ 2 * q) * (4 + r ^ 2 * q)) by field_simp,
      show (4 - r ^ 2 * q) / (4 + r ^ 2 * q) * (4 / (4 + s ^ 2 * q) * s) =
      (4 - r ^ 2 * q) * (4 * s) / ((4 + s ^ 2 * q) * (4 + r ^ 2 * q)) by field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.le hrs 2
    nlinarith [mul_pos hr hs, mul_nonneg (sub_nonneg.2 this) hq.le, mul_nonneg (sub_nonneg.2 hrs) (mul_pos (mul_pos hr hs) hq).le]

end Algebra

/-! ## 2. Good charts near every point of a surface, singular points included -/

section Good

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A lifted chart restricted to an open set. -/
def restr (b : LiftedChart S) {U : Set S} (hU : IsOpen U) : LiftedChart S where
  chart := b.chart.restrOpen U hU
  lift := b.lift
  continuousOn_lift := b.continuousOn_lift.mono fun _ h => h.1
  lift_ne σ h := b.lift_ne σ h.1
  lift_eq σ h := b.lift_eq σ h.1

/-- A lifted chart read through a homeomorphism. -/
def pull (φ : OpenPartialHomeomorph S T) (a : LiftedChart T) : LiftedChart S where
  chart := φ.trans a.chart
  lift := a.lift ∘ φ
  continuousOn_lift := a.continuousOn_lift.comp (φ.continuousOn.mono fun _ h => by
    rw [OpenPartialHomeomorph.trans_source] at h; exact h.1) fun _ h => by
    rw [OpenPartialHomeomorph.trans_source] at h; exact h.2
  lift_ne σ h := by rw [OpenPartialHomeomorph.trans_source] at h; exact a.lift_ne _ h.2
  lift_eq σ h := by rw [OpenPartialHomeomorph.trans_source] at h; exact a.lift_eq _ h.2

/-- `b` fits the lifted structure `B`: its domain is regular, and it differs from the charts of `B` by elements of
`SO₀(1,2)`, on the lifts. -/
structure Fits (B : LiftedSingularHSStructure S) (b : LiftedChart S) : Prop where
  sub : b.chart.source ⊆ B.singᶜ
  compat : ∀ a ∈ B.atlas, ∀ x ∈ a.chart.source ∩ b.chart.source,
    ∃ g : 𝔾, ∀ᶠ y in 𝓝 x, b.lift y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)

theorem fits_of_mem {B : LiftedSingularHSStructure S} {b : LiftedChart S} (hb : b ∈ B.atlas) : Fits B b where
  sub _ hx := by rw [← B.support_eq]; exact mem_support.2 ⟨_, ⟨b, hb, rfl⟩, hx⟩
  compat a ha _ hx := B.compatible a ha b hb _ hx

theorem Fits.restr {B : LiftedSingularHSStructure S} {b : LiftedChart S} (h : Fits B b) {U : Set S} (hU : IsOpen U) :
    Fits B (restr b hU) where
  sub _ hx := h.sub hx.1
  compat a ha _ hx := h.compat a ha _ ⟨hx.1, hx.2.1⟩

/-- Positive combinations of `p` or `-p` and a point of a page stay in the page, nearer to the end. -/
theorem page_star {p : HS 2} (W : 𝕄) {t e α γ : ℝ} (ht : t ∈ Ioo 0 Real.pi) (he : e = 0 ∨ e = Real.pi)
    (hα : 0 ≤ α) (hγ : 0 < γ) : ∃ t₂ ∈ Ioo 0 Real.pi, |t₂ - e| ≤ |t - e| ∧ ∃ l : ℝ, 0 < l ∧
      α • (Real.cos e • (p : 𝕄)) + γ • arcVec p W t = l • arcVec p W t₂ := by
  have hs := Real.sin_pos_of_mem_Ioo ht
  set X := α * Real.cos e + γ * Real.cos t with hX
  set Y := γ * Real.sin t with hY
  have hY0 : 0 < Y := mul_pos hγ hs
  have hpos : 0 < X ^ 2 + Y ^ 2 := by positivity
  set l := √(X ^ 2 + Y ^ 2) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 hpos
  have c2 : l * Real.cos (upAngle X Y) = X := by
    rw [cos_upAngle hpos, mul_div_cancel₀ _ hl0.ne']
  have s2 : l * Real.sin (upAngle X Y) = Y := by
    rw [sin_upAngle hpos hY0.le, mul_div_cancel₀ _ hl0.ne']
  have hm := upAngle_mem X Y
  set t₂ := upAngle X Y
  have hsp : 0 < Real.sin t₂ := by
    by_contra hc; push Not at hc; nlinarith
  have h0 : 0 < t₂ := lt_of_le_of_ne hm.1 fun h => by rw [← h, Real.sin_zero] at hsp; exact lt_irrefl _ hsp
  have hπ : t₂ < Real.pi := lt_of_le_of_ne hm.2 fun h => by rw [h, Real.sin_pi] at hsp; exact lt_irrefl _ hsp
  have key : l * Real.sin (t₂ - t) = -(α * Real.cos e * Real.sin t) := by
    rw [Real.sin_sub]
    have : l * (Real.sin t₂ * Real.cos t - Real.cos t₂ * Real.sin t) =
        (l * Real.sin t₂) * Real.cos t - (l * Real.cos t₂) * Real.sin t := by ring
    rw [this, c2, s2, hX, hY]; ring
  refine ⟨t₂, ⟨h0, hπ⟩, ?_, l, hl0, ?_⟩
  · rcases he with rfl | rfl
    · rw [sub_zero, sub_zero, abs_of_pos h0, abs_of_pos ht.1]
      by_contra hc
      push Not at hc
      have h1 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hc) (by linarith [ht.1])
      rw [Real.cos_zero] at key
      nlinarith [mul_pos hl0 h1, mul_nonneg hα hs.le]
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith [ht.2])]
      by_contra hc
      push Not at hc
      have h1 := Real.sin_neg_of_neg_of_neg_pi_lt (x := t₂ - t) (by linarith) (by linarith [ht.2])
      rw [Real.cos_pi] at key
      nlinarith [mul_pos hl0 (neg_pos.2 h1), mul_nonneg hα hs.le]
  · rw [arcVec, arcVec, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, c2, s2, hX, hY,
      ← add_assoc, ← add_smul]

variable {B : LiftedSingularHSStructure S}

/-- What we ask of a chart near the limit of an ultrafilter `𝒱`: its lift has a limit `x₀ ≠ 0`, is bounded, and the
directions between `x₀` and a point near the limit are in its image. -/
def IsGood (B : LiftedSingularHSStructure S) (𝒱 : Ultrafilter S) (b : LiftedChart S) (x₀ : 𝕄) : Prop :=
  Fits B b ∧ IsPreconnected b.chart.source ∧ b.chart.source ∈ 𝒱 ∧ (∃ C, ∀ σ ∈ b.chart.source, ‖b.lift σ‖ ≤ C) ∧
    x₀ ≠ 0 ∧ Tendsto b.lift 𝒱 (𝓝 x₀) ∧ ∀ᶠ σ in (𝒱 : Filter S), ∀ α γ : ℝ, 0 ≤ α → 0 < γ →
      ∃ σ' ∈ b.chart.source, ∃ l : ℝ, 0 < l ∧ α • x₀ + γ • b.lift σ = l • b.lift σ'

theorem exists_good_reg {𝒱 : Ultrafilter S} {s : S} (h𝒱 : (𝒱 : Filter S) ≤ 𝓝 s) (hs : s ∉ B.sing) :
    ∃ b x₀, IsGood B 𝒱 b x₀ := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hsa⟩ := mem_support.1 (show s ∈ support (LiftedChart.chart '' B.atlas) by
    rw [B.support_eq]; exact hs)
  have hca := a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hsa)
  set N₀ := a.chart.source ∩ {σ | ‖a.lift σ‖ < ‖a.lift s‖ + 1}
  have hN₀ : IsOpen N₀ := a.continuousOn_lift.norm.isOpen_inter_preimage a.chart.open_source isOpen_Iio
  have hsN₀ : s ∈ N₀ := ⟨hsa, by show ‖a.lift s‖ < _; linarith⟩
  set N := connectedComponentIn N₀ s
  have hN : IsOpen N := isOpen_connectedComponentIn_of_subset_source a.chart hN₀ inter_subset_left s
  have hsN : s ∈ N := mem_connectedComponentIn hsN₀
  have hNN₀ : N ⊆ N₀ := connectedComponentIn_subset _ _
  have hsrc : (restr a hN).chart.source = N := by
    show a.chart.source ∩ N = N
    exact inter_eq_right.2 fun _ h => (hNN₀ h).1
  refine ⟨restr a hN, a.lift s, (fits_of_mem ha).restr hN, by rw [hsrc]; exact isPreconnected_connectedComponentIn,
    by rw [hsrc]; exact h𝒱 (hN.mem_nhds hsN), ⟨‖a.lift s‖ + 1, fun σ hσ => by rw [hsrc] at hσ; exact (hNN₀ hσ).2.le⟩,
    a.lift_ne s hsa, hca.tendsto.mono_left h𝒱, ?_⟩
  -- the cone over `N` is a neighbourhood of `a.lift s`
  have hK : a.radialChart '' (Susp.mk '' (N ×ˢ Ioi 0)) ∈ 𝓝 (a.lift s) := by
    refine (a.radialChart.isOpen_image_of_subset_source (Susp.isOpen_image_mk (hN.prod isOpen_Ioi) fun _ h => h.2)
      (image_mono (prod_mono (fun _ h => (hNN₀ h).1) Subset.rfl))).mem_nhds
      ⟨_, ⟨(s, 1), ⟨hsN, (one_pos : (0 : ℝ≥0) < 1)⟩, rfl⟩, ?_⟩
    show ((1 : ℝ≥0) : ℝ) • a.lift s = a.lift s
    rw [NNReal.coe_one, one_smul]
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 hK
  filter_upwards [h𝒱 (hca (Metric.ball_mem_nhds _ hδ))] with σ hσ α γ hα hγ
  have hsum : 0 < α + γ := by linarith
  have h1 := (convex_ball (a.lift s) δ) (Metric.mem_ball_self hδ) hσ (div_nonneg hα hsum.le)
    (div_nonneg hγ.le hsum.le) (by rw [← add_div, div_self hsum.ne'])
  obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := hδK h1
  refine ⟨q.1, by rw [hsrc]; exact hq.1, (α + γ) * (q.2 : ℝ), mul_pos hsum (NNReal.coe_pos.2 hq.2), ?_⟩
  have he' : (q.2 : ℝ) • a.lift q.1 = (α / (α + γ)) • a.lift s + (γ / (α + γ)) • a.lift σ := he
  show α • a.lift s + γ • a.lift σ = ((α + γ) * (q.2 : ℝ)) • a.lift q.1
  rw [mul_smul, he', smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']

/-- The chart of a page-neighbourhood in `𝔢(L)`, over a point `ℓ` of `L`. -/
theorem exists_coneChart {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (ℓ : L) :
    ∃ (c : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (hW : IsConeLift c W),
      ℓ ∈ c.source ∧ liftedConeChart c W hW ∈ Δ.liftedSusp.atlas := by
  set t : Icc (0 : ℝ) Real.pi := ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩
  have ht : ((ℓ, t) : L × Icc (0 : ℝ) Real.pi) ∈ BiSusp.regSet univ :=
    ⟨trivial, by show 0 < Real.pi / 2; positivity, by show Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
  have h1 : BiSusp.mk' (ℓ, t) ∈ support Δ.suspAtlas := by
    rw [Δ.support_suspAtlas, ← BiSusp.image_mk'_regSet_univ]; exact ⟨_, ht, rfl⟩
  obtain ⟨χ, ⟨c, W, hW, hl, rfl⟩, ⟨q, hq, he⟩⟩ := mem_support.1 h1
  have := BiSusp.mk'_injOn_regSet ⟨trivial, hq.2⟩ ht he
  subst this
  exact ⟨c, W, hW, hq.1, c, W, hW, hl, rfl⟩

theorem compactSpace_circle {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L) :
    CompactSpace L ∧ LocallyConnectedSpace L := by
  obtain ⟨f⟩ := C.isCircle
  haveI : LocallyConnectedSpace Circle := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  exact ⟨f.symm.compactSpace, f.isOpenEmbedding.locallyConnectedSpace⟩

theorem exists_good_sing (hB : IsLiftedSingularHSSurface S B) {𝒱 : Ultrafilter S} {s : S}
    (h𝒱 : (𝒱 : Filter S) ≤ 𝓝 s) (hr : ∀ᶠ σ in (𝒱 : Filter S), σ ∉ B.sing) (hs : s ∈ B.sing) :
    ∃ b x₀, IsGood B 𝒱 b x₀ := by
  obtain ⟨L, _, C, Δ, φ, hsφ, hφ⟩ := hB.2.2 s hs
  haveI := (compactSpace_circle C).1
  haveI := (compactSpace_circle C).2
  haveI := C.t2Space_susp
  -- the coordinates `(ℓ, t)` along `𝒱`
  let o : S → L × Icc (0 : ℝ) Real.pi := fun σ => Quotient.out (φ σ)
  have ho : ∀ σ, BiSusp.mk' (o σ) = φ σ := fun σ => Quotient.out_eq _
  obtain ⟨⟨ℓ, t₀⟩, -, hlim⟩ := (isCompact_univ (X := L × Icc (0 : ℝ) Real.pi)).ultrafilter_le_nhds (𝒱.map o)
    (by simp)
  have hlim' : Tendsto o 𝒱 (𝓝 (ℓ, t₀)) := hlim
  have hpole : BiSusp.mk' (ℓ, t₀) = φ s := by
    have h1 : Tendsto φ 𝒱 (𝓝 (φ s)) := (φ.continuousAt hsφ).tendsto.mono_left h𝒱
    have h2 : Tendsto (fun σ => BiSusp.mk' (o σ)) 𝒱 (𝓝 (BiSusp.mk' (ℓ, t₀))) :=
      (BiSusp.continuous_mk'.tendsto _).comp hlim'
    simp only [ho] at h2
    exact tendsto_nhds_unique h2 h1
  have he : (t₀ : ℝ) = 0 ∨ (t₀ : ℝ) = Real.pi := by
    have : φ s ∈ BiSusp.poles L := (hφ.1 s hsφ).2 hs
    rw [← hpole] at this; exact this
  obtain ⟨c, W, hW, hℓ, hca⟩ := exists_coneChart Δ ℓ
  have hWc := hW.continuousOn.continuousAt (c.open_source.mem_nhds hℓ)
  -- a connected neighbourhood of `ℓ` on which `W` is bounded
  have hN₀ : IsOpen (c.source ∩ W ⁻¹' {w | ‖w‖ < ‖W ℓ‖ + 1}) :=
    hW.continuousOn.isOpen_inter_preimage c.open_source (isOpen_lt continuous_norm continuous_const)
  obtain ⟨N, hNs, hN, hℓN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance ℓ _
    (hN₀.mem_nhds ⟨hℓ, by show ‖W ℓ‖ < _; linarith⟩)
  -- a neighbourhood of the apex
  have htube : ∀ᶠ t in 𝓝 t₀, ∀ ℓ' : L, BiSusp.mk' (ℓ', t) ∈ φ.target := by
    have h1 : ∀ ℓ' : L, BiSusp.mk' (ℓ', t₀) = φ s := fun ℓ' => by
      rw [← hpole]
      refine Quotient.sound ?_
      rcases he with h | h
      · exact Or.inr (Or.inl ⟨h, h⟩)
      · exact Or.inr (Or.inr ⟨h, h⟩)
    have h2 : ∀ ℓ' ∈ (univ : Set L), ∀ᶠ z : L × Icc (0 : ℝ) Real.pi in 𝓝 (ℓ', t₀), BiSusp.mk' z ∈ φ.target :=
      fun ℓ' _ => BiSusp.continuous_mk'.continuousAt (φ.open_target.mem_nhds (by
        rw [h1]; exact φ.map_source hsφ))
    have h3 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t₀)
      (P := fun t ℓ' => BiSusp.mk' (ℓ', t) ∈ φ.target) fun ℓ' hℓ' =>
        (continuous_swap.tendsto (t₀, ℓ')).eventually (h2 ℓ' hℓ')
    filter_upwards [h3] with t ht ℓ' using ht ℓ' trivial
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 htube
  set J : Set (Icc (0 : ℝ) Real.pi) := {t | 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ |(t : ℝ) - t₀| < δ}
  have hJo : IsOpen J := (isOpen_lt continuous_const continuous_subtype_val).inter
    ((isOpen_lt continuous_subtype_val continuous_const).inter
      (isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const))
  have hJc : IsPreconnected J := by
    have e : J = Subtype.val ⁻¹' (Ioo (max 0 ((t₀ : ℝ) - δ)) (min Real.pi ((t₀ : ℝ) + δ))) := by
      ext t
      simp only [J, mem_setOf_eq, mem_preimage, mem_Ioo, max_lt_iff, lt_min_iff, abs_lt]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h3, by linarith, by linarith⟩
    rw [e, ← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_right.2]
    · exact isPreconnected_Ioo
    · exact fun t ht => ⟨((le_max_left _ _).trans_lt ht.1).le, (ht.2.trans_le (min_le_left _ _)).le⟩
  set A : Set (L × Icc (0 : ℝ) Real.pi) := N ×ˢ J
  have hA : A ⊆ BiSusp.regSet univ := fun q hq => ⟨trivial, hq.2.1, hq.2.2.1⟩
  have hAo : IsOpen (BiSusp.mk' '' A) := BiSusp.isOpen_image_mk' (hN.prod hJo) hA
  have hAt : BiSusp.mk' '' A ⊆ φ.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact hδt (y := q.2) (by rw [Subtype.dist_eq, Real.dist_eq]; exact hq.2.2.2) q.1
  have hUo : IsOpen (φ.source ∩ φ ⁻¹' (BiSusp.mk' '' A)) := φ.isOpen_inter_preimage hAo
  set b := restr (pull φ (liftedConeChart c W hW)) hUo with hb
  have hsrc : b.chart.source = φ.source ∩ φ ⁻¹' (BiSusp.mk' '' A) := by
    show (φ.trans (suspChart c W hW)).source ∩ _ = _
    refine inter_eq_right.2 fun σ hσ => ?_
    rw [OpenPartialHomeomorph.trans_source]
    obtain ⟨q, hq, he⟩ := hσ.2
    exact ⟨hσ.1, ⟨q, ⟨(hNs hq.1).1, hq.2.1, hq.2.2.1⟩, he⟩⟩
  have hlift : ∀ σ (q : L × Icc (0 : ℝ) Real.pi), φ σ = BiSusp.mk' q → b.lift σ = arcVec C.pt (W q.1) q.2 :=
    fun σ q h => by show suspVec C.pt W (φ σ) = _; rw [h]; rfl
  have hreg : ∀ᶠ σ in (𝒱 : Filter S), σ ∈ φ.source ∧ o σ ∈ A := by
    have h1 : ∀ᶠ σ in (𝒱 : Filter S), σ ∈ φ.source := h𝒱 (φ.open_source.mem_nhds hsφ)
    have h2 : ∀ᶠ σ in (𝒱 : Filter S), (o σ).1 ∈ N :=
      (continuous_fst.continuousAt.tendsto.comp hlim') (hN.mem_nhds hℓN)
    have h3 : ∀ᶠ σ in (𝒱 : Filter S), |((o σ).2 : ℝ) - t₀| < δ := by
      have := (continuous_snd.continuousAt.tendsto.comp hlim') (Metric.ball_mem_nhds t₀ hδ)
      filter_upwards [this] with σ hσ
      have hσ' : dist (o σ).2 t₀ < δ := hσ
      rwa [Subtype.dist_eq, Real.dist_eq] at hσ'
    filter_upwards [h1, h2, h3, hr] with σ k1 k2 k3 k4
    have h5 : φ σ ∉ BiSusp.poles L := fun h => k4 ((hφ.1 σ k1).1 h)
    rw [← ho, BiSusp.notMem_poles_iff] at h5
    exact ⟨k1, k2, h5.1, h5.2, k3⟩
  have hmem : b.chart.source ∈ 𝒱 := by
    filter_upwards [hreg] with σ hσ
    rw [hsrc]; exact ⟨hσ.1, _, hσ.2, ho σ⟩
  have hFit : Fits B b := by
    refine ⟨fun σ hσ => ?_, fun a ha σ hσ => ?_⟩
    · rw [hsrc] at hσ
      intro h
      obtain ⟨q, hq, hq'⟩ := hσ.2
      have h6 := (hφ.1 σ hσ.1).2 h
      rw [← hq'] at h6
      have h9 : BiSusp.mk' q ∈ (BiSusp.poles L)ᶜ := by
        rw [← BiSusp.image_mk'_regSet_univ]; exact ⟨q, hA hq, rfl⟩
      exact h9 h6
    · have hσ2 := hσ.2
      have h7 : φ σ ∈ (liftedConeChart c W hW).chart.source := by
        have := hσ2.1
        rw [show (pull φ (liftedConeChart c W hW)).chart = φ.trans (liftedConeChart c W hW).chart from rfl,
          OpenPartialHomeomorph.trans_source] at this
        exact this.2
      rw [hsrc] at hσ2
      have h8 : σ ∉ B.sing := (fits_of_mem ha).sub hσ.1
      exact hφ.2 σ hσ2.1 h8 a ha hσ.1 _ hca h7
  refine ⟨b, Real.cos t₀ • (C.pt : 𝕄), hFit, ?_, hmem, ⟨‖(C.pt : 𝕄)‖ + (‖W ℓ‖ + 1), fun σ hσ => ?_⟩, ?_, ?_, ?_⟩
  · have : b.chart.source = φ.symm '' (BiSusp.mk' '' A) := by
      rw [hsrc, φ.symm_image_eq_source_inter_preimage hAt]
    rw [this]
    exact ((hNc.isPreconnected.prod hJc).image _ BiSusp.continuous_mk'.continuousOn).image _
      (φ.continuousOn_symm.mono hAt)
  · rw [hsrc] at hσ
    obtain ⟨q, hq, hq'⟩ := hσ.2
    rw [hlift σ q hq'.symm, arcVec]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_smul, Real.norm_eq_abs]
      have : ‖W q.1‖ < ‖W ℓ‖ + 1 := (hNs hq.1).2
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans this.le
  · refine smul_ne_zero ?_ fun h => ?_
    · rcases he with h | h <;> rw [h] <;> simp
    · have := (arcVec_ne_zero C.pt (hW.tpMk_ne ℓ hℓ) 0)
      rw [arcVec, h, smul_zero, Real.sin_zero, zero_smul, add_zero] at this
      exact this rfl
  · have h1 : Tendsto (fun σ => arcVec C.pt (W (o σ).1) (o σ).2) 𝒱 (𝓝 (arcVec C.pt (W ℓ) t₀)) := by
      have hc : ContinuousAt (fun q : L × Icc (0 : ℝ) Real.pi => arcVec C.pt (W q.1) q.2) (ℓ, t₀) := by
        unfold arcVec
        have ht : Continuous fun q : L × Icc (0 : ℝ) Real.pi => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
        exact ((Real.continuous_cos.comp ht).continuousAt.smul continuousAt_const).add
          ((Real.continuous_sin.comp ht).continuousAt.smul (ContinuousAt.comp (f := Prod.fst) hWc continuousAt_fst))
      exact hc.tendsto.comp hlim'
    have h2 : arcVec C.pt (W ℓ) t₀ = Real.cos t₀ • (C.pt : 𝕄) := by
      rw [arcVec]
      rcases he with h | h <;> rw [h] <;> simp
    rw [h2] at h1
    exact h1.congr fun σ => (hlift σ _ (ho σ).symm).symm
  · filter_upwards [hreg] with σ hσ α γ hα hγ
    rw [hlift σ _ (ho σ).symm]
    obtain ⟨t₂, ht₂, hd, l, hl, hE⟩ := page_star (p := C.pt) (W (o σ).1) (t := (o σ).2) (e := t₀)
      ⟨hσ.2.2.1, hσ.2.2.2.1⟩ he hα hγ
    have hq : (((o σ).1, ⟨t₂, ht₂.1.le, ht₂.2.le⟩) : L × Icc (0 : ℝ) Real.pi) ∈ A :=
      ⟨hσ.2.1, ht₂.1, ht₂.2, hd.trans_lt hσ.2.2.2.2⟩
    have hq2 := hAt ⟨_, hq, rfl⟩
    refine ⟨φ.symm (BiSusp.mk' ((o σ).1, ⟨t₂, ht₂.1.le, ht₂.2.le⟩)), ?_, l, hl, ?_⟩
    · rw [hsrc]
      exact ⟨φ.map_target hq2, by rw [mem_preimage, φ.right_inv hq2]; exact ⟨_, hq, rfl⟩⟩
    · rw [hE, hlift _ ((o σ).1, ⟨t₂, ht₂.1.le, ht₂.2.le⟩) (φ.right_inv hq2)]

theorem exists_good (hB : IsLiftedSingularHSSurface S B) {𝒱 : Ultrafilter S} {s : S}
    (h𝒱 : (𝒱 : Filter S) ≤ 𝓝 s) (hr : ∀ᶠ σ in (𝒱 : Filter S), σ ∉ B.sing) :
    ∃ b x₀, IsGood B 𝒱 b x₀ := by
  by_cases hs : s ∈ B.sing
  · exact exists_good_sing hB h𝒱 hr hs
  · exact exists_good_reg h𝒱 hs

end Good

/-! ## 3. Readings of an isomorphism of cones -/

section Readings

variable {κ : ℝ} {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S}
  {B' : LiftedSingularHSStructure S'}

/-- **The reading** of `Ψ` near `x`, in the cone charts of `a` and `b`: one element of `G_κ`. -/
def Reads (κ : ℝ) (Ψ : Susp S → Susp S') (a : LiftedChart S) (b : LiftedChart S') (x : Susp S) (h : kGroup κ 2) : Prop :=
  ∀ᶠ z in 𝓝 x, b.kConeChart κ (Ψ z) = h • a.kConeChart κ z

theorem mem_source_iff (κ : ℝ) (a : LiftedChart S) {σ : S} {r : ℝ≥0} (hr : 0 < r) :
    Susp.mk (σ, r) ∈ (a.kConeChart κ).source ↔ σ ∈ a.chart.source := by
  rw [LiftedChart.kConeChart_source]
  constructor
  · rintro ⟨q, hq, he⟩
    have := Susp.eq_of_mk_eq_of_pos he hq.2
    subst this; exact hq.1
  · exact fun h => ⟨(σ, r), ⟨h, hr⟩, rfl⟩

theorem exists_mk_of_mem {a : LiftedChart S} {x : Susp S} (hx : x ∈ (a.kConeChart κ).source) :
    ∃ σ r, 0 < r ∧ σ ∈ a.chart.source ∧ x = Susp.mk (σ, r) := by
  rw [LiftedChart.kConeChart_source] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q.1, q.2, hq.2, hq.1, rfl⟩

/-- Two charts which fit differ, on the cones, by a linear element. -/
theorem Fits.cone_eq {a b : LiftedChart S} (ha : Fits B a) (hb : Fits B b) {x : Susp S}
    (hxa : x ∈ (a.kConeChart κ).source) (hxb : x ∈ (b.kConeChart κ).source) :
    ∃ g : 𝔾, (∀ᶠ z in 𝓝 x, b.kConeChart κ z = kLinGroup κ 2 g • a.kConeChart κ z) ∧
      ∀ σ r, 0 < r → x = Susp.mk (σ, r) → b.lift σ = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift σ) := by
  obtain ⟨σ, r, hr, hσa, rfl⟩ := exists_mk_of_mem hxa
  have hσb := (mem_source_iff κ b hr).1 hxb
  obtain ⟨_, ⟨c, hc, rfl⟩, hσc⟩ := mem_support.1 (show σ ∈ support (LiftedChart.chart '' B.atlas) by
    rw [B.support_eq]; exact ha.sub hσa)
  obtain ⟨g₁, h₁⟩ := ha.compat c hc σ ⟨hσc, hσa⟩
  obtain ⟨g₂, h₂⟩ := hb.compat c hc σ ⟨hσc, hσb⟩
  have h₃ : ∀ᶠ y in 𝓝 σ, b.lift y = ((g₂ * g₁⁻¹ : 𝔾) : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y) := by
    filter_upwards [h₁, h₂] with y e1 e2
    rw [e2, e1]
    show _ = (g₂ : 𝕄 ≃ₗ[ℝ] 𝕄) ((g₁ : 𝕄 ≃ₗ[ℝ] 𝕄).symm ((g₁ : 𝕄 ≃ₗ[ℝ] 𝕄) (c.lift y)))
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨g₂ * g₁⁻¹, LiftedChart.kConeChart_eventually_eq κ h₃ hr, fun σ' r' hr' he => ?_⟩
  have := Susp.eq_of_mk_eq_of_pos he.symm hr'
  cases this
  exact h₃.self_of_nhds

theorem Fits.exists_atlas {c : LiftedChart S} {y : Susp S} (hc : Fits B c) (hy : y ∈ (c.kConeChart κ).source) :
    ∃ c₀ ∈ B.atlas, y ∈ (c₀.kConeChart κ).source := by
  obtain ⟨σ, r, hr, hσ, rfl⟩ := exists_mk_of_mem hy
  obtain ⟨_, ⟨c₀, hc₀, rfl⟩, h₀⟩ := mem_support.1 (show σ ∈ support (LiftedChart.chart '' B.atlas) by
    rw [B.support_eq]; exact hc.sub hσ)
  exact ⟨c₀, hc₀, (mem_source_iff κ c₀ hr).2 h₀⟩

theorem exists_reads {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')}
    (hΨ : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) {a : LiftedChart S} {b : LiftedChart S'}
    (ha : Fits B a) (hb : Fits B' b) {x : Susp S} (hx : x ∈ Ψ.source) (hxa : x ∈ (a.kConeChart κ).source)
    (hxb : Ψ x ∈ (b.kConeChart κ).source) : ∃ h, Reads κ Ψ a b x h := by
  obtain ⟨a₀, ha₀, hxa₀⟩ := ha.exists_atlas hxa
  obtain ⟨b₀, hb₀, hxb₀⟩ := hb.exists_atlas hxb
  have hns : x ∉ (B.kSuspStructure κ).sing := fun h => by
    have : x ∈ support (B.kSuspStructure κ).atlas := mem_support.2 ⟨_, ⟨a₀, ha₀, rfl⟩, hxa₀⟩
    rw [(B.kSuspStructure κ).support_eq] at this; exact this h
  obtain ⟨g, hg⟩ := hΨ.2 x hx hns _ ⟨a₀, ha₀, rfl⟩ hxa₀ _ ⟨b₀, hb₀, rfl⟩ hxb₀
  obtain ⟨g₁, h₁, -⟩ := (fits_of_mem ha₀).cone_eq ha hxa₀ hxa
  obtain ⟨g₂, h₂, -⟩ := (fits_of_mem hb₀).cone_eq hb hxb₀ hxb
  refine ⟨kLinGroup κ 2 g₂ * g * (kLinGroup κ 2 g₁)⁻¹, ?_⟩
  filter_upwards [hg, h₁, (Ψ.continuousAt hx).eventually h₂] with z k1 k2 k3
  rw [k3, k1, k2, mul_smul, mul_smul, inv_smul_smul]

theorem Reads.unique {Ψ : Susp S → Susp S'} {a : LiftedChart S} {b : LiftedChart S'} {x : Susp S} {h h' : kGroup κ 2}
    (hxa : x ∈ (a.kConeChart κ).source) (h₁ : Reads κ Ψ a b x h) (h₂ : Reads κ Ψ a b x h') : h = h' := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (h₁.and h₂)
  refine kGroup_eq_of_eqOn_open (V := a.kConeChart κ '' ((a.kConeChart κ).source ∩ V))
    ((a.kConeChart κ).isOpen_image_source_inter hVo) ⟨_, _, ⟨hxa, hxV⟩, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (hV z hz.2).1, (hV z hz.2).2]

theorem tm_lin (g : 𝔾) (h : kGroup κ 2) : tm (kLinGroup κ 2 g * h) = tm h := rfl

theorem wv_lin (g : 𝔾) (h : kGroup κ 2) : wv (kLinGroup κ 2 g * h) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (wv h) := rfl

theorem uv_lin (g : 𝔾) (h : kGroup κ 2) (m : 𝕄) : uv (kLinGroup κ 2 g * h) m = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (uv h m) := rfl

/-- The image of the base point does not see the chart of the source. -/
theorem Reads.base_eq {Ψ : Susp S → Susp S'} {a a' : LiftedChart S} {b : LiftedChart S'} (ha : Fits B a) (ha' : Fits B a')
    {x : Susp S} {h h' : kGroup κ 2} (hxa : x ∈ (a.kConeChart κ).source) (hxa' : x ∈ (a'.kConeChart κ).source)
    (h₁ : Reads κ Ψ a b x h) (h₂ : Reads κ Ψ a' b x h') : h.1 (kBase 2) = h'.1 (kBase 2) := by
  obtain ⟨g, hg, -⟩ := ha.cone_eq ha' hxa hxa'
  have h₃ : Reads κ Ψ a b x (h' * kLinGroup κ 2 g) := by
    filter_upwards [h₂, hg] with z k1 k2
    rw [k1, k2, mul_smul]
  rw [h₁.unique hxa h₃]
  show h'.1 (kLin _ (kBase 2)) = _
  congr 1
  simp [kBase]

/-- The numbers `x₀(h p₀)`, `β` and `Q(w)` do not see the chart of the target. -/
theorem Reads.numbers_eq {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {a : LiftedChart S} {b b' : LiftedChart S'}
    (hb : Fits B' b) (hb' : Fits B' b') {x : Susp S} {h h' : kGroup κ 2} (hx : x ∈ Ψ.source)
    (hxa : x ∈ (a.kConeChart κ).source) (hxb : Ψ x ∈ (b.kConeChart κ).source) (hxb' : Ψ x ∈ (b'.kConeChart κ).source)
    (h₁ : Reads κ Ψ a b x h) (h₂ : Reads κ Ψ a b' x h') (m : 𝕄) :
    tm h' = tm h ∧ minkB (wv h') (uv h' m) = minkB (wv h) (uv h m) ∧ 𝐐 (wv h') = 𝐐 (wv h) := by
  obtain ⟨g, hg, -⟩ := hb.cone_eq hb' hxb hxb'
  have h₃ : Reads κ Ψ a b' x (kLinGroup κ 2 g * h) := by
    filter_upwards [h₁, (Ψ.continuousAt hx).eventually hg] with z k1 k2
    rw [k2, k1, mul_smul]
  rw [h₂.unique hxa h₃, tm_lin, wv_lin, uv_lin, Causal.Flat.minkB_map g.2.1]
  exact ⟨rfl, rfl, g.2.1 _⟩

theorem Reads.eventually {Ψ : Susp S → Susp S'} {a : LiftedChart S} {b : LiftedChart S'} {x : Susp S} {h : kGroup κ 2}
    (h₁ : Reads κ Ψ a b x h) : ∀ᶠ z in 𝓝 x, Reads κ Ψ a b z h := eventually_eventually_nhds.2 h₁

end Readings

/-! ## 4. The image of the vertex -/

section Vertex

variable {κ : ℝ} {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S}
  {B' : LiftedSingularHSStructure S'}

/-- **A germ of isomorphism of two cones, vertex to vertex**, defined on the ball of radius `ε`, whose image contains
the one of radius `ε'`. -/
structure Germ (κ : ℝ) (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S')
    (Ψ : OpenPartialHomeomorph (Susp S) (Susp S')) (ε ε' : ℝ≥0) : Prop where
  iso : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ
  pos : 0 < ε
  pos' : 0 < ε'
  src : Susp.ball ε ⊆ Ψ.source
  tgt : Susp.ball ε' ⊆ Ψ.target
  vertex : ∀ x ∈ (Susp.O : Set (Susp S)), Ψ x ∈ (Susp.O : Set (Susp S'))
  vertex' : ∀ x ∈ (Susp.O : Set (Susp S')), Ψ.symm x ∈ (Susp.O : Set (Susp S))

theorem isIso_symm {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')}
    (h : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) :
    (B'.kSuspStructure κ).IsIso (B.kSuspStructure κ) Ψ.symm := h.symm

theorem Germ.symm {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {ε ε' : ℝ≥0} (h : Germ κ B B' Ψ ε ε') :
    Germ κ B' B Ψ.symm ε' ε :=
  ⟨isIso_symm h.iso, h.pos', h.pos, h.tgt, h.src, h.vertex', fun x hx => h.vertex x hx⟩

/-- The point `[σ, r]`, for `r` real. -/
def ray (σ : S) (r : ℝ) : Susp S := Susp.mk (σ, r.toNNReal)

theorem continuous_ray (σ : S) : Continuous (ray σ) :=
  Susp.continuous_mk.comp (continuous_const.prodMk continuous_real_toNNReal)

theorem kCone_ray (κ : ℝ) (a : LiftedChart S) (σ : S) {r : ℝ} (hr : 0 ≤ r) :
    (a.kConeChart κ (ray σ r) : KAmb 2) = kStraight κ (r • a.lift σ) := by
  rw [ray, LiftedChart.kConeChart_mk, Real.coe_toNNReal _ hr]

theorem kCone_eq (κ : ℝ) (b : LiftedChart S') (y : Susp S') :
    (b.kConeChart κ y : KAmb 2) = kStraight κ ((y.r : ℝ) • b.lift y.dir) := by
  conv_lhs => rw [← y.mk_dir_r]
  rw [LiftedChart.kConeChart_mk]

variable {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {ε ε' : ℝ≥0}

theorem Germ.ray_mem (h : Germ κ B B' Ψ ε ε') (σ : S) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ε) : ray σ r ∈ Ψ.source :=
  h.src (by
    show r.toNNReal < ε
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1.le]; exact hr.2)

theorem Germ.r_pos (h : Germ κ B B' Ψ ε ε') (σ : S) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ε) : 0 < (Ψ (ray σ r)).r := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := h.vertex' _ h0
  rw [Ψ.left_inv (h.ray_mem σ hr)] at h1
  have h2 : r.toNNReal = 0 := h1
  rw [Real.toNNReal_eq_zero] at h2
  exact absurd hr.1 (not_lt.2 h2)

theorem Germ.dir_notMem (h : Germ κ B B' Ψ ε ε') {σ : S} (hσ : σ ∉ B.sing) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ε) :
    (Ψ (ray σ r)).dir ∉ B'.sing := by
  have h1 := h.iso.1 _ (h.ray_mem σ hr)
  have hp := h.r_pos σ hr
  have h2 : Ψ (ray σ r) ∈ B'.kSuspSing ↔ (Ψ (ray σ r)).dir ∈ B'.sing := by
    conv_lhs => rw [← (Ψ (ray σ r)).mk_dir_r]
    exact B'.mk_mem_kSuspSing_iff hp
  have h3 : ray σ r ∈ B.kSuspSing ↔ σ ∈ B.sing := B.mk_mem_kSuspSing_iff (Real.toNNReal_pos.2 hr.1)
  rw [← h2]
  exact fun h4 => hσ (h3.1 (h1.1 h4))

theorem mem_kCone_source (κ : ℝ) {b : LiftedChart S'} {y : Susp S'} (hy : 0 < y.r) :
    y ∈ (b.kConeChart κ).source ↔ y.dir ∈ b.chart.source := by
  conv_lhs => rw [← y.mk_dir_r]
  exact mem_source_iff κ b hy

/-- At each point of the ray of a regular direction there is a reading. -/
theorem Germ.exists_reads_ray (h : Germ κ B B' Ψ ε ε') {a : LiftedChart S} (ha : Fits B a) {σ : S}
    (hσ : σ ∈ a.chart.source) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ε) :
    ∃ b, Fits B' b ∧ Ψ (ray σ r) ∈ (b.kConeChart κ).source ∧ ∃ g, Reads κ Ψ a b (ray σ r) g := by
  obtain ⟨_, ⟨b, hb, rfl⟩, h1⟩ := mem_support.1 (show (Ψ (ray σ r)).dir ∈ support (LiftedChart.chart '' B'.atlas) by
    rw [B'.support_eq]; exact h.dir_notMem (ha.sub hσ) hr)
  have h2 := (mem_kCone_source κ (h.r_pos σ hr)).2 h1
  exact ⟨b, fits_of_mem hb, h2, exists_reads h.iso ha (fits_of_mem hb) (h.ray_mem σ hr)
    ((mem_source_iff κ a (Real.toNNReal_pos.2 hr.1)).2 hσ) h2⟩

/-- **The numbers of the readings are constant along a ray.** -/
theorem Germ.exists_numbers (h : Germ κ B B' Ψ ε ε') {a : LiftedChart S} (ha : Fits B a) {σ : S}
    (hσ : σ ∈ a.chart.source) : ∃ t β q : ℝ, ∀ r ∈ Ioo (0 : ℝ) ε, ∀ b g, Fits B' b →
      Ψ (ray σ r) ∈ (b.kConeChart κ).source → Reads κ Ψ a b (ray σ r) g →
        tm g = t ∧ minkB (wv g) (uv g (a.lift σ)) = β ∧ 𝐐 (wv g) = q := by
  choose b hb hsb g hg using fun r : Ioo (0 : ℝ) ε => h.exists_reads_ray ha hσ r.2
  have hsa : ∀ r ∈ Ioo (0 : ℝ) ε, ray σ r ∈ (a.kConeChart κ).source := fun r hr =>
    (mem_source_iff κ a (Real.toNNReal_pos.2 hr.1)).2 hσ
  let f : Ioo (0 : ℝ) ε → ℝ × ℝ × ℝ := fun r => (tm (g r), minkB (wv (g r)) (uv (g r) (a.lift σ)), 𝐐 (wv (g r)))
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r₀ => ?_
    have h1 : ∀ᶠ r : Ioo (0 : ℝ) ε in 𝓝 r₀, Reads κ Ψ a (b r₀) (ray σ r) (g r₀) :=
      ((continuous_ray σ).comp continuous_subtype_val).continuousAt.eventually (hg r₀).eventually
    have h2 : ∀ᶠ r : Ioo (0 : ℝ) ε in 𝓝 r₀, Ψ (ray σ r) ∈ ((b r₀).kConeChart κ).source := by
      have h3 : ContinuousAt (fun r : Ioo (0 : ℝ) ε => Ψ (ray σ r)) r₀ :=
        ContinuousAt.comp (f := fun r : Ioo (0 : ℝ) ε => ray σ r) (Ψ.continuousAt (h.ray_mem σ r₀.2))
          ((continuous_ray σ).comp continuous_subtype_val).continuousAt
      exact h3 (((b r₀).kConeChart κ).open_source.mem_nhds (hsb r₀))
    filter_upwards [h1, h2] with r k1 k2
    obtain ⟨e1, e2, e3⟩ := Reads.numbers_eq (hb r₀) (hb r) (h.ray_mem σ r.2) (hsa r r.2) k2 (hsb r) k1
      (hg r) (a.lift σ)
    exact Prod.ext e1 (Prod.ext e2 e3)
  haveI : PreconnectedSpace (Ioo (0 : ℝ) ε) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hε : (ε : ℝ) / 2 ∈ Ioo (0 : ℝ) ε := by
    have := NNReal.coe_pos.2 h.pos; exact ⟨by linarith, by linarith⟩
  refine ⟨(f ⟨_, hε⟩).1, (f ⟨_, hε⟩).2.1, (f ⟨_, hε⟩).2.2, fun r hr b' g' hb' hs' hg' => ?_⟩
  obtain ⟨e1, e2, e0⟩ := Reads.numbers_eq (hb ⟨r, hr⟩) hb' (h.ray_mem σ hr) (hsa r hr) (hsb ⟨r, hr⟩) hs' (hg ⟨r, hr⟩) hg'
    (a.lift σ)
  have e3 := hf.apply_eq_of_preconnectedSpace ⟨r, hr⟩ ⟨_, hε⟩
  have e4 : tm (g ⟨r, hr⟩) = (f ⟨_, hε⟩).1 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) e3
  have e5 : minkB (wv (g ⟨r, hr⟩)) (uv (g ⟨r, hr⟩) (a.lift σ)) = (f ⟨_, hε⟩).2.1 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e3
  have e6 : 𝐐 (wv (g ⟨r, hr⟩)) = (f ⟨_, hε⟩).2.2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e3
  exact ⟨e1.trans e4, e2.trans e5, e0.trans e6⟩

/-- **The image of the vertex is constant on a connected chart of the target.** -/
theorem Germ.exists_base (h : Germ κ B B' Ψ ε ε') {b : LiftedChart S'} (hb : Fits B' b)
    (hbc : IsPreconnected b.chart.source) : ∃ p : KAmb 2, ∀ a x g, Fits B a → x ∈ Ψ.source →
      x ∈ (a.kConeChart κ).source → Ψ x ∈ (b.kConeChart κ).source → (Ψ x).r < ε' → Reads κ Ψ a b x g →
        g.1 (kBase 2) = p := by
  set Y : Set (Susp S') := Susp.mk '' (b.chart.source ×ˢ Ioo 0 ε')
  have hY : IsPreconnected Y := (hbc.prod isPreconnected_Ioo).image _ Susp.continuous_mk.continuousOn
  have hYs : ∀ y ∈ Y, y ∈ (b.kConeChart κ).source ∧ y.r < ε' := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(mem_source_iff κ b hq.2.1).2 hq.1, hq.2.2⟩
  have hex : ∀ y ∈ Y, ∃ a, Fits B a ∧ Ψ.symm y ∈ (a.kConeChart κ).source ∧ ∃ g, Reads κ Ψ a b (Ψ.symm y) g := by
    intro y hy
    obtain ⟨h1, h2⟩ := hYs y hy
    have h3 : y ∈ Ψ.target := h.tgt h2
    have h4 : y ∉ (B'.kSuspStructure κ).sing := fun h' => by
      obtain ⟨b₀, hb₀, hyb₀⟩ := hb.exists_atlas h1
      have : y ∈ support (B'.kSuspStructure κ).atlas := mem_support.2 ⟨_, ⟨b₀, hb₀, rfl⟩, hyb₀⟩
      rw [(B'.kSuspStructure κ).support_eq] at this; exact this h'
    have h5 : Ψ.symm y ∉ (B.kSuspStructure κ).sing := fun h' => h4 ((isIso_symm h.iso).1 y h3 |>.1 h')
    obtain ⟨_, ⟨a, ha, rfl⟩, h6⟩ := (B.kSuspStructure κ).exists_chart h5
    exact ⟨a, fits_of_mem ha, h6, exists_reads h.iso (fits_of_mem ha) hb (Ψ.map_target h3) h6
      (by rw [Ψ.right_inv h3]; exact h1)⟩
  choose a ha hsa g hg using fun y : Y => hex y y.2
  let f : Y → KAmb 2 := fun y => (g y).1 (kBase 2)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ => ?_
    have hc : ContinuousAt (fun y : Y => Ψ.symm y) y₀ :=
      ContinuousAt.comp (f := Subtype.val) (Ψ.continuousAt_symm (h.tgt (hYs y₀ y₀.2).2)) continuousAt_subtype_val
    filter_upwards [hc.eventually (hg y₀).eventually,
      hc (((a y₀).kConeChart κ).open_source.mem_nhds (hsa y₀))] with y k1 k2
    exact (hg y).base_eq (ha y) (ha y₀) (hsa y) k2 k1
  haveI : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.1 hY
  rcases Y.eq_empty_or_nonempty with h0 | ⟨y₁, hy₁⟩
  · refine ⟨0, fun a' x g' _ hx _ hxb hr _ => ?_⟩
    obtain ⟨σ, r, hr0, hσ, he⟩ := exists_mk_of_mem hxb
    have : Ψ x ∈ Y := ⟨(σ, r), ⟨hσ, hr0, by rw [he] at hr; exact hr⟩, he.symm⟩
    rw [h0] at this; exact this.elim
  · refine ⟨f ⟨y₁, hy₁⟩, fun a' x g' ha' hx hxa hxb hr hg' => ?_⟩
    obtain ⟨σ, r, hr0, hσ, he⟩ := exists_mk_of_mem hxb
    have hy : Ψ x ∈ Y := ⟨(σ, r), ⟨hσ, hr0, by rw [he] at hr; exact hr⟩, he.symm⟩
    have e : Ψ.symm (Ψ x) = x := Ψ.left_inv hx
    have h1 := hg ⟨Ψ x, hy⟩
    have h2 := hsa ⟨Ψ x, hy⟩
    simp only [e] at h1 h2
    rw [hg'.base_eq ha' (ha ⟨Ψ x, hy⟩) hxa h2 h1]
    exact hf.apply_eq_of_preconnectedSpace ⟨_, hy⟩ ⟨_, hy₁⟩

/-- **One reading goes on along a ray** as long as it stays in the image of the chart. -/
theorem Germ.continue_reads [T2Space S'] (h : Germ κ B B' Ψ ε ε') {a : LiftedChart S} (ha : Fits B a)
    {b : LiftedChart S'} (hb : Fits B' b) {σ : S} (hσ : σ ∈ a.chart.source) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) ε)
    {g : kGroup κ 2} (hs : Ψ (ray σ ρ) ∈ (b.kConeChart κ).source) (hg : Reads κ Ψ a b (ray σ ρ) g)
    (ht : ∀ r ∈ Ioc 0 ρ, g • a.kConeChart κ (ray σ r) ∈ (b.kConeChart κ).target) :
    ∀ r ∈ Ioc 0 ρ, Ψ (ray σ r) ∈ (b.kConeChart κ).source ∧ Reads κ Ψ a b (ray σ r) g := by
  have hsub : ∀ r ∈ Ioc 0 ρ, r ∈ Ioo (0 : ℝ) ε := fun r hr => ⟨hr.1, hr.2.trans_lt hρ.2⟩
  have hsa : ∀ r ∈ Ioo (0 : ℝ) ε, ray σ r ∈ (a.kConeChart κ).source := fun r hr =>
    (mem_source_iff κ a (Real.toNNReal_pos.2 hr.1)).2 hσ
  have hcΨ : ∀ r ∈ Ioo (0 : ℝ) ε, ContinuousAt (fun r => Ψ (ray σ r)) r := fun r hr =>
    ContinuousAt.comp (f := ray σ) (Ψ.continuousAt (h.ray_mem σ hr)) (continuous_ray σ).continuousAt
  set u : Set ℝ := {r | r ∈ Ioo (0 : ℝ) ε ∧ Ψ (ray σ r) ∈ (b.kConeChart κ).source ∧ Reads κ Ψ a b (ray σ r) g}
  have hu : IsOpen u := isOpen_iff_mem_nhds.2 fun r hr => by
    filter_upwards [isOpen_Ioo.mem_nhds hr.1, hcΨ r hr.1 ((b.kConeChart κ).open_source.mem_nhds hr.2.1),
      (continuous_ray σ).continuousAt.eventually hr.2.2.eventually] with r' k1 k2 k3
    exact ⟨k1, k2, k3⟩
  have key : Ioc 0 ρ ⊆ u := by
    refine isPreconnected_Ioc.subset_of_closure_inter_subset hu ⟨ρ, ⟨hρ.1, le_rfl⟩, hρ, hs, hg⟩ ?_
    rintro r ⟨hr, hrI⟩
    have hrε := hsub r hrI
    have hfr : ∃ᶠ r' in 𝓝 r, r' ∈ u := mem_closure_iff_frequently.1 hr
    have hq := ht r hrI
    -- the limit of `Ψ` along the ray
    have c1 : Tendsto (fun r' => (b.kConeChart κ).symm (g • a.kConeChart κ (ray σ r'))) (𝓝 r)
        (𝓝 ((b.kConeChart κ).symm (g • a.kConeChart κ (ray σ r)))) := by
      have k1 : ContinuousAt (fun r' => a.kConeChart κ (ray σ r')) r :=
        ContinuousAt.comp (f := ray σ) ((a.kConeChart κ).continuousAt (hsa r hrε)) (continuous_ray σ).continuousAt
      exact ((b.kConeChart κ).continuousAt_symm hq).tendsto.comp (k1.const_smul g)
    have e1 : Ψ (ray σ r) = (b.kConeChart κ).symm (g • a.kConeChart κ (ray σ r)) := by
      refine tendsto_nhds_unique_of_frequently_eq (hcΨ r hrε) c1 (hfr.mono fun r' hr' => ?_)
      rw [← hr'.2.2.self_of_nhds, (b.kConeChart κ).left_inv hr'.2.1]
    have h1 : Ψ (ray σ r) ∈ (b.kConeChart κ).source := by rw [e1]; exact (b.kConeChart κ).map_target hq
    obtain ⟨g', hg'⟩ := exists_reads h.iso ha hb (h.ray_mem σ hrε) (hsa r hrε) h1
    obtain ⟨r', hr', k⟩ := (hfr.and_eventually ((continuous_ray σ).continuousAt.eventually hg'.eventually)).exists
    have := hr'.2.2.unique (hsa r' hr'.1) k
    exact ⟨hrε, h1, this ▸ hg'⟩
  exact fun r hr => (key hr).2

/-- The image of a cone chart contains the vectors over its directions. -/
theorem mem_target_of {b : LiftedChart S'} {q : kModel κ 2} (h1 : -1 < (q : KAmb 2).1) {σ : S'} (hσ : σ ∈ b.chart.source)
    {l : ℝ} (hl : 0 < l) (h2 : (q : KAmb 2).2 = l • b.lift σ) : q ∈ (b.kConeChart κ).target := by
  have hE : (q : KAmb 2) ∈ kE κ 2 := ⟨q.2, h1⟩
  have hc : 0 < 2 / (1 + min (q : KAmb 2).1 1) := div_pos two_pos (one_add_min_pos h1)
  have hpos : 0 < 2 / (1 + min (q : KAmb 2).1 1) * l := mul_pos hc hl
  have e : q = b.kConeChart κ (ray σ (2 / (1 + min (q : KAmb 2).1 1) * l)) := by
    refine Subtype.ext ?_
    rw [kCone_ray κ b σ hpos.le, mul_smul, ← h2]
    exact (kStraight_kStraightInv hE).symm
  rw [e]
  exact (b.kConeChart κ).map_source ((mem_source_iff κ b (Real.toNNReal_pos.2 hpos)).2 hσ)

end Vertex

/-! ## 5. The vertex goes to the vertex, in every chart -/

section Limit

variable {κ : ℝ} {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S}
  {B' : LiftedSingularHSStructure S'} {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {ε ε' : ℝ≥0}

/-- What is known along a ray which goes to the vertex: a good chart, and one image `p` of the vertex. -/
structure Along (κ : ℝ) (B' : LiftedSingularHSStructure S') (Ψ : Susp S → Susp S') (ε : ℝ≥0) (a : LiftedChart S) (σ : S)
    (𝒰 : Ultrafilter ℝ) (b : LiftedChart S') (x₀ : 𝕄) (p : KAmb 2) : Prop where
  le : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0
  fits : Fits B' b
  bdd : ∃ C, ∀ σ' ∈ b.chart.source, ‖b.lift σ'‖ ≤ C
  ne : x₀ ≠ 0
  lim : Tendsto (fun r => b.lift (Ψ (ray σ r)).dir) 𝒰 (𝓝 x₀)
  rad : Tendsto (fun r => ((Ψ (ray σ r)).r : ℝ)) 𝒰 (𝓝 0)
  ev : ∀ᶠ r in (𝒰 : Filter ℝ), r ∈ Ioo (0 : ℝ) ε ∧ 0 < (Ψ (ray σ r)).r ∧ (Ψ (ray σ r)).dir ∈ b.chart.source ∧
    (∀ α γ : ℝ, 0 ≤ α → 0 < γ → ∃ σ' ∈ b.chart.source, ∃ l : ℝ, 0 < l ∧
      α • x₀ + γ • b.lift (Ψ (ray σ r)).dir = l • b.lift σ') ∧ ∃ g, Reads κ Ψ a b (ray σ r) g ∧ g.1 (kBase 2) = p

theorem Germ.exists_along [CompactSpace S'] (h : Germ κ B B' Ψ ε ε') (hB' : IsLiftedSingularHSSurface S' B')
    {a : LiftedChart S} (ha : Fits B a) {σ : S} (hσ : σ ∈ a.chart.source) :
    ∃ 𝒰 b x₀ p, Along κ B' Ψ ε a σ 𝒰 b x₀ p := by
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (𝓝[>] (0 : ℝ))
  set 𝒱 : Ultrafilter S' := 𝒰.map fun r => (Ψ (ray σ r)).dir
  have hε : ∀ᶠ r in (𝒰 : Filter ℝ), r ∈ Ioo (0 : ℝ) ε := h𝒰 (Ioo_mem_nhdsGT (NNReal.coe_pos.2 h.pos))
  obtain ⟨s, -, hs⟩ := (isCompact_univ (X := S')).ultrafilter_le_nhds 𝒱 (by simp)
  have hreg : ∀ᶠ σ' in (𝒱 : Filter S'), σ' ∉ B'.sing :=
    Filter.eventually_map.2 (hε.mono fun r hr => h.dir_notMem (ha.sub hσ) hr)
  obtain ⟨b, x₀, hbF, hbc, hbm, hbd, hx₀, hbl, hst⟩ := exists_good hB' hs hreg
  obtain ⟨p, hp⟩ := h.exists_base hbF hbc
  have hrad : Tendsto (fun r => (Ψ (ray σ r)).r) 𝒰 (𝓝 0) := by
    have h0 : ray σ 0 ∈ (Susp.O : Set (Susp S)) := by show (0 : ℝ).toNNReal = 0; simp
    have h1 : ContinuousAt (fun r => (Ψ (ray σ r)).r) 0 :=
      Susp.continuous_r.continuousAt.comp (ContinuousAt.comp (f := ray σ)
        (Ψ.continuousAt (h.src (Susp.O_subset_ball h.pos h0))) (continuous_ray σ).continuousAt)
    have h2 : (Ψ (ray σ 0)).r = 0 := h.vertex _ h0
    have h3 := h1.tendsto
    rw [h2] at h3
    exact h3.mono_left (h𝒰.trans nhdsWithin_le_nhds)
  refine ⟨𝒰, b, x₀, p, h𝒰, hbF, hbd, hx₀, hbl, by simpa using (NNReal.tendsto_coe.2 hrad), ?_⟩
  filter_upwards [hε, Filter.eventually_map.1 hst, hbm, hrad (Iio_mem_nhds h.pos')] with r k1 k2 k3 k4
  have k5 := h.r_pos σ k1
  have k6 : Ψ (ray σ r) ∈ (b.kConeChart κ).source := (mem_kCone_source κ k5).2 k3
  have k7 := (mem_source_iff κ a (Real.toNNReal_pos.2 k1.1)).2 hσ
  obtain ⟨g, hg⟩ := exists_reads h.iso ha hbF (h.ray_mem σ k1) k7 k6
  exact ⟨k1, k5, k3, k2, g, hg, hp a _ g ha (h.ray_mem σ k1) k7 k6 k4 hg⟩

/-- The equality of the developments, in `ℝ × ℝ^{1,2}`. -/
theorem reads_eq {Ψ : Susp S → Susp S'} {a : LiftedChart S} {b : LiftedChart S'} {σ : S} {r : ℝ} (hr : 0 ≤ r)
    {g : kGroup κ 2} (hg : Reads κ Ψ a b (ray σ r) g) :
    kStraight κ (((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir) = g.1 (kStraight κ (r • a.lift σ)) := by
  have h1 : (b.kConeChart κ (Ψ (ray σ r)) : KAmb 2) = ((g • a.kConeChart κ (ray σ r) : kModel κ 2) : KAmb 2) :=
    congrArg Subtype.val hg.self_of_nhds
  rw [kCone_eq] at h1
  rw [h1]
  show g.1 (a.kConeChart κ (ray σ r) : KAmb 2) = _
  rw [kCone_ray κ a σ hr]

theorem kStraight_zero (κ : ℝ) : kStraight κ (0 : 𝕄) = kBase 2 := by
  have := kStraightInv_kStraight κ (0 : 𝕄)
  have h1 := (kStraightInv_eq_zero_iff (kStraight_mem_kE κ (0 : 𝕄))).1 this
  exact h1

/-- The image `p` of the vertex has `p = (1, w)` with `Q(w) = 0`. -/
theorem Along.null (h : Germ κ B B' Ψ ε ε') {a : LiftedChart S} (ha : Fits B a) {σ : S} (hσ : σ ∈ a.chart.source)
    {𝒰 : Ultrafilter ℝ} {b : LiftedChart S'} {x₀ : 𝕄} {p : KAmb 2} (H : Along κ B' Ψ ε a σ 𝒰 b x₀ p) :
    p.1 = 1 ∧ 𝐐 p.2 = 0 := by
  obtain ⟨t, β, q, hnum⟩ := h.exists_numbers ha hσ
  have hr0 : Tendsto (fun r : ℝ => r) 𝒰 (𝓝 0) := H.le.trans nhdsWithin_le_nhds
  -- `Ξ(r' x) → p₀`, `X → 1`, `M r → 0`
  have hy : Tendsto (fun r => ((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir) 𝒰 (𝓝 0) := by
    have := H.rad.smul H.lim; rwa [zero_smul] at this
  have hΞ : Tendsto (fun r => kStraight κ (((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir)) 𝒰 (𝓝 (kBase 2)) := by
    have := ((continuous_kStraight κ).tendsto (0 : 𝕄)).comp hy
    rwa [kStraight_zero] at this
  have hqV : Tendsto (fun r : ℝ => κ * 𝐐 (r • a.lift σ)) 𝒰 (𝓝 0) := by
    have h1 : Continuous fun r : ℝ => κ * (r ^ 2 * 𝐐 (a.lift σ)) := by fun_prop
    have h2 := (h1.tendsto 0).comp hr0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at h2
    exact h2.congr fun r => by simp [Causal.Flat.minkQ_smul]
  have hX : Tendsto (fun r : ℝ => kStrX (κ * 𝐐 (r • a.lift σ))) 𝒰 (𝓝 1) := by
    have := (continuous_kStrX.tendsto 0).comp hqV
    rwa [show kStrX 0 = 1 by rw [kStrX_of_nonpos le_rfl]; simp] at this
  have hM : Tendsto (fun r : ℝ => kStrM (κ * 𝐐 (r • a.lift σ)) * r) 𝒰 (𝓝 0) := by
    have := ((continuous_kStrM.tendsto 0).comp hqV).mul hr0
    rwa [mul_zero] at this
  have hE : ∀ᶠ r in (𝒰 : Filter ℝ), ∃ g : kGroup κ 2, g.1 (kBase 2) = p ∧
      minkB (wv g) (uv g (a.lift σ)) = β ∧
      kStraight κ (((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir) = g.1 (kStraight κ (r • a.lift σ)) := by
    filter_upwards [H.ev] with r hr
    obtain ⟨k1, k5, k3, -, g, hg, hp⟩ := hr
    exact ⟨g, hp, (hnum r k1 b g H.fits ((mem_kCone_source κ k5).2 k3) hg).2.1, reads_eq k1.1.le hg⟩
  have h1 : p.1 = 1 := by
    have c1 : Tendsto (fun r => kPolar κ (kStraight κ (((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir)) p) 𝒰
        (𝓝 (kPolar κ (kBase 2) p)) := by
      have hc : Continuous fun y : KAmb 2 => kPolar κ y p := by
        unfold kPolar Causal.Flat.minkB; fun_prop
      exact (hc.tendsto _).comp hΞ
    rw [kPolar_kBase] at c1
    refine tendsto_nhds_unique c1 (hX.congr' ?_)
    filter_upwards [hE] with r hr
    obtain ⟨g, hp, -, he⟩ := hr
    rw [he, ← hp, polar_h]
    simp [kPolar, kBase, kStraight, Causal.Flat.minkB]
  refine ⟨h1, ?_⟩
  have c2 : Tendsto (fun r => minkB p.2 (kStraight κ (((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir)).2) 𝒰 (𝓝 0) := by
    have hc : Continuous fun y : KAmb 2 => minkB p.2 y.2 := by
      unfold Causal.Flat.minkB; fun_prop
    have := (hc.tendsto _).comp hΞ
    rwa [show minkB p.2 (kBase 2).2 = 0 by simp [kBase, Causal.Flat.minkB]] at this
  have c3 : Tendsto (fun r : ℝ => kStrX (κ * 𝐐 (r • a.lift σ)) * 𝐐 p.2 + kStrM (κ * 𝐐 (r • a.lift σ)) * r * β) 𝒰
      (𝓝 (1 * 𝐐 p.2 + 0 * β)) := (hX.mul_const _).add (hM.mul_const _)
  rw [one_mul, zero_mul, add_zero] at c3
  refine (tendsto_nhds_unique c2 (c3.congr' ?_)).symm
  filter_upwards [hE] with r hr
  obtain ⟨g, hp, hβ, he⟩ := hr
  rw [he, h_kStraight, hp, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, Causal.Flat.minkB_add_right,
    Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB]
  have e : p.2 = wv g := by rw [← hp]; rfl
  rw [show (g.1 ((0 : ℝ), a.lift σ)).2 = uv g (a.lift σ) from rfl, e, hβ]

/-- **`β` is not negative.** Otherwise the vertex would go, along the ray, to a light-like direction `[w]` of `S'`
which the image of the ray reaches in one chart; and then `r' V'` would have the limit `w ≠ 0`, and `0`. -/
theorem Germ.not_neg [CompactSpace S'] [T2Space S'] (h : Germ κ B B' Ψ ε ε') (hB' : IsLiftedSingularHSSurface S' B')
    {a : LiftedChart S} (ha : Fits B a) {σ : S} (hσ : σ ∈ a.chart.source) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) ε)
    {b₁ : LiftedChart S'} (hb₁ : Fits B' b₁) (hs₁ : Ψ (ray σ r₁) ∈ (b₁.kConeChart κ).source) {g₁ : kGroup κ 2}
    (hg₁ : Reads κ Ψ a b₁ (ray σ r₁) g₁) : 0 ≤ minkB (wv g₁) (uv g₁ (a.lift σ)) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨t, β, q, hnum⟩ := h.exists_numbers ha hσ
  have hβ : β < 0 := by rw [← (hnum r₁ hr₁ b₁ g₁ hb₁ hs₁ hg₁).2.1]; exact hneg
  obtain ⟨𝒰, b, x₀, p, H⟩ := h.exists_along hB' ha hσ
  obtain ⟨hp1, hpQ⟩ := H.null h ha hσ
  set w := p.2 with hw
  set V := a.lift σ
  have hr0 : Tendsto (fun r : ℝ => r) 𝒰 (𝓝 0) := H.le.trans nhdsWithin_le_nhds
  set X : ℝ → ℝ := fun r => kStrX (κ * 𝐐 (r • V))
  set M : ℝ → ℝ := fun r => kStrM (κ * 𝐐 (r • V))
  have hMpos : ∀ r, 0 < M r := fun r => kStrM_pos _
  have cV : Continuous fun r : ℝ => κ * 𝐐 (r • V) := by
    have h1 : Continuous fun r : ℝ => κ * (r ^ 2 * 𝐐 V) := by fun_prop
    exact h1.congr fun r => by rw [Causal.Flat.minkQ_smul]
  have cX : Continuous X := continuous_kStrX.comp cV
  have cM : Continuous M := continuous_kStrM.comp cV
  have X0 : X 0 = 1 := by simp [X, Causal.Flat.minkQ, kStrX]
  -- the readings along `𝒰`
  have hE : ∀ᶠ r in (𝒰 : Filter ℝ), ∃ g : kGroup κ 2, Reads κ Ψ a b (ray σ r) g ∧ tm g = 1 ∧ wv g = w ∧
      minkB w (uv g V) = β := by
    filter_upwards [H.ev] with r hr
    obtain ⟨k1, k5, k3, -, g, hg, hp⟩ := hr
    have e1 : tm g = 1 := by rw [← hp1, ← hp]; rfl
    have e2 : wv g = w := by rw [hw, ← hp]; rfl
    exact ⟨g, hg, e1, e2, e2 ▸ (hnum r k1 b g H.fits ((mem_kCone_source κ k5).2 k3) hg).2.1⟩
  have hw0 : w ≠ 0 := by
    obtain ⟨r, g, -, -, -, hg⟩ := hE.exists
    intro h0; rw [h0, Causal.Flat.minkB_zero_left] at hg; exact hβ.ne hg.symm
  -- the vector equation `M' r' x = X w + M r u`
  set R : ℝ → ℝ := fun r => ((Ψ (ray σ r)).r : ℝ)
  set x : ℝ → 𝕄 := fun r => b.lift (Ψ (ray σ r)).dir
  set M' : ℝ → ℝ := fun r => kStrM (κ * 𝐐 (R r • x r))
  have hM'pos : ∀ r, 0 < M' r := fun r => kStrM_pos _
  have hveq : ∀ r ∈ Ioo (0 : ℝ) ε, ∀ g, Reads κ Ψ a b (ray σ r) g → wv g = w →
      (M' r * R r) • x r = X r • w + (M r * r) • uv g V := by
    intro r hr g hg e2
    have h1 := congrArg Prod.snd (reads_eq hr.1.le hg)
    rw [h_kStraight, Prod.snd_add, Prod.smul_snd, Prod.smul_snd] at h1
    have h2 : (kStraight κ (R r • x r)).2 = M' r • (R r • x r) := rfl
    rw [mul_smul, ← h2]
    rw [show X r • w = X r • (g.1 (kBase 2)).2 by rw [← e2]; rfl]
    exact h1
  have hB1 : ∀ᶠ r in (𝒰 : Filter ℝ), 0 < r ∧ 0 < R r ∧ M' r * R r * minkB (x r) w = M r * r * β ∧
      (M' r * R r) ^ 2 * 𝐐 (x r) = M r * r * (2 * X r * β + M r * r * (𝐐 V - κ * β ^ 2)) := by
    filter_upwards [hE, H.ev] with r hr k
    obtain ⟨g, hg, e1, e2, e3⟩ := hr
    have he := hveq r k.1 g hg e2
    refine ⟨k.1.1, NNReal.coe_pos.2 k.2.1, ?_, ?_⟩
    · have h2 : minkB ((M' r * R r) • x r) w = minkB (X r • w + (M r * r) • uv g V) w := by rw [he]
      rw [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
        Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hpQ, Causal.Flat.minkB_comm (uv g V), e3] at h2
      linarith
    · have h2 := congrArg (Causal.Flat.minkQ (d := 2)) he
      rw [Causal.Flat.minkQ_smul, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
        Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hpQ, minkQ_uv g e1, e2, e3] at h2
      rw [h2]; ring
  have hXl : Tendsto X 𝒰 (𝓝 1) := by rw [← X0]; exact (cX.tendsto 0).comp hr0
  have hMl : Tendsto (fun r => M r * r) 𝒰 (𝓝 0) := by
    have := ((cM.tendsto 0).comp hr0).mul hr0; rwa [mul_zero] at this
  have hyl : Tendsto (fun r => R r • x r) 𝒰 (𝓝 0) := by
    have := H.rad.smul H.lim; rwa [zero_smul] at this
  have hM'l : Tendsto M' 𝒰 (𝓝 (kStrM 0)) := by
    have hc : Continuous fun y : 𝕄 => kStrM (κ * 𝐐 y) :=
      continuous_kStrM.comp (continuous_const.mul Causal.Flat.continuous_minkQ)
    have := (hc.tendsto 0).comp hyl
    rwa [show κ * 𝐐 (0 : 𝕄) = 0 by simp [Causal.Flat.minkQ]] at this
  have hBl : Tendsto (fun r => minkB (x r) w) 𝒰 (𝓝 (minkB x₀ w)) := by
    have hc : Continuous fun y : 𝕄 => minkB y w := by unfold Causal.Flat.minkB; fun_prop
    exact (hc.tendsto _).comp H.lim
  have hQl : Tendsto (fun r => 𝐐 (x r)) 𝒰 (𝓝 (𝐐 x₀)) := (Causal.Flat.continuous_minkQ.tendsto _).comp H.lim
  -- the limit `x₀` is orthogonal to `w`
  have hx₀B : minkB x₀ w = 0 := by
    have l1 : Tendsto (fun r => M' r * R r * 𝐐 (x r)) 𝒰 (𝓝 (kStrM 0 * 0 * 𝐐 x₀)) := (hM'l.mul H.rad).mul hQl
    have l2 : Tendsto (fun r => minkB (x r) w * (2 * X r + M r * r * ((𝐐 V - κ * β ^ 2) / β))) 𝒰
        (𝓝 (minkB x₀ w * (2 * 1 + 0 * ((𝐐 V - κ * β ^ 2) / β)))) :=
      hBl.mul ((hXl.const_mul 2).add (hMl.mul_const _))
    have l3 := tendsto_nhds_unique l1 (l2.congr' (by
      filter_upwards [hB1] with r hr
      obtain ⟨k0, k1, k2, k3⟩ := hr
      have k4 : 0 < M' r * R r := mul_pos (hM'pos r) k1
      have k5 : minkB (x r) w = M r * r * β / (M' r * R r) := by rw [eq_div_iff k4.ne']; linarith
      rw [k5]
      have hβ' : β * ((𝐐 V - κ * β ^ 2) / β) = 𝐐 V - κ * β ^ 2 := mul_div_cancel₀ _ hβ.ne
      rw [div_mul_eq_mul_div, div_eq_iff k4.ne']
      linear_combination (M r * r) * (M r * r) * hβ' - k3))
    simp at l3; exact l3
  have hx₀Q : 𝐐 x₀ ≤ 0 := by
    refine le_of_tendsto hQl ?_
    have l1 : Tendsto (fun r => 2 * X r * β + M r * r * (𝐐 V - κ * β ^ 2)) 𝒰 (𝓝 (2 * 1 * β + 0 * (𝐐 V - κ * β ^ 2))) :=
      ((hXl.const_mul 2).mul_const β).add (hMl.mul_const _)
    have l2 := l1.eventually (gt_mem_nhds (show 2 * 1 * β + 0 * (𝐐 V - κ * β ^ 2) < 0 by linarith))
    filter_upwards [hB1, l2] with r hr k
    obtain ⟨k0, k1, k2, k3⟩ := hr
    have k4 : 0 < M' r * R r := mul_pos (hM'pos r) k1
    have k5 : 0 < M r * r := mul_pos (hMpos r) k0
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (pow_pos k4 2) hc, mul_neg_of_pos_of_neg k5 k]
  obtain ⟨α, hα, hw1⟩ := eq_smul_of_null hw0 hpQ hx₀B hx₀Q
  -- it is on the same side as `w`
  have hα0 : 0 < α := by
    have l1 : Tendsto (fun r => (x r).1 * w.1) 𝒰 (𝓝 (x₀.1 * w.1)) :=
      ((continuous_fst.tendsto _).comp H.lim).mul_const _
    have l2 : 0 ≤ x₀.1 * w.1 := by
      refine ge_of_tendsto l1 ?_
      have l3 : Tendsto (fun r => 2 * X r * β + M r * r * (𝐐 V - κ * β ^ 2)) 𝒰 (𝓝 (2 * 1 * β + 0 * (𝐐 V - κ * β ^ 2))) :=
        ((hXl.const_mul 2).mul_const β).add (hMl.mul_const _)
      have l4 := l3.eventually (gt_mem_nhds (show 2 * 1 * β + 0 * (𝐐 V - κ * β ^ 2) < 0 by linarith))
      filter_upwards [hB1, l4] with r hr k
      obtain ⟨k0, k1, k2, k3⟩ := hr
      have k4 : 0 < M' r * R r := mul_pos (hM'pos r) k1
      have k5 : 0 < M r * r := mul_pos (hMpos r) k0
      refine (same_time hpQ ?_ ?_).le
      · by_contra hc; push Not at hc
        nlinarith [mul_nonneg (pow_pos k4 2).le hc, mul_neg_of_pos_of_neg k5 k]
      · by_contra hc; push Not at hc
        nlinarith [mul_nonneg k4.le hc, mul_neg_of_pos_of_neg k5 hβ]
    rw [hα, Prod.smul_fst, smul_eq_mul, mul_assoc] at l2
    have l3 : 0 < w.1 * w.1 := mul_self_pos.2 hw1
    refine lt_of_le_of_ne (le_of_mul_le_mul_right (by rw [zero_mul]; exact l2) l3) fun h0 => H.ne ?_
    rw [hα, ← h0, zero_smul]
  -- near `0` the first coordinate stays `> -1`
  have hfst : ∀ᶠ r in 𝓝 (0 : ℝ), -1 < X r - κ * (M r * r * β) := by
    have hc : Continuous fun r => X r - κ * (M r * r * β) :=
      cX.sub (continuous_const.mul ((cM.mul continuous_id).mul continuous_const))
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    show -1 < X 0 - κ * (M 0 * 0 * β)
    rw [X0]; norm_num
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 hfst
  have hsm : ∀ᶠ r in (𝒰 : Filter ℝ), dist r 0 < η := hr0.eventually (Metric.ball_mem_nhds 0 hη)
  obtain ⟨ρ, ⟨g, hg, e1, e2, e3⟩, hev, hρη, hB2⟩ := (hE.and (H.ev.and (hsm.and hB1))).exists
  obtain ⟨k1, k5, k3, kst, -⟩ := hev
  have hρη' : ρ < η := by
    rwa [dist_zero_right, Real.norm_of_nonneg k1.1.le] at hρη
  have hsρ : Ψ (ray σ ρ) ∈ (b.kConeChart κ).source := (mem_kCone_source κ k5).2 k3
  have htarget : ∀ r ∈ Ioc 0 ρ, g • a.kConeChart κ (ray σ r) ∈ (b.kConeChart κ).target := by
    intro r hr
    have eq : ((g • a.kConeChart κ (ray σ r) : kModel κ 2) : KAmb 2) = X r • g.1 (kBase 2) + (M r * r) • g.1 ((0 : ℝ), V) := by
      show g.1 (a.kConeChart κ (ray σ r) : KAmb 2) = _
      rw [kCone_ray κ a σ hr.1.le, h_kStraight]
    have h1 : -1 < ((g • a.kConeChart κ (ray σ r) : kModel κ 2) : KAmb 2).1 := by
      rw [eq, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, fst_h g e1, e2, e3]
      change -1 < X r * tm g + M r * r * -(κ * β)
      rw [e1]
      have := hηP (show dist r 0 < η by rw [dist_zero_right, Real.norm_of_nonneg hr.1.le]; exact hr.2.trans_lt hρη')
      linarith
    have h2 : ((g • a.kConeChart κ (ray σ r) : kModel κ 2) : KAmb 2).2 = X r • w + (M r * r) • uv g V := by
      rw [eq, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, ← e2]; rfl
    have hKρ : 0 < M ρ * ρ := mul_pos (hMpos ρ) k1.1
    have hKr : 0 < M r * r := mul_pos (hMpos r) hr.1
    have hL : 0 < M' ρ * R ρ := mul_pos (hM'pos ρ) hB2.2.1
    have hmono := straight_mono κ V hr.1 hr.2
    change X ρ * (M r * r) ≤ X r * (M ρ * ρ) at hmono
    -- a positive combination of `x₀` and of the point at `ρ`
    obtain ⟨σ', hσ', l, hl, he⟩ := kst ((X r - X ρ * (M r * r) / (M ρ * ρ)) / α) (M r * r / (M ρ * ρ) * (M' ρ * R ρ))
      (div_nonneg (sub_nonneg.2 (by rw [div_le_iff₀ hKρ]; exact hmono)) hα0.le) (by positivity)
    refine mem_target_of h1 hσ' hl ?_
    rw [h2, ← he]
    change _ = _ + (M r * r / (M ρ * ρ) * (M' ρ * R ρ)) • x ρ
    rw [mul_smul (M r * r / (M ρ * ρ)), hveq ρ k1 g hg e2, hα, smul_smul, div_mul_cancel₀ _ hα0.ne', smul_add,
      smul_smul, smul_smul, ← add_assoc, ← add_smul, div_mul_cancel₀ _ hKρ.ne']
    congr 2
    ring
  have hcont := h.continue_reads ha H.fits hσ k1 hsρ hg htarget
  -- the two limits
  obtain ⟨C, hC⟩ := H.bdd
  have hsmall : ∀ᶠ r in (𝒰 : Filter ℝ), r ∈ Ioc 0 ρ :=
    H.le (Ioc_mem_nhdsGT k1.1)
  have l1 : Tendsto (fun r : ℝ => g.1 (kStraight κ (r • V))) (𝒰 : Filter ℝ) (𝓝 (g.1 (kBase 2))) := by
    have hc : Continuous fun r : ℝ => g.1 (kStraight κ (r • V)) :=
      (LinearMap.continuous_of_finiteDimensional (g.1 : KAmb 2 →ₗ[ℝ] KAmb 2)).comp
        ((continuous_kStraight κ).comp (continuous_id.smul continuous_const))
    have := (hc.tendsto 0).comp hr0
    rwa [zero_smul, kStraight_zero] at this
  have l2 : Tendsto (fun r : ℝ => g.1 (kStraight κ (r • V))) (𝒰 : Filter ℝ) (𝓝 (kBase 2)) := by
    have h3 := ((continuous_kStraight κ).tendsto (0 : 𝕄)).comp hyl
    rw [kStraight_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hsmall] with r hr
    exact reads_eq hr.1.le (hcont r hr).2
  have h4 := tendsto_nhds_unique l1 l2
  refine hw0 ?_
  rw [← e2, wv, h4]; rfl

end Limit

/-! ## 6. The isomorphism is conical, and comes from the surfaces -/

section Main

variable {κ : ℝ} {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S}
  {B' : LiftedSingularHSStructure S'} {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {ε ε' : ℝ≥0}

/-- The linear form `m ↦ β`, as a linear map. -/
def betaL (g : kGroup κ 2) : 𝕄 →ₗ[ℝ] ℝ where
  toFun m := minkB (wv g) (uv g m)
  map_add' m n := by
    have : uv g (m + n) = uv g m + uv g n := by
      have h1 : ((0 : ℝ), m + n) = ((0 : ℝ), m) + ((0 : ℝ), n) := by simp
      rw [uv, h1, map_add]; rfl
    rw [this, Causal.Flat.minkB_add_right]
  map_smul' c m := by
    have : uv g (c • m) = c • uv g m := by
      have h1 : ((0 : ℝ), c • m) = c • ((0 : ℝ), m) := by simp
      rw [uv, h1, map_smul]; rfl
    rw [this, Causal.Flat.minkB_smul_right]; rfl

/-- **The vertex goes to the vertex in every reading**: `h p₀ = p₀`. -/
theorem Germ.base_eq [CompactSpace S] [CompactSpace S'] [T2Space S] [T2Space S'] (h : Germ κ B B' Ψ ε ε')
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') {a : LiftedChart S} (ha : Fits B a)
    {σ : S} (hσ : σ ∈ a.chart.source) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ε) (hr' : (Ψ (ray σ r)).r < ε') {b : LiftedChart S'}
    (hb : Fits B' b) (hs : Ψ (ray σ r) ∈ (b.kConeChart κ).source) {g : kGroup κ 2} (hg : Reads κ Ψ a b (ray σ r) g) :
    g.1 (kBase 2) = kBase 2 := by
  -- `h p₀ = (1, w)`, `Q(w) = 0`
  have h1 : tm g = 1 ∧ 𝐐 (wv g) = 0 := by
    obtain ⟨t, β, q, hnum⟩ := h.exists_numbers ha hσ
    obtain ⟨𝒰, b₀, x₀, p, H⟩ := h.exists_along hB' ha hσ
    obtain ⟨hp1, hpQ⟩ := H.null h ha hσ
    obtain ⟨r₀, k1, k5, k3, -, g₀, hg₀, hp⟩ := H.ev.exists
    have e0 := hnum r₀ k1 b₀ g₀ H.fits ((mem_kCone_source κ k5).2 k3) hg₀
    have e1 := hnum r hr b g hb hs hg
    rw [← hp] at hp1 hpQ
    exact ⟨(e1.1.trans e0.1.symm).trans hp1, (e1.2.2.trans e0.2.2.symm).trans hpQ⟩
  by_contra hne
  have hw : wv g ≠ 0 := fun h0 => hne (Prod.ext h1.1 h0)
  -- `β = 0` for every direction near `σ`
  have hzero : ∀ τ ∈ a.chart.source, ∀ s ∈ Ioo (0 : ℝ) ε, (Ψ (ray τ s)).r < ε' → Ψ (ray τ s) ∈ (b.kConeChart κ).source →
      Reads κ Ψ a b (ray τ s) g → betaL g (a.lift τ) = 0 := by
    intro τ hτ s hs0 hs' hsb hgs
    refine le_antisymm ?_ (h.not_neg hB' ha hτ hs0 hb hsb hgs)
    by_contra hc
    push Not at hc
    have hp := h.r_pos τ hs0
    set y := Ψ (ray τ s)
    have hy : y = ray y.dir (y.r : ℝ) := by
      rw [ray, Real.toNNReal_coe]; exact y.mk_dir_r.symm
    have hyb := (mem_kCone_source κ hp).1 hsb
    have hsym : Ψ.symm y = ray τ s := Ψ.left_inv (h.ray_mem τ hs0)
    have hreads : Reads κ Ψ.symm b a y g⁻¹ := by
      have k1 : Tendsto Ψ.symm (𝓝 y) (𝓝 (ray τ s)) := by
        have := Ψ.continuousAt_symm (Ψ.map_source (h.ray_mem τ hs0))
        rw [ContinuousAt, hsym] at this; exact this
      filter_upwards [k1.eventually hgs, Ψ.open_target.mem_nhds (Ψ.map_source (h.ray_mem τ hs0))] with z e1 e2
      rw [Ψ.right_inv e2] at e1
      rw [e1, inv_smul_smul]
    have h2 := h.symm.not_neg (r₁ := (y.r : ℝ)) hB hb hyb ⟨NNReal.coe_pos.2 hp, NNReal.coe_lt_coe.2 hs'⟩ ha
      (by rw [← hy, hsym]; exact (mem_source_iff κ a (Real.toNNReal_pos.2 hs0.1)).2 hτ) (by rw [← hy]; exact hreads)
    rw [beta_inv g h1.1] at h2
    -- but `M' r' ⟨x, w⟩ = M r β > 0`
    have h3 := congrArg (fun q : KAmb 2 => minkB q.2 (wv g)) (reads_eq hs0.1.le hgs)
    change minkB (kStraight κ _).2 (wv g) = minkB (g.1 (kStraight κ _)).2 (wv g) at h3
    rw [h_kStraight, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_left] at h3
    change _ = _ * minkB (wv g) (wv g) + _ * minkB (uv g (a.lift τ)) (wv g) at h3
    rw [← Causal.Flat.minkQ_eq_minkB, h1.2, mul_zero, zero_add, Causal.Flat.minkB_comm (uv g (a.lift τ))] at h3
    change minkB (kStrM _ • ((y.r : ℝ) • b.lift y.dir)) (wv g) = _ * betaL g (a.lift τ) at h3
    rw [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_comm (b.lift y.dir)] at h3
    have h4 : 0 < kStrM (κ * 𝐐 (s • a.lift τ)) * s * betaL g (a.lift τ) := mul_pos (mul_pos (kStrM_pos _) hs0.1) hc
    rw [← h3] at h4
    have h5 : 0 < minkB (wv g) (b.lift y.dir) := by
      have := kStrM_pos (κ * 𝐐 ((y.r : ℝ) • b.lift y.dir))
      have h6 : (0 : ℝ) < y.r := NNReal.coe_pos.2 hp
      by_contra hc'
      push Not at hc'
      nlinarith [mul_nonneg this.le (mul_nonneg h6.le (neg_nonneg.2 hc'))]
    linarith
  -- so the linear form vanishes on an open set
  obtain ⟨m, hm⟩ := exists_beta_ne g h1.1 hw
  have hxs : ray σ r ∈ a.radialChart.source := ⟨(σ, r.toNNReal), ⟨hσ, Real.toNNReal_pos.2 hr.1⟩, rfl⟩
  have hev : ∀ᶠ z in 𝓝 (ray σ r), betaL g (a.radialChart z) = 0 := by
    have hxε : ray σ r ∈ Susp.ball ε := by
      show r.toNNReal < ε
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1.le]; exact hr.2
    have hcΨ := Ψ.continuousAt (h.ray_mem σ hr)
    filter_upwards [a.radialChart.open_source.mem_nhds hxs, (Susp.isOpen_ball ε).mem_nhds hxε, hg.eventually,
      hcΨ ((Susp.isOpen_ball ε').mem_nhds hr'), hcΨ ((b.kConeChart κ).open_source.mem_nhds hs)] with z k1 k2 k3 k4 k5
    obtain ⟨⟨τ, s⟩, ⟨hτ, hs0⟩, rfl⟩ := k1
    have e : Susp.mk (τ, s) = ray τ (s : ℝ) := by rw [ray, Real.toNNReal_coe]
    rw [e] at k3 k4 k5
    have h2 := hzero τ hτ s ⟨NNReal.coe_pos.2 hs0, NNReal.coe_lt_coe.2 k2⟩ k4 k5 k3
    show betaL g ((s : ℝ) • a.lift τ) = 0
    rw [map_smul, h2, smul_zero]
  have hev' : ∀ᶠ y in 𝓝 (a.radialChart (ray σ r)), betaL g y = 0 := by
    rw [← a.radialChart.map_nhds_eq hxs]; exact hev
  have hline : Tendsto (fun s : ℝ => a.radialChart (ray σ r) + s • m) (𝓝[≠] 0) (𝓝 (a.radialChart (ray σ r))) := by
    have hc : Continuous fun s : ℝ => a.radialChart (ray σ r) + s • m := by fun_prop
    have := hc.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs2⟩ := ((hline.eventually hev').and self_mem_nhdsWithin).exists
  rw [map_add, hev'.self_of_nhds, zero_add, map_smul, smul_eq_mul] at hs1
  exact hm ((mul_eq_zero.1 hs1).resolve_left hs2)

/-- A reading which fixes the vertex is linear, and then `r' V'(σ') = r A V(σ)`. -/
theorem linear_of_base {g : kGroup κ 2} (hg : g.1 (kBase 2) = kBase 2) :
    ∃ A : 𝔾, ∀ v : 𝕄, g.1 (kStraight κ v) = kStraight κ ((A : 𝕄 ≃ₗ[ℝ] 𝕄) v) := by
  obtain ⟨A, hA, he⟩ := exists_kLin_of_mem_kStab (mem_kStab_iff.2 ⟨g.2, hg⟩)
  refine ⟨⟨A, hA⟩, fun v => ?_⟩
  rw [kStraight_lorentz κ hA, ← he]

/-- At a regular direction, `Ψ [σ, r] = [σ', c r]` with `σ'` and `c` which do not depend on `r`. -/
theorem Germ.ray_const [CompactSpace S] [CompactSpace S'] [T2Space S] [T2Space S'] (h : Germ κ B B' Ψ ε ε')
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') {δ : ℝ≥0} (hδε : δ ≤ ε)
    (hδ : ∀ x ∈ Susp.ball δ, (Ψ x).r < ε') {σ : S} (hσ : σ ∉ B.sing) {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) δ)
    (hs : s ∈ Ioo (0 : ℝ) δ) : (Ψ (ray σ r)).dir = (Ψ (ray σ s)).dir ∧
      ((Ψ (ray σ r)).r : ℝ) * s = ((Ψ (ray σ s)).r : ℝ) * r := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hσa⟩ := mem_support.1 (show σ ∈ support (LiftedChart.chart '' B.atlas) by
    rw [B.support_eq]; exact hσ)
  have ha' := fits_of_mem ha
  have hδε' : (δ : ℝ) ≤ ε := NNReal.coe_le_coe.2 hδε
  have hsub : ∀ r ∈ Ioo (0 : ℝ) δ, r ∈ Ioo (0 : ℝ) ε := fun r hr => ⟨hr.1, hr.2.trans_le hδε'⟩
  have hsm : ∀ r ∈ Ioo (0 : ℝ) δ, (Ψ (ray σ r)).r < ε' := fun r hr => hδ _ (by
    show r.toNNReal < δ
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1.le]; exact hr.2)
  let f : Ioo (0 : ℝ) δ → S' × ℝ := fun r => ((Ψ (ray σ r)).dir, ((Ψ (ray σ r)).r : ℝ) / r)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r₀ => ?_
    obtain ⟨b, hb, hsb, g, hg⟩ := h.exists_reads_ray ha' hσa (hsub _ r₀.2)
    obtain ⟨A, hA⟩ := linear_of_base (h.base_eq hB hB' ha' hσa (hsub _ r₀.2) (hsm _ r₀.2) hb hsb hg)
    -- at every `r` read by the same `g`
    have key : ∀ r ∈ Ioo (0 : ℝ) δ, Ψ (ray σ r) ∈ (b.kConeChart κ).source → Reads κ Ψ a b (ray σ r) g →
        ((Ψ (ray σ r)).r : ℝ) • b.lift (Ψ (ray σ r)).dir = r • (A : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift σ) := by
      intro r hr _ hgr
      have h1 := reads_eq hr.1.le hgr
      rw [hA, map_smul] at h1
      exact kStraight_injective κ h1
    have hdir : ∀ r ∈ Ioo (0 : ℝ) δ, Ψ (ray σ r) ∈ (b.kConeChart κ).source → Reads κ Ψ a b (ray σ r) g →
        (Ψ (ray σ r)).dir = b.chart.symm (rayNormalize (HS.pole 2) ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift σ))) := by
      intro r hr hsr hgr
      have hp := h.r_pos σ (hsub r hr)
      have h2 := (mem_kCone_source κ hp).1 hsr
      have h3 := key r hr hsr hgr
      have hP : (A : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift σ) ≠ 0 := fun h0 => a.lift_ne σ hσa ((A : 𝕄 ≃ₗ[ℝ] 𝕄).map_eq_zero_iff.1 h0)
      rw [← rayNormalize_smul_of_pos _ hP hr.1, ← h3, rayNormalize_smul_of_pos _ (b.lift_ne _ h2) (NNReal.coe_pos.2 hp),
        ← b.chart_eq_rayNormalize h2, b.chart.left_inv h2]
    have h1 : ∀ᶠ r : Ioo (0 : ℝ) δ in 𝓝 r₀, Reads κ Ψ a b (ray σ r) g :=
      ((continuous_ray σ).comp continuous_subtype_val).continuousAt.eventually hg.eventually
    have h2 : ∀ᶠ r : Ioo (0 : ℝ) δ in 𝓝 r₀, Ψ (ray σ r) ∈ (b.kConeChart κ).source := by
      have h3 : ContinuousAt (fun r : Ioo (0 : ℝ) δ => Ψ (ray σ r)) r₀ :=
        ContinuousAt.comp (f := fun r : Ioo (0 : ℝ) δ => ray σ r) (Ψ.continuousAt (h.ray_mem σ (hsub _ r₀.2)))
          ((continuous_ray σ).comp continuous_subtype_val).continuousAt
      exact h3 ((b.kConeChart κ).open_source.mem_nhds hsb)
    filter_upwards [h1, h2] with r k1 k2
    have d1 := hdir r r.2 k2 k1
    have d0 := hdir r₀ r₀.2 hsb hg
    have e1 := key r r.2 k2 k1
    have e0 := key r₀ r₀.2 hsb hg
    have hd : (Ψ (ray σ r)).dir = (Ψ (ray σ r₀)).dir := d1.trans d0.symm
    rw [hd] at e1
    set v := b.lift (Ψ (ray σ r₀)).dir
    have hv : v ≠ 0 := b.lift_ne _ ((mem_kCone_source κ (h.r_pos σ (hsub _ r₀.2))).1 hsb)
    have e2 : (((Ψ (ray σ r)).r : ℝ) * r₀) • v = (((Ψ (ray σ r₀)).r : ℝ) * r) • v := by
      rw [mul_comm, mul_smul, e1, mul_comm, mul_smul, e0, smul_smul, smul_smul, mul_comm]
    refine Prod.ext hd ?_
    show ((Ψ (ray σ r)).r : ℝ) / r = ((Ψ (ray σ r₀)).r : ℝ) / r₀
    rw [div_eq_div_iff r.2.1.ne' r₀.2.1.ne']
    exact smul_left_injective ℝ hv e2
  haveI : PreconnectedSpace (Ioo (0 : ℝ) δ) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have := hf.apply_eq_of_preconnectedSpace ⟨r, hr⟩ ⟨s, hs⟩
  have e1 := congrArg (fun q : S' × ℝ => q.1) this
  have e2 : ((Ψ (ray σ r)).r : ℝ) / r = ((Ψ (ray σ s)).r : ℝ) / s := congrArg (fun q : S' × ℝ => q.2) this
  rw [div_eq_div_iff hr.1.ne' hs.1.ne'] at e2
  exact ⟨e1, e2⟩

/-- **The isomorphism is conical near the vertex**: `[σ, r] ↦ [F σ, c(σ) r]`. -/
theorem Germ.exists_conical [CompactSpace S] [CompactSpace S'] [T2Space S] [T2Space S'] (h : Germ κ B B' Ψ ε ε')
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') [Nonempty S] :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ ε ∧ ∃ (F : S → S') (c : S → ℝ≥0), Continuous F ∧
      Continuous c ∧ (∀ σ, 0 < c σ) ∧ ∀ σ, ∀ r : ℝ≥0, 0 < r → r < δ → Ψ (Susp.mk (σ, r)) = Susp.mk (F σ, c σ * r) := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  have hO : Susp.mk (s₀, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  have hopen : IsOpen (Ψ.source ∩ Ψ ⁻¹' Susp.ball ε') := Ψ.isOpen_inter_preimage (Susp.isOpen_ball ε')
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := Susp.exists_ball_subset_of_isOpen hopen hO
    ⟨h.src (Susp.O_subset_ball h.pos hO), Susp.O_subset_ball h.pos' (h.vertex _ hO)⟩
  set δ := min δ₀ ε
  have hδ0 : 0 < δ := lt_min hδ₀ h.pos
  have hδε : δ ≤ ε := min_le_right _ _
  have hδ : ∀ x ∈ Susp.ball δ, (Ψ x).r < ε' := fun x hx => (hsub₀ (Susp.ball_mono (min_le_left _ _) hx)).2
  have hδε' : (δ : ℝ) ≤ ε := NNReal.coe_le_coe.2 hδε
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ0
  have hsub : ∀ r ∈ Ioo (0 : ℝ) δ, r ∈ Ioo (0 : ℝ) ε := fun r hr => ⟨hr.1, hr.2.trans_le hδε'⟩
  have hm : (δ : ℝ) / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  -- continuity in `σ` at a fixed radius
  have hcΨ : ∀ r ∈ Ioo (0 : ℝ) δ, Continuous fun σ => Ψ (ray σ r) := fun r hr =>
    continuous_iff_continuousAt.2 fun σ => ContinuousAt.comp (f := fun σ => ray σ r)
      (Ψ.continuousAt (h.ray_mem σ (hsub r hr))) (Susp.continuous_mk_left _).continuousAt
  have hcd : ∀ r ∈ Ioo (0 : ℝ) δ, Continuous fun σ => (Ψ (ray σ r)).dir := fun r hr =>
    continuous_iff_continuousAt.2 fun σ => ContinuousAt.comp (f := fun σ => Ψ (ray σ r))
      (Susp.continuousAt_dir (h.r_pos σ (hsub r hr))) (hcΨ r hr).continuousAt
  have hcr : ∀ r ∈ Ioo (0 : ℝ) δ, Continuous fun σ => (Ψ (ray σ r)).r := fun r hr => Susp.continuous_r.comp (hcΨ r hr)
  have hdense := ConeValue.dense_compl_sing hB
  have all : ∀ r ∈ Ioo (0 : ℝ) δ, ∀ σ, (Ψ (ray σ r)).dir = (Ψ (ray σ (δ / 2))).dir ∧
      ((Ψ (ray σ r)).r : ℝ) * (δ / 2) = ((Ψ (ray σ (δ / 2))).r : ℝ) * r := by
    intro r hr σ
    refine ⟨congrFun (Continuous.ext_on hdense (hcd r hr) (hcd _ hm) fun τ hτ =>
      (h.ray_const hB hB' hδε hδ hτ hr hm).1) σ, ?_⟩
    exact congrFun (Continuous.ext_on hdense ((NNReal.continuous_coe.comp (hcr r hr)).mul continuous_const)
      ((NNReal.continuous_coe.comp (hcr _ hm)).mul continuous_const) fun τ hτ =>
        (h.ray_const hB hB' hδε hδ hτ hr hm).2) σ
  refine ⟨δ, hδ0, hδε, fun σ => (Ψ (ray σ (δ / 2))).dir, fun σ => (Ψ (ray σ (δ / 2))).r / (δ / 2), hcd _ hm,
    (hcr _ hm).div_const _, fun σ => div_pos (h.r_pos σ (hsub _ hm)) (by positivity), fun σ r hr0 hrδ => ?_⟩
  have hr : (r : ℝ) ∈ Ioo (0 : ℝ) δ := ⟨NNReal.coe_pos.2 hr0, NNReal.coe_lt_coe.2 hrδ⟩
  obtain ⟨e1, e2⟩ := all r hr σ
  have e : Susp.mk (σ, r) = ray σ (r : ℝ) := by rw [ray, Real.toNNReal_coe]
  rw [e, ← (Ψ (ray σ (r : ℝ))).mk_dir_r, e1]
  congr 2
  rw [← NNReal.coe_inj]
  push_cast
  field_simp
  linarith

/-- **The collision determines its sphere.** Let `Σ`, `Σ'` be compact (Hausdorff) lifted singular HS-surfaces, and
`Ψ` an isomorphism from a neighbourhood of the vertex of `e(Σ)` onto an open set of `e(Σ')`, which sends the vertex to
the vertex. Then, near the vertex, `Ψ` is `[σ, r] ↦ [f σ, ρ(σ) r]`, where `f : Σ → Σ'` is a homeomorphism, `ρ > 0` is
continuous, and `(f, ρ)` is an isomorphism of the lifted structures up to the factor `ρ`. No hypothesis is made on the
holonomy, and `κ` is any real number. -/
theorem vertex_germ_eq_scaledSusp [CompactSpace S] [CompactSpace S'] (κ : ℝ)
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B')
    {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {x₀ : Susp S} (hx₀ : x₀ ∈ Ψ.source)
    (hO : x₀ ∈ (Susp.O : Set (Susp S))) (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S')))
    (hΨ : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) :
    ∃ (f : S ≃ₜ S') (ρ : S → ℝ≥0) (hρ : Continuous ρ) (a b : ℝ≥0) (ha : 0 < a) (hlo : ∀ x, a ≤ ρ x)
      (hhi : ∀ x, ρ x ≤ b), B.IsScaledLiftedIso B' f ρ ∧
        ∀ᶠ z in 𝓝 x₀, Ψ z = (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f) z := by
  haveI := hB.1.t2Space
  haveI := hB'.1.t2Space
  haveI : Nonempty S := ⟨x₀.dir⟩
  haveI : Nonempty S' := ⟨(Ψ x₀).dir⟩
  obtain ⟨ε, hε, hεs⟩ := Susp.exists_ball_subset_of_isOpen Ψ.open_source hO hx₀
  obtain ⟨ε', hε', hεt⟩ := Susp.exists_ball_subset_of_isOpen Ψ.open_target hO' (Ψ.map_source hx₀)
  have h : Germ κ B B' Ψ ε ε' := ⟨hΨ, hε, hε', hεs, hεt, fun x hx => by rw [Susp.eq_of_mem_O hx hO]; exact hO',
    fun x hx => by rw [Susp.eq_of_mem_O hx hO', Ψ.left_inv hx₀]; exact hO⟩
  obtain ⟨δ, hδ, hδε, F, c, hF, hc, hcpos, hcon⟩ := h.exists_conical hB hB'
  obtain ⟨δ', hδ', hδε', F', c', hF', -, hcpos', hcon'⟩ := h.symm.exists_conical hB' hB
  -- small radii
  have small : ∀ k : ℝ≥0, ∀ {e e' : ℝ≥0}, 0 < e → 0 < e' → ∃ r : ℝ≥0, 0 < r ∧ r < e ∧ k * r < e' := by
    intro k e e' he he'
    have h1 : Tendsto (fun r : ℝ≥0 => k * r) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ≥0 => k * r) (𝓝 0) (𝓝 (k * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    haveI : (𝓝[>] (0 : ℝ≥0)).NeBot := nhdsGT_neBot _
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), r ∈ Ioo 0 e := Ioo_mem_nhdsGT he
    obtain ⟨r, ⟨k1, k2⟩, k3⟩ := (h2.and (h1.eventually (gt_mem_nhds he'))).exists
    exact ⟨r, k1, k2, k3⟩
  have inv1 : ∀ σ, F' (F σ) = σ := fun σ => by
    obtain ⟨r, h0, h1, h2⟩ := small (c σ) hδ hδ'
    have e1 := hcon σ r h0 h1
    have hmem : Susp.mk (σ, r) ∈ Ψ.source := hεs (h1.trans_le hδε)
    have e2 := hcon' (F σ) (c σ * r) (mul_pos (hcpos σ) h0) h2
    rw [← e1, Ψ.left_inv hmem] at e2
    exact (congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos e2 h0)).symm
  have inv2 : ∀ σ, F (F' σ) = σ := fun σ => by
    obtain ⟨r, h0, h1, h2⟩ := small (c' σ) hδ' hδ
    have e1 := hcon' σ r h0 h1
    have hmem : Susp.mk (σ, r) ∈ Ψ.target := hεt (h1.trans_le hδε')
    have e2 := hcon (F' σ) (c' σ * r) (mul_pos (hcpos' σ) h0) h2
    rw [← e1, Ψ.right_inv hmem] at e2
    exact (congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos e2 h0)).symm
  let f : S ≃ₜ S' := { toFun := F, invFun := F', left_inv := inv1, right_inv := inv2, continuous_toFun := hF
                       continuous_invFun := hF' }
  obtain ⟨σm, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨σM, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨f, c, hc, c σm, c σM, hcpos _, fun x => hmin trivial, fun x => hmax trivial, ⟨fun σ => ?_, ?_⟩, ?_⟩
  · -- the singular points
    set r := δ / 2
    have h0 : 0 < r := half_pos hδ
    have h1 : r < δ := half_lt_self hδ
    have e := hΨ.1 (Susp.mk (σ, r)) (hεs (h1.trans_le hδε))
    rw [hcon σ r h0 h1] at e
    exact (B'.mk_mem_kSuspSing_iff (q := (F σ, c σ * r)) (mul_pos (hcpos σ) h0)).symm.trans
      (e.trans (B.mk_mem_kSuspSing_iff (q := (σ, r)) h0))
  · -- the charts
    intro σ hσ a ha hσa b hb hσb
    obtain ⟨r, h0, h1, h2⟩ := small (c σ) hδ hε'
    have hrε : (r : ℝ) ∈ Ioo (0 : ℝ) ε := ⟨NNReal.coe_pos.2 h0, NNReal.coe_lt_coe.2 (h1.trans_le hδε)⟩
    have er : ∀ τ : S, ray τ (r : ℝ) = Susp.mk (τ, r) := fun τ => by rw [ray, Real.toNNReal_coe]
    have hΨr : ∀ τ, Ψ (ray τ (r : ℝ)) = Susp.mk (F τ, c τ * r) := fun τ => by rw [er]; exact hcon τ r h0 h1
    have hsb : Ψ (ray σ (r : ℝ)) ∈ (b.kConeChart κ).source := by
      rw [hΨr]; exact (mem_source_iff κ b (mul_pos (hcpos σ) h0)).2 hσb
    have hsa : ray σ (r : ℝ) ∈ (a.kConeChart κ).source := by rw [er]; exact (mem_source_iff κ a h0).2 hσa
    obtain ⟨g, hg⟩ := exists_reads hΨ (fits_of_mem ha) (fits_of_mem hb) (h.ray_mem σ hrε) hsa hsb
    obtain ⟨A, hA⟩ := linear_of_base (h.base_eq hB hB' (fits_of_mem ha) hσa hrε (by rw [hΨr]; exact h2)
      (fits_of_mem hb) hsb hg)
    refine ⟨A, ?_⟩
    have hev : ∀ᶠ τ in 𝓝 σ, Reads κ Ψ a b (ray τ (r : ℝ)) g :=
      (Susp.continuous_mk_left (S := S) _).continuousAt.eventually hg.eventually
    filter_upwards [hev] with τ hτ
    have e1 := reads_eq hrε.1.le hτ
    rw [hA, map_smul] at e1
    have e2 := kStraight_injective κ e1
    have e3 : (Ψ (ray τ (r : ℝ))).r = c τ * r := by rw [hΨr]; rfl
    have e4 : (Ψ (ray τ (r : ℝ))).dir = F τ := by rw [hΨr]; exact Susp.dir_mk_of_pos (mul_pos (hcpos τ) h0)
    rw [e3, e4, NNReal.coe_mul, mul_comm, mul_smul] at e2
    exact smul_right_injective 𝕄 hrε.1.ne' e2
  · -- near the vertex
    filter_upwards [(Susp.isOpen_ball δ).mem_nhds (Susp.O_subset_ball hδ hO)] with z hz
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
    have hz' : r < δ := hz
    show _ = Susp.mk (F σ, c σ * r)
    rcases eq_zero_or_pos r with h0 | h0
    · subst h0
      refine Susp.eq_of_mem_O (h.vertex _ rfl) ?_
      show c σ * 0 = 0
      rw [mul_zero]
    · exact hcon σ r h0 hz'

/-- **So the two surfaces are isomorphic** as singular HS-surfaces. -/
theorem exists_iso_of_vertex_germ [CompactSpace S] [CompactSpace S'] (κ : ℝ)
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B')
    {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {x₀ : Susp S} (hx₀ : x₀ ∈ Ψ.source)
    (hO : x₀ ∈ (Susp.O : Set (Susp S))) (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S')))
    (hΨ : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) :
    ∃ f : S ≃ₜ S', B.toSingular.IsIso B'.toSingular f.toOpenPartialHomeomorph := by
  obtain ⟨f, ρ, -, a, b, ha, hlo, -, hf, -⟩ := vertex_germ_eq_scaledSusp κ hB hB' hx₀ hO hO' hΨ
  exact ⟨f, hf.isIso fun x => ha.trans_le (hlo x)⟩

/-- **The sphere of a point of a spacetime is known.** If two neighbourhoods of a point `x` of `M` are identified with
neighbourhoods of the vertices of `e(Σ)` and of `e(Σ')`, `x` with the vertices, `Σ` and `Σ'` are isomorphic. -/
theorem exists_iso_of_charts [CompactSpace S] [CompactSpace S'] (κ : ℝ)
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure κ M} {x : M} {φ : OpenPartialHomeomorph M (Susp S)} {φ' : OpenPartialHomeomorph M (Susp S')}
    (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) (hO : φ x ∈ (Susp.O : Set (Susp S)))
    (hO' : φ' x ∈ (Susp.O : Set (Susp S'))) (hφ : A.IsIso (B.kSuspStructure κ) φ)
    (hφ' : A.IsIso (B'.kSuspStructure κ) φ') :
    ∃ f : S ≃ₜ S', B.toSingular.IsIso B'.toSingular f.toOpenPartialHomeomorph := by
  have e : φ.symm (φ x) = x := φ.left_inv hx
  refine exists_iso_of_vertex_germ κ hB hB' (Ψ := φ.symm.trans φ') (x₀ := φ x) ?_ hO ?_ (hφ.symm.trans hφ')
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hx, by rw [mem_preimage, e]; exact hx'⟩
  · show φ' (φ.symm (φ x)) ∈ _
    rw [e]; exact hO'

/-- **The germs of isomorphisms at the vertex are the isomorphisms of the lifted surfaces, up to a factor.** -/
theorem exists_germ_iff [CompactSpace S] [CompactSpace S'] (κ : ℝ)
    (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') {x₀ : Susp S}
    (hO : x₀ ∈ (Susp.O : Set (Susp S))) :
    (∃ Ψ : OpenPartialHomeomorph (Susp S) (Susp S'), x₀ ∈ Ψ.source ∧ Ψ x₀ ∈ (Susp.O : Set (Susp S')) ∧
      (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) ↔
    ∃ (f : S ≃ₜ S') (ρ : S → ℝ≥0), Continuous ρ ∧ (∃ a b : ℝ≥0, 0 < a ∧ ∀ x, a ≤ ρ x ∧ ρ x ≤ b) ∧
      B.IsScaledLiftedIso B' f ρ := by
  constructor
  · rintro ⟨Ψ, h1, h2, h3⟩
    obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hf, -⟩ := vertex_germ_eq_scaledSusp κ hB hB' h1 hO h2 h3
    exact ⟨f, ρ, hρ, ⟨a, b, ha, fun x => ⟨hlo x, hhi x⟩⟩, hf⟩
  · rintro ⟨f, ρ, hρ, ⟨a, b, ha, hab⟩, hf⟩
    refine ⟨((Susp.scaleHomeo hρ ha (fun x => (hab x).1) fun x => (hab x).2).trans
      (suspCongr f)).toOpenPartialHomeomorph, trivial, ?_, hf.kSusp_isIso κ hρ ha _ _⟩
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective x₀
    have h0 : r = 0 := hO
    subst h0
    show ρ σ * 0 = 0
    rw [mul_zero]

/-- **An instance where the whole holonomy fixes a vector**: `Σ = 𝔢(L)`, for every link `L`, a light-like one with a
parabolic holonomy included. The change of lift `GX.changeOfLift`, which is not the identity, meets all the hypotheses
of `GX.SphereOfCollision.vertex_germ_eq_scaledSusp`, for every `κ`. -/
theorem instance_link (κ : ℝ) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) :
    CompactSpace (BiSusp L) ∧ T2Space (BiSusp L) ∧ IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧
      IsLiftedSingularHSSurface (BiSusp L) (Δ.scaleLift two_pos).liftedSusp ∧
      (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), changeOfLift L x ∈ (Susp.O : Set (Susp (BiSusp L)))) ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso ((Δ.scaleLift two_pos).liftedSusp.kSuspStructure κ)
        (changeOfLift L).toOpenPartialHomeomorph := by
  refine ⟨C.suspHomeomorph.symm.compactSpace, C.t2Space_susp, Δ.isLiftedSingularHSSurface,
    (Δ.scaleLift two_pos).isLiftedSingularHSSurface, fun x hx => ?_, Δ.isIso_changeOfLift κ⟩
  obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective x
  have h0 : r = 0 := hx
  subst h0
  show halfRad L σ * 0 = 0
  rw [mul_zero]

end Main

end GX.SphereOfCollision
