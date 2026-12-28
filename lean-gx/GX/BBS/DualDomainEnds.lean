import GX.BBS.AdSBTZRay
import GX.BBS.HolonomyPair

/-!
# The future and the past ray of each boundary loop, and the singular AdS spacetime `M̂` of two holonomies (BBS § 7.3)

Targets `T-bbs-s7-pp-ends` and the assembly of `T-bbs-s7-pp` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N74 §§ 1–3,
steps 4 to 7). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.3182–3297. The ledger label `bbsprop:pp` is not marked:
`GX.BBS.SurfacePair` puts the surface and its two metrics in the statement, and `GX.BBS.SurfaceCyclic` proves (H1)–(H4) for them (OQ-215). 0 `sorry`, standard axioms only.

> There exists a manifold with singularities $\hat M$ such that (1) The regular part of $\hat M$ is $M$. (2) There is a
> future BTZ-type singularity and a past BTZ-type singularity for each boundary component of $M$. (l.3243–3250)
>
> So if we put $\hat M=(\Omega\cup\bigcup r(c)\cup\bigcup r_-(c))/\pi_1(S)$ then a neighborhood of $r(c)$ in $\hat M$ is
> isometric to a neighborhood of $l_1$ in $M(\gamma_1,\gamma_2)$, and is thus a BTZ-type singularity (and analogously
> $r_-(c)$ is a white hole singularity). (l.3287–3293)

## Main declarations

* **The theorem from the holonomies**: `GX.HolonomyPair.nonempty_singularSpacetime`: every `GX.HolonomyPair Γ I`
  ((H1)–(H4), `GX.BBS.HolonomyPair`) has a `GX.HolonomyPair.SingularSpacetime`: `Ω ≠ ∅`, `M = Ω/Γ`, a Hausdorff singular AdS
  spacetime `M̂`, `M` embedded isometrically onto its regular part, the singular set the disjoint union of one line of class
  `{btzFuture}` and one of class `{btzPast}` for each `i ∈ I`; every singular line is a connected part of one of these, as
  in `GX.AdjoinLinesData.printed`; no interaction.
* **The theorem on the quadric**, for any `Q : D.QuadricData`: `GX.HolonomyPair.QuadricData.printed`; the data are
  `QuadricData.adjoin`, a `GX.AdjoinLinesData` on `I × Bool`, and `QuadricData.isSeparated` is its two conditions.
* **The rays**, in the frame `g_i` of the axis: `QuadricData.halfLine i b`, `b = true` the future one, `false` the past one,
  bounded by `rayBound`, in `]−1, 1[` (`rayBound_mem`), so not empty. `dual_nonneg_iff`: with its vertex, the ray is exactly the
  set of the points of its component of `l₁` with `B₋₁ ≥ 0` on `Λ`. `smul_halfLine_mem_frontier`: it is in `∂Ω`.
* **`U(c)`** (l.3271): `QuadricData.U i b`; `QuadricData.translates`: `U ⊂ Ω`, `γ U(c_i, b)` meets `U(c_k, b')` iff `i = k`,
  `b = b'` and `γ ∈ ⟨c_i⟩`; the stabiliser of `U(c_i, b)` is `⟨c_i⟩`.
* **The rays in `M̂`**: `rayPt`, an embedding of the ray onto its line (`isEmbedding_rayPt`, `range_rayPt`); a point of the
  ray is in `M̂` the limit of the segments of `Ω` that end there (`tendsto_rayPt`).
* **First condition of separation, for any `GX.DualDomainData`**: `GX.DualDomainData.proj_not_tendsto`.
* **Instance**: `GX.Pants.nonempty_singularSpacetime_pantsPair`, a pair of pants with two of its boundary loops, `h_l = h_r`:
  four disjoint non-empty singular lines.

## The proof

*In `Ω`.* In the frame, a `λ ∈ Λ` beside the axis has `|x₀| < ε y₁`; for `v = (x, 0, y, 0)` on `l₁` with `η x > 0`,
`B(v, λ) > 0` when `ε y < e η x` and `e ε y₁(λ) ≤ η x₀(λ)`; `rayBound` is the largest such `e`.

*Disjoint.* Let `x = cos s · a + sin s · v = cos s' · a' + sin s' · v'`. If the axes differ then `B(a, a') > 1`, and `B(v, a')`,
`B(v', a) ≥ 0` because `a`, `a'` are in the cone on `Λ`. So `cos s = B(x, a) > cos s'` and `cos s' = B(x, a') > cos s`. The
types of the rays play no part: it serves for a future against a past ray. On one axis the two types have opposite signs of `x₀`,
which `c_i` keeps.

*Separated.* The images of the pieces are disjoint; and if `q_n → r_i` in `ℬ` then `B(q_n, a_n) → 0` with `a_n ∈ l₂`, while
`B₋₁(z, a) ≥ δ > 0` for `z` near a point of `Ω` and `a` in the cone on `Λ` with `B₋₁(a, a) = 1`.

## Hypothesis checklist

| text | here |
|---|---|
| `S`, `μ_l`, `μ_r` (l.3182–3187) | (!) replaced by (H1)–(H4), hypotheses on `h_l`, `h_r`; with `S`, `μ_l`, `μ_r`: `GX.BBS.SurfacePair` |
| « manifold with singularities » | ✓ `IsSingularAdSSpacetime`, Hausdorff |
| (1) « the regular part of `M̂` is `M` » | ✓ `isom`, `regular` |
| « each boundary component of `M` » | reading: of `S`, as the proof has it (l.3254–3255), that is, each `i ∈ I`; `M` has no boundary |
| (2) « a future … and a past BTZ-type singularity » | ✓ `future`, `past`, the classes of record (DEC-254) |
| `Ω` (l.3217) | reading of `GX.BBS.DualDomain`: `B₋₁ > 0` on `Λ`, in the quadric |
| the works cited on `Ω`, the face `F`, the normal evolution | not used |

## SCOPE (disclosed)

* **The rays are open**: l.3266 gives `r(c)` its vertex `p`; with it l.3291–3292 fails at `p` (N74 § 2, by hand).
* **`I` is what `GX.HolonomyPair` lists**: all the boundary loops, or some of them, or none. The text's `M̂` is for all of them;
  the instance lists two of three.
* Not here: (H1)–(H4) for surfaces; `M` strongly causal and homeomorphic to `S × ℝ` (l.3198–3199), which the proposition does not
  state; `Ω` or `M̂` connected; `K` and its faces; which part of `∂Ω` is `∂₊Ω`. An instance with `h_l`, `h_r`
  not conjugate, `I` the whole boundary of a one-holed torus: `GX.BBS.HolonomyPairTorus`.
* « Future » is in the frame: `GX.adsBTZWedge_time`; the elements of `G₋₁` keep the time orientation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real
open scoped MatrixGroups

namespace GX

open AcausalSlice (adsQuadricStructure)

universe u w

namespace HolonomyPair

namespace QuadricData

variable {Γ : Type u} {I : Type w} [Group Γ] {D : HolonomyPair Γ I} (Q : D.QuadricData)

/-! ## 1. The two rays of a boundary loop -/

/-- The values `η x₀ / (ε y₁)` on the vectors of `Λ` beside the axis of `ρ c_i`, in the frame of this axis; `η = −1`
for the future line (`b = true`), `η = 1` for the past line. -/
def rayValues (i : I) (b : Bool) : Set ℝ := {r | ∃ l ∈ Q.Λ,
  IsBeside (Q.ε i) (Q.m i) (Q.M i) (((Q.g i)⁻¹ : kGroup (-1) 2).1 l) ∧
  r = adsBTZSign b * (((Q.g i)⁻¹ : kGroup (-1) 2).1 l).1 / (Q.ε i * (((Q.g i)⁻¹ : kGroup (-1) 2).1 l).2.2 0)}

/-- **The end of the ray**: the infimum of these values. -/
def rayBound (i : I) (b : Bool) : ℝ := sInf (Q.rayValues i b)

theorem abs_lt_of_isBeside {ε m M : ℝ} {z : KAmb 2} (h : IsBeside ε m M z) : |z.1| < ε * z.2.2 0 :=
  abs_lt.2 ⟨by linarith [h.2.2.1], by linarith [h.2.1]⟩

theorem nonempty_rayValues (i : I) (b : Bool) : (Q.rayValues i b).Nonempty := by
  obtain ⟨γ, ξ, η, h1, h2⟩ := D.exists_not_mem i
  obtain ⟨r, -, h3⟩ := Q.exists_mem γ ξ η h2
  exact ⟨_, _, h3, (Q.isEnd i).beside γ ξ η r h1 h2 h3, rfl⟩

/-- The bounds `0 < m ≤ u / v ≤ M` keep the values away from `−1`. -/
theorem exists_lower_bound (i : I) (b : Bool) : ∃ e, -1 < e ∧ ∀ r ∈ Q.rayValues i b, e ≤ r := by
  have hm := (Q.isEnd i).m_pos
  have hM : 0 < Q.M i := by
    obtain ⟨-, l, -, h, -⟩ := Q.nonempty_rayValues i b
    by_contra hM
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hM) h.2.1.le
    linarith [h.2.2.1, h.2.2.2.2]
  cases b
  · refine ⟨(Q.m i - 1) / (Q.m i + 1), by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    rintro _ ⟨l, -, h, rfl⟩
    have h0 := (abs_nonneg _).trans_lt (abs_lt_of_isBeside h)
    rw [div_le_div_iff₀ (by linarith) h0]
    simp only [adsBTZSign, cond_false]
    nlinarith [h.2.2.2.1]
  · refine ⟨(1 - Q.M i) / (Q.M i + 1), by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    rintro _ ⟨l, -, h, rfl⟩
    have h0 := (abs_nonneg _).trans_lt (abs_lt_of_isBeside h)
    rw [div_le_div_iff₀ (by linarith) h0]
    simp only [adsBTZSign, cond_true]
    nlinarith [h.2.2.2.2]

theorem le_rayBound_iff (i : I) (b : Bool) (t : ℝ) : t ≤ Q.rayBound i b ↔ ∀ r ∈ Q.rayValues i b, t ≤ r := by
  obtain ⟨e, -, he⟩ := Q.exists_lower_bound i b
  exact le_csInf_iff ⟨e, he⟩ (Q.nonempty_rayValues i b)

/-- **The two rays are not empty, and none is the whole line.** -/
theorem rayBound_mem (i : I) (b : Bool) : Q.rayBound i b ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨e, he, h⟩ := Q.exists_lower_bound i b
  refine ⟨he.trans_le ((Q.le_rayBound_iff i b e).2 h), ?_⟩
  obtain ⟨r, hr⟩ := Q.nonempty_rayValues i b
  refine ((Q.le_rayBound_iff i b _).1 le_rfl r hr).trans_lt ?_
  obtain ⟨l, -, h, rfl⟩ := hr
  have h0 := abs_lt_of_isBeside h
  rw [div_lt_one ((abs_nonneg _).trans_lt h0)]
  refine lt_of_le_of_lt ?_ h0
  rcases adsBTZSign_eq b with e | e <;> rw [e]
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

theorem rayBound_mul_le (i : I) (b : Bool) {l : KAmb 2} (hl : l ∈ Q.Λ)
    (h : IsBeside (Q.ε i) (Q.m i) (Q.M i) (((Q.g i)⁻¹ : kGroup (-1) 2).1 l)) :
    Q.rayBound i b * (Q.ε i * (((Q.g i)⁻¹ : kGroup (-1) 2).1 l).2.2 0) ≤
      adsBTZSign b * (((Q.g i)⁻¹ : kGroup (-1) 2).1 l).1 := by
  rw [← le_div_iff₀ ((abs_nonneg _).trans_lt (abs_lt_of_isBeside h))]
  exact (Q.le_rayBound_iff i b _).1 le_rfl _ ⟨l, hl, h, rfl⟩

/-- **The wedge `U`** of the ray `b` of `c_i`, in the frame of the axis. -/
abbrev wedge (i : I) (b : Bool) : Opens (kModel (-1) 2) := adsBTZWedge (adsBTZSign b) (Q.rayBound i b) (Q.ε i)

/-- The open half-line of `l₁`, in the same frame. -/
abbrev halfLine (i : I) (b : Bool) : Set (kModel (-1) 2) :=
  adsBTZHalfLine (adsBTZSign b) (Q.rayBound i b) (Q.ε i)

theorem coe_smul_kModel (g : kGroup (-1) 2) (q : kModel (-1) 2) : ((g • q : kModel (-1) 2) : KAmb 2) = g.1 q := rfl

theorem cross_pos {η ε e x y z₀ z₁ : ℝ} (hη : η * η = 1) (hε : ε * ε = 1) (hx : 0 < η * x) (hy : ε * y < e * (η * x))
    (h0 : 0 < ε * z₁) (hz : e * (ε * z₁) ≤ η * z₀) : 0 < x * z₀ - y * z₁ := by
  have h1 := mul_le_mul_of_nonneg_left hz hx.le
  have h2 := mul_lt_mul_of_pos_right hy h0
  have e1 : η * x * (η * z₀) = x * z₀ := by linear_combination x * z₀ * hη
  have e2 : ε * y * (ε * z₁) = y * z₁ := by linear_combination y * z₁ * hε
  rw [e1] at h1; rw [e2] at h2
  linarith

theorem ε_mul_self (i : I) : Q.ε i * Q.ε i = 1 := adsBTZ_sign_mul_self (Q.isEnd i).ε_eq

/-- **`U(c) ⊂ Ω`.** -/
theorem smul_wedge_mem (i : I) (b : Bool) {q : kModel (-1) 2} (hq : q ∈ Q.wedge i b) :
    Q.g i • q ∈ Q.toDualDomainData.Omega := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := hq
  rw [coe_smul_kModel]
  rw [abs_lt] at h1
  rcases (Q.isEnd i).dichotomy l hl with ⟨r, hr, rfl | rfl⟩ | h
  · rw [kPolar_smul_right, kPolar_kGroup, kPolar_neg_one_eq]
    exact mul_pos hr (by simp [nullDir]; linarith)
  · rw [kPolar_smul_right, kPolar_kGroup, kPolar_neg_one_eq]
    exact mul_pos hr (by simp [nullDir]; linarith)
  · have h4 := cross_pos (adsBTZ_sign_mul_self (adsBTZSign_eq b)) (Q.ε_mul_self i) ((abs_nonneg _).trans_lt h2) h3
      ((abs_nonneg _).trans_lt (abs_lt_of_isBeside h)) (Q.rayBound_mul_le i b hl h)
    have h5 := mul_lt_mul'' (abs_lt.2 h1) h.1 (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul] at h5
    have h6 := (le_abs_self _).trans_lt h5
    rw [kPolar_eq_inv, kPolar_neg_one_eq]
    linarith

/-- The points of the ray are `≥ 0` on `Λ`. -/
theorem smul_halfLine_nonneg (i : I) (b : Bool) {v : kModel (-1) 2} (hv : v ∈ Q.halfLine i b) {l : KAmb 2}
    (hl : l ∈ Q.Λ) : 0 ≤ kPolar (-1) ((Q.g i).1 v) l := by
  obtain ⟨h0, h1, h2, h3⟩ := hv
  rcases (Q.isEnd i).dichotomy l hl with ⟨r, hr, rfl | rfl⟩ | h
  · rw [kPolar_smul_right, kPolar_kGroup, kPolar_neg_one_eq, h0, h1]; simp [nullDir]
  · rw [kPolar_smul_right, kPolar_kGroup, kPolar_neg_one_eq, h0, h1]; simp [nullDir]
  · have h4 := cross_pos (adsBTZ_sign_mul_self (adsBTZSign_eq b)) (Q.ε_mul_self i) h2 h3
      ((abs_nonneg _).trans_lt (abs_lt_of_isBeside h)) (Q.rayBound_mul_le i b hl h)
    rw [kPolar_eq_inv, kPolar_neg_one_eq, h0, h1]
    linarith

/-- The same on the convex cone of `Λ`. -/
theorem smul_halfLine_nonneg_hull (i : I) (b : Bool) {v : kModel (-1) 2} (hv : v ∈ Q.halfLine i b) {w : KAmb 2}
    (hw : w ∈ PointedCone.hull ℝ Q.Λ) : 0 ≤ kPolar (-1) ((Q.g i).1 v) w := by
  induction hw using Submodule.span_induction with
  | mem l hl => exact Q.smul_halfLine_nonneg i b hv hl
  | zero => rw [← kPolarCLM_apply, map_zero]
  | add x y _ _ h1 h2 => rw [kPolar_add_right]; exact add_nonneg h1 h2
  | smul c x _ h1 =>
    change 0 ≤ kPolar (-1) _ ((c : ℝ) • x)
    rw [kPolar_smul_right]; exact mul_nonneg c.2 h1

/-- **`l₂` is in the cone of `Λ`.** -/
theorem smul_axis_mem_hull (i : I) {a : kModel (-1) 2} (ha : a ∈ adsBTZAxis) :
    (Q.g i).1 a ∈ PointedCone.hull ℝ Q.Λ := by
  obtain ⟨s, hs⟩ := (mem_adsBTZAxis_iff a).1 ha
  have e : (a : KAmb 2) = axisPt s := by
    rw [hs, axisPt, eSp]; congr 2; ext j; fin_cases j <;> simp
  have key : ∀ σ : ℝ, (∃ r : ℝ, 0 < r ∧ ∃ n ∈ Q.Λ, n = r • (Q.g i).1 (nullDir σ)) →
      (Q.g i).1 (nullDir σ) ∈ PointedCone.hull ℝ Q.Λ := by
    rintro σ ⟨r, hr, n, hn, h⟩
    have : (Q.g i).1 (nullDir σ) = r⁻¹ • n := by rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [this]
    exact (PointedCone.hull ℝ Q.Λ).smul_mem (inv_pos.2 hr).le (PointedCone.subset_hull hn)
  obtain ⟨r, hr, ξ, η, -, h1, h2⟩ := (Q.isEnd i).attr
  obtain ⟨r', hr', ξ', η', -, h1', h2'⟩ := (Q.isEnd i).attr_inv
  rw [e, axisPt_eq, map_add, map_smul, map_smul]
  exact add_mem ((PointedCone.hull ℝ Q.Λ).smul_mem (by positivity) (key _ ⟨r, hr, _, h1, h2⟩))
    ((PointedCone.hull ℝ Q.Λ).smul_mem (by positivity) (key _ ⟨r', hr', _, h1', h2'⟩))

/-- **The ray, exactly.** On the component `b` of the line `l₁` of `c_i`, the points where `B₋₁ ≥ 0` on `Λ`, that is,
those dual to a support plane of `K` along `l₂`, are the closed ray `ε u ≤ artanh (rayBound)`; `rayBound` is in
`]−1, 1[`, so it has a vertex; the ray that is adjoined is this one less the vertex. -/
theorem dual_nonneg_iff (i : I) (b : Bool) (u : ℝ) :
    (∀ l ∈ Q.Λ, 0 ≤ kPolar (-1) ((Q.g i).1 (adsBTZLinePt (adsBTZSign_eq b) u)) l) ↔
      Q.ε i * Real.tanh u ≤ Q.rayBound i b := by
  have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
  have hc := Real.cosh_pos u
  have hp : ∀ z : KAmb 2, kPolar (-1) (adsBTZLinePt (adsBTZSign_eq b) u : KAmb 2) z =
      adsBTZSign b * Real.cosh u * z.1 - Real.sinh u * z.2.2 0 := fun z => by
    rw [kPolar_neg_one_eq]; simp [adsBTZLinePt, eSp]
  -- the value on one vector beside the axis
  have key : ∀ z : KAmb 2, 0 < Q.ε i * z.2.2 0 → (0 ≤ kPolar (-1) (adsBTZLinePt (adsBTZSign_eq b) u : KAmb 2) z ↔
      Q.ε i * Real.tanh u ≤ adsBTZSign b * z.1 / (Q.ε i * z.2.2 0)) := fun z hz => by
    rw [hp, le_div_iff₀ hz, Real.tanh_eq_sinh_div_cosh]
    have e : Q.ε i * (Real.sinh u / Real.cosh u) * (Q.ε i * z.2.2 0) = Real.sinh u * z.2.2 0 / Real.cosh u := by
      linear_combination (Real.sinh u / Real.cosh u * z.2.2 0) * Q.ε_mul_self i
    rw [e, div_le_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [Q.le_rayBound_iff]
  constructor
  · rintro h _ ⟨l, hl, hz, rfl⟩
    have h1 := h l hl
    rw [kPolar_eq_inv] at h1
    exact (key _ ((abs_nonneg _).trans_lt (abs_lt_of_isBeside hz))).1 h1
  · intro h l hl
    rcases (Q.isEnd i).dichotomy l hl with ⟨r, hr, rfl | rfl⟩ | hz
    · rw [kPolar_smul_right, kPolar_kGroup, hp]; simp [nullDir]
    · rw [kPolar_smul_right, kPolar_kGroup, hp]; simp [nullDir]
    · rw [kPolar_eq_inv]
      exact (key _ ((abs_nonneg _).trans_lt (abs_lt_of_isBeside hz))).2 (h _ ⟨l, hl, hz, rfl⟩)

/-! ## 2. The translates of the wedges are disjoint -/

/-- `ρ (c_iⁿ)` in the frame. -/
theorem rho_zpow_smul (i : I) (n : ℤ) (q : kModel (-1) 2) :
    Q.ρ (D.c i ^ n) • Q.g i • q = Q.g i • adsBTZGamma (Q.ζ i) ^ n • q := by
  rw [map_zpow, (Q.isEnd i).rho_c, conj_zpow, smul_smul, smul_smul]
  congr 1; group

/-- **Disjointness** (l.3275–3282), a future wedge against a past one included: if `ρ γ` takes a point of `U(c_i, b)`
to a point of `U(c_k, b')`, then `i = k`, `b = b'` and `γ ∈ ⟨c_i⟩`. -/
theorem eq_of_smul_wedge {i k : I} {b b' : Bool} {γ : Γ} {q q' : kModel (-1) 2} (hq : q ∈ Q.wedge i b)
    (hq' : q' ∈ Q.wedge k b') (h : Q.ρ γ • Q.g i • q = Q.g k • q') :
    i = k ∧ b = b' ∧ γ ∈ Subgroup.zpowers (D.c i) := by
  by_cases hax : i = k ∧ γ ∈ Subgroup.zpowers (D.c i)
  · refine ⟨hax.1, ?_, hax.2⟩
    obtain ⟨rfl, n, rfl⟩ := hax
    rw [show (fun x => D.c i ^ x) n = D.c i ^ n from rfl, rho_zpow_smul] at h
    have h1 := MulAction.injective (Q.g i) h
    rw [← h1, adsBTZGamma_zpow] at hq'
    have h2 := (abs_nonneg _).trans_lt hq.2.1
    have h3 := (abs_nonneg _).trans_lt hq'.2.1
    rw [(adsBTZGamma_coords _ q).1] at h3
    revert h2 h3
    cases b <;> cases b' <;> simp only [adsBTZSign, cond_true, cond_false] <;> intro h2 h3 <;>
      first | trivial | (exfalso; linarith)
  · exfalso
    obtain ⟨s, hs, a, ha, v, hv, e⟩ := (mem_adsBTZWedge_iff_exists (adsBTZSign_eq b) q).1 hq
    obtain ⟨s', hs', a', ha', v', hv', e'⟩ := (mem_adsBTZWedge_iff_exists (adsBTZSign_eq b') q').1 hq'
    have hc : ∀ t ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.cos t ∧ 0 < Real.sin t := fun t ht =>
      ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩,
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])⟩
    have c1 := (adsBTZ_comb_sin_sq ha hv.1 hv.2.1 e).2
    have c2 := (adsBTZ_comb_sin_sq ha' hv'.1 hv'.2.1 e').2
    have h1 : (Q.ρ γ).1 ((Q.g i).1 q) = (Q.g k).1 q' := congrArg Subtype.val h
    -- the axes
    have ax : ∀ {a : kModel (-1) 2}, a ∈ adsBTZAxis → ∃ t, (a : KAmb 2) = axisPt t := fun {a} ha => by
      obtain ⟨t, ht⟩ := (mem_adsBTZAxis_iff a).1 ha
      exact ⟨t, by rw [ht, axisPt, eSp]; congr 2; ext j; fin_cases j <;> simp⟩
    obtain ⟨t, ht⟩ := ax ha
    obtain ⟨t', ht'⟩ := ax ha'
    have hB : 1 < kPolar (-1) ((Q.ρ γ).1 ((Q.g i).1 a)) ((Q.g k).1 a') := by
      have := Q.one_lt_axes (i := i) (k := k) (γ := γ) (γ' := 1)
        (fun h => hax ⟨h.1, by simpa using inv_mem h.2⟩) t t'
      rw [ht, ht']; simpa using this
    have n1 : 0 ≤ kPolar (-1) ((Q.g k).1 v') ((Q.ρ γ).1 ((Q.g i).1 a)) :=
      Q.smul_halfLine_nonneg_hull k b' hv' (Q.toDualDomainData.map_mem_hull γ (Q.smul_axis_mem_hull i ha))
    have n2 : 0 ≤ kPolar (-1) ((Q.ρ γ).1 ((Q.g i).1 v)) ((Q.g k).1 a') := by
      rw [kPolar_eq_inv, ← map_inv]
      exact Q.smul_halfLine_nonneg_hull i b hv (Q.toDualDomainData.map_mem_hull γ⁻¹ (Q.smul_axis_mem_hull k ha'))
    have k1 : Real.cos s' < Real.cos s := by
      rw [← c1, ← kPolar_kGroup (Q.g i), ← kPolar_kGroup (Q.ρ γ), h1, e', map_add, map_smul, map_smul, kPolar_add_left,
        kPolar_smul_left, kPolar_smul_left, kPolar_comm (-1) ((Q.g k).1 a')]
      have := mul_lt_mul_of_pos_left hB (hc s' hs').1
      have := mul_nonneg (hc s' hs').2.le n1
      linarith
    have k2 : Real.cos s < Real.cos s' := by
      rw [← c2, ← kPolar_kGroup (Q.g k), ← h1, e]
      simp only [map_add, map_smul]
      rw [kPolar_add_left, kPolar_smul_left, kPolar_smul_left]
      have := mul_lt_mul_of_pos_left hB (hc s hs).1
      have := mul_nonneg (hc s hs).2.le n2
      linarith
    exact lt_asymm k1 k2

theorem nonempty_wedge (i : I) (b : Bool) : Nonempty (Q.wedge i b) :=
  ⟨(surjective_adsBTZRayMap 0 (Q.isEnd i).ζ_pos b (Q.isEnd i).ε_eq (Q.rayBound_mem i b).1
    (AdSBTZPiece.nonempty_regOpens _).some).choose⟩

/-- **`U(c_i)`** (l.3271–3272) for the future ray, `b = true`, and its analogue for the past one: the points
`cos s · a + sin s · v`, `0 < s < π/2`, `a ∈ l₂`, `v` on the ray (`GX.mem_adsBTZWedge_iff_exists`), moved by `g_i`. -/
def U (i : I) (b : Bool) : Set (kModel (-1) 2) := (Q.g i • ·) '' Q.wedge i b

/-- **The translates of the `U`** (l.3275–3282): `U(c_i, b) ⊂ Ω`; `γ U(c_i, b)` meets `U(c_k, b')` iff `i = k`, `b =
b'` and `γ ∈ ⟨c_i⟩`; and then the two are equal. So `⟨c_i⟩` is the stabiliser of `U(c_i, b)`. -/
theorem translates : (∀ i b, Q.U i b ⊆ Q.toDualDomainData.Omega) ∧
    (∀ i b k b' γ, ((Q.ρ γ • ·) '' Q.U i b ∩ Q.U k b').Nonempty ↔ i = k ∧ b = b' ∧ γ ∈ Subgroup.zpowers (D.c i)) ∧
    ∀ i b γ, (Q.ρ γ • ·) '' Q.U i b = Q.U i b ↔ γ ∈ Subgroup.zpowers (D.c i) := by
  have h1 : ∀ i b k b' γ, ((Q.ρ γ • ·) '' Q.U i b ∩ Q.U k b').Nonempty →
      i = k ∧ b = b' ∧ γ ∈ Subgroup.zpowers (D.c i) := by
    rintro i b k b' γ ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, q', hq', h⟩
    exact Q.eq_of_smul_wedge hq hq' h.symm
  have hne : ∀ i b, (Q.U i b).Nonempty := fun i b => ⟨_, _, (Q.nonempty_wedge i b).some.2, rfl⟩
  have h2 : ∀ i b, ∀ γ ∈ Subgroup.zpowers (D.c i), (Q.ρ γ • ·) '' Q.U i b = Q.U i b := by
    rintro i b _ ⟨n, rfl⟩
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, (zpow_smul_mem_adsBTZWedge_iff _ n q).2 hq, (Q.rho_zpow_smul i n q).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨_, ⟨_, (zpow_smul_mem_adsBTZWedge_iff (Q.ζ i) (-n) q).2 hq, rfl⟩, (Q.rho_zpow_smul i n _).trans
        (congrArg (Q.g i • ·) ?_)⟩
      rw [smul_smul (adsBTZGamma _ ^ n), ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
  refine ⟨?_, fun i b k b' γ => ⟨h1 i b k b' γ, ?_⟩, fun i b γ => ⟨fun h => (h1 i b i b γ ?_).2.2, h2 i b γ⟩⟩
  · rintro i b _ ⟨q, hq, rfl⟩
    exact Q.smul_wedge_mem i b hq
  · rintro ⟨rfl, rfl, h⟩
    rw [h2 i b γ h, inter_self]; exact hne i b
  · rw [h, inter_self]; exact hne i b

/-! ## 3. The pieces and the two conditions of separation -/

/-- The wedge in `M = Ω/Γ`. -/
def wedgeMap (i : I) (b : Bool) (q : Q.wedge i b) : Q.toDualDomainData.Space :=
  Q.toDualDomainData.proj ⟨Q.g i • (q : kModel (-1) 2), Q.smul_wedge_mem i b q.2⟩

theorem wedgeMap_eq_iff {i k : I} {b b' : Bool} (q : Q.wedge i b) (q' : Q.wedge k b') :
    Q.wedgeMap i b q = Q.wedgeMap k b' q' ↔
      i = k ∧ b = b' ∧ ∃ n : ℤ, (q' : kModel (-1) 2) = adsBTZGamma (Q.ζ i) ^ n • (q : kModel (-1) 2) := by
  rw [wedgeMap, wedgeMap, DualDomainData.proj_eq_proj_iff]
  constructor
  · rintro ⟨γ, h⟩
    have h1 : Q.ρ γ • Q.g i • (q : kModel (-1) 2) = Q.g k • (q' : kModel (-1) 2) := Subtype.ext h
    obtain ⟨rfl, rfl, n, rfl⟩ := Q.eq_of_smul_wedge q.2 q'.2 h1
    rw [show (fun x => D.c i ^ x) n = D.c i ^ n from rfl, rho_zpow_smul] at h1
    exact ⟨rfl, rfl, n, (MulAction.injective (Q.g i) h1).symm⟩
  · rintro ⟨rfl, rfl, n, h⟩
    refine ⟨D.c i ^ n, congrArg Subtype.val (?_ : Q.ρ (D.c i ^ n) • Q.g i • (q : kModel (-1) 2) = Q.g i • _)⟩
    rw [rho_zpow_smul, h]

theorem isLocIso_wedgeMap (i : I) (b : Bool) :
    (adsQuadricStructure.restrictOpens (Q.wedge i b)).IsLocIso Q.toDualDomainData.str (Q.wedgeMap i b) := by
  haveI := Q.nonempty_wedge i b
  refine SingularChartStructure.IsLocIso.comp (B := Q.toDualDomainData.structureOmega)
    (g := Q.toDualDomainData.proj) (fun x => ?_)
    (isIsoEmbedding_smul_adsQuadric (Q.g i) (Q.wedge i b) Q.toDualDomainData.Omega
      fun q hq => Q.smul_wedge_mem i b hq).isLocIso
  obtain ⟨ψ, h1, h2, h3⟩ := Q.toDualDomainData.exists_isIso_proj x
  exact ⟨ψ, h1, fun _ _ => congrFun h2 _, h3⟩

/-- The piece of `ℬ_{ζ_i}` along the ray `b` of `c_i`. -/
def piece (i : I) (b : Bool) : AdSBTZPiece :=
  adsBTZRayPiece 0 (Q.isEnd i).ζ_pos b (Q.isEnd i).ε_eq (Q.rayBound_mem i b).1

/-- The class of a point of the wedge, in the piece. -/
def pieceMap (i : I) (b : Bool) : Q.wedge i b → (Q.piece i b).str.regOpens :=
  adsBTZRayMap 0 (Q.isEnd i).ζ_pos b (Q.isEnd i).ε_eq (Q.rayBound_mem i b).1

theorem exists_embedding (i : I) (b : Bool) : ∃ j : (Q.piece i b).str.regOpens → Q.toDualDomainData.Space,
    ((Q.piece i b).str.restrictOpens (Q.piece i b).str.regOpens).IsIsometricEmbedding Q.toDualDomainData.str j ∧
      ∀ q, j (Q.pieceMap i b q) = Q.wedgeMap i b q :=
  (existsUnique_isIsometricEmbedding_of_wedge 0 (Q.isEnd i).ζ_pos b (Q.isEnd i).ε_eq (Q.rayBound_mem i b).1
    (Q.isLocIso_wedgeMap i b) fun q q' => by rw [Q.wedgeMap_eq_iff]; simp).exists

/-- **The data of the last display of the proof**: `M = Ω/Γ` and, for each `i`, a piece along the future ray (`b =
true`) and one along the past ray (`b = false`). -/
def adjoin : AdjoinLinesData (I × Bool) Q.toDualDomainData.Space where
  A := Q.toDualDomainData.str
  spacetime := Q.toDualDomainData.isSingularAdSSpacetime
  sing_eq := Q.toDualDomainData.str_sing
  P x := Q.piece x.1 x.2
  j x := (Q.exists_embedding x.1 x.2).choose
  isom x := (Q.exists_embedding x.1 x.2).choose_spec.1

theorem adjoin_j (x : I × Bool) (q : Q.wedge x.1 x.2) :
    Q.adjoin.j x (Q.pieceMap x.1 x.2 q) = Q.wedgeMap x.1 x.2 q :=
  (Q.exists_embedding x.1 x.2).choose_spec.2 q

/-- **No sequence of `Ω` that comes near `l₂` in the sense `B₋₁(x_n, a_n) → 0`, `a_n` in the cone of `Λ`, converges in
`M`.** -/
theorem _root_.GX.DualDomainData.proj_not_tendsto {Γ : Type*} [Group Γ] (D : DualDomainData Γ) (x : ℕ → D.Omega)
    (a : ℕ → KAmb 2) (ha : ∀ n, a n ∈ PointedCone.hull ℝ D.Λ) (haX : ∀ n, a n ∈ kModel (-1) 2)
    (h0 : Tendsto (fun n => kPolar (-1) (x n : kModel (-1) 2) (a n)) atTop (𝓝 0)) (y : D.Space) :
    ¬ Tendsto (fun n => D.proj (x n)) atTop (𝓝 y) := by
  intro hy
  induction y using Quotient.inductionOn with | h y => ?_
  obtain ⟨ε, hε, h⟩ := exists_le_kPolar_of_mem_hull D.isCompact y.2
  have hW := ((continuous_subtype_val.comp continuous_subtype_val).continuousAt (x := y)).eventually h
  have ho : IsOpenMap D.proj := isOpenMap_quotient_mk'_mul
  obtain ⟨n, h1, h2⟩ := ((hy.eventually (ho.image_mem_nhds hW)).and (h0.eventually_lt_const hε)).exists
  obtain ⟨z, hz, e⟩ := h1
  obtain ⟨γ, hγ⟩ := D.proj_eq_proj_iff.1 e.symm
  have h3 := hz _ (D.map_mem_hull γ (ha n)) (kGroup_mem_kModel (D.ρ γ).2 (haX n))
  simp only [Function.comp] at h3
  rw [← hγ, kPolar_kGroup] at h3
  linarith

/-- **The two conditions of separation hold.** -/
theorem isSeparated : Q.adjoin.IsSeparated := by
  constructor
  · intro x p hp y s hs
    have hsur := surjective_adsBTZRayMap 0 (Q.isEnd x.1).ζ_pos x.2 (Q.isEnd x.1).ε_eq (Q.rayBound_mem x.1 x.2).1
    choose q hq using fun n => hsur (s n)
    choose t ht a ha v hv e using fun n => (mem_adsBTZWedge_iff_exists (adsBTZSign_eq x.2) (q n).1).1 (q n).2
    have h0 := (adsBTZRayMap_tendsto 0 (Q.isEnd x.1).ζ_pos x.2 (Q.isEnd x.1).ε_eq (Q.rayBound_mem x.1 x.2).1 hp hs hq
      ht ha hv e).2
    have hj : (fun n => Q.adjoin.j x (s n)) = fun n => Q.wedgeMap x.1 x.2 (q n) := funext fun n => by
      rw [← hq n]; exact Q.adjoin_j x (q n)
    rw [hj]
    refine Q.toDualDomainData.proj_not_tendsto _ (fun n => (Q.g x.1).1 (a n))
      (fun n => Q.smul_axis_mem_hull x.1 (ha n)) (fun n => kGroup_mem_kModel (Q.g x.1).2 (a n).2)
      (h0.congr fun n => ?_) y
    exact (kPolar_kGroup (Q.g x.1) _ _).symm
  · intro x x' hx p _ p' _
    refine ⟨univ, univ_mem, univ, univ_mem, fun c c' _ _ h => hx ?_⟩
    obtain ⟨q, rfl⟩ := surjective_adsBTZRayMap 0 (Q.isEnd x.1).ζ_pos x.2 (Q.isEnd x.1).ε_eq
      (Q.rayBound_mem x.1 x.2).1 c
    obtain ⟨q', rfl⟩ := surjective_adsBTZRayMap 0 (Q.isEnd x'.1).ζ_pos x'.2 (Q.isEnd x'.1).ε_eq
      (Q.rayBound_mem x'.1 x'.2).1 c'
    have h1 : Q.wedgeMap x.1 x.2 q = Q.wedgeMap x'.1 x'.2 q' :=
      (Q.adjoin_j x q).symm.trans (h.trans (Q.adjoin_j x' q'))
    obtain ⟨h2, h3, -⟩ := (Q.wedgeMap_eq_iff q q').1 h1
    exact Prod.ext h2 h3

/-! ## 4. The rays in `M̂`, and in the boundary of `Ω` -/

/-- The point `cos s · a + sin s · v` of the quadric, `a` on `l₂` and `v` on the ray: at the time `s` on the time-like
geodesic from `a` to `v`. -/
def segPt {η m ε : ℝ} (hη : η = 1 ∨ η = -1) {a v : kModel (-1) 2} (ha : a ∈ adsBTZAxis) (hv : v ∈ adsBTZHalfLine η m ε)
    (s : ℝ) : kModel (-1) 2 :=
  ⟨Real.cos s • (a : KAmb 2) + Real.sin s • (v : KAmb 2), by
    have h1 : kForm (-1) (a : KAmb 2) = 1 := a.2
    have h2 : kForm (-1) (v : KAmb 2) = 1 := v.2
    have h3 := (adsBTZWedge_time hη ha hv).1
    change kForm (-1) _ = 1
    rw [← kPolar_self] at h1 h2 ⊢
    simp only [kPolar_add_left, kPolar_add_right, kPolar_smul_left, kPolar_smul_right, kPolar_comm (-1) (v : KAmb 2) a,
      h1, h2, h3]
    linear_combination Real.sin_sq_add_cos_sq s⟩

theorem segPt_mem {η m ε : ℝ} (hη : η = 1 ∨ η = -1) {a v : kModel (-1) 2} (ha : a ∈ adsBTZAxis)
    (hv : v ∈ adsBTZHalfLine η m ε) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (π / 2)) : segPt hη ha hv s ∈ adsBTZWedge η m ε :=
  (mem_adsBTZWedge_iff_exists hη _).2 ⟨s, hs, a, ha, v, hv, rfl⟩

/-- **The ray is in the boundary of `Ω`** (l.3266–3269), and it is made of ends of segments in `Ω` that start on `l₂`. -/
theorem smul_halfLine_mem_frontier (i : I) (b : Bool) {v : kModel (-1) 2} (hv : v ∈ Q.halfLine i b) :
    Q.g i • v ∈ frontier (Q.toDualDomainData.Omega : Set (kModel (-1) 2)) := by
  rw [Q.toDualDomainData.Omega.isOpen.frontier_eq]
  constructor
  · have ha : (⟨axisPt 0, by change kForm (-1) _ = 1; exact kForm_axisPt 0⟩ : kModel (-1) 2) ∈ adsBTZAxis :=
      ⟨rfl, by simp [axisPt], by simp [axisPt]⟩
    set f : ℝ → kModel (-1) 2 := fun s => Q.g i • segPt (adsBTZSign_eq b) ha hv s with hf
    have h1 : Continuous f := (continuous_const_smul (Q.g i)).comp
      (((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)).subtype_mk _)
    have h2 : f (π / 2) = Q.g i • v := by
      exact congrArg (Q.g i • ·) (Subtype.ext (by simp [segPt]))
    rw [← h2]
    refine mem_closure_of_tendsto (h1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (π / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < π / 2 by positivity)] with s hs
    exact Q.smul_wedge_mem i b (segPt_mem (adsBTZSign_eq b) ha hv hs)
  · intro h
    obtain ⟨r, hr, ξ, η, -, h1, h2⟩ := (Q.isEnd i).attr
    have h3 := h _ h1
    rw [h2, coe_smul_kModel, kPolar_smul_right, kPolar_kGroup, kPolar_neg_one_eq, hv.1, hv.2.1] at h3
    simp [nullDir] at h3

/-- **The points of the ray, in `M̂`.** -/
def rayPt (i : I) (b : Bool) (v : Q.halfLine i b) : Q.adjoin.Space :=
  Q.adjoin.inV (i, b) ⟨adsBTZQuadClass 0 (Q.isEnd i).ζ_pos v,
    ((adsBTZRayOpens_inter_line 0 (Q.isEnd i).ζ_pos (adsBTZSign_eq b)).symm.subset ⟨v, v.2, rfl⟩).1⟩

theorem range_rayPt (i : I) (b : Bool) : range (Q.rayPt i b) = Q.adjoin.line (i, b) := by
  have hl := adsBTZRayOpens_inter_line 0 (Q.isEnd i).ζ_pos (m := Q.rayBound i b) (ε := Q.ε i) (adsBTZSign_eq b)
  have hP := adsBTZRayPiece_line 0 (Q.isEnd i).ζ_pos b (Q.isEnd i).ε_eq (Q.rayBound_mem i b).1
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, hP.symm.subset (hl.symm.subset ⟨v, v.2, rfl⟩).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, hv, h⟩ := hl.subset ⟨x.2, hP.subset hx⟩
    exact ⟨⟨v, hv⟩, congrArg (Q.adjoin.inV (i, b)) (Subtype.ext h)⟩

/-- **The ray is embedded in `M̂`.** -/
theorem isEmbedding_rayPt (i : I) (b : Bool) : IsEmbedding (Q.rayPt i b) := by
  have hζ := (Q.isEnd i).ζ_pos
  have hm : ∀ v : Q.halfLine i b, adsLiftE (v : kModel (-1) 2) ∈ adsBTZHat := fun v =>
    adsLiftE_mem_hat (adsBTZSign_eq b) v.2.1 v.2.2.1 v.2.2.2.1
  have h1 : Continuous fun v : Q.halfLine i b => adsBTZQuadClass 0 hζ v :=
    (continuousOn_adsBTZClass 0 hζ).comp_continuous (continuous_adsLiftE.comp
      (continuous_subtype_val.comp continuous_subtype_val)) hm
  refine (Q.adjoin.isIsoEmbedding_inV (i, b)).isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.of_comp (h1.subtype_mk _) continuous_subtype_val ?_)
  refine IsEmbedding.of_comp h1 (g := fun z : AdSBTZSpace 0 (Q.ζ i) => ((AdSBTZSpace.x₀ 0 (Q.ζ i) z,
    (0, AdSBTZSpace.y₁ 0 (Q.ζ i) z • eSp 0)) : KAmb 2)) ((AdSBTZSpace.continuous_x₀ 0 (Q.ζ i)).prodMk
      (continuous_const.prodMk ((AdSBTZSpace.continuous_y₁ 0 (Q.ζ i)).smul continuous_const))) ?_
  convert (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal : IsEmbedding fun v : Q.halfLine i b =>
    ((v : kModel (-1) 2) : KAmb 2)) using 1
  funext v
  obtain ⟨e1, e2⟩ := x₀_y₁_adsBTZQuadClass 0 hζ (hm v) v.2.1.ge
  refine kAmb_two_ext e1 v.2.1.symm (Eq.trans ?_ e2) (Eq.trans ?_ v.2.2.1.symm)
  · change (AdSBTZSpace.y₁ 0 (Q.ζ i) (adsBTZQuadClass 0 hζ v) • eSp 0) 0 = _
    simp [eSp]
  · change (AdSBTZSpace.y₁ 0 (Q.ζ i) (adsBTZQuadClass 0 hζ v) • eSp 0) 1 = _
    simp [eSp]

/-- **A point of the ray is the end in `M̂` of the segments of `Ω` that end there.** -/
theorem tendsto_rayPt (i : I) (b : Bool) (v : Q.halfLine i b) {a : kModel (-1) 2} (ha : a ∈ adsBTZAxis)
    {x : ℕ → Q.toDualDomainData.Omega} {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Ioo (0 : ℝ) (π / 2))
    (hx : ∀ n, ((x n : kModel (-1) 2) : KAmb 2) = (Q.g i).1 (Real.cos (s n) • (a : KAmb 2) + Real.sin (s n) • (v : KAmb 2)))
    (h : Tendsto s atTop (𝓝 (π / 2))) :
    Tendsto (fun n => Q.adjoin.inM (Q.toDualDomainData.proj (x n))) atTop (𝓝 (Q.rayPt i b v)) := by
  have h1 := tendsto_adsBTZQuadClass_segment 0 (Q.isEnd i).ζ_pos (adsBTZSign_eq b) ha v.2
    (q := fun n => segPt (adsBTZSign_eq b) ha v.2 (s n)) hs (fun _ => rfl) h
  have hw := fun n => segPt_mem (adsBTZSign_eq b) ha v.2 (hs n)
  have h2 : Tendsto (fun n => ((Q.pieceMap i b ⟨_, hw n⟩).1 : (Q.piece i b).V)) atTop
      (𝓝 ⟨adsBTZQuadClass 0 (Q.isEnd i).ζ_pos v,
        ((adsBTZRayOpens_inter_line 0 (Q.isEnd i).ζ_pos (adsBTZSign_eq b)).symm.subset ⟨v, v.2, rfl⟩).1⟩) :=
    tendsto_subtype_rng.2 h1
  refine (((Q.adjoin.isIsoEmbedding_inV (i, b)).isOpenEmbedding.continuous.tendsto _).comp h2).congr fun n => ?_
  refine (Q.adjoin.inV_reg (i, b) _).trans (congrArg _ ((Q.adjoin_j (i, b) _).trans ?_))
  exact congrArg Q.toDualDomainData.proj (Subtype.ext (Subtype.ext (hx n).symm))

/-! ## 5. The theorem for the data on the quadric -/

/-- **The singular spacetime `M̂` for any data on the quadric.** `M = Ω/Γ`; for each boundary loop `c_i` the two open rays
`b = true`, `b = false` of the dual axis; `M̂` as a space with `M` and the rays embedded in it. -/
theorem printed : Q.adjoin.IsSeparated ∧
    (T2Space Q.adjoin.Space ∧ IsSingularAdSSpacetime Q.adjoin.Space Q.adjoin.str) ∧
    (Q.toDualDomainData.str.IsIsometricEmbedding Q.adjoin.str Q.adjoin.inM ∧
      range Q.adjoin.inM = Q.adjoin.str.singᶜ ∧ Dense (range Q.adjoin.inM)) ∧
    (∀ i b, IsEmbedding (Q.rayPt i b) ∧ IsConnected (range (Q.rayPt i b))) ∧
    (Q.adjoin.str.sing = ⋃ i, ⋃ b, range (Q.rayPt i b)) ∧
    (∀ i b k b', (i, b) ≠ (k, b') → Disjoint (range (Q.rayPt i b)) (range (Q.rayPt k b'))) ∧
    (∀ ℓ, Q.adjoin.str.IsSingularLine ℓ ↔ IsConnected ℓ ∧ ∃ i b, ℓ ⊆ range (Q.rayPt i b)) ∧
    (∀ i b, ∀ z ∈ range (Q.rayPt i b),
      Q.adjoin.str.HasLineClass z {bif b then LinkType.btzFuture else LinkType.btzPast} ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        Q.adjoin.str.IsSingLinePointVia z Δ → C.linkType = bif b then LinkType.btzFuture else LinkType.btzPast) ∧
    ∀ z, ¬ Q.adjoin.str.IsInteraction z := by
  haveI : Nonempty Q.toDualDomainData.Space :=
    let ⟨x, hx⟩ := Q.nonempty_Omega; ⟨Q.toDualDomainData.proj ⟨x, hx⟩⟩
  obtain ⟨h1, h2, -, ⟨h4, h4'⟩, ⟨h5, h5'⟩, h6, h7⟩ := Q.adjoin.printed Q.isSeparated
  have hr : ∀ i b, range (Q.rayPt i b) = Q.adjoin.inV (i, b) '' (Q.adjoin.P (i, b)).r := Q.range_rayPt
  refine ⟨Q.isSeparated, h1, h2, fun i b => ⟨Q.isEmbedding_rayPt i b, ?_⟩, ?_, fun i b k b' h => ?_, fun ℓ => ?_,
    fun i b z hz => ?_, h7⟩
  · rw [hr]; exact (h5 (i, b)).1
  · rw [h4]; simp only [hr]; exact iUnion_prod' _
  · rw [hr, hr]; exact h4' _ _ h
  · rw [h5']; simp only [hr, Prod.exists]
  · rw [hr] at hz; exact h6 (i, b) z hz

end QuadricData

/-! ## 6. The proposition, from two holonomies -/

/-- **The spacetime `M̂` of a pair of holonomies**, with what `bbsprop:pp` (l.3243–3250) asserts of it: the domain `Ω`
and `M = Ω/Γ`, by `toDual`, `M̂` with regular part `M`, and its lines, a future one and a past one for each boundary
loop. -/
structure SingularSpacetime {Γ : Type u} {I : Type w} [Group Γ] (D : HolonomyPair Γ I) where
  /-- `ρ` and `Λ`: they define `Ω` (`GX.dualDomain`), with its free and properly discontinuous action, and `M = Ω/Γ`
  (`GX.DualDomainData.Space`) -/
  toDual : DualDomainData Γ
  /-- `ρ γ` is `x ↦ A x B⁻¹`, `A`, `B` lifts of `h_l γ`, `h_r γ`: the action of l.3190–3194 -/
  lift : ∀ γ, ∃ A B : SL(2, ℝ), pslMk A = D.hl γ ∧ pslMk B = D.hr γ ∧ toDual.ρ γ = adsLRHom (A, B)
  /-- `Λ` is made of null vectors, with `B₋₁ ≥ 0` between them -/
  null : ∀ l ∈ toDual.Λ, l ≠ 0 ∧ kForm (-1) l = 0 ∧ ∀ n ∈ toDual.Λ, 0 ≤ kPolar (-1) l n
  /-- every pair `(x⁺(h_l γ), x⁺(h_r γ))` is under `Λ` -/
  exists_mem : ∀ γ ξ η, D.Attr γ ξ η → ∃ r : ℝ, r ≠ 0 ∧ r • kNull ξ η ∈ toDual.Λ
  /-- `Λ` is the closure of these (l.3205–3206) -/
  eq_closure : toDual.Λ = closure {l ∈ toDual.Λ | ∃ γ ξ η, D.Attr γ ξ η ∧ l = kNull ξ η}
  /-- `Ω` is not empty -/
  nonempty : (toDual.Omega : Set (kModel (-1) 2)).Nonempty
  /-- `M̂` -/
  Space : Type w
  [top : TopologicalSpace Space]
  /-- its structure -/
  str : SingularKStructure (-1) Space
  t2 : T2Space Space
  /-- « a manifold with singularities »: a singular AdS spacetime of record -/
  spacetime : IsSingularAdSSpacetime Space str
  /-- `M → M̂` -/
  incl : toDual.Space → Space
  isom : toDual.str.IsIsometricEmbedding str incl
  /-- **(1)**: « The regular part of `M̂` is `M` » -/
  regular : range incl = str.singᶜ
  dense : Dense (range incl)
  /-- the lines: `true` for the future one -/
  line : I → Bool → Set Space
  sing_eq : str.sing = ⋃ i, ⋃ b, line i b
  disjoint : ∀ i b k b', (i, b) ≠ (k, b') → Disjoint (line i b) (line k b')
  isSingularLine : ∀ i b, str.IsSingularLine (line i b)
  /-- every singular line is a connected part of one of these -/
  isSingularLine_iff : ∀ ℓ, str.IsSingularLine ℓ ↔ IsConnected ℓ ∧ ∃ i b, ℓ ⊆ line i b
  /-- **(2)**: « There is a future BTZ-type singularity … for each boundary component of `M` » -/
  future : ∀ i, ∀ z ∈ line i true, str.HasLineClass z {LinkType.btzFuture}
  /-- **(2)**: « … and a past BTZ-type singularity » -/
  past : ∀ i, ∀ z ∈ line i false, str.HasLineClass z {LinkType.btzPast}
  /-- l.3291–3292: « a neighborhood of `r(c)` in `M̂` is isometric to a neighborhood of `l₁` », that is, of a connected open
  part of one of the two lines of `ℬ_ζ`, `ζ` the length of the boundary component; for the piece of the proof,
  `QuadricData.piece`, this part is an open half of the line (`GX.adsBTZRayOpens_inter_line`) -/
  model : ∀ i b, ∃ P : AdSBTZPiece, P.fut = b ∧ PSL2.trSq (D.hl (D.c i)) = 4 * Real.cosh (P.ζ / 2) ^ 2 ∧
    ∃ h : P.V → Space, P.str.IsIsometricEmbedding str h ∧ IsOpen (range h) ∧ h '' P.r = line i b
  noInteraction : ∀ z, ¬ str.IsInteraction z

attribute [instance] SingularSpacetime.top

/-- The singular spacetime of the data on the quadric. -/
def QuadricData.singularSpacetime {Γ : Type u} {I : Type w} [Group Γ] {D : HolonomyPair Γ I} (Q : D.QuadricData) :
    D.SingularSpacetime where
  toDual := Q.toDualDomainData
  lift := Q.lift
  null l hl := ⟨fun h => by simpa [h] using Q.norm_eq_one l hl, Q.null l hl, Q.nonneg l hl⟩
  exists_mem := Q.exists_mem
  eq_closure := Q.eq_closure
  nonempty := Q.nonempty_Omega
  Space := Q.adjoin.Space
  str := Q.adjoin.str
  t2 := Q.printed.2.1.1
  spacetime := Q.printed.2.1.2
  incl := Q.adjoin.inM
  isom := Q.printed.2.2.1.1
  regular := Q.printed.2.2.1.2.1
  dense := Q.printed.2.2.1.2.2
  line i b := range (Q.rayPt i b)
  sing_eq := Q.printed.2.2.2.2.1
  disjoint := Q.printed.2.2.2.2.2.1
  isSingularLine i b := (Q.printed.2.2.2.2.2.2.1 _).2 ⟨(Q.printed.2.2.2.1 i b).2, i, b, Subset.rfl⟩
  isSingularLine_iff := Q.printed.2.2.2.2.2.2.1
  future i z hz := (Q.printed.2.2.2.2.2.2.2.1 i true z hz).1
  past i z hz := (Q.printed.2.2.2.2.2.2.2.1 i false z hz).1
  model i b := ⟨Q.piece i b, rfl, (Q.isEnd i).trSq_eq, Q.adjoin.inV (i, b), Q.adjoin.isIsoEmbedding_inV (i, b),
    (Q.adjoin.isIsoEmbedding_inV (i, b)).isOpenEmbedding.isOpen_range, (Q.range_rayPt i b).symm⟩
  noInteraction := Q.printed.2.2.2.2.2.2.2.2

/-- **The spacetime `M̂` exists**, the statement of `bbsprop:pp` (l.3243–3250) for the holonomies: for every pair of
holonomies with (H1)–(H4) there are `Ω`, `M = Ω/Γ` and a Hausdorff singular AdS spacetime `M̂`, with regular part `M`,
the singular lines of which are, for each boundary loop, one future and one past BTZ-type line; it has no interaction.
No theorem on `Ω` is cited. -/
theorem nonempty_singularSpacetime {Γ : Type u} {I : Type w} [Group Γ] (D : HolonomyPair Γ I) :
    Nonempty D.SingularSpacetime :=
  D.nonempty_quadricData.map QuadricData.singularSpacetime

end HolonomyPair

/-- **Instance**: the pair of pants, `h_l = h_r`, with two of its boundary loops. `M̂` exists, and it has four disjoint
singular lines, none of them empty: two future ones and two past ones. -/
theorem Pants.nonempty_singularSpacetime_pantsPair : ∃ N : Pants.pantsPair.SingularSpacetime,
    (∀ i b, (N.line i b).Nonempty) ∧ Function.Injective fun x : Bool × Bool => N.line x.1 x.2 := by
  obtain ⟨N⟩ := Pants.pantsPair.nonempty_singularSpacetime
  have h : ∀ i b, (N.line i b).Nonempty := fun i b => (N.isSingularLine i b).1.nonempty
  refine ⟨N, h, fun x y hxy => ?_⟩
  by_contra hne
  have := N.disjoint x.1 x.2 y.1 y.2 hne
  rw [show N.line x.1 x.2 = N.line y.1 y.2 from hxy, disjoint_self] at this
  exact (h y.1 y.2).ne_empty this

end GX
