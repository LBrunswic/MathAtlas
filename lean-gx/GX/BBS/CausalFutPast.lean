import GX.BBS.FutPastLine

/-!
# BBS § 3.6, l.1035–1037: the causal future and past `J^±` of the vertex of `e(𝔢(L))` at `κ = −1` are the vertex and `e` of the closed time-like part of `𝔢(L)`; `I^± ⊆ J^±`, `closure I^± ⊆ J^±`, and a light-like singular line lies in `J^±` but not in `I^±`

Target `T-bbs-jpm` (`roadmap/roadmap.toml`; research row on `T-bbs-futpast`; DEC-213, DEC-214,
DEC-255 (a), (b)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1032–1042 (`sub.futpast`).
Imports the strict `GX.BBS.FutPastLine` (with `GX.BBS.FutPast`, `GX.BBS.HSFutPast`). 0 `sorry`,
standard axioms only.

No label: l.1035–1037 is prose inside `sub.futpast`, so nothing is marked. FutPast's SCOPE (c)
left `J^±` « defined, not computed »; this module computes them at the vertex of every local
model `e(𝔢(L))`, `κ = −1`, every `L`, every `Δ`.

> Once introduced this notion one can define the future $I^+(x)$ of a point $x$ as the set of final
> extremities of future oriented time-like curves starting from $x$. Similarly, one defines the past
> $I^-(x)$, and the causal past/future $J^\pm(x)$. (l.1035–1037)
>
> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a
> space-like singular line, or to go for a while along a time-like or a light-like singular line.
> (l.1032–1034)

## Main declarations

* **The closed time-like part of `𝔢(L)`** (§ 2): `GX.CausCone b` (the closed future, `b = true`, or
  past causal cone of `ℝ^{1,2}`, `0` included), `GX.closedPiece b = ℍ²± ∪ ∂ℍ²±`
  (`mem_closedPiece_iff`), `GX.GammaLinkCircle.DevData.causPart b` (the points of `𝔢(L)` whose
  developed direction is future (past) causal, read on the covering like `hypPart`; at a regular
  point through any chart, `mem_causPart_iff_chart`, `causCone_lift_iff`; at the apices,
  `north_mem_causPart_iff`, `south_mem_causPart_iff`). It is closed (`isClosed_causPart`) and
  contains `ℍ^±(𝔢(L))` and its closure (`hypPart_subset_causPart`,
  `closure_hypPart_subset_causPart`). `Ξ₋₁(u)` is in the closed cone of `p₀` iff `u` is causal
  (`GX.kStraight_mem_closedCone_iff`).
* **The closed barrier lemma** (§ 1): `GX.mem_closedCone_of_kle_bd`: from a point of the light
  cone of `p₀` (`x₀ = 1`) the local causal future (past) stays in the closed local future (past)
  of `p₀` among the points with `x₀ ≥ 0`; `GX.fst_eq_one_of_mem_closedCone` (closed minus open
  cone is the light cone); `GX.kle_refl` (`KLe κ` is reflexive, every `κ`).
* **Curves** (§ 3): `IsCurve.mono`; the constant curve is causal (`isCurve_const`), so
  `x ∈ J^±(x)` (`mem_causalFuture_self`); `I^± ⊆ J^±` (`chronFuture_subset_causalFuture`,
  `chronPast_subset_causalPast`), every `κ`, every point; the radial causal curves
  (`GX.kle_kStraight_smul`, `kle_radial`, `suspCone_subset_radial_caus`), running along a
  time-like or light-like singular line when the point is on it (DEC-255 (b)).
* **`J^±` of the vertex** (§ 4, `κ = −1`): `causalFuture_vertex`,
  `J⁺(x) = {x} ∪ e(causPart true)`, and `causalPast_vertex`; `⊆` by the closed barrier argument
  along the curve (`IsCl`, `isClosed_isCl`, `isCl_step`, `GX.Icc_subset_of_step`,
  `causalFuture_subset_isCl`, `causalPast_subset_isCl`), `⊇` by the radial curves and the
  constant curve. Consequences: `J^±(x)` closed (`isClosed_causalFuture`), `closure I^±(x) ⊆
  J^±(x)` (`closure_chronFuture_subset`), `x ∈ J⁺(x) ∖ I⁺(x)` (`vertex_mem_causalFuture_diff`).
* **Light-like rays** (§ 4): `lightlike_line_mem_causalFuture` (`p ∈ ∂ℍ²₊`: the whole singular ray
  `[p̄, r]`, `r > 0`, is in `J⁺ ∖ I⁺`); `exists_lightRay_of_timelike` (`Q(p) < 0`: a regular point
  on a light-like ray from the vertex in `J⁺ ∖ I⁺`).
* **Instances** (§ 5): `GX.exists_elliptic_causalFuture_ne` (the time-like circle at the pole of
  FutPastLine's `exists_timelike_line_futpast`, a vertex, a regular point of `J⁺ ∖ I⁺`);
  `GX.exists_lightlike_line_causalFuture` (the degree-`2` light-like circle of
  `exists_lightlike_degree_two_mul` at `p = (1, e₀) ∈ ∂ℍ²₊`, a vertex, its singular line in
  `J⁺ ∖ I⁺`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS spacetime (l.1026) | ⚠ the local model `e(𝔢(L))` at `κ = −1`, every `L`, every `Δ`, at its vertex; `I^± ⊆ J^±` and `x ∈ J^±(x)` at every point and every `κ` |
| causal curves through singular points (l.1032–1034) | ✓ FutPast's `DevData.IsCurve` with `R = KLe (−1)` (DEC-255 (a), (b)) |
| `J^±(x)` (l.1037) | ✓ FutPast's `causalFuture`, `causalPast`: final (initial) extremities of future causal curves on `[0, 1]` |
| « the closed hyperbolic part » (the roadmap row's phrase) | ⚠ reading (DEC-213, definitional): the lift-level `causPart`, which contains `closure ℍ^±(𝔢(L))`; their equality is not claimed (SCOPE (b)) |

## SCOPE (disclosed)

* **(a) `x ∈ J^±(x)`.** FutPast's curve notion admits the constant curve (`KLe κ` is reflexive,
  `kle_refl`, and the line clause only compares developed values), so the vertex is in `J^±` of
  itself and never in `I^±` (`KLt` is irreflexive); this is a property of the definitions of
  record, not a choice made here. Hence `J⁺(x) = {x} ∪ e(causPart true)`.
* **(b) The closed hyperbolic part.** `J⁺(x)` is `e` of the lift-level closed part `causPart`;
  `closure (hypPart b) ⊆ causPart b` is proved, the converse (every causal direction of `𝔢(L)` a
  limit of time-like ones) is not, so `J⁺ = {x} ∪ e(closure ℍ⁺)` is not claimed.
* **(c) Not here.** Points of the line other than the vertex (FutPastLine's centring translation
  carries `J^±_U`, `IsIso.image_futIn`, but no equality is drawn here), and `J^±` in an arbitrary
  singular AdS spacetime (the germ-rigidity of local models, T-bbs-futpast-converse).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The local causal relation near the light cone of `p₀` -/

section Rel

/-- **`KLe κ` is reflexive** on `X_κ`: the tangent part of `a` at `a` is `0`, future causal. So
the constant curve is causal (and never time-like). -/
theorem kle_refl {κ : ℝ} {d : ℕ} {a : KAmb d} (ha : a ∈ kModel κ d) : KLe κ a a := by
  have h1 : kPolar κ a a = 1 := by rw [kPolar_self]; exact ha
  refine ⟨by rw [h1]; norm_num, ?_⟩
  rw [h1, one_smul, sub_self]
  refine ⟨by simp [kMetric, Causal.Flat.minkQ], ?_⟩
  unfold kTime
  split_ifs <;> simp

/-- **The closed barrier lemma** (future): a point `q` in the local causal future of a point `a`
of the light cone of `p₀` (`a₀ = 1`, `a_t ≥ 0`) lies in the closed local future of `p₀`, as soon
as `q₀ ≥ 0`. -/
theorem mem_closedCone_true_of_kle {a q : KAmb 2} (ha : a ∈ kModel (-1) 2)
    (hq : q ∈ kModel (-1) 2) (ha1 : a.1 = 1) (hat : 0 ≤ a.2.1) (h : KLe (-1) a q)
    (hq0 : 0 ≤ q.1) : q ∈ closedCone true := by
  rw [kle_neg_one_iff ha hq] at h
  obtain ⟨-, hP, hω⟩ := h
  have e₁ : kForm (-1) a = 1 := ha
  have e : kForm (-1) q = 1 := hq
  rw [kForm_neg_one] at e₁ e
  simp only [adsTime] at hω
  simp only [kPolar, Causal.Flat.minkB] at hP
  rw [ha1] at hω hP e₁
  set τ := a.2.1
  have hna : ‖a.2.2‖ = τ := by
    have : ‖a.2.2‖ ^ 2 = τ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hat).1 this
  have hqt : q.1 * τ ≤ q.2.1 := by linarith
  have hqt0 : 0 ≤ q.2.1 := le_trans (mul_nonneg hq0 hat) hqt
  refine ⟨?_, by simpa [tSign] using hqt0⟩
  by_contra hgt
  push Not at hgt
  have hCS : inner ℝ a.2.2 q.2.2 ≤ τ * ‖q.2.2‖ := by
    rw [← hna]; exact real_inner_le_norm _ _
  have hnq : ‖q.2.2‖ ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 - 1 := by linarith
  set n := ‖q.2.2‖
  have hn0 : 0 ≤ n := norm_nonneg _
  have hK : q.1 - 1 + τ * q.2.1 ≤ τ * n := by nlinarith
  have hKpos : 0 < q.1 - 1 + τ * q.2.1 := by nlinarith
  have hsq : (q.1 - 1 + τ * q.2.1) ^ 2 ≤ τ ^ 2 * n ^ 2 := by
    have := mul_le_mul hK hK hKpos.le (by positivity)
    nlinarith
  rw [hnq] at hsq
  have h2 : 2 * τ ^ 2 * q.1 * (q.1 - 1) ≤ 2 * τ * q.2.1 * (q.1 - 1) := by
    have h1 : 0 < q.1 - 1 := by linarith
    have : τ * (q.1 * τ) ≤ τ * q.2.1 := mul_le_mul_of_nonneg_left hqt hat
    nlinarith
  have h3 : (q.1 - 1) * ((q.1 - 1) * (1 + τ ^ 2)) ≤ 0 := by nlinarith
  have h4 : 0 < (q.1 - 1) * ((q.1 - 1) * (1 + τ ^ 2)) := by
    have h1 : 0 < q.1 - 1 := by linarith
    positivity
  linarith

/-- **The closed barrier lemma**, future (`b = true`) and past (`b = false`): from a point `a` of
the light cone of `p₀` (`a₀ = 1`), the local causal future (past) stays in the closed local
future (past) of `p₀`, among the points with `q₀ ≥ 0`. -/
theorem mem_closedCone_of_kle_bd {b : Bool} {a q : KAmb 2} (ha : a ∈ kModel (-1) 2)
    (hq : q ∈ kModel (-1) 2) (ha1 : a.1 = 1) (hat : 0 ≤ tSign b a.2.1)
    (h : if b then KLe (-1) a q else KLe (-1) q a) (hq0 : 0 ≤ q.1) : q ∈ closedCone b := by
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    rw [← kle_adsRev_iff hq ha] at h
    have := mem_closedCone_true_of_kle (adsRev_mem ha) (adsRev_mem hq) ha1
      (by simpa [tSign, adsRev] using hat) h hq0
    simpa [closedCone, tSign, adsRev] using this
  · simp only [if_true] at h
    exact mem_closedCone_true_of_kle ha hq ha1 (by simpa [tSign] using hat) h hq0

/-- On `E₋₁(p₀)`, the closed cone minus the open cone is the light cone `x₀ = 1`. -/
theorem fst_eq_one_of_mem_closedCone {b : Bool} {q : KAmb 2} (hq : q ∈ kModel (-1) 2)
    (h1 : -1 < q.1) (hc : q ∈ closedCone b) (ho : q ∉ openCone b) : q.1 = 1 := by
  obtain ⟨hc1, hct⟩ := hc
  rcases hc1.lt_or_eq with hlt | heq
  · exfalso
    apply ho
    refine ⟨h1, hlt, ?_⟩
    rcases hct.lt_or_eq with h | h
    · exact h
    · exfalso
      have ht : q.2.1 = 0 := by
        cases b
        · simp only [tSign, Bool.false_eq_true, if_false] at h; linarith
        · simp only [tSign, if_true] at h; linarith
      have e : kForm (-1) q = 1 := hq
      rw [kForm_neg_one, ht] at e
      nlinarith [norm_nonneg q.2.2]
  · exact heq

end Rel

/-! ## 2. Closed cones of `ℝ^{1,2}` and `HS²`, the closed time-like part of `𝔢(L)` -/

section Cones

/-- **The closed future (`b = true`) or past (`b = false`) causal cone of `ℝ^{1,2}`.** -/
def CausCone : Bool → 𝕄 → Prop
  | true, v => Causal.Flat.IsFutureCausal v
  | false, v => Causal.Flat.IsFutureCausal (-v)

theorem causCone_smul {b : Bool} {c : ℝ} (hc : 0 < c) {v : 𝕄} :
    CausCone b (c • v) ↔ CausCone b v := by
  have key : ∀ w : 𝕄, Causal.Flat.IsFutureCausal (c • w) ↔ Causal.Flat.IsFutureCausal w :=
    fun w => by
      simp only [Causal.Flat.IsFutureCausal, Prod.smul_fst, smul_eq_mul, Causal.Flat.minkQ_smul]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(mul_nonneg_iff_of_pos_left hc).1 h1, ?_⟩
        by_contra hQ
        push Not at hQ
        nlinarith [mul_pos (pow_pos hc 2) hQ]
      · rintro ⟨h1, h2⟩
        exact ⟨mul_nonneg hc.le h1, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h2⟩
  cases b
  · show Causal.Flat.IsFutureCausal (-(c • v)) ↔ Causal.Flat.IsFutureCausal (-v)
    rw [← smul_neg]; exact key _
  · exact key v

theorem isClosed_causCone (b : Bool) : IsClosed {v : 𝕄 | CausCone b v} := by
  have h : IsClosed {v : 𝕄 | Causal.Flat.IsFutureCausal v} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le Causal.Flat.continuous_minkQ continuous_const)
  cases b
  · exact h.preimage continuous_neg
  · exact h

theorem HypCone.causCone {b : Bool} {v : 𝕄} (h : HypCone b v) : CausCone b v := by
  cases b
  · exact ⟨h.1.le, h.2.le⟩
  · exact ⟨h.1.le, h.2.le⟩

/-- A causal vector of negative square is time-like. -/
theorem hypCone_of_causCone {b : Bool} {v : 𝕄} (h : CausCone b v)
    (hQ : Causal.Flat.minkQ v < 0) : HypCone b v := by
  cases b
  · have hQ' : Causal.Flat.minkQ (-v) < 0 := by rwa [Causal.Flat.minkQ_neg]
    refine ⟨lt_of_le_of_ne h.1 fun h0 => ?_, hQ'⟩
    exact (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt hQ'
  · refine ⟨lt_of_le_of_ne h.1 fun h0 => ?_, hQ⟩
    exact (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt hQ

theorem kStrX_le_one_iff (y : ℝ) : kStrX y ≤ 1 ↔ 0 ≤ y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [kStrX_of_nonpos hy]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      have : 1 < √(1 - y) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
      linarith
    · intro h
      rw [le_antisymm hy h]; simp
  · rw [kStrX_of_pos hy, div_le_one (by positivity)]
    constructor <;> intro _ <;> linarith

/-- **The closed cone of `p₀` read through `Ξ₋₁`**: `Ξ₋₁(u)` lies in the closed local future
(past) of `p₀` iff `u` is future (past) causal (`u = 0` included: `Ξ₋₁(0) = p₀`). -/
theorem kStraight_mem_closedCone_iff (b : Bool) (u : 𝕄) :
    kStraight (-1) u ∈ closedCone b ↔ CausCone b u := by
  have hM := kStrM_pos ((-1) * Causal.Flat.minkQ u)
  simp only [closedCone, kStraight, mem_setOf_eq, Prod.smul_fst, smul_eq_mul]
  rw [kStrX_le_one_iff]
  cases b
  · simp only [tSign, Bool.false_eq_true, if_false, CausCone, Causal.Flat.IsFutureCausal,
      Prod.fst_neg, Causal.Flat.minkQ_neg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by nlinarith⟩
  · simp only [tSign, if_true, CausCone, Causal.Flat.IsFutureCausal]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by positivity⟩

/-- **The closed future (past) hemisphere of `HS²`**: `ℍ²±` with its boundary `∂ℍ²±`. -/
def closedPiece (b : Bool) : Set (HS 2) := HS.piece 2 (hypPiece b) ∪ HS.piece 2 (bdPiece b)

theorem mem_closedPiece_iff (σ : HS 2) (b : Bool) :
    σ ∈ closedPiece b ↔ CausCone b (σ : 𝕄) := by
  have h0 : (σ : 𝕄) ≠ 0 := raySphere_ne_zero σ
  have hne : ∀ v : 𝕄, v ≠ 0 → Causal.Flat.minkQ v ≤ 0 → v.1 ≠ 0 := fun v hv hq h =>
    hv (Causal.Flat.eq_zero_of_fst_eq_zero h hq)
  cases b
  · show (Causal.Flat.IsFutureTimelike (-(σ : 𝕄)) ∨
      (Causal.Flat.minkQ (σ : 𝕄) = 0 ∧ (σ : 𝕄).1 < 0)) ↔ Causal.Flat.IsFutureCausal (-(σ : 𝕄))
    simp only [Causal.Flat.IsFutureTimelike, Causal.Flat.IsFutureCausal, Prod.fst_neg,
      Causal.Flat.minkQ_neg]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨by linarith, h1.le⟩
    · rintro ⟨h1, h2⟩
      have h3 := hne _ h0 h2
      rcases h2.lt_or_eq with hQ | hQ
      · exact Or.inl ⟨lt_of_le_of_ne h1 (fun h => h3 (by linarith)), hQ⟩
      · exact Or.inr ⟨hQ, lt_of_le_of_ne (by linarith) h3⟩
  · show (Causal.Flat.IsFutureTimelike (σ : 𝕄) ∨
      (Causal.Flat.minkQ (σ : 𝕄) = 0 ∧ 0 < (σ : 𝕄).1)) ↔ Causal.Flat.IsFutureCausal (σ : 𝕄)
    simp only [Causal.Flat.IsFutureTimelike, Causal.Flat.IsFutureCausal]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨h2.le, h1.le⟩
    · rintro ⟨h1, h2⟩
      have h3 := hne _ h0 h2
      rcases h2.lt_or_eq with hQ | hQ
      · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm h3), hQ⟩
      · exact Or.inr ⟨hQ, lt_of_le_of_ne h1 (Ne.symm h3)⟩

theorem smul_mem_closedPiece_iff (A : Causal.Flat.lorentz 2) {σ : HS 2} (b : Bool) :
    A • σ ∈ closedPiece b ↔ σ ∈ closedPiece b := by
  simp only [closedPiece, mem_union, HS.smul_mem_piece_iff]

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- The lift of the closed time-like part to the covering: the `(s, t)` whose developed point
`[cos t p + sin t w(s)]` lies in the closed hemisphere `ℍ²± ∪ ∂ℍ²±`. -/
def causLift (b : Bool) : Set (ℝ × Icc (0 : ℝ) Real.pi) :=
  {q | arcPt C.pt (Δ.vlift q.1) q.2 ∈ closedPiece b}

/-- **The closed future (`b = true`) and past (`b = false`) time-like part of `𝔢(L)`**: the
points whose developed image is future (past) causal, the apices included when `±p` is; it
contains `ℍ^±(𝔢(L))` and its closure (`closure_hypPart_subset_causPart`). -/
def causPart (b : Bool) : Set (BiSusp L) := Δ.cov '' Δ.causLift b

theorem mem_causLift_iff (b : Bool) (q : ℝ × Icc (0 : ℝ) Real.pi) :
    q ∈ Δ.causLift b ↔ CausCone b (arcComb C.pt (Δ.vlift q.1) q.2) := by
  have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne q.1) q.2
  show arcPt C.pt (Δ.vlift q.1) q.2 ∈ closedPiece b ↔ _
  rw [mem_closedPiece_iff, arcPt, coe_rayNormalize _ hv, causCone_smul (inv_pos.2 (norm_pos_iff.2 hv))]
  rfl

/-- At a regular point, `x ∈ causPart b` iff its value in any HS-chart is in the closed
hemisphere. -/
theorem mem_causPart_iff_chart {χ : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (hχ : χ ∈ Δ.suspAtlas) {x : BiSusp L} (hx : x ∈ χ.source) (b : Bool) :
    x ∈ Δ.causPart b ↔ χ x ∈ closedPiece b := by
  have hxr : x ∉ BiSusp.poles L := by
    have : x ∈ support Δ.suspAtlas := mem_support.2 ⟨χ, hχ, hx⟩
    rw [Δ.support_suspAtlas] at this; exact this
  have key : ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), BiSusp.mk (Δ.E s) t = x →
      (arcPt C.pt (Δ.vlift s) t ∈ closedPiece b ↔ χ x ∈ closedPiece b) := fun s t hst => by
    have h0 := BiSusp.notMem_poles_iff.1 hxr
    rw [← hst, BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.chart_eq hχ h0.1 h0.2 (hst ▸ hx)
    rw [← hst, hg.self_of_nhds t, smul_mem_closedPiece_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q.1 q.2 rfl).1 hq
  · intro h
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    exact ⟨(s, t), (key s t rfl).2 h, rfl⟩

theorem north_mem_causPart_iff (b : Bool) :
    haveI := C.nonempty
    BiSusp.north L ∈ Δ.causPart b ↔ C.pt ∈ closedPiece b := by
  haveI := C.nonempty
  constructor
  · rintro ⟨q, hq, hqn⟩
    have h0 : (q.2 : ℝ) = 0 := by
      have := congrArg BiSusp.ht hqn
      rwa [cov, BiSusp.ht_mk, BiSusp.north, BiSusp.ht_mk] at this
    have hq' : arcPt C.pt (Δ.vlift q.1) q.2 ∈ closedPiece b := hq
    rwa [h0, arcPt_zero] at hq'
  · intro h
    refine ⟨(0, ⟨0, le_rfl, Real.pi_pos.le⟩), ?_, ?_⟩
    · show arcPt C.pt (Δ.vlift 0) 0 ∈ closedPiece b
      rwa [arcPt_zero]
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem south_mem_causPart_iff (b : Bool) :
    haveI := C.nonempty
    BiSusp.south L ∈ Δ.causPart b ↔ -C.pt ∈ closedPiece b := by
  haveI := C.nonempty
  constructor
  · rintro ⟨q, hq, hqn⟩
    have h0 : (q.2 : ℝ) = Real.pi := by
      have := congrArg BiSusp.ht hqn
      rwa [cov, BiSusp.ht_mk, BiSusp.south, BiSusp.ht_mk] at this
    have hq' : arcPt C.pt (Δ.vlift q.1) q.2 ∈ closedPiece b := hq
    rwa [h0, arcPt_pi] at hq'
  · intro h
    refine ⟨(0, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩), ?_, ?_⟩
    · show arcPt C.pt (Δ.vlift 0) Real.pi ∈ closedPiece b
      rwa [arcPt_pi]
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem hypPart_subset_causPart (b : Bool) : Δ.hypPart b ⊆ Δ.causPart b := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, Or.inl hq, rfl⟩

theorem causCone_lift_iff {a : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedAtlas) {x : BiSusp L}
    (hx : x ∈ a.chart.source) (b : Bool) : CausCone b (a.lift x) ↔ x ∈ Δ.causPart b := by
  have hχ : a.chart ∈ Δ.suspAtlas := by
    rw [← Δ.chart_image_liftedAtlas]; exact ⟨a, ha, rfl⟩
  rw [Δ.mem_causPart_iff_chart hχ hx b, mem_closedPiece_iff, a.lift_eq x hx,
    causCone_smul (norm_pos_iff.2 (a.lift_ne x hx))]

end GammaLinkCircle.DevData

end Cones

/-! ## 3. Causal curves: monotonicity, the constant curve, the radial causal curves -/

section Curves

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **A curve for a relation is a curve for any weaker relation.** -/
theorem IsCurve.mono {κ : ℝ} {R R' : KAmb 2 → KAmb 2 → Prop} (hR : ∀ a b, R a b → R' a b)
    {γ : ℝ → Susp (BiSusp L)} (h : Δ.IsCurve κ R γ) : Δ.IsCurve κ R' γ := by
  obtain ⟨hc, hreg, hline⟩ := h
  refine ⟨hc, fun s hs hns => ?_, fun s hs hsg => ?_⟩
  · obtain ⟨e, he, ε, hε, h⟩ := hreg s hs hns
    exact ⟨e, he, ε, hε, fun s₁ hs₁ =>
      ⟨(h s₁ hs₁).1, fun s₂ hs₂ h12 => hR _ _ ((h s₁ hs₁).2 s₂ hs₂ h12)⟩⟩
  · obtain ⟨ε, hε, h⟩ := hline s hs hsg
    exact ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 ho q₁ q₂ hq₁ hq₂ =>
      hR _ _ (h s₁ hs₁ s₂ hs₂ h12 ho q₁ q₂ hq₁ hq₂)⟩

/-- **The constant curve is causal** (every `κ`): `KLe κ` is reflexive. -/
theorem isCurve_const (κ : ℝ) (x : Susp (BiSusp L)) : Δ.IsCurve κ (KLe κ) fun _ => x := by
  refine ⟨continuousOn_const, fun s _ hns => ?_, fun s _ hsg => ?_⟩
  · obtain ⟨e, he, hxe⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hns
    exact ⟨e, he, 1, one_pos, fun _ _ => ⟨hxe, fun _ _ _ => kle_refl (e x).2⟩⟩
  · refine ⟨1, one_pos, fun _ _ _ _ _ _ q₁ q₂ hq₁ hq₂ => ?_⟩
    have e₁ : q₁ = C.lineVal κ x := by
      rcases hq₁ with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd hsg h
      · rfl
    have e₂ : q₂ = C.lineVal κ x := by
      rcases hq₂ with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd hsg h
      · rfl
    rw [e₂, ← e₁]
    exact kle_refl (IsDevVal.mem Δ hq₁).1

/-- **`x ∈ J⁺(x)`** (the constant curve; every `κ`, every point). -/
theorem mem_causalFuture_self (κ : ℝ) (x : Susp (BiSusp L)) : x ∈ Δ.causalFuture κ x :=
  ⟨_, Δ.isCurve_const κ x, rfl, rfl⟩

/-- **`x ∈ J⁻(x)`.** -/
theorem mem_causalPast_self (κ : ℝ) (x : Susp (BiSusp L)) : x ∈ Δ.causalPast κ x :=
  ⟨_, Δ.isCurve_const κ x, rfl, rfl⟩

/-- **`I⁺(x) ⊆ J⁺(x)`** (every `κ`, every point): a time-like curve is causal. -/
theorem chronFuture_subset_causalFuture (κ : ℝ) (x : Susp (BiSusp L)) :
    Δ.chronFuture κ x ⊆ Δ.causalFuture κ x := fun _ ⟨γ, hγ, h0, h1⟩ =>
  ⟨γ, hγ.mono Δ (fun _ _ h => h.kle), h0, h1⟩

/-- **`I⁻(x) ⊆ J⁻(x)`.** -/
theorem chronPast_subset_causalPast (κ : ℝ) (x : Susp (BiSusp L)) :
    Δ.chronPast κ x ⊆ Δ.causalPast κ x := fun _ ⟨γ, hγ, h0, h1⟩ =>
  ⟨γ, hγ.mono Δ (fun _ _ h => h.kle), h0, h1⟩

end GammaLinkCircle.DevData

/-- **A causal geodesic through `p₀`**: `t ↦ Ξ₋₁(t w)`, `w` future causal (time-like or
light-like), is causal on each side of `p₀`. -/
theorem kle_kStraight_smul {w : 𝕄} (hw : Causal.Flat.IsFutureCausal w) {t₁ t₂ : ℝ}
    (h12 : t₁ < t₂) (h0 : 0 ≤ t₁ * t₂) :
    KLe (-1) (kStraight (-1) (t₁ • w)) (kStraight (-1) (t₂ • w)) := by
  rcases hw.2.lt_or_eq with hQ | hQ
  · have hwt : Causal.Flat.IsFutureTimelike w :=
      ⟨lt_of_le_of_ne hw.1 fun h => (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h.symm).not_gt hQ,
        hQ⟩
    exact (klt_kStraight_smul hwt h12 h0).kle
  · have e : ∀ t : ℝ, kStraight (-1) (t • w) = ((1 : ℝ), t • w) := fun t => by
      simp only [kStraight, Causal.Flat.minkQ_smul, hQ, mul_zero, kStrX_of_nonpos le_rfl,
        kStrM_of_nonpos le_rfl, sub_zero, Real.sqrt_one, one_smul]
    have hm : ∀ t : ℝ, ((1 : ℝ), t • w) ∈ kModel (-1) 2 := fun t => by
      rw [← e]; exact kE_subset _ (kStraight_mem_kE _ _)
    rw [e, e, kle_neg_one_iff (hm _) (hm _)]
    simp only [kPolar, adsTime, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      ← Causal.Flat.minkQ_eq_minkB, hQ, Prod.smul_fst, smul_eq_mul]
    refine ⟨by norm_num, by norm_num, by nlinarith [hw.1]⟩

/-- **Radial causality**: along `s ↦ Ξ₋₁(radPar s · w)`, `w` future (past) causal, the curve is
causal. -/
theorem GammaLinkCircle.DevData.kle_radial {b : Bool} {w : 𝕄} (hw : CausCone b w) {r : ℝ} (hr : 0 < r) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc (0 : ℝ) 1) (h2 : s₂ ∈ Icc (0 : ℝ) 1) (h12 : s₁ < s₂) :
    KLe (-1) (kStraight (-1) (radPar b r s₁ • w)) (kStraight (-1) (radPar b r s₂ • w)) := by
  cases b
  · simp only [radPar, Bool.false_eq_true, if_false]
    have e : ∀ s : ℝ, ((1 - s) * r) • w = (-((1 - s) * r)) • (-w) := fun s => by
      rw [neg_smul, smul_neg, neg_neg]
    rw [e, e]
    refine kle_kStraight_smul hw (by nlinarith) ?_
    have : 0 ≤ (1 - s₁) * r := mul_nonneg (by linarith [h1.2]) hr.le
    have : 0 ≤ (1 - s₂) * r := mul_nonneg (by linarith [h2.2]) hr.le
    nlinarith
  · simp only [radPar, if_true]
    refine kle_kStraight_smul hw (by nlinarith) ?_
    have : 0 ≤ s₁ * r := mul_nonneg h1.1 hr.le
    have : 0 ≤ s₂ * r := mul_nonneg h2.1 hr.le
    nlinarith

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- The developed values along the ray over a regular point of the closed part. -/
theorem devVal_ray_reg_caus {κ : ℝ} {x : BiSusp L} (hxp : x ∉ BiSusp.poles L) {b : Bool}
    (hx : x ∈ Δ.causPart b) {t : ℝ} (ht : 0 < t) {q : KAmb 2}
    (h : Δ.IsDevVal κ (Susp.mk (x, Real.toNNReal t)) q) :
    ∃ w, CausCone b w ∧ q = kStraight κ (t • w) := by
  rcases h with ⟨-, e, he, hye, rfl⟩ | ⟨hs, -⟩
  · obtain ⟨a, ha, rfl⟩ := he
    have hye' := hye
    rw [LiftedChart.kConeChart_source] at hye'
    obtain ⟨q', ⟨hq1, hq2⟩, he'⟩ := hye'
    have := Susp.eq_of_mk_eq_of_pos he' hq2
    rw [this] at hq1
    refine ⟨a.lift x, (Δ.causCone_lift_iff ha hq1 b).2 hx, ?_⟩
    rw [LiftedChart.kConeChart_mk, Real.coe_toNNReal _ ht.le]
  · exfalso
    rcases hs with hO | ⟨q', ⟨hq', -⟩, he'⟩
    · exact (ne_of_gt (Real.toNNReal_pos.2 ht)) hO
    · have := Susp.eq_of_mk_eq_of_pos he'.symm (Real.toNNReal_pos.2 ht)
      rw [← this] at hq'
      exact hxp hq'

/-- The developed values along the singular ray over an apex in the closed part. -/
theorem devVal_ray_pole_caus {κ : ℝ} {x : BiSusp L} (hxp : x ∈ BiSusp.poles L) {b : Bool}
    (hx : x ∈ Δ.causPart b) :
    ∃ w, CausCone b w ∧ ∀ t : ℝ, 0 ≤ t → ∀ q, Δ.IsDevVal κ (Susp.mk (x, Real.toNNReal t)) q →
      q = kStraight κ (t • w) := by
  haveI : Nonempty L := C.nonempty
  have hsing : ∀ t : ℝ, Susp.mk (x, Real.toNNReal t) ∈ (Δ.liftedSusp.kSuspStructure κ).sing :=
    fun t => Or.inr ⟨(x, _), ⟨hxp, trivial⟩, rfl⟩
  have hdev : ∀ t q, Δ.IsDevVal κ (Susp.mk (x, Real.toNNReal t)) q →
      q = C.lineVal κ (Susp.mk (x, Real.toNNReal t)) := fun t q h => by
    rcases h with ⟨hs, -⟩ | ⟨-, rfl⟩
    · exact absurd (hsing t) hs
    · rfl
  have hxp' := hxp
  change x ∈ BiSusp.poles L at hxp'
  rw [BiSusp.poles_eq] at hxp'
  rcases hxp' with rfl | rfl
  · refine ⟨(C.pt : 𝕄), ?_, fun t ht q hq => ?_⟩
    · rw [← mem_closedPiece_iff, ← Δ.north_mem_causPart_iff]; exact hx
    · rw [hdev t q hq, GammaLinkCircle.lineVal]
      unfold BiSusp.north; rw [pageA_mk, Real.coe_toNNReal _ ht]; simp
  · refine ⟨-(C.pt : 𝕄), ?_, fun t ht q hq => ?_⟩
    · rw [← coe_neg_sphere, ← mem_closedPiece_iff, ← Δ.south_mem_causPart_iff]; exact hx
    · rw [hdev t q hq, GammaLinkCircle.lineVal]
      unfold BiSusp.south; rw [pageA_mk, Real.coe_toNNReal _ ht]; simp

/-- **`J^±`, `⊇`**: every point of `e(causPart^±)` is reached from (resp. reaches) the vertex
along the radial causal curve, which runs along the singular line when the point is on it (a
time-like or a light-like line, DEC-255 (b)). -/
theorem suspCone_subset_radial_caus {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L)))) (b : Bool) {y : Susp (BiSusp L)}
    (hy : y ∈ suspCone (Δ.causPart b)) :
    ∃ γ, Δ.IsCurve (-1) (KLe (-1)) γ ∧ γ (if b then 0 else 1) = x₀ ∧
      γ (if b then 1 else 0) = y := by
  obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hy
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  set γ : ℝ → Susp (BiSusp L) := fun s => Susp.mk (x, Real.toNNReal (radPar b (r : ℝ) s))
  have hγc : Continuous γ := Susp.continuous_mk.comp (continuous_const.prodMk
    (continuous_real_toNNReal.comp (continuous_radPar b _)))
  have hstart : radPar b (r : ℝ) (if b then 0 else 1) = 0 := by
    cases b <;> simp [radPar]
  have hend : radPar b (r : ℝ) (if b then 1 else 0) = r := by
    cases b <;> simp [radPar]
  have hO : ∀ s, radPar b (r : ℝ) s = 0 → γ s ∈ (Susp.O : Set (Susp (BiSusp L))) := fun s h => by
    show Real.toNNReal _ = 0; rw [h, Real.toNNReal_zero]
  refine ⟨γ, ⟨hγc.continuousOn, ?_, ?_⟩, Susp.eq_of_mem_O (hO _ hstart) hx₀, ?_⟩
  · intro s hs hsing
    have hxp : x ∉ BiSusp.poles L := fun h => hsing (Or.inr ⟨(x, _), ⟨h, trivial⟩, rfl⟩)
    have hpos : 0 < radPar b (r : ℝ) s := by
      rcases (radPar_nonneg b hr' hs).lt_or_eq with h | h
      · exact h
      · exact absurd (Δ.mem_sing_of_mem_O (hO s h.symm)) hsing
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := mem_support.1
      (show x ∈ support (LiftedChart.chart '' Δ.liftedSusp.atlas) by
        rw [Δ.liftedSusp.support_eq]; exact hxp)
    refine ⟨a.kConeChart (-1), ⟨a, ha, rfl⟩, radPar b (r : ℝ) s / r, div_pos hpos hr',
      fun s₁ hs₁ => ?_⟩
    have hpos₁ : 0 < radPar b (r : ℝ) s₁ := by
      have hw := hs₁.1
      rw [mem_Ioo] at hw
      unfold radPar at hpos hw ⊢
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hpos hw ⊢ <;>
        rw [mul_div_cancel_right₀ _ hr'.ne'] at hw
      · exact mul_pos (by linarith [hw.2]) hr'
      · exact mul_pos (by linarith [hw.1]) hr'
    have hsrc : ∀ s', 0 < radPar b (r : ℝ) s' → γ s' ∈ (a.kConeChart (-1)).source :=
      fun s' h => by
        rw [LiftedChart.kConeChart_source]
        exact ⟨(x, Real.toNNReal (radPar b (r : ℝ) s')), ⟨hxa, Real.toNNReal_pos.2 h⟩, rfl⟩
    refine ⟨hsrc s₁ hpos₁, fun s₂ hs₂ h12 => ?_⟩
    have hval : ∀ s', 0 ≤ radPar b (r : ℝ) s' → ((a.kConeChart (-1)) (γ s') : KAmb 2) =
        kStraight (-1) (radPar b (r : ℝ) s' • a.lift x) := fun s' h => by
      show ((a.kConeChart (-1)) (Susp.mk (x, _)) : KAmb 2) = _
      rw [LiftedChart.kConeChart_mk, Real.coe_toNNReal _ h]
    rw [hval s₁ (radPar_nonneg b hr' hs₁.2), hval s₂ (radPar_nonneg b hr' hs₂.2)]
    exact kle_radial ((Δ.causCone_lift_iff ha hxa b).2 hx) hr' hs₁.2 hs₂.2 h12
  · intro s hs hsing
    refine ⟨1, one_pos, fun s₁ hs₁ s₂ hs₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
    by_cases hxp : x ∈ BiSusp.poles L
    · obtain ⟨w, hw, hdev⟩ := Δ.devVal_ray_pole_caus (κ := -1) hxp hx
      rw [hdev _ (radPar_nonneg b hr' hs₁.2) q₁ hq₁, hdev _ (radPar_nonneg b hr' hs₂.2) q₂ hq₂]
      exact kle_radial hw hr' hs₁.2 hs₂.2 h12
    · have hz : ∀ s' ∈ Icc (0 : ℝ) 1, γ s' ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing →
          radPar b (r : ℝ) s' = 0 := fun s' hs' h => by
        have hr0 : Real.toNNReal (radPar b (r : ℝ) s') = 0 := by
          rcases h with h | ⟨q', ⟨hq', -⟩, he'⟩
          · exact h
          · rcases eq_zero_or_pos q'.2 with h0 | h0
            · have := congrArg Susp.r he'
              simp only [Susp.r_mk, γ] at this
              rw [← this]; exact h0
            · exfalso
              have := Susp.eq_of_mk_eq_of_pos he' h0
              rw [this] at hq'
              exact hxp hq'
        exact le_antisymm (Real.toNNReal_eq_zero.1 hr0) (radPar_nonneg b hr' hs')
      have hdv : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ q, Δ.IsDevVal (-1) (γ s') q →
          (radPar b (r : ℝ) s' = 0 → q = kBase 2) ∧
          (0 < radPar b (r : ℝ) s' → ∃ w, CausCone b w ∧
            q = kStraight (-1) (radPar b (r : ℝ) s' • w)) := fun s' hs' q hq =>
        ⟨fun h0 => Δ.devVal_of_mem_O (hO s' h0) hq,
          fun hp => Δ.devVal_ray_reg_caus hxp hx hp hq⟩
      have hne : radPar b (r : ℝ) s₁ ≠ radPar b (r : ℝ) s₂ := fun h =>
        h12.ne (radPar_injective b hr' h)
      have hb0 : ∀ w : 𝕄, kBase 2 = kStraight (-1) ((0 : ℝ) • w) := fun w => by
        rw [zero_smul, kStraight_zero]
      rcases hone with h1 | h2
      · have z1 := hz s₁ hs₁.2 h1
        have p2 : 0 < radPar b (r : ℝ) s₂ :=
          lt_of_le_of_ne (radPar_nonneg b hr' hs₂.2) (z1 ▸ hne)
        obtain ⟨w, hw, rfl⟩ := (hdv s₂ hs₂.2 q₂ hq₂).2 p2
        rw [(hdv s₁ hs₁.2 q₁ hq₁).1 z1, hb0 w, ← z1]
        exact kle_radial hw hr' hs₁.2 hs₂.2 h12
      · have z2 := hz s₂ hs₂.2 h2
        have p1 : 0 < radPar b (r : ℝ) s₁ :=
          lt_of_le_of_ne (radPar_nonneg b hr' hs₁.2) (fun h => hne (h.symm.trans z2.symm))
        obtain ⟨w, hw, rfl⟩ := (hdv s₁ hs₁.2 q₁ hq₁).2 p1
        rw [(hdv s₂ hs₂.2 q₂ hq₂).1 z2, hb0 w, ← z2]
        exact kle_radial hw hr' hs₁.2 hs₂.2 h12
  · show Susp.mk (x, Real.toNNReal (radPar b (r : ℝ) (if b then 1 else 0))) = _
    rw [hend, Real.toNNReal_coe]

end GammaLinkCircle.DevData

end Curves

/-! ## 4. `J^±` of the vertex at `κ = −1`: the closed barrier argument -/

section Vertex

/-- **A connectedness lemma on `[0, 1]`**: a set containing `0`, open to the right inside
`[0, 1]` at each of its points, and containing every `s` with `[0, s[` inside it, contains
`[0, 1]`. -/
theorem Icc_subset_of_step (T : Set ℝ) (h0 : (0 : ℝ) ∈ T)
    (hstep : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ T → ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, s ≤ u → u < s + ε → u ∈ T)
    (hlim : ∀ s ∈ Ioc (0 : ℝ) 1, (∀ u ∈ Ico (0 : ℝ) s, u ∈ T) → s ∈ T) : Icc (0 : ℝ) 1 ⊆ T := by
  intro s₀ hs₀
  by_contra hT
  set X := {u ∈ Icc (0 : ℝ) 1 | u ∉ T}
  have hX : X.Nonempty := ⟨s₀, hs₀, hT⟩
  have hXb : BddBelow X := ⟨0, fun u hu => hu.1.1⟩
  set m := sInf X
  have hm0 : 0 ≤ m := le_csInf hX fun u hu => hu.1.1
  have hm1 : m ≤ s₀ := csInf_le hXb ⟨hs₀, hT⟩
  have hbelow : ∀ u ∈ Ico (0 : ℝ) m, u ∈ T := fun u hu => by
    by_contra h
    have := csInf_le hXb ⟨⟨hu.1, by linarith [hu.2, hs₀.2]⟩, h⟩
    linarith [hu.2]
  have hmT : m ∈ T := by
    rcases hm0.lt_or_eq with hpos | heq
    · exact hlim m ⟨hpos, hm1.trans hs₀.2⟩ hbelow
    · rw [← heq]; exact h0
  obtain ⟨ε, hε, hεT⟩ := hstep m ⟨hm0, hm1.trans hs₀.2⟩ hmT
  have : m + ε ≤ m := le_csInf hX fun u hu => by
    by_contra h
    push Not at h
    exact hu.2 (hεT u hu.1 (csInf_le hXb hu) h)
  linarith

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **A point of the closed local future (`b = true`) or past of the vertex**: every developed
value lies in the closed cone of `p₀`. -/
def IsCl (b : Bool) (y : Susp (BiSusp L)) : Prop :=
  ∀ q, Δ.IsDevVal (-1) y q → q ∈ closedCone b

theorem isCl_of_isFut {b : Bool} {y : Susp (BiSusp L)} (h : Δ.IsFut b y) : Δ.IsCl b y :=
  fun _ hq => openCone_subset_closedCone b (IsFut.dev Δ h hq)

/-- **The closed local future (past) of the vertex is closed.** -/
theorem isClosed_isCl (b : Bool) : IsClosed {y | Δ.IsCl b y} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  intro q hq
  rw [mem_closure_iff_nhds] at hy
  by_contra hqc
  have hN : (closedCone b)ᶜ ∈ 𝓝 q := (isClosed_closedCone b).isOpen_compl.mem_nhds hqc
  rcases hq with ⟨-, e, he, hye, rfl⟩ | ⟨hs, rfl⟩
  · have hc : ContinuousAt (fun y' => (e y' : KAmb 2)) y :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt hye)
    obtain ⟨y', ⟨h1, h2⟩, h3⟩ := hy _ (inter_mem (hc.preimage_mem_nhds hN)
      (e.open_source.mem_nhds hye))
    have h3' : Δ.IsCl b y' := h3
    exact h1 (h3' _ (Or.inl ⟨Δ.notMem_sing_of_mem_source he h2, e, he, h2, rfl⟩))
  · obtain ⟨y', h1, h2⟩ := hy _ (Δ.eventually_isDevVal_near (-1) hs hN)
    have h2' : Δ.IsCl b y' := h2
    obtain ⟨q', hq'⟩ := Δ.exists_isDevVal (-1) y'
    obtain ⟨A, hA⟩ := h1 q' hq'
    have hm := IsDevVal.mem Δ hq'
    exact hA ((kLin_mem_closedCone_iff A hm.1 hm.2).2 (h2' q' hq'))

/-- **The closed local future (past) of the vertex is `{vertex} ∪ e(causPart^±)`.** -/
theorem isCl_iff (b : Bool) (y : Susp (BiSusp L)) :
    Δ.IsCl b y ↔ y ∈ (Susp.O : Set (Susp (BiSusp L))) ∪ suspCone (Δ.causPart b) := by
  haveI : Nonempty L := C.nonempty
  have hbase : kBase 2 ∈ closedCone b := by
    cases b <;> simp [closedCone, kBase, tSign]
  by_cases hs : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · have hF : Δ.IsCl b y ↔ C.lineVal (-1) y ∈ closedCone b :=
      ⟨fun h => h _ (Or.inr ⟨hs, rfl⟩), fun h q hq => by
        rcases hq with ⟨hs', -⟩ | ⟨-, rfl⟩
        · exact absurd hs hs'
        · exact h⟩
    rw [hF]
    rcases hs with hO | ⟨⟨x, r⟩, ⟨hx, -⟩, rfl⟩
    · rw [GammaLinkCircle.lineVal, pageA_of_mem_O hO, zero_smul, kStraight_zero]
      simp only [mem_union, hO, true_or, iff_true]
      exact hbase
    · rcases eq_zero_or_pos r with hr | hr
      · have hO : Susp.mk (x, r) ∈ (Susp.O : Set (Susp (BiSusp L))) := hr
        rw [GammaLinkCircle.lineVal, pageA_of_mem_O hO, zero_smul, kStraight_zero]
        simp only [mem_union, hO, true_or, iff_true]
        exact hbase
      · have hnO : Susp.mk (x, r) ∉ (Susp.O : Set (Susp (BiSusp L))) := fun h => hr.ne' h
        simp only [mem_union, hnO, false_or]
        rw [mem_suspCone_mk_iff hr, GammaLinkCircle.lineVal, kStraight_mem_closedCone_iff]
        change x ∈ BiSusp.poles L at hx
        rw [BiSusp.poles_eq] at hx
        rcases hx with rfl | rfl
        · rw [Δ.north_mem_causPart_iff, mem_closedPiece_iff]
          have : pageA (Susp.mk (BiSusp.north L, r)) = r := by
            unfold BiSusp.north; rw [pageA_mk]; simp
          rw [this, causCone_smul (NNReal.coe_pos.2 hr)]
        · rw [Δ.south_mem_causPart_iff, mem_closedPiece_iff, coe_neg_sphere]
          have : pageA (Susp.mk (BiSusp.south L, r)) = -r := by
            unfold BiSusp.south; rw [pageA_mk]; simp
          rw [this, show (-(r : ℝ)) • (C.pt : 𝕄) = (r : ℝ) • (-(C.pt : 𝕄)) by simp,
            causCone_smul (NNReal.coe_pos.2 hr)]
  · have hnO : y ∉ (Susp.O : Set (Susp (BiSusp L))) := fun h => hs (Δ.mem_sing_of_mem_O h)
    simp only [mem_union, hnO, false_or]
    obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hs
    have key : ∀ e ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas, y ∈ e.source →
        ((e y : KAmb 2) ∈ closedCone b ↔ y ∈ suspCone (Δ.causPart b)) := fun e he hye => by
      obtain ⟨a, ha, rfl⟩ := he
      have hye' := hye
      rw [LiftedChart.kConeChart_source] at hye'
      obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hye'
      rw [LiftedChart.kConeChart_mk, kStraight_mem_closedCone_iff, mem_suspCone_mk_iff hr,
        causCone_smul (NNReal.coe_pos.2 hr), Δ.causCone_lift_iff ha hx b]
    constructor
    · intro h
      exact (key e he hye).1 (h _ (Or.inl ⟨hs, e, he, hye, rfl⟩))
    · intro h q hq
      rcases hq with ⟨-, e', he', hye', rfl⟩ | ⟨hs', -⟩
      · exact (key e' he' hye').2 h
      · exact absurd hs' hs

/-- **The step of the closed barrier argument**: along a causal curve, the closed local future
(past) of the vertex is kept a little after (before) each of its points. In the open cone this is
openness; on the light cone of `p₀` it is the closed barrier lemma `mem_closedCone_of_kle_bd`. -/
theorem isCl_step {b : Bool} {γ : ℝ → Susp (BiSusp L)} (hγ : Δ.IsCurve (-1) (KLe (-1)) γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hcl : Δ.IsCl b (γ s)) :
    ∃ ε > 0, ∀ u ∈ parWin s ε, (if b then s ≤ u else u ≤ s) → Δ.IsCl b (γ u) := by
  by_cases hF : Δ.IsFut b (γ s)
  · obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1 hs
      ((Δ.isOpen_isFut b).mem_nhds hF)
    refine ⟨ε, hε, fun u hu' _ => Δ.isCl_of_isFut (hu u hu'.2 ?_)⟩
    rw [abs_lt]; constructor <;> linarith [hu'.1.1, hu'.1.2]
  have hsW : ∀ ε > 0, s ∈ parWin s ε := fun ε hε => ⟨⟨by linarith, by linarith⟩, hs⟩
  by_cases hsing : γ s ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · set q := C.lineVal (-1) (γ s)
    have hq : Δ.IsDevVal (-1) (γ s) q := Or.inr ⟨hsing, rfl⟩
    have hqc := hcl q hq
    have hqo : q ∉ openCone b := fun h => hF (Or.inr ⟨hsing, h⟩)
    have hm := IsDevVal.mem Δ hq
    have hq1 := fst_eq_one_of_mem_closedCone hm.1 hm.2 hqc hqo
    obtain ⟨ε₁, hε₁, hcl'⟩ := hγ.2.2 s hs hsing
    have hNq : {q' : KAmb 2 | 0 < q'.1} ∈ 𝓝 q :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by show (0 : ℝ) < q.1; rw [hq1]; norm_num)
    obtain ⟨ε₂, hε₂, hu⟩ := eventually_icc_of_continuousOn hγ.1 hs
      (Δ.eventually_isDevVal_near (-1) hsing hNq)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu' hord => ?_⟩
    have hm1 := min_le_left ε₁ ε₂
    have hm2 := min_le_right ε₁ ε₂
    have huW : u ∈ parWin s ε₁ :=
      ⟨⟨by linarith [hu'.1.1], by linarith [hu'.1.2]⟩, hu'.2⟩
    have hdist : |u - s| < ε₂ := by
      rw [abs_lt]; constructor <;> linarith [hu'.1.1, hu'.1.2]
    intro q' hq'
    rcases eq_or_ne u s with rfl | hne
    · exact hcl q' hq'
    have hpos : 0 ≤ q'.1 := by
      obtain ⟨A, hA⟩ := hu u hu'.2 hdist q' hq'
      have : (0 : ℝ) < (kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) q').1 := hA
      rw [kLin_apply] at this
      exact this.le
    have hm' := IsDevVal.mem Δ hq'
    refine mem_closedCone_of_kle_bd hm.1 hm'.1 hq1 hqc.2 ?_ hpos
    cases b
    · simp only [Bool.false_eq_true, if_false] at hord ⊢
      exact hcl' u huW s (hsW ε₁ hε₁) (lt_of_le_of_ne hord hne) (Or.inr hsing) _ _ hq' hq
    · simp only [if_true] at hord ⊢
      exact hcl' s (hsW ε₁ hε₁) u huW (lt_of_le_of_ne hord hne.symm) (Or.inl hsing) _ _ hq hq'
  · obtain ⟨e, he, ε₁, hε₁, hreg⟩ := hγ.2.1 s hs hsing
    have hes := (hreg s (hsW ε₁ hε₁)).1
    set q := (e (γ s) : KAmb 2)
    have hq : Δ.IsDevVal (-1) (γ s) q := Or.inl ⟨hsing, e, he, hes, rfl⟩
    have hqc := hcl q hq
    have hqo : q ∉ openCone b := fun h => hF (Δ.isFut_of_chart he hes h)
    have hm := IsDevVal.mem Δ hq
    have hq1 := fst_eq_one_of_mem_closedCone hm.1 hm.2 hqc hqo
    have hc : ContinuousAt (fun y => (e y : KAmb 2).1) (γ s) :=
      continuous_fst.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (e.continuousAt hes))
    have hNs : ∀ᶠ y in 𝓝 (γ s), 0 < (e y : KAmb 2).1 :=
      hc.eventually (lt_mem_nhds (show (0 : ℝ) < q.1 by rw [hq1]; norm_num))
    obtain ⟨ε₂, hε₂, hu⟩ := eventually_icc_of_continuousOn hγ.1 hs hNs
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu' hord => ?_⟩
    have hm1 := min_le_left ε₁ ε₂
    have hm2 := min_le_right ε₁ ε₂
    have huW : u ∈ parWin s ε₁ :=
      ⟨⟨by linarith [hu'.1.1], by linarith [hu'.1.2]⟩, hu'.2⟩
    have hdist : |u - s| < ε₂ := by
      rw [abs_lt]; constructor <;> linarith [hu'.1.1, hu'.1.2]
    have heu := (hreg u huW).1
    have hpos : 0 ≤ (e (γ u) : KAmb 2).1 := (hu u hu'.2 hdist).le
    have hqu : (e (γ u) : KAmb 2) ∈ closedCone b := by
      rcases eq_or_ne u s with rfl | hne
      · exact hqc
      refine mem_closedCone_of_kle_bd hm.1 (e (γ u)).2 hq1 hqc.2 ?_ hpos
      cases b
      · simp only [Bool.false_eq_true, if_false] at hord ⊢
        exact (hreg u huW).2 s (hsW ε₁ hε₁) (lt_of_le_of_ne hord hne)
      · simp only [if_true] at hord ⊢
        exact (hreg s (hsW ε₁ hε₁)).2 u huW (lt_of_le_of_ne hord hne.symm)
    intro q' hq'
    rcases hq' with ⟨-, e', he', hye', rfl⟩ | ⟨hs', -⟩
    · obtain ⟨A, hA⟩ := Δ.exists_kLin_of_mem_atlas he he' heu hye'
      rw [hA]
      have hmu := IsDevVal.mem Δ
        (Or.inl ⟨Δ.notMem_sing_of_mem_source he heu, e, he, heu, rfl⟩ :
          Δ.IsDevVal (-1) (γ u) (e (γ u) : KAmb 2))
      exact (kLin_mem_closedCone_iff A hmu.1 hmu.2).2 hqu
    · exact absurd hs' (Δ.notMem_sing_of_mem_source he heu)

/-- **`J⁺`, `⊆`**: a future causal curve from the vertex stays in its closed local future. -/
theorem causalFuture_subset_isCl {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.causalFuture (-1) x ⊆ {y | Δ.IsCl true y} := by
  rintro y ⟨γ, hγ, h0, h1⟩
  rw [← h1]
  have key : Icc (0 : ℝ) 1 ⊆ {s | Δ.IsCl true (γ s)} := by
    refine Icc_subset_of_step _ ?_ ?_ ?_
    · show Δ.IsCl true (γ 0)
      rw [h0]; exact (Δ.isCl_iff true x).2 (Or.inl hx)
    · intro s hs hT
      obtain ⟨ε, hε, h⟩ := Δ.isCl_step (b := true) hγ hs hT
      exact ⟨ε, hε, fun u hu hsu hus => h u ⟨⟨by linarith, hus⟩, hu⟩ (by simpa using hsu)⟩
    · intro s hs hT
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hcl : γ s ∈ closure {y | Δ.IsCl true y} := by
        rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1 hsI ht
        obtain ⟨u, hu0, hus, hεu⟩ := exists_left_pt hs.1 hε
        exact ⟨γ u, hu u ⟨hu0.le, (hus.trans_le hs.2).le⟩
          (by rw [abs_of_neg (by linarith)]; linarith), hT u ⟨hu0.le, hus⟩⟩
      exact (Δ.isClosed_isCl true).closure_subset hcl
  exact key ⟨zero_le_one, le_rfl⟩

/-- **`J⁻`, `⊆`**: a future causal curve ending at the vertex starts in its closed local past. -/
theorem causalPast_subset_isCl {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.causalPast (-1) x ⊆ {y | Δ.IsCl false y} := by
  rintro y ⟨γ, hγ, h0, h1⟩
  rw [← h0]
  have key : Icc (0 : ℝ) 1 ⊆ {s | Δ.IsCl false (γ (1 - s))} := by
    refine Icc_subset_of_step _ ?_ ?_ ?_
    · show Δ.IsCl false (γ (1 - 0))
      rw [sub_zero, h1]; exact (Δ.isCl_iff false x).2 (Or.inl hx)
    · intro s hs hT
      have hsI : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨ε, hε, h⟩ := Δ.isCl_step (b := false) hγ hsI hT
      refine ⟨ε, hε, fun u hu hsu hus => h (1 - u) ⟨⟨by linarith, by linarith⟩,
        by linarith [hu.2], by linarith [hu.1]⟩ ?_⟩
      simp only [Bool.false_eq_true, if_false]; linarith
    · intro s hs hT
      have hsI : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hcl : γ (1 - s) ∈ closure {y | Δ.IsCl false y} := by
        rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1 hsI ht
        obtain ⟨u, hu0, hus, hεu⟩ := exists_left_pt hs.1 hε
        refine ⟨γ (1 - u), hu (1 - u) ⟨by linarith [hs.2], by linarith⟩ ?_, hT u ⟨hu0.le, hus⟩⟩
        rw [show 1 - u - (1 - s) = s - u by ring, abs_of_pos (by linarith)]; linarith
      exact (Δ.isClosed_isCl false).closure_subset hcl
  have := key ⟨zero_le_one, le_rfl⟩
  simpa using this

/-- **l.1035–1037, `J⁺` of the vertex of `e(𝔢(L))`** (`κ = −1`, every `L`, every `Δ`): the vertex
itself (the constant curve) and `e` of the closed time-like part `causPart true` (the future
time-like and light-like directions of `𝔢(L)`, the apex `p̄` included when `p` is future causal).
-/
theorem causalFuture_vertex {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.causalFuture (-1) x = insert x (suspCone (Δ.causPart true)) := by
  apply Subset.antisymm
  · intro y hy
    rcases (Δ.isCl_iff true y).1 (Δ.causalFuture_subset_isCl hx hy) with hO | h
    · exact Or.inl (Susp.eq_of_mem_O hO hx)
    · exact Or.inr h
  · intro y hy
    rcases hy with rfl | hy
    · exact Δ.mem_causalFuture_self (-1) y
    · obtain ⟨γ, hγ, h0, h1⟩ := Δ.suspCone_subset_radial_caus hx true hy
      exact ⟨γ, hγ, by simpa using h0, by simpa using h1⟩

/-- **`J⁻` of the vertex**: the vertex and `e(causPart false)`. -/
theorem causalPast_vertex {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.causalPast (-1) x = insert x (suspCone (Δ.causPart false)) := by
  apply Subset.antisymm
  · intro y hy
    rcases (Δ.isCl_iff false y).1 (Δ.causalPast_subset_isCl hx hy) with hO | h
    · exact Or.inl (Susp.eq_of_mem_O hO hx)
    · exact Or.inr h
  · intro y hy
    rcases hy with rfl | hy
    · exact Δ.mem_causalPast_self (-1) y
    · obtain ⟨γ, hγ, h0, h1⟩ := Δ.suspCone_subset_radial_caus hx false hy
      exact ⟨γ, hγ, by simpa using h1, by simpa using h0⟩

/-- **`J^±(x)` is closed**, and the closed time-like part of `𝔢(L)` is closed. -/
theorem isClosed_causalFuture {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    IsClosed (Δ.causalFuture (-1) x) := by
  have : Δ.causalFuture (-1) x = {y | Δ.IsCl true y} := by
    ext y
    rw [Δ.causalFuture_vertex hx, mem_setOf_eq, Δ.isCl_iff, mem_union, mem_insert_iff]
    constructor
    · rintro (rfl | h)
      · exact Or.inl hx
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Susp.eq_of_mem_O h hx)
      · exact Or.inr h
  rw [this]; exact Δ.isClosed_isCl true

theorem isClosed_causalPast {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    IsClosed (Δ.causalPast (-1) x) := by
  have : Δ.causalPast (-1) x = {y | Δ.IsCl false y} := by
    ext y
    rw [Δ.causalPast_vertex hx, mem_setOf_eq, Δ.isCl_iff, mem_union, mem_insert_iff]
    constructor
    · rintro (rfl | h)
      · exact Or.inl hx
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Susp.eq_of_mem_O h hx)
      · exact Or.inr h
  rw [this]; exact Δ.isClosed_isCl false

theorem isClosed_causPart (b : Bool) : IsClosed (Δ.causPart b) := by
  have : Δ.causPart b = (fun x => Susp.mk (x, (1 : ℝ≥0))) ⁻¹' {y | Δ.IsCl b y} := by
    ext x
    have hnO : Susp.mk (x, (1 : ℝ≥0)) ∉ (Susp.O : Set (Susp (BiSusp L))) := fun h =>
      one_ne_zero (h : (1 : ℝ≥0) = 0)
    simp only [mem_preimage, mem_setOf_eq, Δ.isCl_iff, mem_union, hnO, false_or]
    rw [mem_suspCone_mk_iff one_pos]
  rw [this]
  exact (Δ.isClosed_isCl b).preimage
    (Susp.continuous_mk.comp (continuous_id.prodMk continuous_const))

/-- **The closure of `ℍ^±(𝔢(L))` lies in the closed time-like part.** -/
theorem closure_hypPart_subset_causPart (b : Bool) : closure (Δ.hypPart b) ⊆ Δ.causPart b :=
  closure_minimal (Δ.hypPart_subset_causPart b) (Δ.isClosed_causPart b)

/-- **`closure I^±(x) ⊆ J^±(x)`** at the vertex, and `I^± ⊆ J^±`. -/
theorem closure_chronFuture_subset {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    closure (Δ.chronFuture (-1) x) ⊆ Δ.causalFuture (-1) x :=
  closure_minimal (Δ.chronFuture_subset_causalFuture (-1) x) (Δ.isClosed_causalFuture hx)

theorem closure_chronPast_subset {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    closure (Δ.chronPast (-1) x) ⊆ Δ.causalPast (-1) x :=
  closure_minimal (Δ.chronPast_subset_causalPast (-1) x) (Δ.isClosed_causalPast hx)

/-- **The vertex is in `J⁺` and not in `I⁺`**: `J⁺(x) ≠ I⁺(x)` for every `L`. -/
theorem vertex_mem_causalFuture_diff {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    x ∈ Δ.causalFuture (-1) x ∧ x ∉ Δ.chronFuture (-1) x := by
  refine ⟨Δ.mem_causalFuture_self (-1) x, ?_⟩
  rw [Δ.chronFuture_vertex hx]
  exact notMem_suspCone_of_mem_O hx

/-- **A light-like singular line in `J⁺` and not in `I⁺`**: when `p` is future light-like, the
whole singular ray `[p̄, r]`, `r > 0`, lies in `J⁺` of the vertex (the curve along the line,
DEC-255 (b)) and not in `I⁺`. -/
theorem lightlike_line_mem_causalFuture (hp : C.pt ∈ HS.piece 2 .bdPlus)
    {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) {r : ℝ≥0} (hr : 0 < r) :
    haveI : Nonempty L := C.nonempty
    Susp.mk (BiSusp.north L, r) ∈ Δ.causalFuture (-1) x ∧
      Susp.mk (BiSusp.north L, r) ∉ Δ.chronFuture (-1) x := by
  haveI : Nonempty L := C.nonempty
  refine ⟨?_, ?_⟩
  · rw [Δ.causalFuture_vertex hx]
    exact Or.inr ((mem_suspCone_mk_iff hr).2 ((Δ.north_mem_causPart_iff true).2 (Or.inr hp)))
  · rw [Δ.chronFuture_vertex hx, mem_suspCone_mk_iff hr, Δ.north_mem_hypPart_iff]
    intro h
    have h1 : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := h.2
    have h2 : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
    linarith

/-- **A regular light-like ray from the vertex, in `J⁺` and not in `I⁺`**, whenever `p` is
time-like (an elliptic, or any time-like, singular line): the geodesic of `HS²` from `±p` to
`∓p` through the developed directions crosses `∂ℍ²₊`. -/
theorem exists_lightRay_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    ∃ y, y ∈ Δ.causalFuture (-1) x ∧ y ∉ Δ.chronFuture (-1) x ∧
      y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  set P : 𝕄 := (C.pt : 𝕄)
  set f : ℝ → 𝕄 := fun t => arcComb P (Δ.vlift 0) t
  have hf : Continuous f :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hf0 : f 0 = P := by simp [f, arcComb]
  have hfπ : f Real.pi = -P := by simp [f, arcComb, Real.cos_pi, Real.sin_pi]
  have hQ0 : Causal.Flat.minkQ (f 0) < 0 := by rw [hf0]; exact hp
  have hQπ : Causal.Flat.minkQ (f Real.pi) < 0 := by rw [hfπ, Causal.Flat.minkQ_neg]; exact hp
  have hP1 : P.1 ≠ 0 := fun h => (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h).not_gt hp
  obtain ⟨t, ht, hc, hnh⟩ : ∃ t ∈ Icc (0 : ℝ) Real.pi, CausCone true (f t) ∧
      ¬ HypCone true (f t) := by
    by_contra hcon
    push Not at hcon
    set U := {v : 𝕄 | HypCone true v}
    set V := {v : 𝕄 | ¬ CausCone true v}
    have hU : IsOpen U := isOpen_hypCone true
    have hV : IsOpen V := (isClosed_causCone true).isOpen_compl
    have hdisj : Disjoint U V := disjoint_left.2 fun v hu hv => hv (HypCone.causCone hu)
    have hsub : f '' Icc 0 Real.pi ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h : CausCone true (f t)
      · exact Or.inl (hcon t ht h)
      · exact Or.inr h
    have hpre : IsPreconnected (f '' Icc 0 Real.pi) := isPreconnected_Icc.image f hf.continuousOn
    have h0m : f 0 ∈ f '' Icc 0 Real.pi := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
    have hπm : f Real.pi ∈ f '' Icc 0 Real.pi := ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hP1 with hneg | hpos
    · have hπU : f Real.pi ∈ U := by
        show HypCone true (f Real.pi)
        rw [hfπ]; refine ⟨?_, by rw [Causal.Flat.minkQ_neg]; exact hp⟩
        simp only [Prod.fst_neg]; linarith
      have h0V : f 0 ∈ V := fun h => by
        have : 0 ≤ (f 0).1 := h.1
        rw [hf0] at this; linarith
      have := hpre.subset_left_of_subset_union hU hV hdisj hsub ⟨_, hπm, hπU⟩ h0m
      exact disjoint_left.1 hdisj this h0V
    · have h0U : f 0 ∈ U := by
        show HypCone true (f 0)
        rw [hf0]; exact ⟨hpos, hp⟩
      have hπV : f Real.pi ∈ V := fun h => by
        have : 0 ≤ (f Real.pi).1 := h.1
        rw [hfπ] at this; simp only [Prod.fst_neg] at this; linarith
      have := hpre.subset_left_of_subset_union hU hV hdisj hsub ⟨_, h0m, h0U⟩ hπm
      exact disjoint_left.1 hdisj this hπV
  have hQt : ¬ Causal.Flat.minkQ (f t) < 0 := fun h => hnh (hypCone_of_causCone hc h)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hQt (h ▸ hQ0)
  have htπ : t < Real.pi := lt_of_le_of_ne ht.2 fun h => hQt (h ▸ hQπ)
  set tI : Icc (0 : ℝ) Real.pi := ⟨t, ht⟩
  set x' : BiSusp L := Δ.cov (0, tI)
  have hxp : x' ∉ BiSusp.poles L := by
    rw [BiSusp.notMem_poles_iff]
    exact ⟨ht0, htπ⟩
  have hcaus : x' ∈ Δ.causPart true := ⟨(0, tI), (Δ.mem_causLift_iff true (0, tI)).2 hc, rfl⟩
  have hnhyp : x' ∉ Δ.hypPart true := by
    intro h
    obtain ⟨χ, hχ, hxχ⟩ := mem_support.1
      (show x' ∈ support Δ.suspAtlas by rw [Δ.support_suspAtlas]; exact hxp)
    obtain ⟨g, hg⟩ := Δ.chart_eq hχ ht0 htπ hxχ
    have hg0 : χ x' = (g : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift 0) tI := hg.self_of_nhds tI
    rw [Δ.mem_hypPart_iff_chart hχ hxχ true, hg0, HS.smul_mem_piece_iff] at h
    exact hnh ((Δ.mem_hypLift_iff true (0, tI)).1 h)
  refine ⟨Susp.mk (x', 1), ?_, ?_, ?_⟩
  · rw [Δ.causalFuture_vertex hx]
    exact Or.inr ((mem_suspCone_mk_iff one_pos).2 hcaus)
  · rw [Δ.chronFuture_vertex hx, mem_suspCone_mk_iff one_pos]
    exact hnhyp
  · rintro (hO | ⟨⟨z, r'⟩, ⟨hz, -⟩, he⟩)
    · exact one_ne_zero (hO : (1 : ℝ≥0) = 0)
    · have := Susp.eq_of_mk_eq_of_pos he.symm one_pos
      have hz' : z ∈ BiSusp.poles L := hz
      rw [Prod.mk.injEq] at this
      rw [← this.1] at hz'
      exact hxp hz'

end GammaLinkCircle.DevData

end Vertex

/-! ## 5. Instances -/

section Instances

/-- **Instance: an elliptic singular line with `J⁺ ≠ I⁺` off the vertex.** A `(Γ_p, ℓ(p))`-circle
`L` at the pole `p` (`Q(p) < 0`) of type time-like, a vertex, and a regular point of `e(𝔢(L))` on a
light-like ray from the vertex which is in `J⁺` and not in `I⁺`. -/
theorem exists_elliptic_causalFuture_ne :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ)
      (x : Susp (BiSusp L)),
      C.HasType (.timelike true a) ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
        x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        ∃ y, y ∈ Δ.causalFuture (-1) x ∧ y ∉ Δ.chronFuture (-1) x ∧
          y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  obtain ⟨L, _, C, Δ, a, ht, hp, -⟩ := exists_timelike_line_futpast
  haveI : Nonempty L := C.nonempty
  have hx : Susp.mk (BiSusp.north L, (0 : ℝ≥0)) ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  exact ⟨L, inferInstance, C, Δ, a, _, ht, hp, hx, Δ.exists_lightRay_of_timelike hp hx⟩

/-- **Instance: a light-like singular line inside `J⁺` and outside `I⁺`.** A light-like
`(Γ_p, ℓ(p))`-circle `L` of degree `2` at the future light-like point `p = (1, e₀)` of `∂ℍ²₊`, a
vertex `x`, and the whole singular ray `[p̄, r]`, `r > 0`, in `J⁺(x) ∖ I⁺(x)`. -/
theorem exists_lightlike_line_causalFuture :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (x : Susp (BiSusp L)),
      C.pt ∈ HS.piece 2 .bdPlus ∧ x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        ∀ r : ℝ≥0, 0 < r → haveI : Nonempty L := C.nonempty
          Susp.mk (BiSusp.north L, r) ∈ Δ.causalFuture (-1) x ∧
            Susp.mk (BiSusp.north L, r) ∉ Δ.chronFuture (-1) x := by
  have hp := HS.base_mem (d := 2) (by norm_num) .bdPlus
  obtain ⟨⟨L, _, C, θ, E, D, g, hCp, -⟩, -⟩ :=
    exists_lightlike_degree_two_mul hp.1 (k := 1) le_rfl
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hx : Susp.mk (BiSusp.north L, (0 : ℝ≥0)) ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  have hp' : C.pt ∈ HS.piece 2 .bdPlus := hCp ▸ hp
  exact ⟨L, inferInstance, C, Δ, _, hp', hx, fun r hr =>
    Δ.lightlike_line_mem_causalFuture hp' hx hr⟩

end Instances

end GX
