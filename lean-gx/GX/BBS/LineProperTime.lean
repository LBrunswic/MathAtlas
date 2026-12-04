import GX.BBS.TimelikeCausality
import GX.BBS.VertexGermRigidityAll

/-!
# BBS § 6, the proper time of the singular lines at `κ = −1`: chart changes at time-like line points are translations of the time-oriented proper time `θ`, the chart lemma of the line development

Target `T-bbs-s6-line-proper-time` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger label,
so nothing is marked; route `papers/bbs/NOTES-3+1.md` N31 § 1; DEC-213 (widened: `θ` is a
definitional choice), DEC-214). On `T-bbs-s6-timelike-causality` (`centrePH_singLine_zero`,
`kTrMu_neg_one`) and `T-bbs-vertex-germ-rigidity-all`. Imports the strict
`GX.BBS.TimelikeCausality` and `GX.BBS.VertexGermRigidityAll` only. **0 `sorry`**, standard axioms
only.

> (i) the time-oriented proper time θ_L : ℝ → ℝ of singLine L, a homeomorphism onto an open
> interval (expected θ_L(s) = ε_p · 2 arctan(s √(−Q(p)) / 2) […]); (ii) the centring translation
> centrePH (−1) c sends singLine L s to the line point of θ-parameter θ_L(s) − θ_L(c), wherever
> singLine L s is in its source […]; (iii) a vertex germ isomorphism ψ : e(𝔢(L)) → e(𝔢(L′)),
> L′ time-like, preserves θ on the line near the vertex […]; (iv) every isomorphism ψ of singular
> κ-structures from an open set of e(𝔢(L)) to one of e(𝔢(L′)), both time-like, with
> singLine L s₀ in its source: ψ maps line points near it to line points, and there is k with
> θ_{L′} of the image equal to θ_L(s) + k for s near s₀ (the target's title)

## Main declarations

* **(i) The proper time.** `GX.lineTheta P s = ε_P · 2 arctan(s √(−Q(P)) / 2)` (`GX.timeSign`,
  `ε_P = ±1` as `P₀ > 0` or not), exactly the target's normalisation: `GX.kStraight_neg_one_smul`,
  `Ξ₋₁(s P) = (cos θ_P(s), sin θ_P(s) e_P)` with `e_P = GX.lineUnit P` future unit time-like
  (`GX.isFutureTimelike_lineUnit`), so `θ` is the proper time along the time-like geodesic through
  `p₀`, oriented to the future. `GX.isOpenEmbedding_lineTheta`, `GX.range_lineTheta`
  (`= ]−π, π[`), `GX.strictMono_lineTheta` (future `P`), `GX.strictAnti_lineTheta` (past `P`).
  On the model: `GX.GammaLinkCircle.lineVal_singLine` (`lineVal (singLine L s) = Ξ_κ(s p)`, every
  `κ`), `…lineVal_singLine_neg_one`, the line chart `GX.GammaLinkCircle.lineCoord = θ_p ∘ pageA`
  (`…lineCoord_singLine`, `…continuous_lineCoord`; `GX.pageA_singLine`,
  `…DevData.singLine_pageA_of_mem_sing`).
* **(ii) Centring.** `GX.kTrLin_cos_sin`: `R_{c/2}` rotates `a ↦ (cos a, sin a e_P)` by `−θ_P(c)`;
  `GX.trTau_neg_one`; `…DevData.singLine_mem_centrePH_source_iff` (the source on the line, in `θ`);
  `…DevData.centrePH_singLine` (the image is the line point of parameter
  `θ(s) − θ(c) + 2πk`, `k ∈ ℤ`), `…DevData.centrePH_singLine_of_lt` (`k = 0` when
  `|θ(s) − θ(c)| < π`), and `…DevData.exists_centrePH_singLine_wrap` (SCOPE (a)).
* **(iii) Vertex germs.** `…DevData.vertex_germ_singLine` (every `κ`, `L′` time-like): `c ≠ 0`,
  `c² Q(p′) = Q(p)`, and near the vertex `ψ (singLine L s) = singLine L′ (c s)` with
  `θ_{p′}(c s) = θ_p(s)` (`GX.lineTheta_smul`, `GX.lineTheta_lorentz`: `B` orthochronous).
* **(iv) Chart changes.** `…DevData.exists_lineTheta_add` (in the parameter `s`) and
  `…DevData.exists_lineCoord_add` (at every point of the source, in the form of the `trans`
  field of `Causal.IsTranslationAtlas`: `∃ k, ∀ᶠ y in 𝓝 x, y ∈ sing → ψ y ∈ sing' ∧
  lineCoord' (ψ y) = lineCoord y + k`).
* **Instance.** `GX.flip_lineTheta`: a time-like `L` (`GX.exists_timelike_line_futpast`) and the
  flip germ `e(𝔢(L)) → e(𝔢(L⁻))`, an isomorphism at every `κ` fixing the vertex, with
  `singLine L s ↦ singLine L (−s)` and `θ_{−p}(−s) = θ_p(s)`; the `c` of
  `vertex_germ_singLine` is forced to be `−1` there.

## Hypothesis checklist

| target | here |
|---|---|
| (i) `θ_L` a homeomorphism onto an open interval | ✓ `isOpenEmbedding_lineTheta`, range `]−π, π[` |
| (i) « the closer fixes the normalisation against kStraight, lineVal and kTrLin » | ✓ the expected formula, `kStraight_neg_one_smul`, `lineVal_singLine_neg_one`, `kTrLin_cos_sin` |
| (ii) « wherever singLine L s is in its source » | ⚠ modulo `2π` there (`centrePH_singLine`); exactly when `|θ(s) − θ(c)| < π` (`centrePH_singLine_of_lt`); SCOPE (a) |
| (iii) `L′` time-like | ✓ only `Q(p′) < 0` is assumed (`Q(p) < 0` follows from `c² Q(p′) = Q(p)`); every `κ` |
| (iii) `ψ(singLine L s) = singLine L′(±λ s)`, `λ² Q(p′) = Q(p)` | ✓ with `c = ±λ`, `c² Q(p′) = Q(p)` |
| (iv) both time-like, `κ = −1`, `singLine L s₀` in the source | ✓ carried |
| (iv) `θ_{L′}(image) = θ_L(s) + k` near `s₀` | ✓ `exists_lineTheta_add`; pointwise `exists_lineCoord_add` (every point of the source) |

## SCOPE (disclosed)

* **(a) Clause (ii) holds modulo `2π`.** The source of `centrePH (−1) c` on the line is
  `{s | τ_c < cos θ(s), τ_c < cos(θ(s) − θ(c))}`, `τ_c = (cos θ(c) − 1)/2`
  (`singLine_mem_centrePH_source_iff`), larger than `{|θ(s) − θ(c)| < π}`: the time-like geodesic
  of AdS is closed and the translation wraps. For every time-like `Δ` there are `c`, `s` with
  `singLine L s` in the source, `|θ(s) − θ(c)| = 4π/3`, and no line point of parameter
  `θ(s) − θ(c)` at all (`exists_centrePH_singLine_wrap`, `θ(c) = 2π/3`, `s = −c`). The image is
  always the line point of parameter `θ(s) − θ(c) + 2πk`, `k ∈ ℤ`; (iv) is untouched, since its `k`
  is local.
* **(b) Route.** (iii) uses the strict `vertex_reading_lineVal` (FutPastConverse), which gives the
  line values through `diag(1, B)` near the vertex directly, so the limit `t → 0, π` of the
  target's route is not needed. (iv) centres on both sides at the image of `s₀`, applies (iii) to
  the composite (`IsIso.symm`, `IsIso.trans`), and uses `pageA` as the continuous inverse of the
  line to keep both centrings in their `k = 0` range.
* **(c) Not here.** The atlas itself (indexing by the singular set of a particle structure, the
  vertex readings) and the line development: T-bbs-s6-line-inextensible.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The proper time of `s ↦ Ξ₋₁(s P)` -/

section Theta

/-- The time orientation `ε_P = ±1` of a vector: `+1` if `P₀ > 0`, `−1` otherwise. -/
def timeSign (P : 𝕄) : ℝ := if 0 < P.1 then 1 else -1

/-- **The time-oriented proper time** of the line `s ↦ Ξ₋₁(s P)`:
`θ_P(s) = ε_P · 2 arctan(s √(−Q(P)) / 2)`. -/
def lineTheta (P : 𝕄) (s : ℝ) : ℝ :=
  timeSign P * (2 * Real.arctan (s * √(-Causal.Flat.minkQ P) / 2))

/-- The future unit vector `ε_P P / √(−Q(P))` of a time-like `P`. -/
def lineUnit (P : 𝕄) : 𝕄 := (timeSign P / √(-Causal.Flat.minkQ P)) • P

theorem timeSign_eq_or (P : 𝕄) : timeSign P = 1 ∨ timeSign P = -1 := by
  unfold timeSign; split_ifs <;> simp

theorem timeSign_mul_self (P : 𝕄) : timeSign P * timeSign P = 1 := by
  rcases timeSign_eq_or P with h | h <;> rw [h] <;> norm_num

theorem fst_ne_zero_of_minkQ_neg {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) : P.1 ≠ 0 := by
  intro h
  have := Causal.Flat.minkQ_nonneg_of_fst_eq_zero (v := P) h
  linarith

theorem fst_neg_of_not_pos {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (h : ¬ 0 < P.1) : P.1 < 0 :=
  lt_of_le_of_ne (not_lt.1 h) (fst_ne_zero_of_minkQ_neg hP)

theorem cos_two_mul_arctan (u : ℝ) : Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  have : 0 < 1 + u ^ 2 := by positivity
  field_simp
  ring

theorem sin_two_mul_arctan (u : ℝ) : Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h0 : 0 < 1 + u ^ 2 := by positivity
  have h1 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt h0.le
  have h2 : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 h0
  field_simp
  rw [h1]

/-- `cos θ_P(s) = (1 − u²)/(1 + u²)`, `u = s √(−Q(P)) / 2`. -/
theorem cos_lineTheta (P : 𝕄) (s : ℝ) : Real.cos (lineTheta P s) =
    (1 - (s * √(-Causal.Flat.minkQ P) / 2) ^ 2) / (1 + (s * √(-Causal.Flat.minkQ P) / 2) ^ 2) := by
  unfold lineTheta
  rcases timeSign_eq_or P with h | h <;> rw [h]
  · rw [one_mul, cos_two_mul_arctan]
  · rw [neg_one_mul, Real.cos_neg, cos_two_mul_arctan]

/-- `sin θ_P(s) = ε_P 2u/(1 + u²)`. -/
theorem sin_lineTheta (P : 𝕄) (s : ℝ) : Real.sin (lineTheta P s) = timeSign P *
    (2 * (s * √(-Causal.Flat.minkQ P) / 2) / (1 + (s * √(-Causal.Flat.minkQ P) / 2) ^ 2)) := by
  unfold lineTheta
  rcases timeSign_eq_or P with h | h <;> rw [h]
  · rw [one_mul, one_mul, sin_two_mul_arctan]
  · rw [neg_one_mul, neg_one_mul, Real.sin_neg, sin_two_mul_arctan]

/-- `e_P` is future unit time-like. -/
theorem isFutureTimelike_lineUnit {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) :
    Causal.Flat.IsFutureTimelike (lineUnit P) ∧ Causal.Flat.minkQ (lineUnit P) = -1 := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  have hr : 0 < √(-Causal.Flat.minkQ P) := Real.sqrt_pos.2 hq
  have hr2 : √(-Causal.Flat.minkQ P) ^ 2 = -Causal.Flat.minkQ P := Real.sq_sqrt hq.le
  have hQ : Causal.Flat.minkQ (lineUnit P) = -1 := by
    unfold lineUnit
    rw [Causal.Flat.minkQ_smul, div_pow, hr2, show timeSign P ^ 2 = 1 by
      rw [sq, timeSign_mul_self]]
    field_simp
    rw [div_self hP.ne]
  refine ⟨⟨?_, by rw [hQ]; norm_num⟩, hQ⟩
  show 0 < (timeSign P / √(-Causal.Flat.minkQ P)) * P.1
  unfold timeSign
  split_ifs with h
  · exact mul_pos (div_pos one_pos hr) h
  · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) hr) (fst_neg_of_not_pos hP h)

/-- **`θ` is the time-oriented proper time**: `Ξ₋₁(s P) = (cos θ_P(s), sin θ_P(s) e_P)`. -/
theorem kStraight_neg_one_smul {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (s : ℝ) :
    kStraight (-1) (s • P) =
      (Real.cos (lineTheta P s), Real.sin (lineTheta P s) • lineUnit P) := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  set r := √(-Causal.Flat.minkQ P) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = -Causal.Flat.minkQ P := Real.sq_sqrt hq.le
  have hy : (-1) * Causal.Flat.minkQ (s • P) = s ^ 2 * r ^ 2 := by
    rw [Causal.Flat.minkQ_smul, hr2]; ring
  have hy0 : 0 ≤ s ^ 2 * r ^ 2 := by positivity
  have h4 : 0 < 4 + s ^ 2 * r ^ 2 := by positivity
  unfold kStraight lineUnit
  rw [hy, kStrX_of_nonneg hy0, kStrM_of_nonneg hy0, cos_lineTheta, sin_lineTheta, ← hrdef]
  refine Prod.ext ?_ ?_
  · show (4 - s ^ 2 * r ^ 2) / (4 + s ^ 2 * r ^ 2) = (1 - (s * r / 2) ^ 2) / (1 + (s * r / 2) ^ 2)
    field_simp
    ring
  · show (4 / (4 + s ^ 2 * r ^ 2)) • s • P = (timeSign P * (2 * (s * r / 2) /
      (1 + (s * r / 2) ^ 2))) • (timeSign P / r) • P
    rw [smul_smul, smul_smul]
    congr 1
    have he := timeSign_mul_self P
    field_simp
    linear_combination (-(16 * s) - 4 * s ^ 3 * r ^ 2) * he

/-- `θ_P` takes its values in `]−π, π[`. -/
theorem lineTheta_mem_Ioo (P : 𝕄) (s : ℝ) : lineTheta P s ∈ Ioo (-Real.pi) Real.pi := by
  have h1 := Real.arctan_lt_pi_div_two (s * √(-Causal.Flat.minkQ P) / 2)
  have h2 := Real.neg_pi_div_two_lt_arctan (s * √(-Causal.Flat.minkQ P) / 2)
  unfold lineTheta
  rcases timeSign_eq_or P with h | h <;> rw [h] <;> constructor <;> linarith

theorem continuous_lineTheta (P : 𝕄) : Continuous (lineTheta P) := by
  unfold lineTheta
  have := Real.continuous_arctan
  fun_prop

/-- **`θ_P` is onto `]−π, π[`** for `P` time-like. -/
theorem range_lineTheta {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) :
    range (lineTheta P) = Ioo (-Real.pi) Real.pi := by
  refine Subset.antisymm (range_subset_iff.2 (lineTheta_mem_Ioo P)) fun t ht => ?_
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  set r := √(-Causal.Flat.minkQ P) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have he := timeSign_mul_self P
  have hx : -(Real.pi / 2) < timeSign P * t / 2 ∧ timeSign P * t / 2 < Real.pi / 2 := by
    rcases timeSign_eq_or P with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  refine ⟨2 * Real.tan (timeSign P * t / 2) / r, ?_⟩
  unfold lineTheta
  rw [← hrdef, show 2 * Real.tan (timeSign P * t / 2) / r * r / 2 = Real.tan (timeSign P * t / 2)
    by field_simp, Real.arctan_tan hx.1 hx.2]
  linear_combination t * he

/-- **`θ_P` is a homeomorphism onto the open interval `]−π, π[`** for `P` time-like. -/
theorem isOpenEmbedding_lineTheta {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) :
    Topology.IsOpenEmbedding (lineTheta P) := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  have hr : √(-Causal.Flat.minkQ P) / 2 ≠ 0 := (div_pos (Real.sqrt_pos.2 hq) two_pos).ne'
  have hε : timeSign P * 2 ≠ 0 := by
    rcases timeSign_eq_or P with h | h <;> rw [h] <;> norm_num
  have h1 : Topology.IsOpenEmbedding Real.arctan := by
    have e : Real.arctan = Subtype.val ∘ (Real.tanOrderIso.symm.toHomeomorph) := by
      funext x; rfl
    rw [e]
    exact isOpen_Ioo.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding _)
  have e : lineTheta P = (Homeomorph.mulLeft₀ _ hε) ∘ Real.arctan ∘
      (Homeomorph.mulLeft₀ _ hr) := by
    funext s
    simp only [Function.comp_apply, Homeomorph.coe_mulLeft₀, lineTheta]
    ring_nf
  rw [e]
  exact (Homeomorph.isOpenEmbedding _).comp (h1.comp (Homeomorph.isOpenEmbedding _))

theorem strictMono_lineTheta {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (hf : 0 < P.1) :
    StrictMono (lineTheta P) := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  have hr : 0 < √(-Causal.Flat.minkQ P) := Real.sqrt_pos.2 hq
  have hε : timeSign P = 1 := if_pos hf
  intro a b hab
  unfold lineTheta
  rw [hε, one_mul, one_mul]
  have := Real.arctan_strictMono (show a * √(-Causal.Flat.minkQ P) / 2 <
    b * √(-Causal.Flat.minkQ P) / 2 by have := mul_lt_mul_of_pos_right hab hr; linarith)
  linarith

theorem strictAnti_lineTheta {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (hf : ¬ 0 < P.1) :
    StrictAnti (lineTheta P) := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  have hr : 0 < √(-Causal.Flat.minkQ P) := Real.sqrt_pos.2 hq
  have hε : timeSign P = -1 := if_neg hf
  intro a b hab
  unfold lineTheta
  rw [hε]
  have := Real.arctan_strictMono (show a * √(-Causal.Flat.minkQ P) / 2 <
    b * √(-Causal.Flat.minkQ P) / 2 by have := mul_lt_mul_of_pos_right hab hr; linarith)
  linarith

theorem lineTheta_injective {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) :
    Function.Injective (lineTheta P) := by
  by_cases hf : 0 < P.1
  · exact (strictMono_lineTheta hP hf).injective
  · exact (strictAnti_lineTheta hP hf).injective

@[simp] theorem lineTheta_zero (P : 𝕄) : lineTheta P 0 = 0 := by
  simp [lineTheta]

/-- `θ` is `SO₀(1,2)`-invariant on time-like vectors (`B` preserves `Q` and the time orientation). -/
theorem lineTheta_lorentz {P : 𝕄} (hP : Causal.Flat.minkQ P < 0)
    {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ Causal.Flat.lorentz 2) : lineTheta (A P) = lineTheta P := by
  have hs : timeSign (A P) = timeSign P := by
    unfold timeSign
    by_cases hf : 0 < P.1
    · rw [if_pos hf, if_pos (Causal.Flat.lorentz.isFutureTimelike_apply hA ⟨hf, hP⟩).1]
    · rw [if_neg hf]
      have hneg : Causal.Flat.IsFutureTimelike (-P) :=
        ⟨by show 0 < -P.1; linarith [fst_neg_of_not_pos hP hf], by rw [Causal.Flat.minkQ_neg]; exact hP⟩
      have h2 := (Causal.Flat.lorentz.isFutureTimelike_apply hA hneg).1
      rw [map_neg] at h2
      have h3 : 0 < -(A P).1 := h2
      rw [if_neg (by linarith)]
  funext s
  unfold lineTheta
  rw [hs, Causal.Flat.lorentz.minkQ_apply hA]

/-- `θ_{cP}(s) = θ_P(c s)`, `c ≠ 0`. -/
theorem lineTheta_smul {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    lineTheta (c • P) s = lineTheta P (c * s) := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  have hsq : √(-Causal.Flat.minkQ (c • P)) = |c| * √(-Causal.Flat.minkQ P) := by
    rw [Causal.Flat.minkQ_smul, show -(c ^ 2 * Causal.Flat.minkQ P) = c ^ 2 *
      (-Causal.Flat.minkQ P) by ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  unfold lineTheta
  rw [hsq]
  rcases lt_or_gt_of_ne hc with h | h
  · have hs : timeSign (c • P) = -timeSign P := by
      unfold timeSign
      have e : (c • P).1 = c * P.1 := rfl
      by_cases hf : 0 < P.1
      · rw [if_pos hf, if_neg (by rw [e]; nlinarith)]
      · have := fst_neg_of_not_pos hP hf
        rw [if_neg hf, if_pos (by rw [e]; nlinarith)]; norm_num
    rw [hs, abs_of_neg h, show s * (-c * √(-Causal.Flat.minkQ P)) / 2 =
      -(c * s * √(-Causal.Flat.minkQ P) / 2) by ring, Real.arctan_neg]
    ring
  · have hs : timeSign (c • P) = timeSign P := by
      unfold timeSign
      have e : (c • P).1 = c * P.1 := rfl
      by_cases hf : 0 < P.1
      · rw [if_pos hf, if_pos (by rw [e]; positivity)]
      · have := fst_neg_of_not_pos hP hf
        rw [if_neg hf, if_neg (by rw [e]; nlinarith)]
    rw [hs, abs_of_pos h]
    ring_nf

/-- `θ_P` is odd: `θ_P(−s) = −θ_P(s)`. -/
theorem lineTheta_neg (P : 𝕄) (s : ℝ) : lineTheta P (-s) = -lineTheta P s := by
  unfold lineTheta
  rw [show -s * √(-Causal.Flat.minkQ P) / 2 = -(s * √(-Causal.Flat.minkQ P) / 2) by ring,
    Real.arctan_neg]
  ring

/-- Two reals with the same cosine and sine differ by a multiple of `2π`. -/
theorem exists_int_of_cos_sin_eq {x y : ℝ} (hc : Real.cos x = Real.cos y)
    (hs : Real.sin x = Real.sin y) : ∃ k : ℤ, x = y + 2 * Real.pi * k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- `R_{c/2}` rotates the time-like geodesic `a ↦ (cos a, sin a e)` by `−θ_P(c)`. -/
theorem kTrLin_cos_sin {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (c a : ℝ) :
    kTrLin (-1) P (c / 2) (Real.cos a, Real.sin a • lineUnit P) =
      (Real.cos (a - lineTheta P c), Real.sin (a - lineTheta P c) • lineUnit P) := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  set r := √(-Causal.Flat.minkQ P) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = -Causal.Flat.minkQ P := Real.sq_sqrt hq.le
  have he := timeSign_mul_self P
  have hQ : Causal.Flat.minkQ P = -r ^ 2 := by rw [hr2]; ring
  have hB : Causal.Flat.minkB P (Real.sin a • lineUnit P) =
      -(Real.sin a * timeSign P * r) := by
    unfold lineUnit
    rw [← hrdef, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right,
      ← Causal.Flat.minkQ_eq_minkB, hQ]
    field_simp
  rw [kTrLin_apply, hB, Real.cos_sub, Real.sin_sub, cos_lineTheta, sin_lineTheta, ← hrdef]
  have hD : kTrD (-1) P (c / 2) = 1 + (c * r / 2) ^ 2 := by
    unfold kTrD; rw [hQ]; ring
  rw [hD, hQ]
  have h1 : 0 < 1 + (c * r / 2) ^ 2 := by positivity
  refine Prod.ext ?_ ?_
  · show Real.cos a + 2 * -1 * (c / 2) / (1 + (c * r / 2) ^ 2) *
        (-(Real.sin a * timeSign P * r) - -r ^ 2 * (c / 2) * Real.cos a) = _
    field_simp
    ring
  · show Real.sin a • lineUnit P + (-(2 * (c / 2) / (1 + (c * r / 2) ^ 2)) *
        (Real.cos a + -1 * (c / 2) * -(Real.sin a * timeSign P * r))) • P = _
    unfold lineUnit
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    field_simp
    linear_combination (4 * c * r * Real.cos a) * he

/-- The clamp of the centring translation at `κ = −1`: `τ_c = (cos θ(c) − 1)/2`. -/
theorem trTau_neg_one {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (c : ℝ) :
    trTau (-1) P c = (Real.cos (lineTheta P c) - 1) / 2 := by
  have h := congrArg Prod.fst (kStraight_neg_one_smul hP c)
  simp only [kStraight] at h
  unfold trTau
  rw [h, min_eq_left]
  linarith [Real.cos_le_one (lineTheta P c)]

end Theta

/-! ## 2. The line of `e(𝔢(L))` in proper time; the centring translations -/

section Line

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

local notation "Pt" => ((C.pt : HS 2) : 𝕄)
local notation "Qp" => Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄)

omit [TopologicalSpace L] in
theorem pageA_singLine [TopologicalSpace L] [Nonempty L] (s : ℝ) : pageA (singLine L s) = s := by
  rw [singLine_eq_pagePt (Classical.arbitrary L) s,
    GammaLinkCircle.DevData.pageA_pagePt _ le_rfl]

/-- **The developed value of the line point `s`** is `Ξ_κ(s p)`; at `κ = −1`, `Q(p) < 0`, it is
`cos θ p₀ + sin θ e`, `θ = θ_p(s)`, `e` the future unit vector of `p`. -/
theorem GammaLinkCircle.lineVal_singLine (C : GammaLinkCircle L) (κ s : ℝ) :
    haveI := C.nonempty
    C.lineVal κ (singLine L s) = kStraight κ (s • (C.pt : 𝕄)) := by
  haveI := C.nonempty
  rw [GammaLinkCircle.lineVal, pageA_singLine]

/-- The line chart `z ↦ θ_p(pageA z)` of `e(𝔢(L))`: on the line, `singLine L s ↦ θ_p(s)`. -/
def GammaLinkCircle.lineCoord (C : GammaLinkCircle L) (z : Susp (BiSusp L)) : ℝ :=
  lineTheta (C.pt : 𝕄) (pageA z)

/-- **The developed value in proper time** (`κ = −1`, `Q(p) < 0`):
`lineVal (singLine L s) = (cos θ_p(s), sin θ_p(s) e_p)`, `e_p` the future unit vector of `p`. -/
theorem GammaLinkCircle.lineVal_singLine_neg_one (C : GammaLinkCircle L) (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (s : ℝ) :
    haveI := C.nonempty
    C.lineVal (-1) (singLine L s) =
      (Real.cos (lineTheta (C.pt : 𝕄) s), Real.sin (lineTheta (C.pt : 𝕄) s) • lineUnit (C.pt : 𝕄)) := by
  rw [C.lineVal_singLine, kStraight_neg_one_smul hQ]

theorem GammaLinkCircle.lineCoord_singLine (C : GammaLinkCircle L) (s : ℝ) :
    haveI := C.nonempty
    C.lineCoord (singLine L s) = lineTheta (C.pt : 𝕄) s := by
  haveI := C.nonempty
  rw [GammaLinkCircle.lineCoord, pageA_singLine]

theorem GammaLinkCircle.continuous_lineCoord (C : GammaLinkCircle L) : Continuous C.lineCoord := by
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  exact (continuous_lineTheta _).comp continuous_pageA

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- A singular point of `e(𝔢(L))` is the line point of parameter `pageA z`. -/
theorem singLine_pageA_of_mem_sing (κ : ℝ) {z : Susp (BiSusp L)}
    (hz : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    haveI := C.nonempty
    singLine L (pageA z) = z := by
  haveI := C.nonempty
  rw [Δ.kSuspStructure_sing_eq κ] at hz
  obtain ⟨v, rfl⟩ := hz
  rw [pageA_singLine]

/-- **The source of `centrePH (−1) c` on the line**, read in `θ`. -/
theorem singLine_mem_centrePH_source_iff (hQ : Qp < 0) (c s : ℝ) :
    haveI := C.nonempty
    singLine L s ∈ (Δ.centrePH (-1) c).source ↔
      (Real.cos (lineTheta Pt c) - 1) / 2 < Real.cos (lineTheta Pt s) ∧
      (Real.cos (lineTheta Pt c) - 1) / 2 < Real.cos (lineTheta Pt s - lineTheta Pt c) := by
  haveI := C.nonempty
  set σ := Classical.arbitrary L
  obtain ⟨hb, hq⟩ := Δ.liftBQ_wOf' σ
  set W := Δ.wOf σ
  have hu : s • Pt + (0 : ℝ) • W = s • Pt := by rw [zero_smul, add_zero]
  show singLine L s ∈ Δ.trSrc (-1) (kTrMu (-1) Pt c) (trTau (-1) Pt c) ↔ _
  rw [singLine_eq_pagePt σ, Δ.mem_trSrc_pagePt _ _ _ σ le_rfl, hb, hq,
    ← kStraight_smul_add_smul, ← kTrLin_kStraight_fst, hu, (kTrMu_neg_one c hQ).1,
    kStraight_neg_one_smul hQ, kTrLin_cos_sin hQ, trTau_neg_one hQ]

/-- **(ii), modulo `2π`**: on its source, `centrePH (−1) c` sends the line point `s` to the line
point of parameter `θ(s) − θ(c) + 2πk`. -/
theorem centrePH_singLine (hQ : Qp < 0) {c s : ℝ}
    (hs : haveI := C.nonempty; singLine L s ∈ (Δ.centrePH (-1) c).source) :
    haveI := C.nonempty
    ∃ s', Δ.centrePH (-1) c (singLine L s) = singLine L s' ∧
      ∃ k : ℤ, lineTheta Pt s' = lineTheta Pt s - lineTheta Pt c + 2 * Real.pi * k := by
  haveI := C.nonempty
  set σ := Classical.arbitrary L
  obtain ⟨hb, hq⟩ := Δ.liftBQ_wOf' σ
  set W := Δ.wOf σ
  have hs' : singLine L s ∈ Δ.trSrc (-1) (kTrMu (-1) Pt c) (trTau (-1) Pt c) := hs
  rw [singLine_eq_pagePt σ, Δ.mem_trSrc_pagePt _ _ _ σ le_rfl] at hs'
  have key := Δ.kStraight_tr (trTau_lt_one (-1) Pt c) (kTrD_kTrMu_pos (-1) Pt c) σ
    (Δ.liftBQ_wOf σ).symm hs'.2 (neg_one_lt_trTau (-1) Pt c)
  set a' := trA (-1) Qp (kTrMu (-1) Pt c) (trTau (-1) Pt c) (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 s 0
  rw [trB_zero, zero_smul, add_zero, add_zero, (kTrMu_neg_one c hQ).1,
    kStraight_neg_one_smul hQ, kStraight_neg_one_smul hQ, kTrLin_cos_sin hQ] at key
  refine ⟨a', ?_, ?_⟩
  · show Δ.trMap (-1) (kTrMu (-1) Pt c) (trTau (-1) Pt c) (singLine L s) = singLine L a'
    rw [singLine_eq_pagePt σ, Δ.trMap_pagePt _ _ _ σ le_rfl, trB_zero, singLine_eq_pagePt σ]
  · have h1 := congrArg Prod.fst key
    have h2 := congrArg Prod.snd key
    simp only at h1 h2
    have hne : lineUnit Pt ≠ 0 := fun h0 => by
      have := (isFutureTimelike_lineUnit hQ).2
      rw [h0, Causal.Flat.minkQ_zero] at this
      norm_num at this
    exact exists_int_of_cos_sin_eq h1 (smul_left_injective ℝ hne h2)

/-- **(ii)** when `|θ(s) − θ(c)| < π`: the shift is exactly `−θ(c)`. -/
theorem centrePH_singLine_of_lt (hQ : Qp < 0) {c s : ℝ}
    (hs : haveI := C.nonempty; singLine L s ∈ (Δ.centrePH (-1) c).source)
    (hlt : |lineTheta Pt s - lineTheta Pt c| < Real.pi) :
    haveI := C.nonempty
    ∃ s', Δ.centrePH (-1) c (singLine L s) = singLine L s' ∧
      lineTheta Pt s' = lineTheta Pt s - lineTheta Pt c := by
  obtain ⟨s', he, k, hk⟩ := Δ.centrePH_singLine hQ hs
  refine ⟨s', he, ?_⟩
  have h1 := lineTheta_mem_Ioo Pt s'
  have h2 := abs_lt.1 hlt
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra h; have h := not_lt.1 h; nlinarith [h1.2]
  have hk2 : (-1 : ℝ) < k := by
    by_contra h; have h := not_lt.1 h; nlinarith [h1.1]
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk, hk0]
  simp

/-- **The literal (ii) fails on part of the source**: `θ(c) = 2π/3`, `s = −c`; `singLine L s` is in
the source, `|θ(s) − θ(c)| = 4π/3 > π`, and `θ(s) − θ(c)` is no line parameter. -/
theorem exists_centrePH_singLine_wrap (hQ : Qp < 0) :
    haveI := C.nonempty
    ∃ c s : ℝ, singLine L s ∈ (Δ.centrePH (-1) c).source ∧
      Real.pi < |lineTheta Pt s - lineTheta Pt c| ∧
      ∀ s', lineTheta Pt s' ≠ lineTheta Pt s - lineTheta Pt c := by
  haveI := C.nonempty
  have hpi := Real.pi_pos
  obtain ⟨c, hc⟩ : 2 * Real.pi / 3 ∈ range (lineTheta Pt) := by
    rw [range_lineTheta hQ]; constructor <;> linarith
  have hs : lineTheta Pt (-c) = -(2 * Real.pi / 3) := by rw [lineTheta_neg, hc]
  have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have h43 : Real.cos (-(2 * Real.pi / 3) - 2 * Real.pi / 3) = -1 / 2 := by
    rw [show -(2 * Real.pi / 3) - 2 * Real.pi / 3 = -(Real.pi / 3 + Real.pi) by ring,
      Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  refine ⟨c, -c, ?_, ?_, fun s' h => ?_⟩
  · rw [Δ.singLine_mem_centrePH_source_iff hQ, hs, hc, Real.cos_neg, h23, h43]
    constructor <;> norm_num
  · rw [hs, hc, show -(2 * Real.pi / 3) - 2 * Real.pi / 3 = -(4 * Real.pi / 3) by ring,
      abs_neg, abs_of_pos (by positivity)]
    linarith
  · have := (lineTheta_mem_Ioo Pt s').1
    rw [h, hs, hc] at this
    linarith

end GammaLinkCircle.DevData

end Line

/-! ## 3. Vertex germs preserve the proper time -/

section Vertex

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

namespace GammaLinkCircle.DevData

/-- **(iii) A vertex germ isomorphism preserves `θ` on the line** (every `κ`, `L′` time-like):
`ψ (singLine L s) = singLine L′ (c s)` near the vertex, `c² Q(p′) = Q(p)`, `θ_{p′}(c s) = θ_p(s)`. -/
theorem vertex_germ_singLine (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hQ' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0) :
    haveI := C.nonempty; haveI := C'.nonempty
    ∃ c : ℝ, c ≠ 0 ∧ c ^ 2 * Causal.Flat.minkQ (C'.pt : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) ∧
      ∃ N ∈ 𝓝 x₀, N ⊆ ψ.source ∧ ∀ s, singLine L s ∈ N →
        ψ (singLine L s) = singLine L' (c * s) ∧
        lineTheta (C'.pt : 𝕄) (c * s) = lineTheta (C.pt : 𝕄) s := by
  haveI := C.nonempty; haveI := C'.nonempty
  obtain ⟨N, hN, B, hNs, ⟨c, hc0, hBc⟩, -, hline, -⟩ :=
    vertex_reading_lineVal κ Δ Δ' hx₀ hO hO' hψ (Or.inl hQ'.ne)
  have hBm := (B : Causal.Flat.lorentz 2).2
  have hcQ : c ^ 2 * Causal.Flat.minkQ (C'.pt : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) := by
    rw [← Causal.Flat.minkQ_smul, ← hBc, Causal.Flat.lorentz.minkQ_apply hBm]
  have hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
    rw [← hcQ]; exact mul_neg_of_pos_of_neg (by positivity) hQ'
  have hp' : (C'.pt : 𝕄) ≠ 0 := raySphere_ne_zero _
  refine ⟨c, hc0, hcQ, N, hN, hNs, fun s hs => ⟨?_, ?_⟩⟩
  · have hz : singLine L s ∈ (Δ.liftedSusp.kSuspStructure κ).sing := by
      rw [Δ.kSuspStructure_sing_eq κ]; exact mem_range_self _
    have hz' := (hψ.1 _ (hNs hs)).2 hz
    rw [Δ'.kSuspStructure_sing_eq κ] at hz'
    obtain ⟨v, hv⟩ := hz'
    have h := hline _ hs hz
    rw [← hv, C'.lineVal_singLine, C.lineVal_singLine, ← kStraight_lorentz κ hBm, map_smul, hBc,
      smul_smul] at h
    have h2 := congrArg kStraightInv h
    rw [kStraightInv_kStraight, kStraightInv_kStraight] at h2
    rw [← hv, smul_left_injective ℝ hp' h2, mul_comm]
  · rw [← lineTheta_smul hQ' hc0, ← hBc, lineTheta_lorentz hQ hBm]

/-- **(iv) Chart changes are translations of `θ`** near every line point of the source
(`κ = −1`, both lines time-like), in the line parameter. -/
theorem exists_lineTheta_add (Δ : C.DevData) (Δ' : C'.DevData)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hQ' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))}
    (hψ : (Δ.liftedSusp.kSuspStructure (-1)).IsIso (Δ'.liftedSusp.kSuspStructure (-1)) ψ)
    {s₀ : ℝ} (hs₀ : haveI := C.nonempty; singLine L s₀ ∈ ψ.source) :
    haveI := C.nonempty; haveI := C'.nonempty
    ∃ k : ℝ, ∀ᶠ s in 𝓝 s₀, singLine L s ∈ ψ.source ∧
      ψ (singLine L s) = singLine L' (pageA (ψ (singLine L s))) ∧
      lineTheta (C'.pt : 𝕄) (pageA (ψ (singLine L s))) = lineTheta (C.pt : 𝕄) s + k := by
  haveI := C.nonempty; haveI := C'.nonempty
  haveI : CompactSpace L' := (Classical.choice C'.isCircle).symm.compactSpace
  set A := Δ.liftedSusp.kSuspStructure (-1)
  set A' := Δ'.liftedSusp.kSuspStructure (-1)
  have hline : ∀ s, singLine L s ∈ ψ.source → singLine L' (pageA (ψ (singLine L s))) =
      ψ (singLine L s) := fun s hs => by
    have hz : singLine L s ∈ A.sing := by
      rw [Δ.kSuspStructure_sing_eq (-1)]; exact mem_range_self _
    exact Δ'.singLine_pageA_of_mem_sing (-1) ((hψ.1 _ hs).2 hz)
  set s₁ := pageA (ψ (singLine L s₀))
  have hψs₀ : ψ (singLine L s₀) = singLine L' s₁ := (hline s₀ hs₀).symm
  set φ₀ := Δ.centrePH (-1) s₀
  set φ₁ := Δ'.centrePH (-1) s₁
  obtain ⟨h₀src, h₀O, h₀iso⟩ := Δ.centrePH_spec (-1) s₀
  obtain ⟨h₁src, h₁O, h₁iso⟩ := Δ'.centrePH_spec (-1) s₁
  set Φ := φ₀.symm.trans (ψ.trans φ₁)
  have hΦ : A.IsIso A' Φ := h₀iso.symm.trans (hψ.trans h₁iso)
  set x₀ := φ₀ (singLine L s₀)
  have hx₀t : x₀ ∈ φ₀.target := φ₀.map_source h₀src
  have hsymm : φ₀.symm x₀ = singLine L s₀ := φ₀.left_inv h₀src
  have hx₀ : x₀ ∈ Φ.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨hx₀t, ?_⟩
    show φ₀.symm x₀ ∈ ψ.source ∩ ψ ⁻¹' φ₁.source
    rw [hsymm]
    exact ⟨hs₀, by show ψ (singLine L s₀) ∈ φ₁.source; rw [hψs₀]; exact h₁src⟩
  have hΦx₀ : Φ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))) := by
    show φ₁ (ψ (φ₀.symm x₀)) ∈ _
    rw [hsymm, hψs₀]; exact h₁O
  obtain ⟨c, -, -, N, hN, -, hNline⟩ :=
    vertex_germ_singLine (-1) Δ Δ' hx₀ h₀O hΦx₀ hΦ hQ'
  -- the eventual conditions at `s₀`
  have hsl := (continuous_singLine L).continuousAt (x := s₀)
  have ea : ∀ᶠ s in 𝓝 s₀, singLine L s ∈ φ₀.source :=
    hsl.preimage_mem_nhds (φ₀.open_source.mem_nhds h₀src)
  have eb : ∀ᶠ s in 𝓝 s₀, singLine L s ∈ ψ.source :=
    hsl.preimage_mem_nhds (ψ.open_source.mem_nhds hs₀)
  have ec : ∀ᶠ s in 𝓝 s₀, φ₀ (singLine L s) ∈ N :=
    ((φ₀.continuousAt h₀src).comp hsl).preimage_mem_nhds hN
  have hψc : ContinuousAt (fun s => ψ (singLine L s)) s₀ := (ψ.continuousAt hs₀).comp hsl
  have ed : ∀ᶠ s in 𝓝 s₀, ψ (singLine L s) ∈ φ₁.source :=
    hψc.preimage_mem_nhds (φ₁.open_source.mem_nhds (by rw [hψs₀]; exact h₁src))
  have ee : ∀ᶠ s in 𝓝 s₀, |lineTheta (C.pt : 𝕄) s - lineTheta (C.pt : 𝕄) s₀| < Real.pi :=
    ContinuousAt.eventually_lt
      (((continuous_lineTheta _).sub continuous_const).abs.continuousAt) continuousAt_const
      (by simp [Real.pi_pos])
  have hF : ContinuousAt (fun s => lineTheta (C'.pt : 𝕄) (pageA (ψ (singLine L s)))) s₀ :=
    (continuous_lineTheta _).continuousAt.comp (continuous_pageA.continuousAt.comp hψc)
  have ef : ∀ᶠ s in 𝓝 s₀,
      |lineTheta (C'.pt : 𝕄) (pageA (ψ (singLine L s))) - lineTheta (C'.pt : 𝕄) s₁| < Real.pi :=
    ContinuousAt.eventually_lt ((hF.sub continuousAt_const).abs) continuousAt_const
      (by simp [s₁, Real.pi_pos])
  refine ⟨lineTheta (C'.pt : 𝕄) s₁ - lineTheta (C.pt : 𝕄) s₀, ?_⟩
  filter_upwards [ea, eb, ec, ed, ee, ef] with s ha hb hc hd he hf
  refine ⟨hb, (hline s hb).symm, ?_⟩
  set v := pageA (ψ (singLine L s))
  have hv : ψ (singLine L s) = singLine L' v := (hline s hb).symm
  obtain ⟨u, hu, hθu⟩ := Δ.centrePH_singLine_of_lt hQ ha he
  obtain ⟨hΦu, hθcu⟩ := hNline u (by rw [← hu]; exact hc)
  rw [hv] at hd
  obtain ⟨w, hw, hθw⟩ := Δ'.centrePH_singLine_of_lt hQ' hd hf
  have hΦu' : Φ (singLine L u) = singLine L' w := by
    show φ₁ (ψ (φ₀.symm (singLine L u))) = _
    rw [← hu, φ₀.left_inv ha, hv]
    exact hw
  have hwc : w = c * u := singLine_injective L' (hΦu'.symm.trans hΦu)
  rw [hwc, hθcu, hθu] at hθw
  linarith

/-- **(iv), the `trans` field of `Causal.IsTranslationAtlas`**: at every point `x` of the source,
near `x` and on the singular set, `ψ` keeps the line and `lineCoord′ ∘ ψ = lineCoord + k`. -/
theorem exists_lineCoord_add (Δ : C.DevData) (Δ' : C'.DevData)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hQ' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))}
    (hψ : (Δ.liftedSusp.kSuspStructure (-1)).IsIso (Δ'.liftedSusp.kSuspStructure (-1)) ψ)
    {x : Susp (BiSusp L)} (hx : x ∈ ψ.source) :
    ∃ k : ℝ, ∀ᶠ y in 𝓝 x, y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing →
      ψ y ∈ (Δ'.liftedSusp.kSuspStructure (-1)).sing ∧ C'.lineCoord (ψ y) = C.lineCoord y + k := by
  haveI := C.nonempty; haveI := C'.nonempty
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  set A := Δ.liftedSusp.kSuspStructure (-1)
  by_cases hxs : x ∈ A.sing
  · have hx' : singLine L (pageA x) = x := Δ.singLine_pageA_of_mem_sing (-1) hxs
    obtain ⟨k, hk⟩ := exists_lineTheta_add Δ Δ' hQ hQ' hψ (s₀ := pageA x) (by rw [hx']; exact hx)
    refine ⟨k, ?_⟩
    have hk' := (continuous_pageA.continuousAt (x := x)).eventually hk
    filter_upwards [hk'] with y hy hys
    obtain ⟨h1, h2, h3⟩ := hy
    have hy' : singLine L (pageA y) = y := Δ.singLine_pageA_of_mem_sing (-1) hys
    rw [hy'] at h1 h2 h3
    refine ⟨?_, ?_⟩
    · rw [h2, Δ'.kSuspStructure_sing_eq (-1)]; exact mem_range_self _
    · exact h3
  · refine ⟨0, ?_⟩
    filter_upwards [A.isClosed_sing.isOpen_compl.mem_nhds hxs] with y hy hys
    exact absurd hys hy

end GammaLinkCircle.DevData

/-- **Instance**: the flip germ `e(𝔢(L)) → e(𝔢(L⁻))` at a time-like `L` is a vertex germ
isomorphism (every `κ`) reversing the line parameter and preserving `θ`. -/
theorem flip_lineTheta :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 ∧
      haveI := C.nonempty
      ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.antipode.liftedSusp.kSuspStructure κ)
          (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph ∧
        suspCongr (BiSusp.flip (S := L)) (singLine L 0) = singLine L 0 ∧
        (∀ s, suspCongr (BiSusp.flip (S := L)) (singLine L s) = singLine L (-s) ∧
          lineTheta (C.antipode.pt : 𝕄) (-s) = lineTheta (C.pt : 𝕄) s) ∧
        ∀ c : ℝ, (∃ N ∈ 𝓝 (singLine L 0), ∀ s, singLine L s ∈ N →
          suspCongr (BiSusp.flip (S := L)) (singLine L s) = singLine L (c * s)) → c = -1 := by
  obtain ⟨L, tL, C, Δ, -, -, hQ, -⟩ := exists_timelike_line_futpast
  haveI := C.nonempty
  have hQ' : Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hQ
  have hflip : ∀ s, suspCongr (BiSusp.flip (S := L)) (singLine L s) = singLine L (-s) := by
    intro s
    show Susp.map _ (singLine L s) = _
    unfold singLine
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [if_pos h.le, if_neg (by linarith), Susp.map_mk]
      rw [BiSusp.flip_south]
    · simp only [le_refl, if_true, neg_zero, Real.toNNReal_zero, Susp.map_mk]
      exact Susp.mk_zero_eq _ _
    · rw [if_neg (by linarith), if_pos (by linarith), Susp.map_mk, neg_neg]
      rw [BiSusp.flip_north]
  refine ⟨L, tL, C, Δ, hQ, hQ', fun κ => ⟨Δ.isLiftedIso_flip.kSusp_isIso_congr κ, ?_,
    fun s => ⟨hflip s, ?_⟩, fun c ⟨N, hN, hc⟩ => ?_⟩⟩
  · rw [hflip, neg_zero]
  · rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, ← neg_one_smul ℝ (C.pt : 𝕄),
      lineTheta_smul hQ (by norm_num)]
    ring_nf
  · have hev : ∀ᶠ s in 𝓝 (0 : ℝ), singLine L s ∈ N :=
      (continuous_singLine L).continuousAt.preimage_mem_nhds hN
    obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1 hev
    have hs : singLine L (ε / 2) ∈ N := hεN (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have h := singLine_injective L ((hc _ hs).symm.trans (hflip _))
    have hne : ε / 2 ≠ 0 := (half_pos hε).ne'
    have : (c + 1) * (ε / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hne

end Vertex

end GX
