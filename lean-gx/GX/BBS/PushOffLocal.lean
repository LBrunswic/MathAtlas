import GX.BBS.FutPastLine
import GX.BBS.VertexGermRigidity
import GX.BBS.HSPositiveMass
import GX.BBS.AdSLocTrans
import GX.BBS.TimelikeCausality

/-!
# BBS § 6, the push-off near a time-like line, local form: at `κ = −1`, for a time-like line of any cone angle, regular points of the local past and the local future of a line point are joined by a future time-like curve of `e(𝔢(L))` meeting no singular point

Target `T-bbs-s6-pushoff-local` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no `\label`,
so nothing is marked; DEC-213, DEC-214, DEC-255, DEC-270), the local lemma of
`papers/bbs/NOTES-3+1.md` N14 § 2 for the push-off of `papers/bbs/legacy/labeled/colI_v1.tex`,
l.2442–2444. Imports the strict `GX.BBS.FutPastLine`, `GX.BBS.VertexGermRigidity`,
`GX.BBS.HSPositiveMass`, `GX.BBS.AdSLocTrans` and `GX.BBS.TimelikeCausality` only. **0 `sorry`**,
standard axioms only.

> Moreover, we also have $g_1 \prec g'$ on $M^\ast$. Hence any time-like curve
> for $g_1$ can be slightly perturbed to a time-like curve for $g'$
> avoiding the singular lines. (l.2441–2444)

## Main declarations

* **The local push-off** `GX.GammaLinkCircle.DevData.pushOff_local` (`Q(p) < 0`, every cone
  angle, every point `z = singLine L c` of the line, the germ form): there is `ε₀ > 0` such that
  for every `ε ∈ ]0, ε₀]` there is `δ ∈ ]0, ε]` such that every regular `a` of
  `Δ.PastIn (−1) (KLt (−1)) (lineNbhd (−1) c δ) z` and every regular `b` of the corresponding
  `FutIn` are joined by a curve `γ` with `Δ.IsCurve (−1) (KLt (−1)) γ`, `γ 0 = a`, `γ 1 = b`,
  every `γ u` regular and in `lineNbhd (−1) c ε`. The planner's form (one `ε` for both the
  endpoints and nothing on the curve's support) is `…pushOff_local_nbhd`.
* **At the vertex** `…exists_pushOff_vertex`: the same between `e(ℍ⁻) ∩ {r < δ}` and
  `e(ℍ⁺) ∩ {r < δ}`, the curve in `{r < ε}`; the general point is centred by `centrePH` and the
  curve carried back (`isCurve_trMap_iff`).
* **The graph chart of AdS** (§ 1): `GX.pushGr M = (√(1 + Q M), M)`; `GX.klt_pushGr`: for
  `‖M₁‖, ‖M₂‖ ≤ 1/4` and `M₂ − M₁` future time-like in `ℝ^{1,2}`, the graph points are
  `KLt (−1)`-related. Every point of `E₋₁(p₀)` near `p₀` is `kStraight (−1) V` for
  `V = lam M • M` (`…PushAngle.kStraightInv_pushGr`), so a curve whose graph coordinates
  increase in the Minkowski order is time-like, on both branches of `kStraight` at once.
* **Covering coordinates** (§ 2–4): a time-like frame `F` (`GX.TFrame`), the frame vectors
  `GX.TFrame.vecOf T z`, the criterion `GX.TFrame.isFutureTimelike_iff` (`‖cz‖ < ta`); angle
  data `GX.GammaLinkCircle.DevData.PushAngle` (a continuous section `ψ` of the angle of the lift,
  from `exists_angle`, `…nonempty_pushAngle`); the point `…PushAngle.pt (T, ρ, φ)` of `e(𝔢(L))`
  on the page `E (ψ φ)` whose development is the graph point of `M = A (T, ρ e^{iφ})`
  (`…PushAngle.lam_smul_M`), regular for `ρ > 0`; `…PushAngle.isCurve_pt` (a chronological path of
  graph coordinates gives a time-like curve of the model, read in the cone charts through
  `eventually_kChart_lift`); `…PushAngle.exists_pt_eq` (every regular point of `e(ℍ^±)` near the
  vertex is such a point, with `ρ < ±T`).
* **The three pieces** (§ 5): `…exists_three_pieces`, `…PushAngle.exists_curve_of_endpoints`:
  shrink `ρ` on the page of `a`, turn around the line at a small radius `ρ_ε` to the page of `b`,
  expand on the page of `b`; each piece linear in `(T, ρ, φ)` (`…PushAngle.isCurve_linPath`,
  `|Δρ| + ρ_max |Δφ| < ΔT`); joined at regular points by `IsCurve.concat_klt_of_neg`.
* **Instances** (§ 7): `…exists_reg_page` (a regular point of `e(ℍ^±)` on every page, at every
  radius), `…exists_pushOff_endpoints` (the hypotheses met on any two pages, at every line point
  and every `δ`), `…pushOff_on_pages`, and `…exists_pushOff_instances`: the elliptic circle of cone
  angle `π` (a massive particle) and that of cone angle `3π` (beyond the massive class), each with
  two distinct pages carrying the endpoints of such a curve.

## Hypothesis checklist

| BBS / N14 § 2 | here |
|---|---|
| « any time-like curve … can be slightly perturbed … avoiding the singular lines » (l.2442–2444) | ⚠ local form only (N14 § 2's statement): near one point of one time-like line, in the model `e(𝔢(L))`; the global form is T-bbs-s6-pushoff |
| `κ = −1`, `L` time-like (`Q(p) < 0`) | ✓ carried |
| « any cone angle » (N14 § 2), DEC-270's fallback `θ < 2π` | ✓ every cone angle: the fallback is not used; no larger angle is left open |
| `a ∈ PastIn(z)`, `b ∈ FutIn(z)` regular, in a small `lineNbhd` | ✓ carried; the curve moreover stays in a given `lineNbhd ε` |
| « time-like curve of the model meeting no singular point » | ✓ `Δ.IsCurve (−1) (KLt (−1)) γ`, every `γ u ∉ sing` |
| « by chords (plane sections of the quadric) » (N14 § 2, the route) | ⚠ another route: three pieces linear in the graph-cylinder coordinates `(T, ρ, φ)`; SCOPE (a) |

## SCOPE (disclosed)

* **(a) The route.** N14 § 2's chords (AdS geodesics, with a lift through `Δ.d` as the weak point,
  and `⌈θ/π⌉` chords for `θ ≥ 2π`) are not used. The curve is read in the graph chart
  `M ↦ (√(1 + Q M), M)` of AdS near `p₀`, whose chronology contains the Minkowski order of the
  graph coordinates (`klt_pushGr`), and in cylindrical frame coordinates `(T, ρ, φ)` around the
  line, lifted to the covering of the regular part by the angle section `ψ`. The turn around the
  line costs `ρ_ε |Δφ|`, which is made small by `ρ_ε`: no bound on the cone angle is needed, and
  the curve is not claimed to consist of chords or to lie in `e(ℍ⁺)` after its first piece.
* **(b) Not here.** The global push-off of l.2442–2444 along a chain curve and the
  junctions through `germ_independence_all` (T-bbs-s6-pushoff); light-like and space-like lines;
  causal (`KLe`) curves; interactions.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The graph chart of AdS near `p₀`, and its chronology -/

section Graph

/-- **The graph point** `(√(1 + Q(M)), M)` of `X₋₁` over `M ∈ ℝ^{1,2}` (`Q(M) ≥ −1`). -/
def pushGr (M : 𝕄) : KAmb 2 := (√(1 + Causal.Flat.minkQ M), M)

theorem abs_minkQ_le {M : 𝕄} {c : ℝ} (h : ‖M‖ ≤ c) :
    |Causal.Flat.minkQ M| ≤ c ^ 2 := by
  have h1 : |M.1| ≤ c := (norm_fst_le M).trans h
  have h2 : ‖M.2‖ ≤ c := (norm_snd_le M).trans h
  have e1 : M.1 ^ 2 ≤ c ^ 2 := by
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2; linarith
  have e2 : ‖M.2‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [Causal.Flat.minkQ, abs_le]
  constructor <;> nlinarith [sq_nonneg M.1, sq_nonneg ‖M.2‖]

theorem pushGr_mem {M : 𝕄} (h : -1 ≤ Causal.Flat.minkQ M) : pushGr M ∈ kModel (-1) 2 := by
  show kForm (-1) (pushGr M) = 1
  simp only [kForm, pushGr]
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem pushGr_mem_kE {M : 𝕄} (h : -1 ≤ Causal.Flat.minkQ M) : pushGr M ∈ kE (-1) 2 :=
  ⟨pushGr_mem h, lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)⟩

/-- **The graph chart is chronological near `p₀`**: for `‖M₁‖, ‖M₂‖ ≤ 1/4` and `M₂ − M₁` future
time-like, the graph points are `KLt`-related. -/
theorem klt_pushGr {M₁ M₂ : 𝕄} (h₁ : ‖M₁‖ ≤ 1 / 4) (h₂ : ‖M₂‖ ≤ 1 / 4)
    (h : Causal.Flat.IsFutureTimelike (M₂ - M₁)) : KLt (-1) (pushGr M₁) (pushGr M₂) := by
  have hQ₁ := abs_minkQ_le h₁
  have hQ₂ := abs_minkQ_le h₂
  have hm₁ : -1 ≤ Causal.Flat.minkQ M₁ := by have := (abs_le.1 hQ₁).1; nlinarith
  have hm₂ : -1 ≤ Causal.Flat.minkQ M₂ := by have := (abs_le.1 hQ₂).1; nlinarith
  rw [klt_neg_one_iff (pushGr_mem hm₁) (pushGr_mem hm₂)]
  have hpol : kPolar (-1) (pushGr M₁) (pushGr M₂) =
      √(1 + Causal.Flat.minkQ M₁) * √(1 + Causal.Flat.minkQ M₂) - Causal.Flat.minkB M₁ M₂ := by
    simp only [kPolar, pushGr]; ring
  have hads : adsTime (pushGr M₁) (pushGr M₂) =
      √(1 + Causal.Flat.minkQ M₁) * M₂.1 - √(1 + Causal.Flat.minkQ M₂) * M₁.1 := rfl
  rw [hpol, hads]
  have hx₁s : √(1 + Causal.Flat.minkQ M₁) ^ 2 = 1 + Causal.Flat.minkQ M₁ :=
    Real.sq_sqrt (by linarith)
  have hx₂s : √(1 + Causal.Flat.minkQ M₂) ^ 2 = 1 + Causal.Flat.minkQ M₂ :=
    Real.sq_sqrt (by linarith)
  have hx₁0 : 0 ≤ √(1 + Causal.Flat.minkQ M₁) := Real.sqrt_nonneg _
  have hx₂0 : 0 ≤ √(1 + Causal.Flat.minkQ M₂) := Real.sqrt_nonneg _
  generalize √(1 + Causal.Flat.minkQ M₁) = x₁ at hx₁s hx₁0 ⊢
  generalize √(1 + Causal.Flat.minkQ M₂) = x₂ at hx₂s hx₂0 ⊢
  have hQ1' := abs_le.1 hQ₁
  have hQ2' := abs_le.1 hQ₂
  have hx₁l : 3 / 4 ≤ x₁ := by nlinarith
  have hx₂l : 3 / 4 ≤ x₂ := by nlinarith
  -- coordinates
  have a1 : |M₁.1| ≤ 1 / 4 := (norm_fst_le M₁).trans h₁
  have a2 : |M₂.1| ≤ 1 / 4 := (norm_fst_le M₂).trans h₂
  have b1 : ‖M₁.2‖ ≤ 1 / 4 := (norm_snd_le M₁).trans h₁
  have b2 : ‖M₂.2‖ ≤ 1 / 4 := (norm_snd_le M₂).trans h₂
  obtain ⟨ht, hq⟩ := h
  simp only [Prod.fst_sub] at ht
  rw [Causal.Flat.minkQ, Prod.fst_sub, Prod.snd_sub] at hq
  set Δ₀ := M₂.1 - M₁.1 with hΔ₀
  have hd : ‖M₂.2 - M₁.2‖ < Δ₀ := by
    have h0 : 0 ≤ ‖M₂.2 - M₁.2‖ := norm_nonneg _
    nlinarith
  have hB : |Causal.Flat.minkB M₁ M₂| ≤ 1 / 8 := by
    rw [Causal.Flat.minkB]
    have c1 : |M₁.1 * M₂.1| ≤ 1 / 16 := by
      rw [abs_mul]; nlinarith [abs_nonneg M₁.1, abs_nonneg M₂.1]
    have c2 : |inner ℝ M₁.2 M₂.2| ≤ 1 / 16 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg M₁.2, norm_nonneg M₂.2]
    have := abs_add_le (-(M₁.1 * M₂.1)) (inner ℝ M₁.2 M₂.2)
    rw [abs_neg] at this
    linarith
  have hBl := abs_le.1 hB
  -- `Q(M₂ − M₁) < 0`
  have hQd : Causal.Flat.minkQ (M₂ - M₁) < 0 := by
    rw [Causal.Flat.minkQ, Prod.fst_sub, Prod.snd_sub]; exact hq
  have hQexp : Causal.Flat.minkQ (M₂ - M₁) = Causal.Flat.minkQ M₂ + Causal.Flat.minkQ M₁ -
      2 * Causal.Flat.minkB M₁ M₂ := by
    simp only [Causal.Flat.minkQ, Causal.Flat.minkB, Prod.fst_sub, Prod.snd_sub]
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  have hid : 2 * (1 - (x₁ * x₂ - Causal.Flat.minkB M₁ M₂)) =
      (x₁ - x₂) ^ 2 - Causal.Flat.minkQ (M₂ - M₁) := by
    linear_combination (-1 : ℝ) * hx₁s - hx₂s + hQexp
  have hx12 : 0 ≤ x₁ * x₂ := mul_nonneg hx₁0 hx₂0
  refine ⟨by linarith [hBl.2], by nlinarith [sq_nonneg (x₁ - x₂)], ?_⟩
  have hdiff : (x₁ - x₂) * (x₁ + x₂) = Causal.Flat.minkQ M₁ - Causal.Flat.minkQ M₂ := by
    linear_combination hx₁s - hx₂s
  have hQdiff : |Causal.Flat.minkQ M₁ - Causal.Flat.minkQ M₂| ≤ Δ₀ := by
    have e : Causal.Flat.minkQ M₁ - Causal.Flat.minkQ M₂ =
        (M₂.1 - M₁.1) * (M₂.1 + M₁.1) + (‖M₁.2‖ ^ 2 - ‖M₂.2‖ ^ 2) := by
      simp only [Causal.Flat.minkQ]; ring
    have hn : |‖M₁.2‖ ^ 2 - ‖M₂.2‖ ^ 2| ≤ ‖M₂.2 - M₁.2‖ * (1 / 2) := by
      have e2 : ‖M₁.2‖ ^ 2 - ‖M₂.2‖ ^ 2 = (‖M₁.2‖ - ‖M₂.2‖) * (‖M₁.2‖ + ‖M₂.2‖) := by ring
      rw [e2, abs_mul]
      have h3 : |‖M₁.2‖ - ‖M₂.2‖| ≤ ‖M₂.2 - M₁.2‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
      have h4 : |‖M₁.2‖ + ‖M₂.2‖| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      exact mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)
    have hs : |(M₂.1 - M₁.1) * (M₂.1 + M₁.1)| ≤ Δ₀ * (1 / 2) := by
      rw [abs_mul, ← hΔ₀, abs_of_pos ht]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      refine (abs_add_le _ _).trans ?_
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hxd : |x₁ - x₂| ≤ 2 / 3 * Δ₀ := by
    have hsum : 3 / 2 ≤ x₁ + x₂ := by linarith
    have hm := abs_mul (x₁ - x₂) (x₁ + x₂)
    rw [abs_of_pos (show 0 < x₁ + x₂ by linarith), hdiff] at hm
    have : |x₁ - x₂| * (x₁ + x₂) ≤ Δ₀ := by rw [← hm]; exact hQdiff
    have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (x₁ - x₂))
    linarith
  have key : x₁ * M₂.1 - x₂ * M₁.1 = x₁ * Δ₀ + M₁.1 * (x₁ - x₂) := by rw [hΔ₀]; ring
  rw [key]
  have : |M₁.1 * (x₁ - x₂)| ≤ 1 / 4 * (2 / 3 * Δ₀) := by
    rw [abs_mul]; exact mul_le_mul a1 hxd (abs_nonneg _) (by norm_num)
  have h5 := (abs_le.1 this).1
  have h6 : 3 / 4 * Δ₀ ≤ x₁ * Δ₀ := mul_le_mul_of_nonneg_right hx₁l ht.le
  linarith

end Graph

/-! ## 2. Frame coordinates `(T, z)` on `ℝ^{1,2}` -/

namespace TFrame

variable {p : HS 2} (F : TFrame p)

/-- **The vector of frame coordinates** `(T, z)`: `A (T, Re z, Im z)`. -/
def vecOf (T : ℝ) (z : ℂ) : 𝕄 := ((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 T z.re z.im)

theorem co_vecOf (T : ℝ) (z : ℂ) : F.co (F.vecOf T z) = mink3 T z.re z.im := by
  show ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((F.A : 𝕄 ≃ₗ[ℝ] 𝕄) _) = _
  rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
  rfl

@[simp] theorem ta_vecOf (T : ℝ) (z : ℂ) : F.ta (F.vecOf T z) = T := by
  simp [ta, co_vecOf]

@[simp] theorem cz_vecOf (T : ℝ) (z : ℂ) : F.cz (F.vecOf T z) = z := by
  apply Complex.ext <;> simp [cz, co_vecOf]

theorem eq_vecOf (y : 𝕄) : y = F.vecOf (F.ta y) (F.cz y) := by
  conv_lhs => rw [F.eq_of_co y]
  unfold vecOf
  congr 1
  exact mink3_ext (by simp [ta]) (by simp [cz]) (by simp [cz])

theorem eq_of_ta_cz {y y' : 𝕄} (h1 : F.ta y = F.ta y') (h2 : F.cz y = F.cz y') : y = y' := by
  rw [F.eq_vecOf y, F.eq_vecOf y', h1, h2]

theorem vecOf_sub (T T' : ℝ) (z z' : ℂ) :
    F.vecOf T z - F.vecOf T' z' = F.vecOf (T - T') (z - z') :=
  F.eq_of_ta_cz (by rw [F.ta_vecOf, ← F.ta_vecOf T z, ← F.ta_vecOf T' z', sub_eq_add_neg,
    F.ta_add, ← neg_one_smul ℝ, F.ta_smul]; simp; ring)
    (by rw [F.cz_vecOf, ← F.cz_vecOf T z, ← F.cz_vecOf T' z', sub_eq_add_neg,
      F.cz_add, ← neg_one_smul ℝ, F.cz_smul]; simp; ring)

/-- **Future time-like in frame coordinates**: `‖z‖ < T`. -/
theorem isFutureTimelike_iff (y : 𝕄) :
    Causal.Flat.IsFutureTimelike y ↔ ‖F.cz y‖ < F.ta y := by
  have h1 : Causal.Flat.IsFutureTimelike (F.co y) ↔ Causal.Flat.IsFutureTimelike y :=
    Causal.Flat.lorentz.isFutureTimelike_apply_iff (F.A⁻¹).2
  rw [← h1]
  have hQ : Causal.Flat.minkQ (F.co y) = Causal.Flat.minkQ y :=
    Causal.Flat.lorentz.minkQ_apply (F.A⁻¹).2 y
  show 0 < (F.co y).1 ∧ Causal.Flat.minkQ (F.co y) < 0 ↔ _
  rw [hQ, F.minkQ_eq]
  change 0 < F.ta y ∧ _ ↔ _
  have hn := norm_nonneg (F.cz y)
  constructor
  · rintro ⟨h1, h2⟩; nlinarith
  · intro h; exact ⟨by linarith, by nlinarith⟩

/-- `‖A (T, z)‖ ≤ K (|T| + ‖z‖)`. -/
theorem exists_norm_vecOf_le : ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ) (z : ℂ),
    ‖F.vecOf T z‖ ≤ K * (|T| + ‖z‖) := by
  set Acl := LinearMap.toContinuousLinearMap
    (((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
  refine ⟨‖Acl‖ + 1, by positivity, fun T z => ?_⟩
  have hm : ‖mink3 T z.re z.im‖ ≤ |T| + ‖z‖ := by
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · show ‖T‖ ≤ _
      rw [Real.norm_eq_abs]; linarith [norm_nonneg z]
    · have e : ‖(mink3 T z.re z.im).2‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [norm_sq_snd_two, mink3_snd_zero, mink3_snd_one, Complex.sq_norm, Complex.normSq_apply]
        ring
      have e' : ‖(mink3 T z.re z.im).2‖ = ‖z‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e
      rw [e']; linarith [abs_nonneg T]
  have h1 : ‖F.vecOf T z‖ ≤ ‖Acl‖ * ‖mink3 T z.re z.im‖ := Acl.le_opNorm _
  have h2 : 0 ≤ ‖mink3 T z.re z.im‖ := norm_nonneg _
  nlinarith [norm_nonneg Acl]

end TFrame

/-! ## 3. Angle data and the covering coordinates of the regular part -/

/-- `‖e^{ia} − e^{ib}‖ ≤ |a − b|`. -/
theorem norm_circleExp_sub_le (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  rw [Circle.coe_exp, Circle.coe_exp]
  have e : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [Real.norm_eq_abs] at this

/-- `‖ρ₂ e^{iφ₂} − ρ₁ e^{iφ₁}‖ ≤ |ρ₂ − ρ₁| + ρ₁ |φ₂ − φ₁|`. -/
theorem norm_polar_sub_le {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (ρ₂ φ₁ φ₂ : ℝ) :
    ‖(ρ₂ : ℂ) * (Circle.exp φ₂ : ℂ) - (ρ₁ : ℂ) * (Circle.exp φ₁ : ℂ)‖ ≤
      |ρ₂ - ρ₁| + ρ₁ * |φ₂ - φ₁| := by
  have e : (ρ₂ : ℂ) * (Circle.exp φ₂ : ℂ) - (ρ₁ : ℂ) * (Circle.exp φ₁ : ℂ) =
      ((ρ₂ - ρ₁ : ℝ) : ℂ) * (Circle.exp φ₂ : ℂ) +
        (ρ₁ : ℂ) * ((Circle.exp φ₂ : ℂ) - (Circle.exp φ₁ : ℂ)) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hρ₁]
  have := norm_circleExp_sub_le φ₂ φ₁
  have := mul_le_mul_of_nonneg_left this hρ₁
  linarith

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **Angle data at a time-like `p`**: a frame `F` and a continuous section `ψ` of the angle of
the lift, `cz (w (ψ φ)) ∈ ℝ₊ e^{iφ}`, onto `ℝ`. -/
structure PushAngle where
  F : TFrame C.pt
  ψ : ℝ → ℝ
  continuous_ψ : Continuous ψ
  cz_vlift : ∀ φ : ℝ, F.cz (Δ.vlift (ψ φ)) = (‖F.cz (Δ.vlift (ψ φ))‖ : ℂ) * (Circle.exp φ : ℂ)
  surj : ∀ s : ℝ, ∃ φ : ℝ, ψ φ = s

/-- **Angle data exist** at every time-like `p` (`GX.GammaLinkCircle.DevData.exists_angle`). -/
theorem nonempty_pushAngle (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : Nonempty Δ.PushAngle := by
  obtain ⟨F⟩ := exists_tFrame hp
  obtain ⟨Φ, c, hΦc, hΦ, hΦ1, hΦi, hc, -⟩ := Δ.exists_angle F
  set ε₀ : ℝ := if 0 < c then 1 else -1 with hε₀_def
  have hε₀c : 0 < ε₀ * c := by
    by_cases h : 0 < c
    · simp [ε₀, h]
    · simp only [ε₀, h, if_false]
      have : c < 0 := lt_of_le_of_ne (not_lt.1 h) hc
      linarith
  have hε₀2 : ε₀ * ε₀ = 1 := by by_cases h : 0 < c <;> simp [ε₀, h]
  set Φ' : ℝ → ℝ := fun s => ε₀ * Φ s with hΦ'_def
  have hΦ'c : Continuous Φ' := continuous_const.mul hΦc
  have hΦ'i : Function.Injective Φ' := fun a b h => hΦi (by
    have := congrArg (ε₀ * ·) h
    simp only [Φ', ← mul_assoc, hε₀2, one_mul] at this
    exact this)
  have hΦ'1 : ∀ s, Φ' (s + 1) = Φ' s + ε₀ * c := fun s => by
    simp only [Φ', hΦ1, mul_add]
  obtain ⟨hmono, hsurj⟩ := strictMono_surjective_of_add one_pos hε₀c hΦ'c hΦ'i hΦ'1
  set e := StrictMono.orderIsoOfSurjective Φ' hmono hsurj
  refine ⟨⟨F, fun φ => e.symm (ε₀ * φ),
    e.symm.continuous.comp (continuous_const.mul continuous_id), fun φ => ?_, fun s => ?_⟩⟩
  · have h1 : Φ' (e.symm (ε₀ * φ)) = ε₀ * φ :=
      StrictMono.orderIsoOfSurjective_self_symm_apply Φ' hmono hsurj _
    have h2 : Φ (e.symm (ε₀ * φ)) = φ := by
      have h1' : ε₀ * Φ (e.symm (ε₀ * φ)) = ε₀ * φ := h1
      calc Φ (e.symm (ε₀ * φ)) = ε₀ * (ε₀ * Φ (e.symm (ε₀ * φ))) := by
            rw [← mul_assoc, hε₀2, one_mul]
        _ = φ := by rw [h1', ← mul_assoc, hε₀2, one_mul]
    have hne : (‖F.cz (Δ.vlift (e.symm (ε₀ * φ)))‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (Δ.cz_vlift_ne F _)
    have h3 := hΦ (e.symm (ε₀ * φ))
    rw [h2] at h3
    show F.cz (Δ.vlift (e.symm (ε₀ * φ))) = _
    rw [h3]
    field_simp
  · refine ⟨Φ s, ?_⟩
    show e.symm (ε₀ * Φ s) = s
    exact StrictMono.orderIsoOfSurjective_symm_apply_self Φ' hmono hsurj s

/-- The invariants of the lift in a frame are bounded, `‖cz w‖` away from `0`. -/
theorem exists_bounds_vlift (F : TFrame C.pt) : ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ s : ℝ,
    m ≤ ‖F.cz (Δ.vlift s)‖ ∧ ‖F.cz (Δ.vlift s)‖ ≤ K ∧ |F.ta (Δ.vlift s)| ≤ K := by
  have hc1 : ContinuousOn (fun s => ‖F.cz (Δ.vlift s)‖) (Icc 0 1) :=
    (continuous_norm.comp (Δ.continuous_cz_vlift F)).continuousOn
  have hc2 : ContinuousOn (fun s => F.ta (Δ.vlift s)) (Icc 0 1) :=
    (F.continuous_ta.comp Δ.continuous_vlift).continuousOn
  obtain ⟨s₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hc1
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  refine ⟨‖F.cz (Δ.vlift s₀)‖, max (max K₁ K₂) 1, norm_pos_iff.2 (Δ.cz_vlift_ne F s₀),
    lt_of_lt_of_le one_pos (le_max_right _ _), fun s => ?_⟩
  have hs' : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hv : Δ.vlift s = (((Δ.hol ^ ⌊s⌋ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ.vlift (Int.fract s)) := by
    rw [← Δ.vlift_add_int, Int.fract_add_floor]
  obtain ⟨u, hu, hrot⟩ := F.exists_rot (Δ.hol ^ ⌊s⌋)
  have e1 : ‖F.cz (Δ.vlift s)‖ = ‖F.cz (Δ.vlift (Int.fract s))‖ := by
    rw [hv, (hrot _).2, norm_mul, hu, one_mul]
  have e2 : F.ta (Δ.vlift s) = F.ta (Δ.vlift (Int.fract s)) := by rw [hv, (hrot _).1]
  rw [e1, e2]
  refine ⟨hmin hs', ?_, ?_⟩
  · have := hK₁ _ hs'
    simp only [Real.norm_eq_abs, abs_norm] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := hK₂ _ hs'
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

namespace PushAngle

variable {Δ} (A : Δ.PushAngle)

/-- The factor `2 / (1 + min(√(1 + Q M), 1))` of `kStraightInv` on the graph point. -/
def lam (M : 𝕄) : ℝ := 2 / (1 + min (√(1 + Causal.Flat.minkQ M)) 1)

/-- The graph coordinate `M = A (T, ρ e^{iφ})` of `x = (T, ρ, φ)`. -/
def M (x : ℝ × ℝ × ℝ) : 𝕄 := A.F.vecOf x.1 ((x.2.1 : ℂ) * (Circle.exp x.2.2 : ℂ))

/-- The covering parameter `s = ψ φ` of the page. -/
def s (x : ℝ × ℝ × ℝ) : ℝ := A.ψ x.2.2

/-- The page coordinate `β`. -/
def β (x : ℝ × ℝ × ℝ) : ℝ := lam (A.M x) * x.2.1 / ‖A.F.cz (Δ.vlift (A.s x))‖

/-- The page coordinate `α`. -/
def α (x : ℝ × ℝ × ℝ) : ℝ :=
  (lam (A.M x) * x.1 - A.β x * A.F.ta (Δ.vlift (A.s x))) / A.F.κ

/-- **The point of `e(𝔢(L))` over `x = (T, ρ, φ)`**: the page point `(α, β)` of `E (ψ φ)`, whose
development is the AdS point `(√(1 + Q M), M)`. -/
def pt (x : ℝ × ℝ × ℝ) : Susp (BiSusp L) := pagePt (Δ.E (A.s x)) (A.α x) (A.β x)

theorem one_le_lam_den (M : 𝕄) : 1 ≤ 1 + min (√(1 + Causal.Flat.minkQ M)) 1 := by
  have := Real.sqrt_nonneg (1 + Causal.Flat.minkQ M)
  have : 0 ≤ min (√(1 + Causal.Flat.minkQ M)) 1 := le_min this zero_le_one
  linarith

theorem lam_pos (M : 𝕄) : 0 < lam M :=
  div_pos two_pos (lt_of_lt_of_le one_pos (one_le_lam_den M))

theorem lam_le_two (M : 𝕄) : lam M ≤ 2 := by
  unfold lam
  rw [div_le_iff₀ (lt_of_lt_of_le one_pos (one_le_lam_den M))]
  nlinarith [one_le_lam_den M]

theorem continuous_lam : Continuous lam := by
  unfold lam
  refine continuous_const.div ?_ fun M => (lt_of_lt_of_le one_pos (one_le_lam_den M)).ne'
  exact continuous_const.add ((Real.continuous_sqrt.comp
    (continuous_const.add Causal.Flat.continuous_minkQ)).min continuous_const)

/-- `kStraightInv` of the graph point is `lam M • M`. -/
theorem kStraightInv_pushGr (M : 𝕄) : kStraightInv (pushGr M) = lam M • M := rfl

theorem continuous_M : Continuous A.M := by
  have h : Continuous fun x : ℝ × ℂ => A.F.vecOf x.1 x.2 := by
    unfold TFrame.vecOf mink3
    exact (LinearMap.continuous_of_finiteDimensional
      (((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp (by fun_prop)
  refine h.comp (continuous_fst.prodMk ?_)
  exact (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_snd.comp continuous_snd)))

theorem continuous_s : Continuous A.s := A.continuous_ψ.comp (continuous_snd.comp continuous_snd)

theorem norm_cz_pos (x : ℝ × ℝ × ℝ) : 0 < ‖A.F.cz (Δ.vlift (A.s x))‖ :=
  norm_pos_iff.2 (Δ.cz_vlift_ne A.F _)

theorem continuous_norm_cz : Continuous fun x => ‖A.F.cz (Δ.vlift (A.s x))‖ :=
  continuous_norm.comp ((Δ.continuous_cz_vlift A.F).comp A.continuous_s)

theorem continuous_β : Continuous A.β :=
  ((continuous_lam.comp A.continuous_M).mul (continuous_fst.comp continuous_snd)).div
    A.continuous_norm_cz fun x => (A.norm_cz_pos x).ne'

theorem continuous_α : Continuous A.α :=
  (((continuous_lam.comp A.continuous_M).mul continuous_fst).sub (A.continuous_β.mul
    ((A.F.continuous_ta.comp Δ.continuous_vlift).comp A.continuous_s))).div_const _

theorem continuous_pt : Continuous A.pt :=
  continuous_pagePt.comp ((Δ.periodic.isCoveringMap.continuous.comp A.continuous_s).prodMk
    (A.continuous_α.prodMk A.continuous_β))

theorem β_pos {x : ℝ × ℝ × ℝ} (hx : 0 < x.2.1) : 0 < A.β x :=
  div_pos (mul_pos (lam_pos _) hx) (A.norm_cz_pos x)

/-- **The development of the point over `x`**: `lam M • M = α p + β w(s)`. -/
theorem lam_smul_M (x : ℝ × ℝ × ℝ) :
    lam (A.M x) • A.M x = A.α x • (C.pt : 𝕄) + A.β x • Δ.vlift (A.s x) := by
  have hκ := A.F.hκ
  have hn := (A.norm_cz_pos x).ne'
  refine A.F.eq_of_ta_cz ?_ ?_
  · rw [A.F.ta_smul, A.F.ta_add, A.F.ta_smul, A.F.ta_smul, A.F.ta_p]
    simp only [M, TFrame.ta_vecOf, α]
    field_simp
    ring
  · rw [A.F.cz_smul, A.F.cz_add, A.F.cz_smul, A.F.cz_smul, A.F.cz_p, mul_zero, zero_add]
    simp only [M, TFrame.cz_vecOf, β, s]
    have h := A.cz_vlift x.2.2
    have hn' : (‖A.F.cz (Δ.vlift (A.ψ x.2.2))‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    generalize ‖A.F.cz (Δ.vlift (A.ψ x.2.2))‖ = N at h hn' ⊢
    rw [h]
    push_cast
    field_simp

/-- The point over `x` is regular when `ρ > 0`. -/
theorem pt_notMem_sing {x : ℝ × ℝ × ℝ} (hx : 0 < x.2.1) :
    A.pt x ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  rw [Δ.sing_eq]
  intro h
  have := (pagePt_mem_sing_iff (Δ.E (A.s x)) (A.α x) (A.β_pos hx).le).1 h
  exact (A.β_pos hx).ne' this

/-- **The radius of the point over `x`** is at most `c (|T| + ρ)`. -/
theorem pt_r_le {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hb : ∀ s : ℝ, m ≤ ‖A.F.cz (Δ.vlift s)‖ ∧ ‖A.F.cz (Δ.vlift s)‖ ≤ K ∧
      |A.F.ta (Δ.vlift s)| ≤ K) {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) :
    ((A.pt x).r : ℝ) ≤ ((2 + 2 * K / m) / |A.F.κ| + 2 / m) * (|x.1| + x.2.1) := by
  obtain ⟨hm1, -, hK3⟩ := hb (A.s x)
  have hκ : 0 < |A.F.κ| := abs_pos.2 A.F.hκ
  have hl0 := lam_pos (A.M x)
  have hl2 := lam_le_two (A.M x)
  have hN : 0 < ‖A.F.cz (Δ.vlift (A.s x))‖ := A.norm_cz_pos x
  have hT0 := abs_nonneg x.1
  -- `β ≤ 2 ρ / m`
  have hβ0 : 0 ≤ A.β x := div_nonneg (mul_nonneg hl0.le hx) hN.le
  have hβ : A.β x ≤ 2 * x.2.1 / m := by
    unfold β
    rw [div_le_div_iff₀ hN hm]
    have h1 : lam (A.M x) * x.2.1 * m ≤ 2 * x.2.1 * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 hx) hm.le
    have h2 : 2 * x.2.1 * m ≤ 2 * x.2.1 * ‖A.F.cz (Δ.vlift (A.s x))‖ :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  -- `|α| ≤ (2 |T| + 2 K ρ / m) / |κ|`
  have hα : |A.α x| ≤ (2 * |x.1| + K * (2 * x.2.1 / m)) / |A.F.κ| := by
    unfold α
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg hβ0]
    have h1 : lam (A.M x) * |x.1| ≤ 2 * |x.1| := mul_le_mul_of_nonneg_right hl2 hT0
    have h2 : A.β x * |A.F.ta (Δ.vlift (A.s x))| ≤ (2 * x.2.1 / m) * K :=
      mul_le_mul hβ hK3 (abs_nonneg _) (by positivity)
    linarith
  have hr : ((A.pt x).r : ℝ) = √(A.α x ^ 2 + A.β x ^ 2) := by
    show ((Real.toNNReal √(A.α x ^ 2 + A.β x ^ 2) : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  rw [hr]
  have hsq : √(A.α x ^ 2 + A.β x ^ 2) ≤ |A.α x| + A.β x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := sq_abs (A.α x)
    nlinarith [abs_nonneg (A.α x)]
  refine hsq.trans ?_
  have e1 : (2 * |x.1| + K * (2 * x.2.1 / m)) / |A.F.κ| ≤
      (2 + 2 * K / m) / |A.F.κ| * (|x.1| + x.2.1) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    have : 0 ≤ 2 * K / m * |x.1| := by positivity
    have e : K * (2 * x.2.1 / m) = 2 * K / m * x.2.1 := by ring
    nlinarith
  have e2 : 2 * x.2.1 / m ≤ 2 / m * (|x.1| + x.2.1) := by
    have : 0 ≤ 2 / m * |x.1| := by positivity
    have e : 2 * x.2.1 / m = 2 / m * x.2.1 := by ring
    nlinarith
  nlinarith

/-- `√(a² + b²) • arcVec p w (upAngle a b) = a p + b w` for `b > 0`. -/
theorem smul_arcVec_upAngle (w : 𝕄) {a b : ℝ} (hb : 0 < b) :
    ((Real.toNNReal √(a ^ 2 + b ^ 2) : ℝ≥0) : ℝ) • arcVec C.pt w (upAngle a b) =
      a • (C.pt : 𝕄) + b • w := by
  have h : 0 < a ^ 2 + b ^ 2 := by positivity
  have hr : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), arcVec, smul_add, smul_smul, smul_smul,
    cos_upAngle h, sin_upAngle h hb.le, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr]

/-- **A curve of `e(𝔢(L))` over a chronological path of graph coordinates** (`κ = −1`): if the
graph coordinates `M(X u)` stay in the ball `‖M‖ ≤ 1/4` and increase in the future time-like
order, and `ρ > 0`, the points over `X` form a future time-like curve of the model, every point
of which is regular. -/
theorem isCurve_pt {X : ℝ → ℝ × ℝ × ℝ} (hX : Continuous X)
    (hρ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (X u).2.1) (hM : ∀ u ∈ Icc (0 : ℝ) 1, ‖A.M (X u)‖ ≤ 1 / 4)
    (hT : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ < u₂ →
      Causal.Flat.IsFutureTimelike (A.M (X u₂) - A.M (X u₁))) :
    Δ.IsCurve (-1) (KLt (-1)) (A.pt ∘ X) := by
  refine ⟨(A.continuous_pt.comp hX).continuousOn, fun u hu hsing => ?_,
    fun u hu hsing => absurd hsing (A.pt_notMem_sing (hρ u hu))⟩
  obtain ⟨e, he, hue⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hsing
  obtain ⟨g, hg⟩ := eventually_kChart_lift (Δ := Δ) (κ := -1) he
    (ŝ := fun v => A.s (X v)) (A.continuous_s.comp hX)
    (τ := fun v => ⟨upAngle (A.α (X v)) (A.β (X v)), upAngle_mem _ _⟩)
    (ρ := fun v => Real.toNNReal √(A.α (X v) ^ 2 + A.β (X v) ^ 2)) (x₀ := u) hue
  have hsrc : ∀ᶠ v in 𝓝 u, A.pt (X v) ∈ e.source :=
    (A.continuous_pt.comp hX).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hue)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hg.and hsrc)
  have hd : ∀ v ∈ parWin u ε, dist v u < ε := fun v hv => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1.1, hv.1.2]
  have hval : ∀ v ∈ parWin u ε, (e (A.pt (X v)) : KAmb 2) =
      kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (pushGr (A.M (X v))) := fun v hv => by
    have h1 := (hball (hd v hv)).1
    refine h1.trans ?_
    congr 1
    have hQ := abs_minkQ_le (hM v hv.2)
    have hQ' : -1 ≤ Causal.Flat.minkQ (A.M (X v)) := by
      have := (abs_le.1 hQ).1; nlinarith
    rw [show (((⟨upAngle (A.α (X v)) (A.β (X v)), upAngle_mem _ _⟩ : Icc (0 : ℝ) Real.pi)) : ℝ) =
      upAngle (A.α (X v)) (A.β (X v)) from rfl,
      smul_arcVec_upAngle _ (A.β_pos (hρ v hv.2)), ← A.lam_smul_M, ← kStraightInv_pushGr,
      kStraight_kStraightInv (pushGr_mem_kE hQ')]
  refine ⟨e, he, ε, hε, fun s₁ hs₁ => ⟨(hball (hd s₁ hs₁)).2, fun s₂ hs₂ h12 => ?_⟩⟩
  rw [Function.comp_apply, Function.comp_apply, hval s₁ hs₁, hval s₂ hs₂]
  have hQ := abs_minkQ_le (hM s₁ hs₁.2)
  have hQ' : -1 ≤ Causal.Flat.minkQ (A.M (X s₁)) := by
    have := (abs_le.1 hQ).1; nlinarith
  exact (isKInvariant_klt (-1) (kLinGroup (-1) 2 (g : Causal.Flat.lorentz 2)) _ _
    (pushGr_mem hQ')).2 (klt_pushGr (hM s₁ hs₁.2) (hM s₂ hs₂.2) (hT s₁ hs₁.2 s₂ hs₂.2 h12))

/-- **The linear path** from `P₀` to `P₁` in the coordinates `(T, ρ, φ)`. -/
def linPath (P₀ P₁ : ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (P₀.1 + u * (P₁.1 - P₀.1), P₀.2.1 + u * (P₁.2.1 - P₀.2.1), P₀.2.2 + u * (P₁.2.2 - P₀.2.2))

@[simp] theorem linPath_zero (P₀ P₁ : ℝ × ℝ × ℝ) : linPath P₀ P₁ 0 = P₀ := by
  simp [linPath]

@[simp] theorem linPath_one (P₀ P₁ : ℝ × ℝ × ℝ) : linPath P₀ P₁ 1 = P₁ := by
  simp [linPath]

theorem continuous_linPath (P₀ P₁ : ℝ × ℝ × ℝ) : Continuous (linPath P₀ P₁) := by
  unfold linPath; fun_prop

theorem abs_convex_le {a b η u : ℝ} (ha : |a| ≤ η) (hb : |b| ≤ η) (hu : u ∈ Icc (0 : ℝ) 1) :
    |a + u * (b - a)| ≤ η := by
  have e : a + u * (b - a) = (1 - u) * a + u * b := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u),
    abs_of_nonneg hu.1]
  nlinarith [hu.1, hu.2]

/-- **A linear piece** (`κ = −1`): the path from `P₀` to `P₁` (`ρ₀, ρ₁ > 0`, all coordinates
`≤ η` in size) is a future time-like curve of regular points as soon as
`|Δρ| + max ρ · |Δφ| < ΔT`. -/
theorem isCurve_linPath {η : ℝ}
    (hη : ∀ (T : ℝ) (z : ℂ), |T| ≤ η → ‖z‖ ≤ η → ‖A.F.vecOf T z‖ ≤ 1 / 4)
    {P₀ P₁ : ℝ × ℝ × ℝ} (h₀ : 0 < P₀.2.1) (h₁ : 0 < P₁.2.1) (hT₀ : |P₀.1| ≤ η)
    (hT₁ : |P₁.1| ≤ η) (hr₀ : P₀.2.1 ≤ η) (hr₁ : P₁.2.1 ≤ η)
    (hc : |P₁.2.1 - P₀.2.1| + max P₀.2.1 P₁.2.1 * |P₁.2.2 - P₀.2.2| < P₁.1 - P₀.1) :
    Δ.IsCurve (-1) (KLt (-1)) (A.pt ∘ linPath P₀ P₁) := by
  have hρ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (linPath P₀ P₁ u).2.1 := fun u hu => by
    show 0 < P₀.2.1 + u * (P₁.2.1 - P₀.2.1)
    have e : P₀.2.1 + u * (P₁.2.1 - P₀.2.1) = (1 - u) * P₀.2.1 + u * P₁.2.1 := by ring
    rw [e]
    rcases hu.1.eq_or_lt with h | h
    · subst h; simpa using h₀
    · have : 0 ≤ (1 - u) * P₀.2.1 := mul_nonneg (by linarith [hu.2]) h₀.le
      have : 0 < u * P₁.2.1 := mul_pos h h₁
      linarith
  have hρmax : ∀ u ∈ Icc (0 : ℝ) 1, (linPath P₀ P₁ u).2.1 ≤ max P₀.2.1 P₁.2.1 := fun u hu => by
    show P₀.2.1 + u * (P₁.2.1 - P₀.2.1) ≤ _
    have := le_max_left P₀.2.1 P₁.2.1
    have := le_max_right P₀.2.1 P₁.2.1
    nlinarith [hu.1, hu.2]
  refine A.isCurve_pt (continuous_linPath P₀ P₁) hρ (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ h12 => ?_)
  · refine hη _ _ (abs_convex_le hT₀ hT₁ hu) ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hρ u hu)]
    exact (hρmax u hu).trans (max_le hr₀ hr₁)
  · simp only [M]
    rw [TFrame.vecOf_sub, A.F.isFutureTimelike_iff, TFrame.ta_vecOf, TFrame.cz_vecOf]
    refine lt_of_le_of_lt (norm_polar_sub_le (hρ u₁ hu₁).le _ _ _) ?_
    simp only [linPath]
    have hd : 0 < u₂ - u₁ := by linarith
    have e1 : P₀.2.1 + u₂ * (P₁.2.1 - P₀.2.1) - (P₀.2.1 + u₁ * (P₁.2.1 - P₀.2.1)) =
        (u₂ - u₁) * (P₁.2.1 - P₀.2.1) := by ring
    have e2 : P₀.2.2 + u₂ * (P₁.2.2 - P₀.2.2) - (P₀.2.2 + u₁ * (P₁.2.2 - P₀.2.2)) =
        (u₂ - u₁) * (P₁.2.2 - P₀.2.2) := by ring
    have e3 : P₀.1 + u₂ * (P₁.1 - P₀.1) - (P₀.1 + u₁ * (P₁.1 - P₀.1)) =
        (u₂ - u₁) * (P₁.1 - P₀.1) := by ring
    rw [e1, e2, e3, abs_mul, abs_mul, abs_of_pos hd]
    have hm := hρmax u₁ hu₁
    have hφ := abs_nonneg (P₁.2.2 - P₀.2.2)
    have k1 : (P₀.2.1 + u₁ * (P₁.2.1 - P₀.2.1)) * ((u₂ - u₁) * |P₁.2.2 - P₀.2.2|) ≤
        max P₀.2.1 P₁.2.1 * ((u₂ - u₁) * |P₁.2.2 - P₀.2.2|) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    have k2 := mul_lt_mul_of_pos_left hc hd
    nlinarith

theorem kStrM_le_one (y : ℝ) : kStrM y ≤ 1 := by
  unfold kStrM
  rw [div_le_one (four_add_max_pos y)]
  linarith [le_max_right y 0]

theorem kStrX_nonneg {y : ℝ} (hy : y ≤ 4) : 0 ≤ kStrX y := by
  rcases le_or_gt y 0 with h | h
  · rw [kStrX_of_nonpos h]; exact Real.sqrt_nonneg _
  · rw [kStrX_of_pos h]; exact div_nonneg (by linarith) (by linarith)

/-- **The covering coordinates of an endpoint**: a regular point `y` of `e(ℍ^b(𝔢(L)))` near the
vertex is the point over some `x = (T, ρ, φ)`, `ρ > 0`, with `|T|` and `ρ` controlled by the radius
of `y`, and `ρ < T` (future, `b = true`) or `ρ < −T` (past). -/
theorem exists_pt_eq {m K : ℝ}
    (hb : ∀ s : ℝ, m ≤ ‖A.F.cz (Δ.vlift s)‖ ∧ ‖A.F.cz (Δ.vlift s)‖ ≤ K ∧
      |A.F.ta (Δ.vlift s)| ≤ K) {b : Bool} {y : Susp (BiSusp L)}
    (hy : y ∈ suspCone (Δ.hypPart b)) (hreg : y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing)
    (hr : (y.r : ℝ) * (|A.F.κ| + K) ≤ 1) :
    ∃ x : ℝ × ℝ × ℝ, A.pt x = y ∧ 0 < x.2.1 ∧ |x.1| ≤ y.r * (|A.F.κ| + K) ∧
      x.2.1 ≤ y.r * K ∧ (if b then x.2.1 < x.1 else x.2.1 < -x.1) := by
  obtain ⟨⟨x₀, r⟩, ⟨hx₀, hr₀⟩, rfl⟩ := hy
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := hx₀
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr₀
  simp only [Susp.r_mk] at hr ⊢
  -- regularity: `0 < t < π`
  have hnp : BiSusp.mk (Δ.E s) t ∉ BiSusp.poles L := fun h =>
    hreg (Or.inr ⟨(BiSusp.mk (Δ.E s) t, r), ⟨h, trivial⟩, rfl⟩)
  rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk] at hnp
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi hnp.1 hnp.2
  set α₀ := (r : ℝ) * Real.cos t
  set β₀ := (r : ℝ) * Real.sin t
  have hβ₀ : 0 < β₀ := mul_pos hr0 hsin
  set V : 𝕄 := α₀ • (C.pt : 𝕄) + β₀ • Δ.vlift s with hV
  have hVarc : V = (r : ℝ) • arcComb (C.pt : 𝕄) (Δ.vlift s) t := by
    simp only [V, α₀, β₀, arcComb, smul_add, smul_smul]
  have hVb : HypCone b V := by
    rw [hVarc, hypCone_smul hr0]; exact (Δ.mem_hypLift_iff b (s, t)).1 hst
  have hy : pagePt (Δ.E s) α₀ β₀ = Susp.mk (BiSusp.mk (Δ.E s) t, r) := pagePt_mk _ _ _
  obtain ⟨-, hK2, hK3⟩ := hb s
  have hκ0 := abs_nonneg A.F.κ
  -- frame coordinates of `V`
  have htaV : A.F.ta V = α₀ * A.F.κ + β₀ * A.F.ta (Δ.vlift s) := by
    rw [hV, A.F.ta_add, A.F.ta_smul, A.F.ta_smul, A.F.ta_p]
  have hczV : A.F.cz V = β₀ * A.F.cz (Δ.vlift s) := by
    rw [hV, A.F.cz_add, A.F.cz_smul, A.F.cz_smul, A.F.cz_p, mul_zero, zero_add]
  have hα₀ : |α₀| ≤ r := by
    simp only [α₀, abs_mul, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one t)
  have hβ₀r : β₀ ≤ r := by
    simp only [β₀]; exact mul_le_of_le_one_right hr0.le (Real.sin_le_one t)
  have htaVb : |A.F.ta V| ≤ r * (|A.F.κ| + K) := by
    rw [htaV]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul α₀, abs_mul β₀, abs_of_pos hβ₀]
    have h1 : |α₀| * |A.F.κ| ≤ r * |A.F.κ| := mul_le_mul_of_nonneg_right hα₀ hκ0
    have h2 : β₀ * |A.F.ta (Δ.vlift s)| ≤ r * K := mul_le_mul hβ₀r hK3 (abs_nonneg _) hr0.le
    linarith
  -- the AdS point and its graph coordinate
  set q := kStraight (-1) V with hq
  set k := kStrM ((-1) * Causal.Flat.minkQ V) with hk
  have hk0 : 0 < k := kStrM_pos _
  have hk1 : k ≤ 1 := kStrM_le_one _
  have hM₀ : q.2 = k • V := rfl
  have hyQ : (-1) * Causal.Flat.minkQ V ≤ 4 := by
    rw [A.F.minkQ_eq]
    have := sq_abs (A.F.ta V)
    have h1 : |A.F.ta V| ≤ 1 := htaVb.trans hr
    nlinarith [abs_nonneg (A.F.ta V), sq_nonneg ‖A.F.cz V‖]
  have hq1 : 0 ≤ q.1 := kStrX_nonneg hyQ
  have hqM : q ∈ kModel (-1) 2 := kE_subset _ (kStraight_mem_kE (-1) V)
  have hgr : pushGr q.2 = q := by
    have hF : q.1 ^ 2 + (-1) * Causal.Flat.minkQ q.2 = 1 := hqM
    refine Prod.ext ?_ rfl
    show √(1 + Causal.Flat.minkQ q.2) = q.1
    rw [show 1 + Causal.Flat.minkQ q.2 = q.1 ^ 2 by linarith, Real.sqrt_sq hq1]
  -- the angle
  obtain ⟨φ₀, hφ₀⟩ := A.surj s
  have hczw := A.cz_vlift φ₀
  rw [hφ₀] at hczw
  set N := ‖A.F.cz (Δ.vlift s)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.2 (Δ.cz_vlift_ne A.F s)
  have hczM : A.F.cz q.2 = ((k * β₀ * N : ℝ) : ℂ) * (Circle.exp φ₀ : ℂ) := by
    rw [hM₀, A.F.cz_smul, hczV, hczw]; push_cast; ring
  have hnM : ‖A.F.cz q.2‖ = k * β₀ * N := by
    rw [hczM, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  refine ⟨(A.F.ta q.2, ‖A.F.cz q.2‖, φ₀), ?_, ?_, ?_, ?_, ?_⟩
  · -- the point is `y`
    set x : ℝ × ℝ × ℝ := (A.F.ta q.2, ‖A.F.cz q.2‖, φ₀)
    have hMx : A.M x = q.2 := by
      refine A.F.eq_of_ta_cz (by simp [M, x]) ?_
      simp only [M, x, TFrame.cz_vecOf]
      rw [hnM, hczM]
    have hsx : A.s x = s := hφ₀
    have hlam : lam (A.M x) • A.M x = V := by
      rw [hMx, ← kStraightInv_pushGr, hgr, hq, kStraightInv_kStraight]
    have hβx : A.β x = β₀ := by
      have h1 := congrArg (fun v => ‖A.F.cz v‖) hlam
      simp only [A.F.cz_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lam_pos _)] at h1
      rw [hczV, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ₀, hMx] at h1
      simp only [β, hsx, hMx]
      show lam q.2 * ‖A.F.cz q.2‖ / N = β₀
      rw [h1, mul_div_assoc, div_self hNpos.ne', mul_one]
    have hαx : A.α x = α₀ := by
      have h2 := A.lam_smul_M x
      rw [hlam, hβx, hsx, hV] at h2
      have h3 := congrArg A.F.ta h2
      simp only [A.F.ta_add, A.F.ta_smul] at h3
      have hX : A.F.ta ((C.pt : HS 2) : 𝕄) ≠ 0 := by
        have := A.F.ta_p; rw [this]; exact A.F.hκ
      have : α₀ * A.F.ta ((C.pt : HS 2) : 𝕄) = A.α x * A.F.ta ((C.pt : HS 2) : 𝕄) := by
        linarith
      exact (mul_right_cancel₀ hX this).symm
    show pagePt (Δ.E (A.s x)) (A.α x) (A.β x) = _
    rw [hsx, hαx, hβx, hy]
    rfl
  · show 0 < ‖A.F.cz q.2‖
    rw [hnM]; positivity
  · show |A.F.ta q.2| ≤ _
    rw [hM₀, A.F.ta_smul, abs_mul, abs_of_pos hk0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans htaVb
  · show ‖A.F.cz q.2‖ ≤ _
    rw [hnM]
    have h1 : k * β₀ ≤ r := by nlinarith
    calc k * β₀ * N ≤ r * K := mul_le_mul h1 hK2 hNpos.le hr0.le
      _ = _ := rfl
  · have hMb : HypCone b q.2 := by rw [hM₀, hypCone_smul hk0]; exact hVb
    cases b
    · show ‖A.F.cz q.2‖ < -A.F.ta q.2
      have h := (A.F.isFutureTimelike_iff (-q.2)).1 hMb
      rwa [← neg_one_smul ℝ q.2, A.F.cz_smul, A.F.ta_smul, norm_mul, Complex.norm_real,
        norm_neg, norm_one, one_mul, neg_one_mul] at h
    · exact (A.F.isFutureTimelike_iff q.2).1 hMb

theorem linPath_ρ_pos {P₀ P₁ : ℝ × ℝ × ℝ} (h₀ : 0 < P₀.2.1) (h₁ : 0 < P₁.2.1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (linPath P₀ P₁ u).2.1 := by
  show 0 < P₀.2.1 + u * (P₁.2.1 - P₀.2.1)
  have e : P₀.2.1 + u * (P₁.2.1 - P₀.2.1) = (1 - u) * P₀.2.1 + u * P₁.2.1 := by ring
  rw [e]
  rcases hu.1.eq_or_lt with h | h
  · subst h; simpa using h₀
  · have : 0 ≤ (1 - u) * P₀.2.1 := mul_nonneg (by linarith [hu.2]) h₀.le
    have : 0 < u * P₁.2.1 := mul_pos h h₁
    linarith

theorem linPath_ρ_le {P₀ P₁ : ℝ × ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (linPath P₀ P₁ u).2.1 ≤ max P₀.2.1 P₁.2.1 := by
  show P₀.2.1 + u * (P₁.2.1 - P₀.2.1) ≤ _
  have := le_max_left P₀.2.1 P₁.2.1
  have := le_max_right P₀.2.1 P₁.2.1
  nlinarith [hu.1, hu.2]

end PushAngle

/-! ## 5. The push-off at the vertex -/

/-- A curve of the model all of whose points are regular is a curve of `e(𝔢(L))` as a singular
κ-spacetime. -/
theorem isCurve_structure_of_reg {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → Susp (BiSusp L)}
    (h : Δ.IsCurve κ R γ) (hreg : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure κ).sing) :
    (Δ.liftedSusp.kSuspStructure κ).IsCurve R γ :=
  ⟨h.1, h.2.1, fun u hu hl => absurd hl.1 (hreg u hu)⟩

theorem isCurve_of_structure_of_reg {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop}
    {γ : ℝ → Susp (BiSusp L)} (h : (Δ.liftedSusp.kSuspStructure κ).IsCurve R γ)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure κ).sing) :
    Δ.IsCurve κ R γ :=
  ⟨h.1, h.2.1, fun u hu hs => absurd hs (hreg u hu)⟩

theorem _root_.GX.concatPath_forall {M : Type*} {P : M → Prop} {γ₁ γ₂ : ℝ → M}
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, P (γ₁ u)) (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, P (γ₂ u)) :
    ∀ u ∈ Icc (0 : ℝ) 1, P (concatPath γ₁ γ₂ u) := by
  intro u hu
  unfold concatPath
  split_ifs with h
  · exact h₁ _ ⟨by linarith [hu.1], by linarith⟩
  · push Not at h
    exact h₂ _ ⟨by linarith, by linarith [hu.2]⟩

/-- The admissibility of a linear piece from `P` to `Q`. -/
def PieceOK (P Q : ℝ × ℝ × ℝ) : Prop :=
  |Q.2.1 - P.2.1| + max P.2.1 Q.2.1 * |Q.2.2 - P.2.2| < Q.1 - P.1

/-- **The three pieces** (real arithmetic): from a past point `xa` (`ρ_a < −T_a`) to a future
point `xb` (`ρ_b < T_b`), shrink `ρ` at the angle of `xa`, turn at a small `ρ_ε` to the angle of
`xb`, then expand; each piece admissible, every coordinate bounded by `η`. No bound on the angle
`|φ_b − φ_a|` is needed: the turn costs `ρ_ε |φ_b − φ_a|`, small with `ρ_ε`. -/
theorem exists_three_pieces {η : ℝ} {xa xb : ℝ × ℝ × ℝ} (hρa : 0 < xa.2.1) (hρb : 0 < xb.2.1)
    (hTa : |xa.1| ≤ η) (hTb : |xb.1| ≤ η) (hρa' : xa.2.1 ≤ η) (hsa : xa.2.1 < -xa.1)
    (hsb : xb.2.1 < xb.1) :
    ∃ P₁ P₂ : ℝ × ℝ × ℝ, 0 < P₁.2.1 ∧ 0 < P₂.2.1 ∧ |P₁.1| ≤ η ∧ |P₂.1| ≤ η ∧ P₁.2.1 ≤ η ∧
      P₂.2.1 ≤ η ∧ PieceOK xa P₁ ∧ PieceOK P₁ P₂ ∧ PieceOK P₂ xb := by
  obtain ⟨g, hg, hg0⟩ : ∃ g, g = xb.1 - xa.1 - xa.2.1 - xb.2.1 ∧ 0 < g := ⟨_, rfl, by linarith⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D, D = |xb.2.2 - xa.2.2| ∧ 0 ≤ D := ⟨_, rfl, abs_nonneg _⟩
  obtain ⟨ρ, hρ0, hρa, hρb, hρD⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ xa.2.1 ∧ ρ ≤ xb.2.1 ∧ ρ * D ≤ g / 4 := by
    refine ⟨min (min xa.2.1 xb.2.1) (g / (4 * (D + 1))), lt_min (lt_min hρa hρb) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (D + 1))).1
      (min_le_right (min xa.2.1 xb.2.1) (g / (4 * (D + 1))))
    have h2 : 0 ≤ min (min xa.2.1 xb.2.1) (g / (4 * (D + 1))) :=
      le_of_lt (lt_min (lt_min hρa hρb) (by positivity))
    nlinarith
  obtain ⟨hTa1, hTa2⟩ := abs_le.1 hTa
  obtain ⟨hTb1, hTb2⟩ := abs_le.1 hTb
  refine ⟨(xa.1 + (xa.2.1 - ρ) + g / 4, ρ, xa.2.2),
    (xa.1 + (xa.2.1 - ρ) + g / 4 + ρ * D + g / 4, ρ, xb.2.2), hρ0, hρ0, ?_, ?_,
    hρa.trans hρa', hρa.trans hρa', ?_, ?_, ?_⟩
  · dsimp only
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · dsimp only
    have := mul_nonneg hρ0.le hD0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · show |ρ - xa.2.1| + max xa.2.1 ρ * |xa.2.2 - xa.2.2| < _ - xa.1
    rw [sub_self, abs_zero, mul_zero, add_zero, abs_of_nonpos (by linarith)]
    linarith
  · show |ρ - ρ| + max ρ ρ * |xb.2.2 - xa.2.2| < _ - _
    rw [sub_self, abs_zero, max_self, zero_add, ← hD]
    linarith
  · show |xb.2.1 - ρ| + max ρ xb.2.1 * |xb.2.2 - xb.2.2| < xb.1 - _
    rw [sub_self, abs_zero, mul_zero, add_zero, abs_of_nonneg (by linarith)]
    linarith

/-- **The curve of three linear pieces** between the points over `xa` and `xb`. -/
theorem PushAngle.exists_curve_of_endpoints (A : Δ.PushAngle) {η : ℝ} {ε : ℝ≥0}
    (hη : ∀ (T : ℝ) (z : ℂ), |T| ≤ η → ‖z‖ ≤ η → ‖A.F.vecOf T z‖ ≤ 1 / 4)
    (hball : ∀ x : ℝ × ℝ × ℝ, 0 ≤ x.2.1 → |x.1| ≤ η → x.2.1 ≤ η → A.pt x ∈ Susp.ball ε)
    {xa xb : ℝ × ℝ × ℝ} (hρa : 0 < xa.2.1) (hρb : 0 < xb.2.1)
    (hTa : |xa.1| ≤ η) (hTb : |xb.1| ≤ η) (hρa' : xa.2.1 ≤ η) (hρb' : xb.2.1 ≤ η)
    (hsa : xa.2.1 < -xa.1) (hsb : xb.2.1 < xb.1) :
    ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = A.pt xa ∧ γ 1 = A.pt xb ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        γ u ∈ Susp.ball ε := by
  obtain ⟨P₁, P₂, h1, h2, hT₁, hT₂, hr₁, hr₂, k1, k2, k3⟩ :=
    exists_three_pieces hρa hρb hTa hTb hρa' hsa hsb
  have c1 := A.isCurve_linPath hη hρa h1 hTa hT₁ hρa' hr₁ k1
  have c2 := A.isCurve_linPath hη h1 h2 hT₁ hT₂ hr₁ hr₂ k2
  have c3 := A.isCurve_linPath hη h2 hρb hT₂ hTb hr₂ hρb' k3
  have props : ∀ {P Q : ℝ × ℝ × ℝ}, 0 < P.2.1 → 0 < Q.2.1 → |P.1| ≤ η → |Q.1| ≤ η →
      P.2.1 ≤ η → Q.2.1 ≤ η → ∀ u ∈ Icc (0 : ℝ) 1,
        (A.pt ∘ PushAngle.linPath P Q) u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
          (A.pt ∘ PushAngle.linPath P Q) u ∈ Susp.ball ε := by
    intro P Q hP hQ hP1 hQ1 hP2 hQ2 u hu
    have hpos := PushAngle.linPath_ρ_pos hP hQ hu
    refine ⟨A.pt_notMem_sing hpos, hball _ hpos.le (PushAngle.abs_convex_le hP1 hQ1 hu) ?_⟩
    exact (PushAngle.linPath_ρ_le hu).trans (max_le hP2 hQ2)
  have p1 := props hρa h1 hTa hT₁ hρa' hr₁
  have p2 := props h1 h2 hT₁ hT₂ hr₁ hr₂
  have p3 := props h2 hρb hT₂ hTb hr₂ hρb'
  have hj12 : (A.pt ∘ PushAngle.linPath xa P₁) 1 = (A.pt ∘ PushAngle.linPath P₁ P₂) 0 := by
    simp only [Function.comp_apply, PushAngle.linPath_one, PushAngle.linPath_zero]
  have hj23 : concatPath (A.pt ∘ PushAngle.linPath xa P₁) (A.pt ∘ PushAngle.linPath P₁ P₂) 1 =
      (A.pt ∘ PushAngle.linPath P₂ xb) 0 := by
    rw [concatPath_one]
    simp only [Function.comp_apply, PushAngle.linPath_one, PushAngle.linPath_zero]
  have i01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have s12 := SingularChartStructure.IsCurve.concat_klt_of_neg (by norm_num : (-1 : ℝ) < 0)
    (isCurve_structure_of_reg Δ c1 fun u hu => (p1 u hu).1)
    (isCurve_structure_of_reg Δ c2 fun u hu => (p2 u hu).1) hj12
    (fun h => (p1 1 i01).1 h.1)
  have p12 := concatPath_forall (P := fun y => y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
    y ∈ Susp.ball ε) p1 p2
  have s123 := SingularChartStructure.IsCurve.concat_klt_of_neg (by norm_num : (-1 : ℝ) < 0)
    s12 (isCurve_structure_of_reg Δ c3 fun u hu => (p3 u hu).1) hj23
    (fun h => (p12 1 i01).1 h.1)
  have p123 := concatPath_forall (P := fun y => y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
    y ∈ Susp.ball ε) p12 p3
  refine ⟨_, isCurve_of_structure_of_reg Δ s123 fun u hu => (p123 u hu).1, ?_, ?_, p123⟩
  · rw [concatPath_zero, concatPath_zero]
    simp only [Function.comp_apply, PushAngle.linPath_zero]
  · rw [concatPath_one]
    simp only [Function.comp_apply, PushAngle.linPath_one]

/-- **The push-off at the vertex** (`κ = −1`, `Q(p) < 0`, every cone angle): for every `ε > 0`
there is `δ > 0` such that every regular point `a` of `e(ℍ⁻(𝔢(L)))` and every regular point `b` of
`e(ℍ⁺(𝔢(L)))`, both of radius `< δ`, are joined by a future time-like curve of the model all of
whose points are regular and of radius `< ε`. -/
theorem exists_pushOff_vertex (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ a ∈ suspCone (Δ.hypPart false) ∩ Susp.ball δ,
      ∀ b ∈ suspCone (Δ.hypPart true) ∩ Susp.ball δ,
        a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
          ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
            γ u ∈ Susp.ball ε := by
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨m, K, hm, hK, hb⟩ := Δ.exists_bounds_vlift A.F
  obtain ⟨Kv, hKv, hvec⟩ := A.F.exists_norm_vecOf_le
  have hκ : 0 < |A.F.κ| := abs_pos.2 A.F.hκ
  set Cr := (2 + 2 * K / m) / |A.F.κ| + 2 / m with hCr
  have hCr0 : 0 < Cr := by positivity
  have hε' : (0 : ℝ) < ε := hε
  set η : ℝ := min (1 / (8 * Kv)) (ε / (4 * Cr)) with hη_def
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η * (8 * Kv) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hη2 : η * (4 * Cr) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hη : ∀ (T : ℝ) (z : ℂ), |T| ≤ η → ‖z‖ ≤ η → ‖A.F.vecOf T z‖ ≤ 1 / 4 :=
    fun T z hT hz => by
      refine (hvec T z).trans ?_
      have : Kv * (|T| + ‖z‖) ≤ Kv * (2 * η) :=
        mul_le_mul_of_nonneg_left (by linarith) hKv.le
      nlinarith
  have hball : ∀ x : ℝ × ℝ × ℝ, 0 ≤ x.2.1 → |x.1| ≤ η → x.2.1 ≤ η →
      A.pt x ∈ Susp.ball ε := fun x hx0 hx1 hx2 => by
    have h1 := A.pt_r_le hm hK hb hx0
    have h2 : Cr * (|x.1| + x.2.1) ≤ Cr * (2 * η) :=
      mul_le_mul_of_nonneg_left (by linarith) hCr0.le
    show (A.pt x).r < ε
    rw [← NNReal.coe_lt_coe]
    nlinarith
  -- the radius `δ`
  set δr : ℝ := min (η / (|A.F.κ| + K)) (min (1 / (|A.F.κ| + K)) (η / K)) with hδr
  have hδr0 : 0 < δr := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δr.toNNReal, Real.toNNReal_pos.2 hδr0, ?_⟩
  have hsmall : ∀ y : Susp (BiSusp L), y ∈ Susp.ball δr.toNNReal →
      (y.r : ℝ) * (|A.F.κ| + K) ≤ η ∧ (y.r : ℝ) * (|A.F.κ| + K) ≤ 1 ∧ (y.r : ℝ) * K ≤ η := by
    intro y hy
    have hy' : (y.r : ℝ) < δr := (Real.lt_toNNReal_iff_coe_lt).1 hy
    have hy0 := y.r.2
    have hpos : 0 < |A.F.κ| + K := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have := (le_div_iff₀ hpos).1 ((hy'.le).trans (min_le_left _ _)); linarith
    · have := (le_div_iff₀ hpos).1 ((hy'.le).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    · have := (le_div_iff₀ hK).1 ((hy'.le).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
  rintro a ⟨ha, har⟩ b ⟨hb', hbr⟩ hareg hbreg
  obtain ⟨ka1, ka2, ka3⟩ := hsmall a har
  obtain ⟨kb1, kb2, kb3⟩ := hsmall b hbr
  obtain ⟨xa, hxa, hρa, hTa, hρa', hsa⟩ := A.exists_pt_eq hb ha hareg ka2
  obtain ⟨xb, hxb, hρb, hTb, hρb', hsb⟩ := A.exists_pt_eq hb hb' hbreg kb2
  simp only [Bool.false_eq_true, if_false, if_true] at hsa hsb
  obtain ⟨γ, hγ, h0, h1, hγp⟩ := PushAngle.exists_curve_of_endpoints Δ A hη hball hρa hρb (hTa.trans ka1)
    (hTb.trans kb1) (hρa'.trans ka3) (hρb'.trans kb3) hsa hsb
  exact ⟨γ, hγ, h0.trans hxa, h1.trans hxb, hγp⟩

/-! ## 6. The push-off at every point of a time-like line -/

/-- **The push-off near a time-like line, local form** (`κ = −1`, `Q(p) < 0`, every cone angle;
the germ form at `z = singLine L c`): there is `ε₀ > 0` such that for every `ε ∈ ]0, ε₀]` there is
`δ ∈ ]0, ε]` with the following property. Every regular `a` of the local past of `z` in
`U_δ = lineNbhd (−1) c δ` and every regular `b` of its local future in `U_δ` are joined by a
future time-like curve of `e(𝔢(L))` which meets no singular point and stays in `U_ε`. -/
theorem pushOff_local (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (c : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ → ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ ε ∧
      ∀ a b : Susp (BiSusp L), a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) →
        b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) →
        ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
          ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
            γ u ∈ Δ.lineNbhd (-1) c ε := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, hball, hF⟩ := Δ.futIn_lineNbhd c
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨δ', hδ', hV⟩ := Δ.exists_pushOff_vertex hp hε
  have hδ0 : 0 < min δ' ε := lt_min hδ' hε
  refine ⟨min δ' ε, hδ0, min_le_right _ _, fun a b ha hb haP hbF => ?_⟩
  have hδε₀ : min δ' ε ≤ ε₀ := (min_le_right _ _).trans hεε₀
  obtain ⟨-, -, eF, eP⟩ := hF (min δ' ε) hδ0 hδε₀
  rw [eP] at haP
  rw [eF] at hbF
  obtain ⟨a', ⟨ha'c, ha'b⟩, rfl⟩ := haP
  obtain ⟨b', ⟨hb'c, hb'b⟩, rfl⟩ := hbF
  set φ := Δ.centrePH (-1) c with hφ
  obtain ⟨-, -, hiso⟩ := Δ.centrePH_spec (-1) c
  have hreg' : ∀ y ∈ φ.target, φ.symm y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
      y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun y hy h hs => by
    have := (hiso.1 (φ.symm y) (φ.map_target hy)).1
    rw [φ.right_inv hy] at this
    exact h (this hs)
  have ha't : a' ∈ φ.target := hball (Susp.ball_mono hδε₀ ha'b)
  have hb't : b' ∈ φ.target := hball (Susp.ball_mono hδε₀ hb'b)
  obtain ⟨γ', hγ', h0, h1, hγp⟩ := hV a' ⟨ha'c, Susp.ball_mono (min_le_left _ _) ha'b⟩
    b' ⟨hb'c, Susp.ball_mono (min_le_left _ _) hb'b⟩ (hreg' a' ha't ha) (hreg' b' hb't hb)
  have ht : ∀ u ∈ Icc (0 : ℝ) 1, γ' u ∈ φ.target := fun u hu =>
    hball (Susp.ball_mono hεε₀ (hγp u hu).2)
  obtain ⟨γ, hγ, hγU⟩ := Δ.isCurve_trMap_iff (κ := -1) (neg_one_lt_trTau (-1) _ c)
    (trTau_lt_one (-1) _ c) (kTrD_kTrMu_pos (-1) _ c) (isKInvariant_klt (-1))
    (U := Δ.lineNbhd (-1) c ε) (Δ.lineNbhd_subset_source (-1) c ε) hγ' (fun u hu =>
      ⟨φ.symm (γ' u), ⟨φ.map_target (ht u hu), by
        rw [mem_preimage, φ.right_inv (ht u hu)]; exact (hγp u hu).2⟩, φ.right_inv (ht u hu)⟩)
  have hγφ : ∀ u ∈ Icc (0 : ℝ) 1, γ u = φ.symm (γ' u) := fun u hu => by
    have h := (hγU u hu).2
    change φ (γ u) = γ' u at h
    rw [← h, φ.left_inv (Δ.lineNbhd_subset_source (-1) c ε (hγU u hu).1)]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨γ, hγ, by rw [hγφ 0 i0, h0], by rw [hγφ 1 i1, h1], fun u hu => ⟨?_, (hγU u hu).1⟩⟩
  intro hs
  have hsrc := Δ.lineNbhd_subset_source (-1) c ε (hγU u hu).1
  have := (hiso.1 (γ u) hsrc).2 hs
  have h := (hγU u hu).2
  change φ (γ u) = γ' u at h
  rw [h] at this
  exact (hγp u hu).1 this

/-- **The roadmap form** of the local push-off: some `ε > 0` works for the points of the local
past and future of `z = singLine L c` in `U_ε` themselves. -/
theorem pushOff_local_nbhd (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (c : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a b : Susp (BiSusp L), a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c ε) (singLine L c) →
        b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c ε) (singLine L c) →
        ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
          ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, h⟩ := Δ.pushOff_local hp c
  obtain ⟨δ, hδ, -, hδ'⟩ := h ε₀ hε₀ le_rfl
  refine ⟨δ, hδ, fun a b ha hb haP hbF => ?_⟩
  obtain ⟨γ, hγ, h0, h1, hγp⟩ := hδ' a b ha hb haP hbF
  exact ⟨γ, hγ, h0, h1, fun u hu => (hγp u hu).1⟩

/-! ## 7. Instances: regular endpoints on any two pages -/

/-- **Regular points of `e(ℍ^b(𝔢(L)))` on every page, at every radius** (`Q(p) < 0`): for every
`σ ∈ L` and `δ > 0` there is a regular point `[[σ, t], r]` of `e(ℍ^b)`, `0 < t < π`, `0 < r < δ`. -/
theorem exists_reg_page (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (b : Bool) (σ : L)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
      Susp.mk (BiSusp.mk σ t, r) ∈ suspCone (Δ.hypPart b) ∩ Susp.ball δ ∧
      Susp.mk (BiSusp.mk σ t, r) ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨K, hK⟩ := Δ.exists_bound_vlift
  have hpi := Real.pi_pos
  -- a time `t ∈ ]0, π[` with `(s, t)` in the lift of `ℍ^b`
  obtain ⟨t, ht0, htπ, htb⟩ : ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧
      HypCone b (arcComb (C.pt : 𝕄) (Δ.vlift s) t) := by
    have hor : HypCone b (C.pt : 𝕄) ∨ HypCone b (-(C.pt : 𝕄)) := by
      rcases Causal.Flat.isFutureTimelike_or_neg hp with h | h <;> cases b
      · right; show Causal.Flat.IsFutureTimelike (-(-(C.pt : 𝕄))); rwa [neg_neg]
      · left; exact h
      · left; exact h
      · right; exact h
    rcases hor with h | h
    · obtain ⟨η, hη, hη'⟩ := hypCone_arcComb_of_bound h K
      refine ⟨min η (Real.pi / 2), lt_min hη (by linarith), by
        linarith [min_le_right η (Real.pi / 2)], hη' _ (hK s).1 (hK s).2 _
          ⟨(lt_min hη (by linarith)).le, min_le_left _ _⟩⟩
    · obtain ⟨η, hη, hη'⟩ := hypCone_arcComb_of_bound h K
      set t' := min η (Real.pi / 2)
      have ht'0 : 0 < t' := lt_min hη (by linarith)
      have ht'π : t' ≤ Real.pi / 2 := min_le_right _ _
      refine ⟨Real.pi - t', by linarith, by linarith, ?_⟩
      have key := hη' (Δ.vlift s) (by rw [Causal.Flat.minkB_neg_left, abs_neg]; exact (hK s).1)
        (hK s).2 t' ⟨ht'0.le, min_le_left _ _⟩
      convert key using 1
      simp only [arcComb, Real.cos_pi_sub, Real.sin_pi_sub, smul_neg, neg_smul]
  set tI : Icc (0 : ℝ) Real.pi := ⟨t, ht0.le, htπ.le⟩
  set r : ℝ≥0 := δ / 2
  have hr : 0 < r := half_pos hδ
  refine ⟨tI, r, ht0, htπ, hr, ⟨⟨(BiSusp.mk (Δ.E s) tI, r), ⟨⟨(s, tI), ?_, rfl⟩, hr⟩, rfl⟩,
    show r < δ from half_lt_self hδ⟩, ?_⟩
  · exact (Δ.mem_hypLift_iff b (s, tI)).2 htb
  · rintro (h | ⟨q, ⟨hq, -⟩, hqe⟩)
    · exact hr.ne' h
    · have := Susp.eq_of_mk_eq_of_pos hqe.symm hr
      rw [← this] at hq
      exact (BiSusp.notMem_poles_iff.2 (by rw [BiSusp.ht_mk]; exact ⟨ht0, htπ⟩)) hq

/-- **The hypotheses of the local push-off are met on two different pages** (`Q(p) < 0`): at every
point `z = singLine L c` of the line, for every small `δ`, and for any two pages `σ_a ≠ σ_b`
centred at `z`, there are regular points of the local past and the local future of `z` in `U_δ`
whose centred images lie on the pages `σ_a` and `σ_b`. -/
theorem exists_pushOff_endpoints (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (c : ℝ) :
    haveI : Nonempty L := C.nonempty
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ ε₀ → ∀ σa σb : L,
      ∃ a b : Susp (BiSusp L), a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) ∧
        b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) ∧
        (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
          Δ.centrePH (-1) c a = Susp.mk (BiSusp.mk σa t, r)) ∧
        (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
          Δ.centrePH (-1) c b = Susp.mk (BiSusp.mk σb t, r)) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, hball, hF⟩ := Δ.futIn_lineNbhd c
  refine ⟨ε₀, hε₀, fun δ hδ hδε₀ σa σb => ?_⟩
  obtain ⟨-, -, eF, eP⟩ := hF δ hδ hδε₀
  set φ := Δ.centrePH (-1) c
  obtain ⟨-, -, hiso⟩ := Δ.centrePH_spec (-1) c
  obtain ⟨ta, ra, hta0, htaπ, hra, hamem, hareg⟩ := Δ.exists_reg_page hp false σa hδ
  obtain ⟨tb, rb, htb0, htbπ, hrb, hbmem, hbreg⟩ := Δ.exists_reg_page hp true σb hδ
  have hreg : ∀ y ∈ φ.target, y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
      φ.symm y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun y hy h hs => by
    have := (hiso.1 (φ.symm y) (φ.map_target hy)).2 hs
    rw [φ.right_inv hy] at this
    exact h this
  have hat := hball (Susp.ball_mono hδε₀ hamem.2)
  have hbt := hball (Susp.ball_mono hδε₀ hbmem.2)
  refine ⟨φ.symm _, φ.symm _, hreg _ hat hareg, hreg _ hbt hbreg, by rw [eP]; exact ⟨_, hamem, rfl⟩,
    by rw [eF]; exact ⟨_, hbmem, rfl⟩, ⟨ta, ra, hta0, htaπ, hra, φ.right_inv hat⟩, ⟨tb, rb, htb0, htbπ, hrb, φ.right_inv hbt⟩⟩

/-- **The local push-off applied on two pages**: at every point `z = singLine L c` of a time-like
line and for any two pages `σ_a, σ_b`, there are regular points `a` of the local past and `b` of
the local future of `z` (in the `U_δ` of `pushOff_local`), centred on the pages `σ_a` and `σ_b`,
joined by a future time-like curve of the model meeting no singular point. -/
theorem pushOff_on_pages (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (c : ℝ) (σa σb : L) :
    haveI : Nonempty L := C.nonempty
    ∃ a b : Susp (BiSusp L), ∃ δ : ℝ≥0, 0 < δ ∧
      a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) ∧
      b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) ∧
      (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
          Δ.centrePH (-1) c a = Susp.mk (BiSusp.mk σa t, r)) ∧
      (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
          Δ.centrePH (-1) c b = Susp.mk (BiSusp.mk σb t, r)) ∧
      ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
        ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, h⟩ := Δ.pushOff_local hp c
  obtain ⟨δ, hδ, -, hδ'⟩ := h ε₀ hε₀ le_rfl
  obtain ⟨ε₁, hε₁, hE⟩ := Δ.exists_pushOff_endpoints hp c
  obtain ⟨a, b, ha, hb, haP, hbF, hσa, hσb⟩ :=
    hE (min δ ε₁) (lt_min hδ hε₁) (min_le_right _ _) σa σb
  have hsub := Δ.lineNbhd_mono (-1) c (min_le_left δ ε₁)
  have haP' : a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) := by
    obtain ⟨γ, hγ, hU, h0, h1⟩ := haP
    exact ⟨γ, hγ, fun u hu => hsub (hU u hu), h0, h1⟩
  have hbF' : b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) c δ) (singLine L c) := by
    obtain ⟨γ, hγ, hU, h0, h1⟩ := hbF
    exact ⟨γ, hγ, fun u hu => hsub (hU u hu), h0, h1⟩
  obtain ⟨γ, hγ, h0, h1, hγp⟩ := hδ' a b ha hb haP' hbF'
  exact ⟨a, b, δ, hδ, ha, hb, haP', hbF', hσa, hσb, γ, hγ, h0, h1, fun u hu => (hγp u hu).1⟩

theorem exists_two_pages {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) :
    ∃ σa σb : L, σa ≠ σb := by
  refine ⟨Δ.E 0, Δ.E (1 / 2), fun h => ?_⟩
  obtain ⟨n, hn⟩ := Δ.periodic.fiber 0 (1 / 2) h
  rw [zero_add] at hn
  have h1 : (0 : ℝ) < n := by linarith
  have h2 : (n : ℝ) < 1 := by linarith
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- **Instances** (the dispatch's: `a ∈ e(ℍ⁻)`, `b ∈ e(ℍ⁺)` on different pages of the model of a
massive line): the elliptic circle of cone angle `π` (a massive particle, `θ < 2π`), and, beyond
the massive class, the elliptic circle of cone angle `3π`; both time-like. For each, at the
vertex `z = singLine L 0`, two distinct pages carry a regular point of the local past and one of
the local future, joined by a future time-like curve meeting no singular point. -/
theorem exists_pushOff_instances :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI : Nonempty L := C.nonempty
      C.coneAngle = Real.pi ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ∃ σa σb : L, σa ≠ σb ∧
        ∃ a b : Susp (BiSusp L), ∃ δ : ℝ≥0, 0 < δ ∧
          a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
          b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
          a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) 0 δ) (singLine L 0) ∧
          b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) 0 δ) (singLine L 0) ∧
          (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
            Δ.centrePH (-1) 0 a = Susp.mk (BiSusp.mk σa t, r)) ∧
          (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
            Δ.centrePH (-1) 0 b = Susp.mk (BiSusp.mk σb t, r)) ∧
          ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
            ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI : Nonempty L := C.nonempty
      C.coneAngle = 3 * Real.pi ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ∃ σa σb : L, σa ≠ σb ∧
        ∃ a b : Susp (BiSusp L), ∃ δ : ℝ≥0, 0 < δ ∧
          a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
          b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
          a ∈ Δ.PastIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) 0 δ) (singLine L 0) ∧
          b ∈ Δ.FutIn (-1) (KLt (-1)) (Δ.lineNbhd (-1) 0 δ) (singLine L 0) ∧
          (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
            Δ.centrePH (-1) 0 a = Susp.mk (BiSusp.mk σa t, r)) ∧
          (∃ (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧ 0 < r ∧
            Δ.centrePH (-1) 0 b = Susp.mk (BiSusp.mk σb t, r)) ∧
          ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
            ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
    obtain ⟨Δ⟩ := C.nonempty_devData
    have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
    obtain ⟨σa, σb, hne⟩ := exists_two_pages Δ
    exact ⟨L, inferInstance, C, Δ, hθ, hp, σa, σb, hne, Δ.pushOff_on_pages hp 0 σa σb⟩
  · obtain ⟨L, _, C, hpC, hθ, -⟩ := HSCheminsing.exists_mass_neg minkQ_pole_neg
    obtain ⟨Δ⟩ := C.nonempty_devData
    have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
    obtain ⟨σa, σb, hne⟩ := exists_two_pages Δ
    exact ⟨L, inferInstance, C, Δ, hθ, hp, σa, σb, hne, Δ.pushOff_on_pages hp 0 σa σb⟩

end GammaLinkCircle.DevData

end GX
