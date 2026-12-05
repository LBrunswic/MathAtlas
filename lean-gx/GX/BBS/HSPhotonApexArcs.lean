import GX.BBS.HSPhotonApexZero
import GX.BBS.HSDegree
import GX.BBS.HSApexDegree
import GX.BBS.HSRemarkReadings
import GX.BBS.HSIsotropicApex

/-!
# BBS § 5 opening, research: near a light-like apex of degree `k ≥ 1` the photons are `p̄` and `k` arcs

Target `T-bbs-photon-apex-arcs` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N53 § 1 and N55 § 1, the degree-`≥ 1` half of T-bbs-photon-apex).
`papers/bbs/legacy/labeled/colI_v1.tex` l.1866–1868 and `bbsrem:photon` (l.1457–1461). No label is
marked: the § 5 opening carries no `\label`, and `bbsrem:photon` is a remark of terminology. Imports
strict `GX.BBS` modules only (no `Causal.*`, DEC-33).

> *Photons:* a photon is a point corresponding in every HS-chart to points in $\partial\HH^2_\pm$.
> Observe that a photon might be singular, *i.e.* corresponds to a light-like singularity (a
> massless particle or an extreme BTZ-like singularity). (l.1866–1868, line breaks dropped)
>
> light-like singularities of degree $2$ appear very frequently in physics, where they are called
> wordlines, or cosmic strings, of massless particles, or even sometimes ``photons''. (l.1459–1460)

N55 § 1 [r]: at a light-like `p` of degree `≥ 1` « the photons of small height near `s*` are the
graph `t = τ(s)`, `tan τ = −2B/Q`, on the one side where `B < 0`, with `τ(s) → 0` as `s → s*`; away
from the `s*` the degree-`0` bound applies », the statement of record being « the photon part near
`p̄` *equal* to `{p̄}` and the graphs, each graph with `p̄` an arc ». This file proves it, for every
developing data of every circle at a light-like `p` (no degree hypothesis: in degree `0` there is
no zero and it says that `p̄` is isolated, as `GX.BBS.HSPhotonApexZero` does), counts the arcs (the
degree), and glues the two arcs of degree `2` into an interval.

## Main declarations (all proved, 0 `sorry`, no axiom)

Notation: `p = C.pt` light-like, `w = Δ.vlift`, `B(s) = B(p, w(s))` (`photonB`), `Q(s) = Q(w(s))`
(`photonQ`), `τ(s) = arctan(−2B(s)/Q(s))` (`photonHt`), `E = Δ.E`.

* **(1) Elementary facts.** `GX.minkQ_pos_of_minkB_eq_zero`: at a light-like `p`, a vector of
  `p^⊥` off `ℝ p` is space-like (`Q(w) = (x₀w₂ − x₁w₁)²`). `GX.nullPairingCover`, `F(x) =
  B(p, θ⁻¹(e^{iπx}))`, is a sinusoid (`GX.nullPairingCover_add`: `F(a + u) = cos(πu) F(a) +
  sin(πu) F(a + 1/2)`) with simple zeros (`GX.nullPairingCover_ne_zero`).
  `GX.cos_mul_add_sin_mul_eq_zero_iff`: for `Q > 0`, `0 < t < π/2`, `2 cos t B + sin t Q = 0` iff
  `B < 0` and `t = arctan(−2B/Q)`.
* **(2) Windows.** `GX.GammaLinkCircle.DevData.exists_sign_window`: `B` changes sign at each of
  its zeros, in a window of uniform size (`B(s) = κ(s) F(D(s))`, `κ > 0`, `photonB_eq_mul`, with
  `D` a strictly monotone or antitone lift of the developing map, `DevData.exists_lift`,
  `DevData.isLiftedDev_or`). `…exists_photonQ_window`: `Q > 0` on a window of uniform size around
  the zeros (by (1) and `IsCompact.exists_cthickening_subset_open`). `…exists_ht_bound_off_zeros`:
  off the windows, no solution of the photon equation at height `< δ` (the estimate
  `GX.minkQ_arcPt_ne_zero_of_null` of HSPhotonApexZero).
* **(3) The photon criterion.** `…DevData.mem_photonPart_iff`: a regular point `[E s, t]` is a
  photon iff `2 cos t B(s) + sin t Q(s) = 0`.
* **(4) The arcs and the photon part near `p̄`.** `…DevData.photonArc_spec` (one arc) and
  `…DevData.photon_arcs` (the statement of record): there are `δ`, `ε` and a side `σ z = ±1` per
  zero `z` such that (a) `B(z + σu) < 0 < B(z − σu)` and `Q > 0` for `0 < u ≤ ε`; (b) for
  `0 < t < δ`, `[E s, t]` is a photon iff `B(s) < 0` and `t = τ(s)` (the graph over the side
  `B < 0`); (c) each arc `v ↦ [E(z + σεv), τ(z + σεv)]` is a closed embedding of `[0, 1]`, an
  embedding of `[0, 1)` with `0 ↦ p̄`, its other points regular photons of height in `(0, π/2)`;
  (d) `p̄` is a photon and `{ht < δ} ∩ 𝒫 = {ht < δ} ∩ ({p̄} ∪ ⋃ arcs)`, over the zeros in `[0, 1)`;
  (e) finitely many zeros in `[0, 1)`; (f) the arcs of distinct zeros meet only at `p̄`.
* **(5) The count.** `…DevData.photonB_eq_zero_iff`: the zeros of `B` are the parameters
  developing onto a tangent direction. `…DevData.ncard_zeros_of_lightlike`: for `C.HasType
  (.lightlike b c k)`, `p` is light-like and there are exactly `k` zeros in `[0, 1)` (`k/2` over
  each tangent direction, `IsLiftedDev.ncard_chartFiber`, `smul_eq_of_null`): `k` arcs at `p̄`.
* **(6) Degree `2`, the massless particle.** `…DevData.photon_interval_of_ncard_two` and
  `…DevData.photon_interval_of_lightlike_two`: near `p̄` the photon part is the image of an
  embedding `]−1, 1[ → 𝔢(L)` with `0 ↦ p̄`.
* **(7) Not isolated.** `…DevData.north_photon_not_isolated`: with one zero, every neighbourhood
  of `p̄` holds another photon. `GX.SingularHSStructure.IsApexLink.photon_not_isolated_of_lightlike`:
  in every singular HS-structure, a point with a link at `p̄` of type `.lightlike b c k` is a
  photon and not isolated in the photon part.
* **Instances.** `GX.exists_lightlike_photon_arcs b c k` (`k ≥ 1`): a circle of type
  `.lightlike b c (2k)` with developing data, `Q(p) = 0`, exactly `2k` zeros, `p̄` not isolated.
  `GX.exists_massless_photon_interval b c`: type `.lightlike b c 2` with the interval of (6).

## Hypothesis checklist

| N55 § 1 / BBS | here |
|---|---|
| « a light-like apex `p̄` of `𝔢(L)` of degree `≥ 1` » | ⚠ weakened: (2)–(4) need only `Q(p) = 0` and developing data; the degree enters in (5)–(7) |
| « one arc for each point `s*` of a period developing onto a tangent direction » | ✓ the arcs are indexed by the zeros of `B` in `[0, 1)`, which are those points ((5), `photonB_eq_zero_iff`); there are `k` of them |
| « the graph `t = τ(s)`, `tan τ = −2B/Q`, on the side where `B < 0` » | ✓ (4)(b), with `τ = arctan(−2B/Q)`, the branch in `(0, π/2)` |
| « `τ(s) → 0` as `s → s*` » | ✓ as continuity of the arc at `0` with value `p̄`, (4)(c) |
| « each arc with `p̄` homeomorphic to `[0, 1)` » | ✓ an embedding of `[0, 1)` (indeed of `[0, 1]`), (4)(c) |
| « the photon part near `p̄` equal to `p̄` and the graphs » | ✓ (4)(d), on the neighbourhood `{ht < δ}` |
| « a closed connected positive causal HS-surface » (l.1863) | ⚠ weakened: not used; (7) holds in every `SingularHSStructure` |

## SCOPE (disclosed)

* **(a)** The apex `−p̄` (`BiSusp.south`) is not treated here (its link is `C.antipode`, of the same
  degree, HSApexDegree); the statements are at `p̄`.
* **(b)** The transfer of the arc picture (4)(d) and of the interval (6) to an arbitrary singular
  HS-structure through a link `IsApexLink` is not formalized; only the non-isolation (7) is.
* **(c)** That for degree `k ≥ 4` the photon part is not a 1-manifold at `p̄` (`k ≥ 4` arcs meet
  there) is not formalized: (5) gives the number of arcs, not the local topology of their union.
* **(d)** The global statement (« a finite union of circles and points », T-bbs-photon-apex) is
  not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

theorem minkQ_pos_of_minkB_eq_zero {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄}
    (hB : Causal.Flat.minkB (p : 𝕄) w = 0) (hw : tpMk p w ≠ 0) : 0 < Causal.Flat.minkQ w := by
  have hx : (p : 𝕄).2 0 ^ 2 + (p : 𝕄).2 1 ^ 2 = 1 := by
    rw [← norm_sq_two, norm_snd_of_null hp, one_pow]
  have ht : (p : 𝕄).1 ^ 2 = 1 := by
    have := hp; rw [minkQ_two] at this; linarith
  rw [minkB_two] at hB
  set t0 := (p : 𝕄).1
  set x0 := (p : 𝕄).2 0
  set x1 := (p : 𝕄).2 1
  set l := x0 * w.2 0 + x1 * w.2 1
  have ha : w.1 = t0 * l := by
    linear_combination (-(w.1)) * ht - t0 * hB
  have hQ : Causal.Flat.minkQ w = (x0 * w.2 1 - x1 * w.2 0) ^ 2 := by
    rw [minkQ_two, ha]
    linear_combination (-l ^ 2) * ht - (w.2 0 ^ 2 + w.2 1 ^ 2) * hx
  rw [hQ]
  refine lt_of_le_of_ne (sq_nonneg _) fun h0 => hw ((tpMk_eq_zero_iff p).2 ⟨l, ?_⟩)
  have h1 : x0 * w.2 1 = x1 * w.2 0 := by
    have := h0.symm; rw [sq_eq_zero_iff, sub_eq_zero] at this; exact this
  refine Prod.ext ?_ ?_
  · rw [ha]; simp only [Prod.smul_fst, smul_eq_mul]; ring
  · ext i
    fin_cases i
    · simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      show w.2 0 = l * x0
      linear_combination (-(w.2 0)) * hx - x1 * h1
    · simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      show w.2 1 = l * x1
      linear_combination (-(w.2 1)) * hx + x0 * h1

/-- `F(x) = B(p, θ⁻¹(e^{iπx}))`: the pairing `B(p, ·)` read on the universal covering of `ℓ(p)`
(`GX.linkCover`), before normalisation. -/
def nullPairingCover {p : HS 2} (θ : TpHS p ≃ₗ[ℝ] ℂ) (x : ℝ) : ℝ :=
  nullPairing p (θ.symm (Circle.exp (Real.pi * x) : ℂ))

/-- `e^{iπ(a+u)} = cos(πu) e^{iπa} + sin(πu) e^{iπ(a+1/2)}`. -/
theorem circle_exp_pi_add (a u : ℝ) :
    ((Circle.exp (Real.pi * (a + u)) : Circle) : ℂ) =
      (Real.cos (Real.pi * u)) • ((Circle.exp (Real.pi * a) : Circle) : ℂ) +
        (Real.sin (Real.pi * u)) • ((Circle.exp (Real.pi * (a + 1 / 2)) : Circle) : ℂ) := by
  simp only [Circle.coe_exp, Complex.real_smul]
  push_cast
  rw [show (↑Real.pi * (↑a + ↑u)) * Complex.I = ↑Real.pi * ↑a * Complex.I +
      (↑Real.pi * ↑u) * Complex.I by ring,
    show (↑Real.pi * (↑a + 1 / 2)) * Complex.I = ↑Real.pi * ↑a * Complex.I +
      ↑Real.pi / 2 * Complex.I by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
    Complex.exp_mul_I (↑Real.pi * ↑u)]
  ring

/-- **`F` is a sinusoid**: `F(a + u) = cos(πu) F(a) + sin(πu) F(a + 1/2)`. -/
theorem nullPairingCover_add {p : HS 2} (θ : TpHS p ≃ₗ[ℝ] ℂ) (a u : ℝ) :
    nullPairingCover θ (a + u) = Real.cos (Real.pi * u) * nullPairingCover θ a +
      Real.sin (Real.pi * u) * nullPairingCover θ (a + 1 / 2) := by
  simp only [nullPairingCover]
  rw [circle_exp_pi_add, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

/-- **The zeros of `F` are simple**: `F(a) = 0` forces `F(a + 1/2) ≠ 0` (otherwise `B(p, ·)` would
vanish on `T_p HS²`). -/
theorem nullPairingCover_ne_zero {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (θ : TpHS p ≃ₗ[ℝ] ℂ) {a : ℝ} (ha : nullPairingCover θ a = 0) :
    nullPairingCover θ (a + 1 / 2) ≠ 0 := by
  intro hb
  set z₀ : ℂ := (Circle.exp (Real.pi * a) : ℂ)
  have hz₀ : z₀ ≠ 0 := Circle.coe_ne_zero _
  have hI : ((Circle.exp (Real.pi * (a + 1 / 2)) : Circle) : ℂ) = Complex.I * z₀ := by
    simp only [z₀, Circle.coe_exp]; push_cast
    rw [show (↑Real.pi * (↑a + 1 / 2)) * Complex.I = ↑Real.pi / 2 * Complex.I +
      ↑Real.pi * ↑a * Complex.I by ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hall : ∀ ζ : ℂ, nullPairing p (θ.symm ζ) = 0 := by
    intro ζ
    have hζ : ζ = (ζ / z₀).re • z₀ + (ζ / z₀).im • (Complex.I * z₀) := by
      simp only [Complex.real_smul]
      rw [show (((ζ / z₀).re : ℂ) * z₀ + ((ζ / z₀).im : ℂ) * (Complex.I * z₀)) =
        (((ζ / z₀).re : ℂ) + ((ζ / z₀).im : ℂ) * Complex.I) * z₀ by ring, Complex.re_add_im,
        div_mul_cancel₀ _ hz₀]
    rw [hζ, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hI]
    simp only [nullPairingCover] at ha hb
    rw [ha, hb, smul_zero, smul_zero, add_zero]
  set w : 𝕄 := ((1 : ℝ), 0)
  have hw : Causal.Flat.minkB (p : 𝕄) w = -(p : 𝕄).1 := by
    rw [minkB_two]; simp [w]
  have ht : (p : 𝕄).1 ^ 2 = 1 := by
    have hx : (p : 𝕄).2 0 ^ 2 + (p : 𝕄).2 1 ^ 2 = 1 := by
      rw [← norm_sq_two, norm_snd_of_null hp, one_pow]
    have := hp; rw [minkQ_two] at this; linarith
  have h0 := hall (θ (tpMk p w))
  rw [LinearEquiv.symm_apply_apply, nullPairing_mk p hp, hw] at h0
  have : (p : 𝕄).1 = 0 := by linarith
  rw [this] at ht; norm_num at ht

/-- **The photon equation at small height, solved**: for `Q > 0` and `0 < t < π/2`,
`2 cos t B + sin t Q = 0` iff `B < 0` and `t = arctan(−2B/Q)`. -/
theorem cos_mul_add_sin_mul_eq_zero_iff {B Q t : ℝ} (hQ : 0 < Q) (ht0 : 0 < t)
    (ht : t < Real.pi / 2) :
    2 * Real.cos t * B + Real.sin t * Q = 0 ↔ B < 0 ∧ t = Real.arctan (-2 * B / Q) := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht⟩
  have htp : 0 < Real.tan t := Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht
  constructor
  · intro h
    have htan : Real.tan t = -2 * B / Q := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hQ.ne']; linarith
    refine ⟨?_, ?_⟩
    · rw [htan] at htp
      have := (div_pos_iff_of_pos_right hQ).1 htp
      linarith
    · rw [← htan, Real.arctan_tan (by linarith) ht]
  · rintro ⟨-, h⟩
    have htan : Real.tan t = -2 * B / Q := by rw [h, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hQ.ne'] at htan
    linarith

/-- `B < 0` and `t = arctan(−2B/Q) > 0` force `Q > 0`. -/
theorem pos_of_eq_arctan {B Q t : ℝ} (hB : B < 0) (ht0 : 0 < t)
    (h : t = Real.arctan (-2 * B / Q)) : 0 < Q := by
  by_contra hQ
  push Not at hQ
  have : -2 * B / Q ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hQ
  have h2 : Real.arctan (-2 * B / Q) ≤ 0 := by
    rw [← Real.arctan_zero]; exact Real.arctan_mono this
  linarith


/-! ## 2. Along the developing map: `B(p, w(s))`, `Q(w(s))`, their windows -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `B(p, w(s))`, along the lift `w` of the developing map. -/
def photonB (Δ : C.DevData) (s : ℝ) : ℝ := Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s)
/-- `Q(w(s))`, along the lift `w` of the developing map. -/
def photonQ (Δ : C.DevData) (s : ℝ) : ℝ := Causal.Flat.minkQ (Δ.vlift s)

/-- `B(p, w(·))` is `1`-periodic (`Γ_p` fixes `p`). -/
theorem photonB_add_int (Δ : C.DevData) (s : ℝ) (n : ℤ) : Δ.photonB (s + n) = Δ.photonB s := by
  simp only [photonB]; rw [Δ.vlift_add_int, minkB_gammaP]

/-- `Q(w(·))` is `1`-periodic. -/
theorem photonQ_add_int (Δ : C.DevData) (s : ℝ) (n : ℤ) : Δ.photonQ (s + n) = Δ.photonQ s := by
  simp only [photonQ]; rw [Δ.vlift_add_int, Causal.Flat.lorentz.minkQ_apply (Δ.hol ^ n : GammaP C.pt).1.2]

/-- `B(p, w(·))` is continuous. -/
theorem continuous_photonB (Δ : C.DevData) : Continuous Δ.photonB := by
  show Continuous fun s => Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s)
  simp only [Causal.Flat.minkB]
  have := Δ.continuous_vlift
  fun_prop

/-- `Q(w(·))` is continuous. -/
theorem continuous_photonQ (Δ : C.DevData) : Continuous Δ.photonQ :=
  Causal.Flat.continuous_minkQ.comp Δ.continuous_vlift

/-- `B(p, w(s)) = κ(s) F(D(s))` with `κ(s) > 0`, for a lift `D` of the developing map. -/
theorem photonB_eq_mul (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ} (hD : ∀ s, linkCover C.pt θ (D s) = Δ.d s) (s : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ Δ.photonB s = κ * nullPairingCover θ (D s) := by
  have h1 := nullPairing_dirOf C.pt hp (Δ.tpMk_vlift_ne s)
  rw [Δ.dirOf_vlift, ← hD, coe_linkCover, map_smul, smul_eq_mul] at h1
  have hn1 : 0 < ‖tpMk C.pt (Δ.vlift s)‖ := norm_pos_iff.2 (Δ.tpMk_vlift_ne s)
  have hn2 : 0 < ‖θ.symm (Circle.exp (Real.pi * D s) : ℂ)‖ :=
    norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (Circle.coe_ne_zero _))
  refine ⟨‖tpMk C.pt (Δ.vlift s)‖ * ‖θ.symm (Circle.exp (Real.pi * D s) : ℂ)‖⁻¹,
    mul_pos hn1 (inv_pos.2 hn2), ?_⟩
  show Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s) = _ * nullPairing C.pt (θ.symm _)
  field_simp at h1 ⊢
  linarith

/-- **`B(p, w(·))` changes sign at each of its zeros**, in a window of uniform size. -/
theorem exists_sign_window (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ z, Δ.photonB z = 0 →
      (∀ u, 0 < u → u ≤ η → 0 < Δ.photonB (z + u) ∧ Δ.photonB (z - u) < 0) ∨
      (∀ u, 0 < u → u ≤ η → Δ.photonB (z + u) < 0 ∧ 0 < Δ.photonB (z - u)) := by
  obtain ⟨θ, -⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have hmono : StrictMono D ∨ StrictAnti D := by
    rcases Δ.isLiftedDev_or hDc hD hf with h | h
    · exact Or.inl h.2.2.1
    · refine Or.inr fun a b hab => ?_
      have := h.2.2.1 (neg_lt_neg hab)
      simpa using this
  obtain ⟨η₀, hη₀, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hDc.continuousOn)
    1 one_pos
  refine ⟨min (η₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  -- the key product inequality, at a zero `z₀ ∈ [0, 1)`
  have key : ∀ z₀ ∈ Ico (0 : ℝ) 1, Δ.photonB z₀ = 0 →
      ∃ G : ℝ, G ≠ 0 ∧ ∀ u, 0 < u → u ≤ min (η₀ / 2) (1 / 2) →
        0 < Δ.photonB (z₀ + u) * (G * (D (z₀ + u) - D z₀)) ∧
        0 < Δ.photonB (z₀ - u) * (G * (D (z₀ - u) - D z₀)) := by
    intro z₀ hz₀ hB0
    obtain ⟨κ₀, hκ₀, hB₀⟩ := Δ.photonB_eq_mul hp hD z₀
    have hF0 : nullPairingCover θ (D z₀) = 0 := by
      rw [hB0] at hB₀
      exact (mul_eq_zero.1 hB₀.symm).resolve_left hκ₀.ne'
    set G := nullPairingCover θ (D z₀ + 1 / 2)
    have hG : G ≠ 0 := nullPairingCover_ne_zero hp θ hF0
    have hs : ∀ s, s ∈ Icc (-1 : ℝ) 2 → |s - z₀| < η₀ → s ≠ z₀ →
        0 < Δ.photonB s * (G * (D s - D z₀)) := by
      intro s hsI hsd hsz
      obtain ⟨κ, hκ, hBs⟩ := Δ.photonB_eq_mul hp hD s
      have hF := nullPairingCover_add θ (D z₀) (D s - D z₀)
      rw [add_sub_cancel, hF0, mul_zero, zero_add] at hF
      set x := D s - D z₀
      have hx1 : |x| < 1 := by
        have := hU s hsI z₀ ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩ (by rwa [Real.dist_eq])
        rwa [Real.dist_eq] at this
      have hx0 : x ≠ 0 := by
        intro h0
        have : D s = D z₀ := by linarith [show x = D s - D z₀ from rfl]
        rcases hmono with hm | hm
        · exact hsz (hm.injective this)
        · exact hsz (hm.injective this)
      have hsx : 0 < Real.sin (Real.pi * x) * x := by
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · have : Real.sin (Real.pi * x) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, (abs_lt.1 hx1).1])
          nlinarith
        · have : 0 < Real.sin (Real.pi * x) := Real.sin_pos_of_pos_of_lt_pi
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, (abs_lt.1 hx1).2])
          nlinarith
      rw [hBs, hF]
      have : κ * (Real.sin (Real.pi * x) * G) * (G * x) = κ * G ^ 2 * (Real.sin (Real.pi * x) * x) := by
        ring
      rw [this]
      exact mul_pos (mul_pos hκ (by positivity)) hsx
    refine ⟨G, hG, fun u hu hu' => ⟨?_, ?_⟩⟩
    · have hu2 : u ≤ η₀ / 2 := hu'.trans (min_le_left _ _)
      have hu3 : u ≤ 1 / 2 := hu'.trans (min_le_right _ _)
      exact hs _ ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
        (by rw [add_sub_cancel_left, abs_of_pos hu]; linarith) (by linarith)
    · have hu2 : u ≤ η₀ / 2 := hu'.trans (min_le_left _ _)
      have hu3 : u ≤ 1 / 2 := hu'.trans (min_le_right _ _)
      exact hs _ ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
        (by rw [show z₀ - u - z₀ = -u by ring, abs_neg, abs_of_pos hu]; linarith) (by linarith)
  intro z hz
  set z₀ := Int.fract z
  have hz₀ : z₀ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  have hsh : ∀ v, Δ.photonB (z + v) = Δ.photonB (z₀ + v) := fun v => by
    rw [← Δ.photonB_add_int (z₀ + v) ⌊z⌋]; congr 1
    simp only [z₀, Int.fract]; ring
  have hB0 : Δ.photonB z₀ = 0 := by rw [← add_zero z₀, ← hsh, add_zero]; exact hz
  obtain ⟨G, hG, hk⟩ := key z₀ hz₀ hB0
  have hsub : ∀ v, Δ.photonB (z - v) = Δ.photonB (z₀ - v) := fun v => by
    rw [sub_eq_add_neg, sub_eq_add_neg, hsh]
  simp only [hsh, hsub]
  rcases hmono with hm | hm <;> rcases lt_or_gt_of_ne hG with hGn | hGp
  · right; intro u hu hu'
    obtain ⟨h1, h2⟩ := hk u hu hu'
    have d1 : 0 < D (z₀ + u) - D z₀ := sub_pos.2 (hm (by linarith))
    have d2 : D (z₀ - u) - D z₀ < 0 := sub_neg.2 (hm (by linarith))
    constructor <;> nlinarith [mul_neg_of_neg_of_pos hGn d1, mul_pos_of_neg_of_neg hGn d2]
  · left; intro u hu hu'
    obtain ⟨h1, h2⟩ := hk u hu hu'
    have d1 : 0 < D (z₀ + u) - D z₀ := sub_pos.2 (hm (by linarith))
    have d2 : D (z₀ - u) - D z₀ < 0 := sub_neg.2 (hm (by linarith))
    constructor <;> nlinarith [mul_pos hGp d1, mul_neg_of_pos_of_neg hGp d2]
  · left; intro u hu hu'
    obtain ⟨h1, h2⟩ := hk u hu hu'
    have d1 : D (z₀ + u) - D z₀ < 0 := sub_neg.2 (hm (by linarith))
    have d2 : 0 < D (z₀ - u) - D z₀ := sub_pos.2 (hm (by linarith))
    constructor <;> nlinarith [mul_pos_of_neg_of_neg hGn d1, mul_neg_of_neg_of_pos hGn d2]
  · right; intro u hu hu'
    obtain ⟨h1, h2⟩ := hk u hu hu'
    have d1 : D (z₀ + u) - D z₀ < 0 := sub_neg.2 (hm (by linarith))
    have d2 : 0 < D (z₀ - u) - D z₀ := sub_pos.2 (hm (by linarith))
    constructor <;> nlinarith [mul_neg_of_pos_of_neg hGp d1, mul_pos hGp d2]

/-- `Q` is positive on a window of uniform size around each zero of `B(p, w(·))`. -/
theorem exists_photonQ_window (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ z, Δ.photonB z = 0 → ∀ s, |s - z| ≤ η → 0 < Δ.photonQ s := by
  set Z₀ := Icc (0 : ℝ) 1 ∩ {z | Δ.photonB z = 0}
  have hK : IsCompact Z₀ := isCompact_Icc.inter_right (isClosed_eq Δ.continuous_photonB continuous_const)
  have hU : IsOpen {s | 0 < Δ.photonQ s} := isOpen_lt continuous_const Δ.continuous_photonQ
  have hZU : Z₀ ⊆ {s | 0 < Δ.photonQ s} := fun z hz =>
    minkQ_pos_of_minkB_eq_zero hp hz.2 (Δ.tpMk_vlift_ne z)
  obtain ⟨η, hη, hsub⟩ := hK.exists_cthickening_subset_open hU hZU
  refine ⟨η, hη, fun z hz s hs => ?_⟩
  set z₀ := Int.fract z
  have hz₀ : z₀ ∈ Z₀ := by
    refine ⟨⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩, ?_⟩
    show Δ.photonB z₀ = 0
    rw [← Δ.photonB_add_int z₀ ⌊z⌋, Int.fract_add_floor]; exact hz
  have hmem := hsub (Metric.mem_cthickening_of_dist_le (s - ⌊z⌋) z₀ η Z₀ hz₀ (by
    rw [Real.dist_eq]; simp only [z₀, Int.fract]; rw [show s - ⌊z⌋ - (z - ⌊z⌋) = s - z by ring]
    exact hs))
  have : Δ.photonQ s = Δ.photonQ (s - ⌊z⌋) := by
    rw [← Δ.photonQ_add_int (s - ⌊z⌋) ⌊z⌋, sub_add_cancel]
  rw [this]; exact hmem

/-! ## 3. The photon criterion, the arcs, the photon part near `p̄` -/

/-- In every chart, a regular point `[E s, t]` reads light-like iff `Q(arcVec) = 0`. -/
theorem minkQ_chart_eq_zero_iff (Δ : C.DevData) {s : ℝ} {t : Icc (0 : ℝ) Real.pi}
    (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspAtlas) (hq : BiSusp.mk (Δ.E s) t ∈ e.source) :
    Causal.Flat.minkQ ((e (BiSusp.mk (Δ.E s) t) : HS 2) : 𝕄) = 0 ↔
      Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) = 0 := by
  obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he
    (ŝ := fun _ => s) continuous_const (τ := fun _ => t) ht0 htπ hq
  rw [hg.self_of_nhds, HS.minkQ_eq_zero_iff_mem_bd]
  have e1 : ∀ k, (g : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 k ↔
      arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 k := fun k => HS.smul_mem_piece_iff _
  rw [mem_union, e1, e1, ← mem_union, ← HS.minkQ_eq_zero_iff_mem_bd, arcPt,
    coe_rayNormalize _ (arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) _), Causal.Flat.minkQ_smul]
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2
      (arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) _))))
  · intro h; rw [h, mul_zero]

/-- **The photon criterion over the covering**: at a light-like `p`, a regular point `[E s, t]` is a
photon iff `2 cos t B(p, w(s)) + sin t Q(w(s)) = 0`. -/
theorem mem_photonPart_iff (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (s : ℝ)
    (t : Icc (0 : ℝ) Real.pi) (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi) :
    BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.photonPart ↔
      2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s = 0 := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hns : BiSusp.mk (Δ.E s) t ∉ Δ.suspStructure.sing := by
    show _ ∉ BiSusp.poles L
    rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ⟨ht0, htπ⟩
  have key : Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) = 0 ↔
      2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s = 0 := by
    rw [minkQ_arcVec_of_null hp, mul_eq_zero, or_iff_right hsin.ne']; rfl
  rw [SingularHSStructure.mem_photonPart_iff_of_notMem_sing hns, ← key]
  constructor
  · intro h
    obtain ⟨e, he, hqe⟩ := Δ.suspStructure.exists_chart hns
    exact (Δ.minkQ_chart_eq_zero_iff ht0 htπ he hqe).1
      ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h e he hqe))
  · intro h e he hqe
    exact (HS.minkQ_eq_zero_iff_mem_bd _).1 ((Δ.minkQ_chart_eq_zero_iff ht0 htπ he hqe).2 h)

/-- **The height of the photon over `s`**: `τ(s) = arctan(−2B(p, w(s))/Q(w(s)))`. -/
def photonHt (Δ : C.DevData) (s : ℝ) : ℝ := Real.arctan (-2 * Δ.photonB s / Δ.photonQ s)

/-- `τ` is `1`-periodic. -/
theorem photonHt_add_int (Δ : C.DevData) (s : ℝ) (n : ℤ) : Δ.photonHt (s + n) = Δ.photonHt s := by
  simp only [photonHt, photonB_add_int, photonQ_add_int]

/-- **The photon arc** from the zero `z` of `B(p, w(·))`, on the side `σ`, of length `ε`:
`v ↦ [E(z + σ ε v), τ(z + σ ε v)]`. -/
def photonArc (Δ : C.DevData) (z σ ε v : ℝ) : BiSusp L :=
  BiSusp.mk (Δ.E (z + σ * (ε * v)))
    (projIcc 0 Real.pi Real.pi_pos.le (Δ.photonHt (z + σ * (ε * v))))

/-- **Off the windows of the zeros, no photon at small height**: if `s ∈ [0, 1]` is at distance
`≥ ε` from every zero of `B(p, w(·))`, the photon equation has no solution `0 < t < δ`. -/
theorem exists_ht_bound_off_zeros (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (∀ z, Δ.photonB z = 0 → ε ≤ |s - z|) →
      ∀ t : ℝ, 0 < t → t < δ → 2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s ≠ 0 := by
  set K := Icc (0 : ℝ) 1 ∩ ⋂ z, ⋂ (_ : Δ.photonB z = 0), {s : ℝ | ε ≤ |s - z|}
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_iInter fun z => isClosed_iInter
    fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hmemK : ∀ s ∈ Icc (0 : ℝ) 1, (∀ z, Δ.photonB z = 0 → ε ≤ |s - z|) → s ∈ K :=
    fun s hs h => ⟨hs, mem_iInter₂.2 fun z hz => h z hz⟩
  have hBK : ∀ s ∈ K, Δ.photonB s ≠ 0 := by
    intro s hs h0
    have : ε ≤ |s - s| := mem_iInter₂.1 hs.2 s h0
    rw [sub_self, abs_zero] at this; linarith
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ K, c ≤ |Δ.photonB s| := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨1, one_pos, by simp [hK]⟩
    · obtain ⟨s₀, hs₀, hmin⟩ := hKc.exists_isMinOn hK Δ.continuous_photonB.abs.continuousOn
      exact ⟨|Δ.photonB s₀|, abs_pos.2 (hBK s₀ hs₀), fun s hs => hmin hs⟩
  obtain ⟨s₁, -, hs₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (Δ.continuous_photonQ.abs.continuousOn (s := Icc (0 : ℝ) 1))
  set M := |Δ.photonQ s₁|
  have hM : 0 ≤ M := abs_nonneg _
  refine ⟨min (1 / 2) (c / (M + 1)), lt_min (by norm_num) (div_pos hc (by linarith)),
    min_le_left _ _, fun s hs hsK t ht0 htδ h0 => ?_⟩
  have hsK' := hmemK s hs hsK
  have htπ : t < Real.pi := by linarith [min_le_left (1 / 2 : ℝ) (c / (M + 1)), Real.pi_gt_three]
  have hne := minkQ_arcPt_ne_zero_of_null hp hc (hcK s hsK') (hs₁ hs) ht0 htπ
    (lt_of_le_of_lt (Real.sin_le ht0.le) htδ)
  apply hne
  rw [arcPt, coe_rayNormalize _ (arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) _), Causal.Flat.minkQ_smul,
    minkQ_arcVec_of_null hp]
  have : 2 * Real.cos t * Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s) +
      Real.sin t * Causal.Flat.minkQ (Δ.vlift s) = 0 := h0
  rw [this, mul_zero, mul_zero]

/-- **One arc**: at a zero `z` of `B(p, w(·))`, if `B(p, w(z + σu)) < 0` for `0 < u ≤ ε` and
`Q(w(·)) > 0` on `[z − ε, z + ε]`, the arc `v ↦ [E(z + σεv), τ(z + σεv)]` embeds `[0, 1)` with
`0 ↦ p̄`, and its other points are regular photons. -/
theorem photonArc_spec (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {z σ ε : ℝ}
    (hz : Δ.photonB z = 0) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hneg : ∀ u, 0 < u → u ≤ ε → Δ.photonB (z + σ * u) < 0)
    (hQ : ∀ s, |s - z| ≤ ε → 0 < Δ.photonQ s) :
    haveI := C.nonempty
    IsClosedEmbedding (fun v : Icc (0 : ℝ) 1 => Δ.photonArc z σ ε v) ∧
      IsEmbedding (fun v : Ico (0 : ℝ) 1 => Δ.photonArc z σ ε v) ∧
      Δ.photonArc z σ ε 0 = BiSusp.north L ∧
      ∀ v ∈ Ioc (0 : ℝ) 1, Δ.photonArc z σ ε v ∈ Δ.suspStructure.photonPart ∧
        0 < BiSusp.ht (Δ.photonArc z σ ε v) ∧ BiSusp.ht (Δ.photonArc z σ ε v) < Real.pi / 2 := by
  haveI := C.nonempty
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  set sv : ℝ → ℝ := fun v => z + σ * (ε * v) with hsv
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hdist : ∀ v ∈ Icc (0 : ℝ) 1, |sv v - z| ≤ ε := fun v hv => by
    simp only [hsv, add_sub_cancel_left, abs_mul, habsσ, one_mul, abs_of_pos hε,
      abs_of_nonneg hv.1]
    nlinarith [hv.2]
  have hQv : ∀ v ∈ Icc (0 : ℝ) 1, 0 < Δ.photonQ (sv v) := fun v hv => hQ _ (hdist v hv)
  have hBv : ∀ v ∈ Ioc (0 : ℝ) 1, Δ.photonB (sv v) < 0 := fun v hv =>
    hneg _ (mul_pos hε hv.1) (by nlinarith [hv.2])
  have hτpos : ∀ v ∈ Ioc (0 : ℝ) 1, 0 < Δ.photonHt (sv v) := fun v hv => by
    show 0 < Real.arctan _
    rw [← Real.arctan_zero, Real.arctan_lt_arctan_iff]
    exact div_pos (by linarith [hBv v hv]) (hQv v ⟨hv.1.le, hv.2⟩)
  have hτlt : ∀ s, Δ.photonHt s < Real.pi / 2 := fun s => Real.arctan_lt_pi_div_two _
  have hsv0 : sv 0 = z := by simp [hsv]
  have hτ0 : Δ.photonHt (sv 0) = 0 := by
    rw [hsv0]; show Real.arctan _ = 0; rw [hz, mul_zero, zero_div, Real.arctan_zero]
  have hτnn : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ Δ.photonHt (sv v) := fun v hv => by
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h, hτ0]
    · exact (hτpos v ⟨h, hv.2⟩).le
  have hproj : ∀ v ∈ Icc (0 : ℝ) 1, ((projIcc 0 Real.pi Real.pi_pos.le (Δ.photonHt (sv v)) :
      Icc (0 : ℝ) Real.pi) : ℝ) = Δ.photonHt (sv v) := fun v hv => by
    rw [projIcc_of_mem _ ⟨hτnn v hv, (hτlt _).le.trans (by linarith [Real.pi_pos])⟩]
  have hht : ∀ v ∈ Icc (0 : ℝ) 1, BiSusp.ht (Δ.photonArc z σ ε v) = Δ.photonHt (sv v) :=
    fun v hv => by rw [photonArc, BiSusp.ht_mk]; exact hproj v hv
  -- the arc on `[0, 1]`
  set g : Icc (0 : ℝ) 1 → BiSusp L := fun v => Δ.photonArc z σ ε v with hg
  have hτc : Continuous fun v : Icc (0 : ℝ) 1 =>
      Real.arctan (-2 * Δ.photonB (sv v) / Δ.photonQ (sv v)) := by
    have hsc : Continuous fun v : Icc (0 : ℝ) 1 => sv v := by
      simp only [hsv]; fun_prop
    exact Real.continuous_arctan.comp (((continuous_const.mul
      (Δ.continuous_photonB.comp hsc))).div (Δ.continuous_photonQ.comp hsc)
      fun v => (hQv v v.2).ne')
  have hgc : Continuous g := by
    have hsc : Continuous fun v : Icc (0 : ℝ) 1 => sv v := by
      simp only [hsv]; fun_prop
    exact BiSusp.continuous_mk'.comp ((Δ.periodic.isCoveringMap.continuous.comp hsc).prodMk
      (continuous_projIcc.comp hτc))
  have hginj : Function.Injective g := by
    rintro ⟨v, hv⟩ ⟨v', hv'⟩ h
    simp only [hg, photonArc] at h
    rcases BiSusp.mk_eq_mk.1 h with ⟨hE, -⟩ | ⟨h0, h0'⟩ | ⟨hπ, -⟩
    · obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ hE
      have hn' : (n : ℝ) = σ * ε * (v' - v) := by linarith
      have hb : |(n : ℝ)| < 1 := by
        rw [hn', abs_mul, abs_mul, habsσ, one_mul, abs_of_pos hε]
        have : |v' - v| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hv.1, hv'.2], by linarith [hv.2, hv'.1]⟩
        nlinarith [abs_nonneg (v' - v)]
      have hn0 : n = 0 := by
        have h1 : (-1 : ℝ) < n := (abs_lt.1 hb).1
        have h2 : (n : ℝ) < 1 := (abs_lt.1 hb).2
        have : (-1 : ℤ) < n := by exact_mod_cast h1
        have : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hn0, Int.cast_zero] at hn'
      have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have : v' - v = 0 := by
        rcases mul_eq_zero.1 hn'.symm with h | h
        · exact absurd h (mul_ne_zero hσ0 hε.ne')
        · exact h
      exact Subtype.ext (by linarith)
    · have e0 : Δ.photonHt (sv v) = 0 := (hproj v hv).symm.trans h0
      have e0' : Δ.photonHt (sv v') = 0 := (hproj v' hv').symm.trans h0'
      have hv0 : v = 0 := by
        rcases eq_or_lt_of_le hv.1 with h | h
        · exact h.symm
        · exact absurd e0 (hτpos v ⟨h, hv.2⟩).ne'
      have hv0' : v' = 0 := by
        rcases eq_or_lt_of_le hv'.1 with h | h
        · exact h.symm
        · exact absurd e0' (hτpos v' ⟨h, hv'.2⟩).ne'
      exact Subtype.ext (hv0.trans hv0'.symm)
    · have := (hproj v hv).symm.trans hπ
      linarith [hτlt (sv v), Real.pi_pos]
  have hemb : IsClosedEmbedding g := hgc.isClosedEmbedding hginj
  refine ⟨hemb, hemb.isEmbedding.comp (IsEmbedding.inclusion Ico_subset_Icc_self), ?_, ?_⟩
  · apply BiSusp.eq_north_of_ht
    rw [hht 0 ⟨le_rfl, zero_le_one⟩, hτ0]
  · intro v hv
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hpos := hτpos v hv
    refine ⟨?_, by rw [hht v hvI]; exact hpos, by rw [hht v hvI]; exact hτlt _⟩
    have ht0 : 0 < ((projIcc 0 Real.pi Real.pi_pos.le (Δ.photonHt (sv v)) :
        Icc (0 : ℝ) Real.pi) : ℝ) := by rw [hproj v hvI]; exact hpos
    have htπ2 : ((projIcc 0 Real.pi Real.pi_pos.le (Δ.photonHt (sv v)) :
        Icc (0 : ℝ) Real.pi) : ℝ) < Real.pi / 2 := by rw [hproj v hvI]; exact hτlt _
    show BiSusp.mk (Δ.E (sv v)) _ ∈ _
    rw [Δ.mem_photonPart_iff hp _ _ ht0 (by linarith [Real.pi_pos]),
      cos_mul_add_sin_mul_eq_zero_iff (hQv v hvI) ht0 htπ2, hproj v hvI]
    exact ⟨hBv v hv, rfl⟩

/-- **The photon arcs at a light-like apex** (N55 § 1, the statement of record): (a) the side of
each zero, (b) the photons of small height are the graph `t = τ(s)` over `{B < 0}`, (c) each zero
carries an embedded arc ending at `p̄`, (d) near `p̄` the photon part is `p̄` and the arcs, (e) finitely
many zeros per period, (f) distinct arcs meet only at `p̄`. -/
theorem photon_arcs (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    haveI := C.nonempty
    ∃ (δ ε : ℝ) (σ : ℝ → ℝ), 0 < δ ∧ δ < Real.pi / 2 ∧ 0 < ε ∧ ε < 1 / 2 ∧
      (∀ z, σ z = 1 ∨ σ z = -1) ∧
      (∀ z, Δ.photonB z = 0 → ∀ u, 0 < u → u ≤ ε →
        Δ.photonB (z + σ z * u) < 0 ∧ 0 < Δ.photonB (z - σ z * u) ∧
          0 < Δ.photonQ (z + σ z * u) ∧ 0 < Δ.photonQ (z - σ z * u)) ∧
      (∀ s (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) → (t : ℝ) < δ →
        (BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.photonPart ↔
          Δ.photonB s < 0 ∧ (t : ℝ) = Δ.photonHt s)) ∧
      (∀ z, Δ.photonB z = 0 →
        IsClosedEmbedding (fun v : Icc (0 : ℝ) 1 => Δ.photonArc z (σ z) ε v) ∧
        IsEmbedding (fun v : Ico (0 : ℝ) 1 => Δ.photonArc z (σ z) ε v) ∧
        Δ.photonArc z (σ z) ε 0 = BiSusp.north L ∧
        ∀ v ∈ Ioc (0 : ℝ) 1, Δ.photonArc z (σ z) ε v ∈ Δ.suspStructure.photonPart ∧
          0 < BiSusp.ht (Δ.photonArc z (σ z) ε v) ∧
          BiSusp.ht (Δ.photonArc z (σ z) ε v) < Real.pi / 2) ∧
      BiSusp.north L ∈ Δ.suspStructure.photonPart ∧
      {q | BiSusp.ht q < δ} ∩ Δ.suspStructure.photonPart =
        {q | BiSusp.ht q < δ} ∩ ({BiSusp.north L} ∪
          ⋃ z ∈ {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0},
            range (fun v : Ico (0 : ℝ) 1 => Δ.photonArc z (σ z) ε v)) ∧
      {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.Finite ∧
      (∀ z z', z ∈ Ico (0 : ℝ) 1 → z' ∈ Ico (0 : ℝ) 1 → Δ.photonB z = 0 → Δ.photonB z' = 0 →
        ∀ v ∈ Ioc (0 : ℝ) 1, ∀ v' ∈ Ioc (0 : ℝ) 1,
          Δ.photonArc z (σ z) ε v = Δ.photonArc z' (σ z') ε v' → z = z') := by
  haveI := C.nonempty
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  obtain ⟨η₁, hη₁, hη₁', hW⟩ := Δ.exists_sign_window hp
  obtain ⟨η₂, hη₂, hQW⟩ := Δ.exists_photonQ_window hp
  set ε := min (min (η₁ / 2) η₂) (1 / 4) with hε_def
  have hε : 0 < ε := lt_min (lt_min (by linarith) hη₂) (by norm_num)
  have hε1' : 2 * ε ≤ η₁ := by
    have : ε ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε1 : ε ≤ η₁ := by linarith
  have hε2 : ε ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨δ, hδ, hδ2, hbd⟩ := Δ.exists_ht_bound_off_zeros hp hε
  have hδπ : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  -- the side
  set P : ℝ → Prop := fun z => ∀ u, 0 < u → u ≤ η₁ →
    Δ.photonB (z + u) < 0 ∧ 0 < Δ.photonB (z - u)
  classical
  set σ : ℝ → ℝ := fun z => if P z then 1 else -1 with hσ_def
  have hσ1 : ∀ z, σ z = 1 ∨ σ z = -1 := fun z => by
    simp only [hσ_def]; split_ifs <;> simp
  have hPshift : ∀ z (n : ℤ), P (z + n) ↔ P z := by
    intro z n
    simp only [P]
    have e1 : ∀ u, Δ.photonB (z + n + u) = Δ.photonB (z + u) := fun u => by
      rw [show z + n + u = (z + u) + n by ring, Δ.photonB_add_int]
    have e2 : ∀ u, Δ.photonB (z + n - u) = Δ.photonB (z - u) := fun u => by
      rw [show z + n - u = (z - u) + n by ring, Δ.photonB_add_int]
    simp only [e1, e2]
  have hσshift : ∀ z (n : ℤ), σ (z + n) = σ z := fun z n => by
    simp only [hσ_def, hPshift]
  -- (a)
  have hA : ∀ z, Δ.photonB z = 0 → ∀ u, 0 < u → u ≤ ε →
      Δ.photonB (z + σ z * u) < 0 ∧ 0 < Δ.photonB (z - σ z * u) ∧
        0 < Δ.photonQ (z + σ z * u) ∧ 0 < Δ.photonQ (z - σ z * u) := by
    intro z hz u hu huε
    have hQ1 : 0 < Δ.photonQ (z + σ z * u) := hQW z hz _ (by
      rcases hσ1 z with h | h <;> rw [h] <;> simp [abs_of_pos hu] <;> linarith)
    have hQ2 : 0 < Δ.photonQ (z - σ z * u) := hQW z hz _ (by
      rcases hσ1 z with h | h <;> rw [h] <;> simp [abs_of_pos hu] <;> linarith)
    refine ⟨?_, ?_, hQ1, hQ2⟩ <;> by_cases hPz : P z
    · have : σ z = 1 := if_pos hPz
      rw [this, one_mul]; exact (hPz u hu (huε.trans hε1)).1
    · have : σ z = -1 := if_neg hPz
      rcases hW z hz with h | h
      · rw [this, neg_one_mul, ← sub_eq_add_neg]; exact (h u hu (huε.trans hε1)).2
      · exact absurd h hPz
    · have : σ z = 1 := if_pos hPz
      rw [this, one_mul]; exact (hPz u hu (huε.trans hε1)).2
    · have : σ z = -1 := if_neg hPz
      rcases hW z hz with h | h
      · rw [this, neg_one_mul, sub_neg_eq_add]; exact (h u hu (huε.trans hε1)).1
      · exact absurd h hPz
  -- (b)
  have hfract : ∀ s, Δ.E s = Δ.E (Int.fract s) ∧ Δ.photonB s = Δ.photonB (Int.fract s) ∧
      Δ.photonQ s = Δ.photonQ (Int.fract s) ∧ Δ.photonHt s = Δ.photonHt (Int.fract s) := by
    intro s
    have e : s = Int.fract s + ⌊s⌋ := (Int.fract_add_floor s).symm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> conv_lhs => rw [e]
    · exact Δ.periodic.add_int _ _
    · exact Δ.photonB_add_int _ _
    · exact Δ.photonQ_add_int _ _
    · exact Δ.photonHt_add_int _ _
  have hBc : ∀ s (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) → (t : ℝ) < δ →
      (BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.photonPart ↔
        Δ.photonB s < 0 ∧ (t : ℝ) = Δ.photonHt s) := by
    intro s t ht0 htδ
    have htπ2 : (t : ℝ) < Real.pi / 2 := htδ.trans hδπ
    rw [Δ.mem_photonPart_iff hp s t ht0 (by linarith [Real.pi_pos])]
    by_cases hQ : 0 < Δ.photonQ s
    · exact cos_mul_add_sin_mul_eq_zero_iff hQ ht0 htπ2
    · obtain ⟨-, hB', hQ', -⟩ := hfract s
      have hfar : ∀ z, Δ.photonB z = 0 → ε ≤ |Int.fract s - z| := by
        intro z hz
        by_contra hlt
        push Not at hlt
        exact hQ (hQ' ▸ hQW z hz _ (hlt.le.trans hε2))
      have hne := hbd _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hfar t ht0 htδ
      constructor
      · intro h; exact absurd (by rw [← hB', ← hQ']; exact h) hne
      · rintro ⟨hBn, hτ⟩; exact absurd (pos_of_eq_arctan hBn ht0 hτ) hQ
  -- (c)
  have hC : ∀ z, Δ.photonB z = 0 →
      IsClosedEmbedding (fun v : Icc (0 : ℝ) 1 => Δ.photonArc z (σ z) ε v) ∧
      IsEmbedding (fun v : Ico (0 : ℝ) 1 => Δ.photonArc z (σ z) ε v) ∧
      Δ.photonArc z (σ z) ε 0 = BiSusp.north L ∧
      ∀ v ∈ Ioc (0 : ℝ) 1, Δ.photonArc z (σ z) ε v ∈ Δ.suspStructure.photonPart ∧
        0 < BiSusp.ht (Δ.photonArc z (σ z) ε v) ∧
        BiSusp.ht (Δ.photonArc z (σ z) ε v) < Real.pi / 2 := fun z hz =>
    Δ.photonArc_spec hp hz (hσ1 z) hε (by linarith) (fun u hu hu' => (hA z hz u hu hu').1)
      (fun s hs => hQW z hz s (hs.trans hε2))
  -- `p̄` is a photon
  have hN : BiSusp.north L ∈ Δ.suspStructure.photonPart := by
    refine (SingularHSStructure.mem_photonPart_iff_of_mem_sing Δ.isApexLink_north.mem_sing).2
      fun L' _ C' hC' => ?_
    have hr := Δ.isApexLink_north.region_eq_all hC'
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with hb | hb
    · exact Or.inl (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
    · exact Or.inr (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
  -- the zeros are `ε`-separated
  have hnz : ∀ z, Δ.photonB z = 0 → ∀ u, 0 < u → u ≤ ε →
      Δ.photonB (z + u) ≠ 0 ∧ Δ.photonB (z - u) ≠ 0 := by
    intro z hz u hu hu'
    obtain ⟨h1, h2, -⟩ := hA z hz u hu hu'
    rcases hσ1 z with h | h <;> rw [h] at h1 h2
    · rw [one_mul] at h1 h2; exact ⟨h1.ne, h2.ne'⟩
    · rw [neg_one_mul, ← sub_eq_add_neg] at h1; rw [neg_one_mul, sub_neg_eq_add] at h2
      exact ⟨h2.ne', h1.ne⟩
  have hsep : ∀ z z', Δ.photonB z = 0 → Δ.photonB z' = 0 → |z' - z| < ε → z = z' := by
    intro z z' hz hz' hd
    by_contra hne
    have hu : 0 < |z' - z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    rcases le_or_gt 0 (z' - z) with h | h
    · rw [abs_of_nonneg h] at hu hd
      exact (hnz z hz _ hu hd.le).1 (by rw [add_sub_cancel]; exact hz')
    · rw [abs_of_neg h] at hu hd
      exact (hnz z hz _ hu hd.le).2 (by rw [sub_neg_eq_add, add_sub_cancel]; exact hz')
  refine ⟨δ, ε, σ, hδ, hδπ, hε, by linarith, hσ1, hA, hBc, hC, hN, ?_, ?_, ?_⟩
  · -- (d) near `p̄`
    ext q
    constructor
    · rintro ⟨hq, hph⟩
      refine ⟨hq, ?_⟩
      have hq' : BiSusp.ht q < δ := hq
      by_cases hqp : q ∈ BiSusp.poles L
      · rcases hqp with h | h
        · exact Or.inl (BiSusp.eq_north_of_ht h)
        · exfalso; rw [show BiSusp.ht q = Real.pi from h] at hq'
          linarith [Real.pi_gt_three]
      · right
        obtain ⟨σ', t, rfl⟩ := BiSusp.mk_surjective q
        obtain ⟨s₀, rfl⟩ := Δ.periodic.surjective σ'
        obtain ⟨ht0, -⟩ := BiSusp.notMem_poles_iff.1 hqp
        rw [BiSusp.ht_mk] at ht0 hq'
        obtain ⟨hEs, -, -, hτs⟩ := hfract s₀
        set s := Int.fract s₀
        have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₀, Int.fract_lt_one s₀⟩
        rw [hEs] at hph ⊢
        obtain ⟨hBs, htτ⟩ := (hBc s t ht0 hq').1 hph
        obtain ⟨z, hz, hzd⟩ : ∃ z, Δ.photonB z = 0 ∧ |s - z| < ε := by
          by_contra hno
          push Not at hno
          exact hbd s ⟨hsI.1, hsI.2.le⟩ hno t ht0 hq'
            ((Δ.mem_photonPart_iff hp s t ht0 (by linarith [Real.pi_gt_three])).1 hph)
        set u := |s - z|
        have hu : 0 < u := abs_pos.2 (sub_ne_zero.2 fun h => by rw [h] at hBs; linarith)
        have hseq : s = z + σ z * u := by
          obtain ⟨h1, h2, -⟩ := hA z hz u hu hzd.le
          have hc : s = z + u ∨ s = z - u := by
            rcases le_or_gt 0 (s - z) with h | h
            · left; simp only [u, abs_of_nonneg h]; ring
            · right; simp only [u, abs_of_neg h]; ring
          rcases hσ1 z with hs | hs <;> rw [hs] at h1 h2 ⊢ <;> rcases hc with hc | hc
          · rw [one_mul]; exact hc
          · rw [one_mul, ← hc] at h2; linarith
          · rw [neg_one_mul, sub_neg_eq_add, ← hc] at h2; linarith
          · rw [neg_one_mul, ← sub_eq_add_neg]; exact hc
        set z₀ := Int.fract z
        have hzz : z = z₀ + ⌊z⌋ := (Int.fract_add_floor z).symm
        have hz₀ : Δ.photonB z₀ = 0 := by rw [← Δ.photonB_add_int z₀ ⌊z⌋, ← hzz]; exact hz
        have hσz : σ z₀ = σ z := by rw [hzz, hσshift]
        refine mem_iUnion₂.2 ⟨z₀, ⟨⟨Int.fract_nonneg z, Int.fract_lt_one z⟩, hz₀⟩,
          ⟨u / ε, div_nonneg hu.le hε.le, (div_lt_one hε).2 hzd⟩, ?_⟩
        have harg : z₀ + σ z₀ * (ε * (u / ε)) + ⌊z⌋ = s := by
          rw [mul_div_cancel₀ _ hε.ne', hσz, hseq]; linarith [Int.fract_add_floor z]
        show BiSusp.mk (Δ.E (z₀ + σ z₀ * (ε * (u / ε))))
          (projIcc 0 Real.pi Real.pi_pos.le (Δ.photonHt (z₀ + σ z₀ * (ε * (u / ε))))) = _
        have hE' : Δ.E (z₀ + σ z₀ * (ε * (u / ε))) = Δ.E s := by
          rw [← harg, Δ.periodic.add_int]
        have hτ' : Δ.photonHt (z₀ + σ z₀ * (ε * (u / ε))) = Δ.photonHt s := by
          rw [← harg, Δ.photonHt_add_int]
        rw [hE', hτ', ← htτ, projIcc_val]
    · rintro ⟨hq, hmem⟩
      refine ⟨hq, ?_⟩
      rcases hmem with h | h
      · rw [mem_singleton_iff.1 h]; exact hN
      · obtain ⟨z, ⟨-, hz⟩, v, rfl⟩ := mem_iUnion₂.1 h
        obtain ⟨-, -, h0, hph⟩ := hC z hz
        rcases eq_or_lt_of_le v.2.1 with hv | hv
        · show Δ.photonArc z (σ z) ε v ∈ _
          rw [← hv, h0]; exact hN
        · exact (hph v ⟨hv, v.2.2.le⟩).1
  · -- (e) finitely many zeros
    refine Set.Finite.of_finite_image (f := fun z : ℝ => ⌊z / ε⌋)
      ((Set.finite_Icc (0 : ℤ) ⌊1 / ε⌋).subset ?_) ?_
    · rintro _ ⟨z, ⟨hzI, -⟩, rfl⟩
      exact ⟨Int.floor_nonneg.2 (div_nonneg hzI.1 hε.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right hzI.2.le hε.le)⟩
    · intro z hz z' hz' h
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
      rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at h1
      exact (hsep z' z hz'.2 hz.2 h1).symm
  · -- (f) the arcs of distinct zeros meet only at `p̄`
    intro z z' hzI hz'I hz hz' v hv v' hv' heq
    have hτv := (hC z hz).2.2.2 v hv
    simp only [photonArc, BiSusp.ht_mk] at hτv heq
    rcases BiSusp.mk_eq_mk.1 heq with ⟨hE, -⟩ | ⟨h0, -⟩ | ⟨hπ, -⟩
    · obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ hE
      have hz'' : Δ.photonB (z' - n) = 0 := by
        rw [← Δ.photonB_add_int (z' - n) n, sub_add_cancel]; exact hz'
      have habs : ∀ w, |σ w| = 1 := fun w => by rcases hσ1 w with h | h <;> rw [h] <;> norm_num
      have hd : |z' - n - z| ≤ 2 * ε := by
        have e : z' - n - z = σ z * (ε * v) - σ z' * (ε * v') := by linarith
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul (σ z), abs_mul (σ z'), habs, habs, one_mul, one_mul, abs_of_pos (mul_pos hε hv.1),
          abs_of_pos (mul_pos hε hv'.1)]
        nlinarith [hv.2, hv'.2]
      have hzz : z' - n = z := by
        by_contra hne
        have hu : 0 < |z' - n - z| := abs_pos.2 (sub_ne_zero.2 hne)
        rcases hW z hz with hw | hw <;> rcases le_or_gt 0 (z' - n - z) with hs | hs
        · have := (hw _ hu (hd.trans hε1')).1
          rw [abs_of_nonneg hs, add_sub_cancel] at this; linarith
        · have := (hw _ hu (hd.trans hε1')).2
          rw [abs_of_neg hs, sub_neg_eq_add, add_sub_cancel] at this; linarith
        · have := (hw _ hu (hd.trans hε1')).1
          rw [abs_of_nonneg hs, add_sub_cancel] at this; linarith
        · have := (hw _ hu (hd.trans hε1')).2
          rw [abs_of_neg hs, sub_neg_eq_add, add_sub_cancel] at this; linarith
      have h1 : (-1 : ℝ) < n := by linarith [hzI.1, hzI.2, hz'I.1, hz'I.2]
      have h2 : (n : ℝ) < 1 := by linarith [hzI.1, hzI.2, hz'I.1, hz'I.2]
      have : n = 0 := by
        have : (-1 : ℤ) < n := by exact_mod_cast h1
        have : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [this, Int.cast_zero, sub_zero] at hzz; exact hzz.symm
    · linarith [hτv.2.1]
    · linarith [hτv.2.2, Real.pi_pos]

/-! ## 4. Degree `≥ 1`: the zeros are the points over the tangent directions, `k` of them -/

/-- **The zeros of `B(p, w(·))` are the points developing onto a tangent direction.** -/
theorem photonB_eq_zero_iff (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (s : ℝ) :
    Δ.photonB s = 0 ↔ Δ.d s ∈ tangentDirs C.pt := by
  have h := nullPairing_dirOf C.pt hp (Δ.tpMk_vlift_ne s)
  rw [Δ.dirOf_vlift] at h
  have hn : ‖tpMk C.pt (Δ.vlift s)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (Δ.tpMk_vlift_ne s))
  show _ ↔ nullPairing C.pt (Δ.d s) = 0
  rw [h, mul_eq_zero, or_iff_right hn]; rfl

/-- **The number of photon arcs at `p̄` is the degree**: for a light-like circle of degree `k`
(type `.lightlike b c k`), `B(p, w(·))` has exactly `k` zeros in a period `[0, 1)`; they are the
`k` points of `L` developing onto one of the two tangent directions (`k/2` over each,
`GX.GammaLinkCircle.IsLiftedDev.ncard_chartFiber`). -/
theorem ncard_zeros_of_lightlike (Δ : C.DevData) {b c : Bool} {k : ℤ}
    (hC : C.HasType (.lightlike b c k)) :
    Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧
      (({z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard : ℕ) : ℤ) = k := by
  obtain ⟨hev, hk2⟩ := GammaLinkCircle.HasType.degree_even (Or.inr hC)
  obtain ⟨θ, hθ, E, D, f, h, ht⟩ := hC
  obtain ⟨hr, g, hg, hfg⟩ : HS.region C.pt = bdPiece b ∧ ∃ g : GTilde, (∃ x, g x = x) ∧
      f = GTilde.delta ^ k * g := by
    cases c
    · obtain ⟨hr, -, g, hg, -, hfg, -⟩ := ht; exact ⟨hr, g, hg, hfg⟩
    · obtain ⟨hr, -, g, hg, -, hfg, -⟩ := ht; exact ⟨hr, g, hg, hfg⟩
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
    cases b <;> exact (HS.mem_piece_iff_region.2 hr).1
  refine ⟨hp, ?_⟩
  obtain ⟨m, hm⟩ := hev
  set k' : ℕ := m.toNat
  have hk' : (k' : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k' := by omega
  have h' : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k' : ℤ) * g) := by
    have e : GTilde.delta ^ (2 * (k' : ℤ)) * g = f := by rw [hk', hfg, hm, two_mul]
    rw [e]; exact h
  set σ₀ := dirOf C.pt (jVec C.pt)
  have hT : tangentDirs C.pt = {σ₀, -σ₀} := tangentDirs_eq hp
  have h0 : ∀ σ ∈ tangentDirs C.pt, ∀ A : GammaP C.pt, A • σ = σ := fun σ hσ A =>
    smul_eq_of_null hp hσ A
  have hσ₀ : σ₀ ∈ tangentDirs C.pt := by rw [hT]; exact mem_insert _ _
  have hσ₁ : -σ₀ ∈ tangentDirs C.pt := by rw [hT]; exact mem_insert_of_mem _ rfl
  have n₀ := GammaLinkCircle.IsLiftedDev.ncard_chartFiber h' hk1 hg (h0 σ₀ hσ₀)
  have n₁ := GammaLinkCircle.IsLiftedDev.ncard_chartFiber h' hk1 hg (h0 (-σ₀) hσ₁)
  set T := C.chartFiber σ₀ ∪ C.chartFiber (-σ₀)
  have hdisj : Disjoint (C.chartFiber σ₀) (C.chartFiber (-σ₀)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact neg_ne_self_link C.pt σ₀ (h2.symm.trans h1)
  have hTn : T.ncard = 2 * k' := by
    rw [Set.ncard_union_eq hdisj (Set.finite_of_ncard_ne_zero (by omega))
      (Set.finite_of_ncard_ne_zero (by omega)), n₀, n₁]; ring
  have hfib : ∀ σ ∈ tangentDirs C.pt, ∀ s, Δ.d s = σ ↔ Δ.E s ∈ C.chartFiber σ := fun σ hσ s =>
    Set.ext_iff.1 (Δ.dev.preimage_chartFiber (h0 σ hσ)) s
  have hZT : {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = T.ncard := by
    refine Set.ncard_congr (fun z _ => Δ.E z) ?_ ?_ ?_
    · rintro z ⟨-, hz⟩
      have hd := (Δ.photonB_eq_zero_iff hp z).1 hz
      rw [hT] at hd
      rcases hd with hd | hd
      · exact Or.inl ((hfib σ₀ hσ₀ z).1 hd)
      · exact Or.inr ((hfib (-σ₀) hσ₁ z).1 hd)
    · rintro z z' ⟨hz, -⟩ ⟨hz', -⟩ he
      obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ he
      have h1 : (-1 : ℝ) < n := by linarith [hz.1, hz.2, hz'.1, hz'.2]
      have h2 : (n : ℝ) < 1 := by linarith [hz.1, hz.2, hz'.1, hz'.2]
      have : n = 0 := by
        have : (-1 : ℤ) < n := by exact_mod_cast h1
        have : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [this, Int.cast_zero, add_zero] at hn; exact hn.symm
    · intro x hx
      obtain ⟨s, rfl⟩ := Δ.periodic.surjective x
      have hE : Δ.E (Int.fract s) = Δ.E s := by
        conv_rhs => rw [← Int.fract_add_floor s]
        exact (Δ.periodic.add_int _ _).symm
      refine ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩, hE⟩
      rw [Δ.photonB_eq_zero_iff hp]
      rcases hx with hx | hx
      · rw [← hE] at hx; rw [(hfib σ₀ hσ₀ _).2 hx]; exact hσ₀
      · rw [← hE] at hx; rw [(hfib (-σ₀) hσ₁ _).2 hx]; exact hσ₁
  rw [hZT, hTn]; push_cast; rw [hk', hm]; ring

/-- **Two zeros: near `p̄` the photon part is an embedded open interval through `p̄`** (degree `2`,
the massless particle of `bbsrem:photon`, by `ncard_zeros_of_lightlike`): the two arcs glue at
`p̄` into an embedding of `]−1, 1[`, and near `p̄` the photon part is its image. -/
theorem photon_interval_of_ncard_two (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (h2 : {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = 2) :
    haveI := C.nonempty
    ∃ U ∈ 𝓝 (BiSusp.north L), ∃ ψ : Ioo (-1 : ℝ) 1 → BiSusp L, IsEmbedding ψ ∧
      ψ ⟨0, by norm_num, by norm_num⟩ = BiSusp.north L ∧
      U ∩ Δ.suspStructure.photonPart = U ∩ range ψ := by
  haveI := C.nonempty
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  obtain ⟨δ, ε, σ, hδ, -, -, -, -, -, -, hC, -, hD, -, hF⟩ := Δ.photon_arcs hp
  obtain ⟨z₁, z₂, hne, hZ⟩ := Set.ncard_eq_two.1 h2
  have hz₁ : z₁ ∈ Ico (0 : ℝ) 1 ∧ Δ.photonB z₁ = 0 := by
    have : z₁ ∈ {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0} := by rw [hZ]; exact mem_insert _ _
    exact this
  have hz₂ : z₂ ∈ Ico (0 : ℝ) 1 ∧ Δ.photonB z₂ = 0 := by
    have : z₂ ∈ {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0} := by
      rw [hZ]; exact mem_insert_of_mem _ rfl
    exact this
  obtain ⟨hc₁, -, h0₁, hph₁⟩ := hC z₁ hz₁.2
  obtain ⟨hc₂, -, h0₂, hph₂⟩ := hC z₂ hz₂.2
  set A₁ : ℝ → BiSusp L := fun v => Δ.photonArc z₁ (σ z₁) ε v
  set A₂ : ℝ → BiSusp L := fun v => Δ.photonArc z₂ (σ z₂) ε v
  have hA₁ : ContinuousOn A₁ (Icc 0 1) := continuousOn_iff_continuous_restrict.2 hc₁.continuous
  have hA₂ : ContinuousOn A₂ (Icc 0 1) := continuousOn_iff_continuous_restrict.2 hc₂.continuous
  classical
  set Ψ : Icc (-1 : ℝ) 1 → BiSusp L := fun x => if (0 : ℝ) ≤ x.1 then A₁ x.1 else A₂ (-x.1)
  have hΨc : Continuous Ψ := by
    refine continuous_if_le continuous_const continuous_subtype_val
      (hA₁.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2.2⟩)
      (hA₂.comp continuous_subtype_val.neg.continuousOn fun x (hx : x.1 ≤ 0) =>
        ⟨neg_nonneg.2 hx, by linarith [x.2.1]⟩) fun x hx => ?_
    show A₁ x.1 = A₂ (-x.1)
    rw [← hx, neg_zero]; exact h0₁.trans h0₂.symm
  have hpos₂ : ∀ v ∈ Ioc (0 : ℝ) 1, A₂ v ≠ BiSusp.north L := fun v hv h => by
    have := (hph₂ v hv).2.1
    rw [show A₂ v = Δ.photonArc z₂ (σ z₂) ε v from rfl] at h
    rw [h, show BiSusp.ht (BiSusp.north L) = 0 from rfl] at this; exact lt_irrefl 0 this
  have hpos₁ : ∀ v ∈ Ioc (0 : ℝ) 1, A₁ v ≠ BiSusp.north L := fun v hv h => by
    have := (hph₁ v hv).2.1
    rw [show A₁ v = Δ.photonArc z₁ (σ z₁) ε v from rfl] at h
    rw [h, show BiSusp.ht (BiSusp.north L) = 0 from rfl] at this; exact lt_irrefl 0 this
  have hmix : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Ioc (0 : ℝ) 1 → A₁ x ≠ A₂ y := by
    intro x y hx hy h
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0] at h; exact hpos₂ y hy (h.symm.trans h0₁)
    · exact hne (hF z₁ z₂ hz₁.1 hz₂.1 hz₁.2 hz₂.2 x ⟨h0, hx.2⟩ y hy h)
  have hΨi : Function.Injective Ψ := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [Ψ] at hxy
    by_cases hx0 : (0 : ℝ) ≤ x <;> by_cases hy0 : (0 : ℝ) ≤ y <;>
      simp only [hx0, hy0, if_true, if_false] at hxy
    · have := @hc₁.injective ⟨x, hx0, hx.2⟩ ⟨y, hy0, hy.2⟩ hxy
      have h' : x = y := congrArg Subtype.val this
      exact Subtype.ext h'
    · exact absurd hxy (hmix x (-y) ⟨hx0, hx.2⟩ ⟨by linarith, by linarith [hy.1]⟩)
    · exact absurd hxy.symm (hmix y (-x) ⟨hy0, hy.2⟩ ⟨by linarith, by linarith [hx.1]⟩)
    · have := @hc₂.injective ⟨-x, by linarith, by linarith [hx.1]⟩
        ⟨-y, by linarith, by linarith [hy.1]⟩ hxy
      have h' : -x = -y := congrArg Subtype.val this
      exact Subtype.ext (by simp only; linarith)
  have hΨ : IsClosedEmbedding Ψ := hΨc.isClosedEmbedding hΨi
  set ψ : Ioo (-1 : ℝ) 1 → BiSusp L := fun v => Ψ (inclusion Ioo_subset_Icc_self v)
  have hψ : IsEmbedding ψ := hΨ.isEmbedding.comp (IsEmbedding.inclusion Ioo_subset_Icc_self)
  have hψ0 : ψ ⟨0, by norm_num, by norm_num⟩ = BiSusp.north L := by
    show (if (0 : ℝ) ≤ 0 then A₁ 0 else A₂ (-0)) = _
    rw [if_pos le_rfl]; exact h0₁
  have hN0 : BiSusp.ht (BiSusp.north L) < δ := by
    rw [show BiSusp.ht (BiSusp.north L) = 0 from rfl]; exact hδ
  refine ⟨{q | BiSusp.ht q < δ},
    (isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds hN0, ψ, hψ, hψ0, ?_⟩
  rw [hD]
  congr 1
  rw [hZ, biUnion_insert, biUnion_singleton]
  ext q
  constructor
  · rintro (h | ⟨v, rfl⟩ | ⟨v, rfl⟩)
    · rw [mem_singleton_iff.1 h]; exact ⟨_, hψ0⟩
    · refine ⟨⟨v, by linarith [v.2.1], v.2.2⟩, ?_⟩
      show (if (0 : ℝ) ≤ v.1 then A₁ v.1 else A₂ (-v.1)) = _
      rw [if_pos v.2.1]
    · rcases eq_or_lt_of_le v.2.1 with h0 | h0
      · refine ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩
        rw [hψ0]; show _ = A₂ v.1; rw [← h0]; exact h0₂.symm
      · refine ⟨⟨-v.1, by linarith [v.2.2], by linarith⟩, ?_⟩
        show (if (0 : ℝ) ≤ -v.1 then A₁ (-v.1) else A₂ (- -v.1)) = _
        rw [if_neg (by linarith), neg_neg]
  · rintro ⟨⟨x, hx⟩, rfl⟩
    show (if (0 : ℝ) ≤ x then A₁ x else A₂ (-x)) ∈ _
    by_cases hx0 : (0 : ℝ) ≤ x
    · rw [if_pos hx0]; exact Or.inr (Or.inl ⟨⟨x, hx0, hx.2⟩, rfl⟩)
    · rw [if_neg hx0]
      exact Or.inr (Or.inr ⟨⟨-x, by linarith, by linarith [hx.1]⟩, rfl⟩)

/-- **The massless particle** (`bbsrem:photon`: a light-like singularity of degree `2`): at `p̄`
of a circle of type `.lightlike b c 2`, the photon part near `p̄` is an embedded open interval
through `p̄`, for every developing data. -/
theorem photon_interval_of_lightlike_two (Δ : C.DevData) {b c : Bool}
    (hC : C.HasType (.lightlike b c 2)) :
    haveI := C.nonempty
    ∃ U ∈ 𝓝 (BiSusp.north L), ∃ ψ : Ioo (-1 : ℝ) 1 → BiSusp L, IsEmbedding ψ ∧
      ψ ⟨0, by norm_num, by norm_num⟩ = BiSusp.north L ∧
      U ∩ Δ.suspStructure.photonPart = U ∩ range ψ := by
  obtain ⟨hp, hn⟩ := Δ.ncard_zeros_of_lightlike hC
  exact Δ.photon_interval_of_ncard_two hp (by exact_mod_cast hn)

/-- **In degree `≥ 1` the apex is not an isolated photon**: if `B(p, w(·))` has a zero (degree
`≥ 1`, `ncard_zeros_of_lightlike`), every neighbourhood of `p̄` contains a photon other than `p̄`
(the contrast with degree `0`, `GX.GammaLinkCircle.DevData.photonPart_isolated`). -/
theorem north_photon_not_isolated (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    {z : ℝ} (hz : Δ.photonB z = 0) :
    haveI := C.nonempty
    ∀ U ∈ 𝓝 (BiSusp.north L), ∃ q ∈ U ∩ Δ.suspStructure.photonPart, q ≠ BiSusp.north L := by
  haveI := C.nonempty
  intro U hU
  obtain ⟨δ, ε, σ, -, -, -, -, -, -, -, hC, -⟩ := Δ.photon_arcs hp
  obtain ⟨-, hemb, h0, hph⟩ := hC z hz
  set v : ℕ → Ico (0 : ℝ) 1 := fun n => ⟨1 / ((n : ℝ) + 1) / 2, by positivity, by
    rw [div_lt_one (by norm_num)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith⟩
  have hv : Tendsto v atTop (𝓝 ⟨0, le_rfl, one_pos⟩) := by
    refine tendsto_subtype_rng.2 ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    rwa [zero_div] at this
  have ht := (hemb.continuous.tendsto _).comp hv
  simp only [Function.comp_def] at ht
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (Filter.mem_of_superset hU subset_rfl)).exists
  have hvn : ((v n : Ico (0 : ℝ) 1) : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨(v n).2.1.lt_of_ne' (by
    simp only [v]; positivity), (v n).2.2⟩
  obtain ⟨hP, hpos, -⟩ := hph _ ⟨hvn.1, hvn.2.le⟩
  refine ⟨_, ⟨hn, hP⟩, fun h => ?_⟩
  rw [h] at hpos
  exact absurd hpos (by rw [show BiSusp.ht (BiSusp.north L) = 0 from rfl]; exact lt_irrefl 0)

end GammaLinkCircle.DevData

/-! ## 5. In every singular HS-structure -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **A point with a light-like link of degree `k ≥ 1` at `p̄` is a non-isolated photon**, in every
singular HS-structure (the « massless particle » of l.1868, `bbsrem:photon`): it is a photon, and
every neighbourhood contains another photon (a regular one, on one of the `k` arcs). -/
theorem IsApexLink.photon_not_isolated_of_lightlike {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) {b c : Bool} {k : ℤ}
    (hC : C.HasType (.lightlike b c k)) :
    x ∈ A.photonPart ∧ ∀ U ∈ 𝓝 x, ∃ y ∈ U ∩ A.photonPart, y ≠ x := by
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := id h
  haveI := C.nonempty
  obtain ⟨hp, hn⟩ := Δ.ncard_zeros_of_lightlike hC
  have hk2 := (GammaLinkCircle.HasType.degree_even (Or.inr hC)).2
  obtain ⟨z, -, hz⟩ := Set.nonempty_of_ncard_ne_zero
    (s := {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}) (by omega)
  have hph : x ∈ A.photonPart := by
    refine (mem_photonPart_iff_of_mem_sing h.mem_sing).2 fun L' _ C' hC' => ?_
    have hr := h.region_eq_all hC'
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with hb | hb
    · exact Or.inl (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
    · exact Or.inr (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
  refine ⟨hph, fun U hU => ?_⟩
  have hφx : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  have hV : φ '' (U ∩ φ.source) ∩ {q | BiSusp.ht q < 1} ∈ 𝓝 (BiSusp.north L) := by
    refine inter_mem ?_ ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds
      (show BiSusp.ht (BiSusp.north L) < 1 from by
        rw [show BiSusp.ht (BiSusp.north L) = 0 from rfl]; exact one_pos))
    rw [← hφx]
    exact φ.image_mem_nhds hxφ (inter_mem hU (φ.open_source.mem_nhds hxφ))
  obtain ⟨_, ⟨⟨⟨y, ⟨hyU, hyφ⟩, rfl⟩, hq1⟩, hqph⟩, hqN⟩ :=
    Δ.north_photon_not_isolated hp hz _ hV
  have hq1' : BiSusp.ht (φ y) < 1 := hq1
  have hqp : φ y ∉ BiSusp.poles L := by
    rintro (h' | h')
    · exact hqN (BiSusp.eq_north_of_ht h')
    · rw [show BiSusp.ht (φ y) = Real.pi from h'] at hq1'; linarith [Real.pi_gt_three]
  have hys : y ∉ A.sing := fun hs => hqp ((hφ.1 y hyφ).2 hs)
  refine ⟨y, ⟨hyU, ?_⟩, fun hyx => hqN (by rw [hyx, hφx])⟩
  refine (mem_photonPart_iff_of_notMem_sing hys).2 fun e he hye => ?_
  have hsupp : φ y ∈ support Δ.suspAtlas := by rw [Δ.support_suspAtlas]; exact hqp
  obtain ⟨e', he', hye'⟩ := mem_support.1 hsupp
  obtain ⟨g, hg⟩ := hφ.2 y hyφ hys e he hye e' he' hye'
  have hbd := (mem_photonPart_iff_of_notMem_sing (A := Δ.suspStructure) hqp).1 hqph e' he' hye'
  rw [hg.self_of_nhds] at hbd
  rcases hbd with hb | hb
  · exact Or.inl ((HS.smul_mem_piece_iff _).1 hb)
  · exact Or.inr ((HS.smul_mem_piece_iff _).1 hb)

end SingularHSStructure

/-! ## 6. Instance -/

/-- **Instance**: for each `b`, `c` and `k ≥ 1`, a light-like circle of type `.lightlike b c (2k)`
(degree `2k`) with developing data, at a light-like point, with exactly `2k` zeros of
`B(p, w(·))` in a period, hence `2k` photon arcs at `p̄`, which is a non-isolated photon. -/
theorem exists_lightlike_photon_arcs (b c : Bool) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.lightlike b c (2 * k)) ∧ Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧
      {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = 2 * k ∧
      ∀ U ∈ 𝓝 (@BiSusp.north L C.nonempty), ∃ q ∈ U ∩ Δ.suspStructure.photonPart,
        q ≠ @BiSusp.north L C.nonempty := by
  obtain ⟨p, hr, -⟩ := exists_cuspExtreme_hsSphere b
  obtain ⟨L, _, C, -, hC⟩ := exists_hasType_listed.2 b p hr c k hk
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨hp, hn⟩ := Δ.ncard_zeros_of_lightlike hC
  have hn' : {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = 2 * k := by exact_mod_cast hn
  obtain ⟨z, -, hz⟩ := Set.nonempty_of_ncard_ne_zero (s := {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0})
    (by omega)
  exact ⟨L, inferInstance, C, Δ, hC, hp, hn', Δ.north_photon_not_isolated hp hz⟩

/-- **Instance of the massless particle**: for each `b`, `c`, a circle of type `.lightlike b c 2`
with developing data; near `p̄` its photon part is an embedded open interval through `p̄`. -/
theorem exists_massless_photon_interval (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.lightlike b c 2) ∧
      ∃ U ∈ 𝓝 (@BiSusp.north L C.nonempty), ∃ ψ : Ioo (-1 : ℝ) 1 → BiSusp L, IsEmbedding ψ ∧
        ψ ⟨0, by norm_num, by norm_num⟩ = @BiSusp.north L C.nonempty ∧
        U ∩ Δ.suspStructure.photonPart = U ∩ range ψ := by
  obtain ⟨p, hr, -⟩ := exists_cuspExtreme_hsSphere b
  obtain ⟨L, _, C, -, hC⟩ := exists_hasType_listed.2 b p hr c 1 le_rfl
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hC' : C.HasType (.lightlike b c 2) := by simpa using hC
  exact ⟨L, inferInstance, C, Δ, hC', Δ.photon_interval_of_lightlike_two hC'⟩

end GX
