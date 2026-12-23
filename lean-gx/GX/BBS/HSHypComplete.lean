import GX.BBS.HSRegionFrontier
import GX.BBS.HSPhotonSides
import GX.BBS.HSTorusSwap
import GX.BBS.HSApexDegreeZero
import GX.BBS.HSHypExpDisc

/-!
# BBS § 5, research: the hyperbolic regions of compact closure are complete, along paths read in the charts

Target `T-bbs-hyp-complete` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N65 § 2,
step 0). `papers/bbs/legacy/labeled/colI_v1.tex` l.1933–1936. **No label is marked**: this text carries
no `\label`. 0 `sorry`, standard axioms only.

> Every component of the hyperbolic region has a compact closure in $\Sigma$. It follows easily that
> every hyperbolic region is a complete hyperbolic surface with cone singularities (corresponding to
> massive particles) and cusps (corresponding to extreme BTZ-like singularities) and that is of finite
> type, \textit{i.e.} homeomorphic to a compact surface without boundary with a finite set of points
> removed. (l.1933–1936)

## Main declarations (all proved)

`A : GX.SingularHSStructure M`, `H ∈ A.hypRegions b`, `ℍ²_b = HS.piece 2 (hypPiece b)`.

* **The forms of the theorem**, `A` a singular HS-surface, `closure H` compact:
  * `exists_limit`: a pair `(c, ℓ)` with `IsReadAlong A b H c ℓ` (the hypotheses of the target as
    first stated, in its order of quantifiers), `c` being constant near no `t ∈ [0, 1[`. Then `ℓ` converges at `1⁻` to a
    point `y ∈ H`; every chart `e` at `y` (there is one iff `y ∉ A.sing`) has one `G ∈ SO₀(1,2)` with
    `e (ℓ t) = G • c t` for `t < 1` near `1`, and `e y = G • c 1`.
  * `exists_limit_hsMap`: `ℓ = j ∘ c`, `j` an HS-map (`HypExpDisc.IsHSMap A S j`) on an open
    `S ⊆ HS²` with values in `H`, `c t ∈ S` for `t < 1`. **No condition on `c`** other
    than continuity and `c t ∈ ℍ²_b`; and `e ∘ j = G •` on a neighbourhood of `c t`, with one `G` for all `t < 1` near `1`.
  * `exists_limit_of_coherent`: both follow from this, for a pair `(c, ℓ)` with a coherent reading
    (`IsCoherentReading`: the elements `G` read in two charts at one point differ by the chart change,
    and persist).
  * `exists_limit_within`: the limit of `j` itself. `j` an HS-map on an open `S` with values in `H`,
    `X ∈ ℍ²_b ∩ closure S` with arbitrarily small open neighbourhoods `W` such that `W ∩ S` is
    connected: `j` has a limit `y ∈ H` at `X` within `S`, and at a regular `y` every chart `e` has one
    `G` with `e ∘ j = G •` on `S` near `X`, and `e y = G • X`. (`exists_concat`: infinitely many short
    paths make one path, to which `exists_limit_hsMap` applies.)
  * `exists_limit_horoball`: this for `S = horoball b p C`, `p` light-like, the points of `ℍ²_b` where
    `B(σ, p)²/(−Q(σ)) < C`, at every `X ∈ ℍ²_b` where this is `C`. The two conditions on `X` are proved:
    `mem_closure_horoball`, `exists_nhds_cone` with `convex_cone_horoball`.
* **Without a condition on `c` it is false**: `exists_path_without_limit b`: on `HS²`, `H = ℍ²_b`, a pair with
  `IsReadAlong` whose `ℓ` has no limit in `H`. `c` goes back and forth on a geodesic, by `1/(n+1)`, with a
  stop at each turn (`zig`); `ℓ` is the same path unfolded (`zag`, `zag_eq_zig`), and goes to infinity.
* **The model.** `coshSq σ τ = B(σ, τ)²/(Q(σ)Q(τ))`, invariant by `SO₀(1,2)` (`coshSq_smul`), `≥ 1` on
  time-like rays; `gaugeSq p v = B(p, v)²/(−Q(v))`; `gaugeSq_le`: for `Q(p) ≤ 0` the gauge at `p` changes
  between `σ` and `τ` by a factor at most `(√R + √(R − 1))²`, `R = coshSq σ τ` (the Gram identity).
* **Near an apex.** `NoEscape Δ δ`: a path of time-like points of the cone coordinates that starts at a
  small height does not reach the height `δ` at small hyperbolic distance. `noEscape_timelike`,
  `noEscape_null`: this holds for every small `δ`, at a time-like and at a light-like `p`, whatever the
  type of the link: the only distinction made is whether `B(p, w(·))` is negative, has a zero, or is
  positive (`photonB_cases`). `no_limit_null`: at a light-like apex, along a path whose height tends to
  `0`, `[cos t p + sin t w(s)]` has no limit in `ℍ²₊ ∪ ℍ²₋`.
* **From the model to `Σ`.** `ConeChart A y Δ φ`: a chart of a neighbourhood of `y` in `𝔢(L)`, for a
  singular `y` (`coneChart_of_link`) or a regular one (`exists_coneChart_of_regular`);
  `ConeChart.exists_lift`: there `ℓ` lifts to `[E (S r), T r]` with
  `[cos T p + sin T w(S)] = g • c` for one `g`. `ConeChart.tendsto`: convergence to a time-like apex;
  `ConeChart.no_cluster`: a photon, regular or singular, is not an accumulation point of `ℓ`;
  `tendsto_regular`: convergence to a regular point of `ℍ²(Σ)`.
* **Instances.** `instance_hs2 b`: `HS²`, `H = ℍ²_b`, `c = ℓ` a geodesic, regular limit; `instance_hsMap b`:
  the identity as an HS-map; `instance_suspension b hθ`: the suspension of an elliptic circle of any cone
  angle `θ > 0` at a point of `ℍ²_b`, `H` the region of `p̄`, `ℓ` a segment that ends at the singular
  point `p̄`. Every hypothesis of `exists_limit` is in the conclusion of the first and of the third;
  `instance_hs2` and `instance_hsMap` give every hypothesis of `exists_limit_hsMap`.
  `instance_horoball b`: the identity on a horodisc of `ℍ²_b`, and a point of its horocycle; with
  `instance_hs2`, every hypothesis of `exists_limit_horoball`, so of `exists_limit_within`.

## Hypothesis checklist

| the target as first stated / l.1933–1936 | here |
|---|---|
| `IsSingularHSSurface M A`, `H ∈ A.hypRegions b`, `closure H` compact | ✓ carried; `M` is not asked to be compact |
| `c` continuous on `[0, 1]`, values in `ℍ²_b`; `ℓ` continuous on `[0, 1[`, values in `H ∖ A.sing` | ✓ carried (`IsReadAlong`) |
| « for every `t` and every `e ∈ A.atlas` with `ℓ t ∈ e.source` there is `G` … near `t` » | ✓ carried (`IsReadAlong.reads`, `t′ → t` in `[0, 1[`) |
| (not in the target as first stated) | ⚠ **added** in `exists_limit`: `c` is constant near no `t ∈ [0, 1[` (`∃ᶠ t'`, `c t' ≠ c t`). Without it the statement is false (`exists_path_without_limit`). An injective `c` has it (`frequently_ne`). It is not a hypothesis of the form for HS-maps |
| no hypothesis on the cone angles, on the degrees of the photons, nor on closed causal curves | ✓ none; positivity (l.1862) is not used either |
| « $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface » (l.1862) | ⚠ weakened: only `closure H` is compact |

## SCOPE (disclosed)

* **(a) Completeness is along paths.** No distance on `H` is defined, and « complete » (l.1934) is not
  stated as the convergence of Cauchy sequences.
* **(b)** The rest of l.1933–1936 is not here: that the closure of a region is compact is a hypothesis
  (it holds when `M` is compact); the cusps, the cone singularities and the finite type are not stated.
* **(c)** With `c` constant on some interval, `exists_limit` says nothing. The condition is sufficient; it
  is not claimed to be the weakest one, and for a `c` of finite length nothing is claimed without it.
* **(d)** `exists_limit_hsMap` is along one path. The limit of `j` at `X` within `S` is
  `exists_limit_within`, under its condition on the neighbourhoods of `X`, sufficient and not claimed
  necessary. At a singular `y` no form of `j` near `X` is stated beyond the convergence.
* **(e)** That compactness of `closure H` is needed is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSRegionFrontier`, `GX.BBS.HSPhotonSides`, `GX.BBS.HSTorusSwap` and `GX.BBS.HSApexDegreeZero`;
lean-causal only through them (DEC-33). The notion of an HS-map and its elementary properties are those of
`GX.BBS.HSHypExpDisc`.
-/

noncomputable section

open Set Filter Topology GX

namespace GX.HypComplete

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The gauge at `p`, and the change of the gauge along a short path of `ℍ²` -/

section Model

variable {p σ τ : HS 2}

/-- `cosh²` of the hyperbolic distance of two time-like rays: `B(σ, τ)² / (Q(σ) Q(τ))`. -/
def coshSq (σ τ : HS 2) : ℝ :=
  Causal.Flat.minkB (σ : 𝕄) (τ : 𝕄) ^ 2 /
    (Causal.Flat.minkQ (σ : 𝕄) * Causal.Flat.minkQ (τ : 𝕄))

/-- The square of the gauge at `p` of a vector `v`: `B(p, v)² / (−Q(v))`. -/
def gaugeSq (p : HS 2) (v : 𝕄) : ℝ :=
  Causal.Flat.minkB (p : 𝕄) v ^ 2 / (-Causal.Flat.minkQ v)

theorem gaugeSq_smul (p : HS 2) {k : ℝ} (hk : k ≠ 0) (v : 𝕄) :
    gaugeSq p (k • v) = gaugeSq p v := by
  unfold gaugeSq
  rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_smul, mul_pow, ← mul_neg,
    mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

theorem gaugeSq_nonneg {v : 𝕄} (hv : Causal.Flat.minkQ v < 0) : 0 ≤ gaugeSq p v :=
  div_nonneg (sq_nonneg _) (by linarith)

theorem one_le_coshSq (hσ : Causal.Flat.minkQ (σ : 𝕄) < 0) (hτ : Causal.Flat.minkQ (τ : 𝕄) < 0) :
    1 ≤ coshSq σ τ := by
  rw [coshSq, one_le_div (mul_pos_of_neg_of_neg hσ hτ)]
  exact Causal.Flat.minkQ_mul_le_minkB_sq hσ

theorem coshSq_self (hσ : Causal.Flat.minkQ (σ : 𝕄) < 0) : coshSq σ σ = 1 := by
  rw [coshSq, ← Causal.Flat.minkQ_eq_minkB, sq, div_self (mul_pos_of_neg_of_neg hσ hσ).ne']

/-- `coshSq` is invariant by `SO₀(1,2)`. -/
theorem coshSq_smul (g : Causal.Flat.lorentz 2) (σ τ : HS 2) :
    coshSq (g • σ) (g • τ) = coshSq σ τ := by
  have hB := Causal.Flat.lorentz.minkB_apply g.2 (σ : 𝕄) (τ : 𝕄)
  have h1 := pow_pos (moveFactor_pos g σ) 2
  have h2 := pow_pos (moveFactor_pos g τ) 2
  unfold coshSq
  rw [PositiveEvery.minkQ_smul_eq, PositiveEvery.minkQ_smul_eq, coe_hs_smul, coe_hs_smul, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, hB]
  set a := ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) σ‖⁻¹
  set b := ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) τ‖⁻¹
  rw [show (a * (b * Causal.Flat.minkB (σ : 𝕄) τ)) ^ 2 =
    (a ^ 2 * b ^ 2) * Causal.Flat.minkB (σ : 𝕄) τ ^ 2 by ring,
    show a ^ 2 * Causal.Flat.minkQ (σ : 𝕄) * (b ^ 2 * Causal.Flat.minkQ (τ : 𝕄)) =
    (a ^ 2 * b ^ 2) * (Causal.Flat.minkQ (σ : 𝕄) * Causal.Flat.minkQ (τ : 𝕄)) by ring,
    mul_div_mul_left _ _ (mul_pos h1 h2).ne']

theorem continuousAt_coshSq (hσ : Causal.Flat.minkQ (σ : 𝕄) < 0)
    (hτ : Causal.Flat.minkQ (τ : 𝕄) < 0) :
    ContinuousAt (fun q : HS 2 × HS 2 => coshSq q.1 q.2) (σ, τ) := by
  have hQ : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  have hB : Continuous fun q : HS 2 × HS 2 => Causal.Flat.minkB (q.1 : 𝕄) (q.2 : 𝕄) := by
    simp only [Causal.Flat.minkB]; fun_prop
  exact (hB.pow 2).continuousAt.div ((hQ.comp continuous_fst).mul
    (hQ.comp continuous_snd)).continuousAt (mul_pos_of_neg_of_neg hσ hτ).ne'

/-- **The change of the gauge**: `β(τ) ≤ e^d β(σ)`, `d` the distance of `σ` and `τ`, for a gauge at
a time-like or light-like `p` (the Gram identity). -/
theorem gaugeSq_le (hp : Causal.Flat.minkQ (p : 𝕄) ≤ 0) (hσ : Causal.Flat.minkQ (σ : 𝕄) < 0)
    (hτ : Causal.Flat.minkQ (τ : 𝕄) < 0) :
    gaugeSq p τ ≤ (√(coshSq σ τ) + √(coshSq σ τ - 1)) ^ 2 * gaugeSq p σ := by
  have hR := one_le_coshSq hσ hτ
  have hG := vol3_sq_eq_neg_gram (p : 𝕄) (σ : 𝕄) (τ : 𝕄)
  have hG0 := sq_nonneg (vol3 (p : 𝕄) (σ : 𝕄) (τ : 𝕄))
  rw [hG] at hG0
  simp only [← Causal.Flat.minkQ_eq_minkB] at hG0
  set a := -Causal.Flat.minkQ (σ : 𝕄) with ha
  set b := -Causal.Flat.minkQ (τ : 𝕄) with hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hQa : Causal.Flat.minkQ (σ : 𝕄) = -a := by linarith
  have hQb : Causal.Flat.minkQ (τ : 𝕄) = -b := by linarith
  set R := coshSq σ τ with hRdef
  set β := Causal.Flat.minkB (σ : 𝕄) (τ : 𝕄) with hβ
  set u := Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) with hu
  set v := Causal.Flat.minkB (p : 𝕄) (τ : 𝕄) with hv
  set m := Causal.Flat.minkQ (p : 𝕄) with hm
  have hβR : β ^ 2 = R * (a * b) := by
    rw [hRdef, coshSq, hQa, hQb, ← hβ]; field_simp
  rw [hQa, hQb] at hG0
  -- `(√b u, √a v)`
  set x := √R with hx
  set y := √(R - 1) with hy
  have hx2 : x ^ 2 = R := Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 = R - 1 := Real.sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  set U := √b * |u| with hU
  set V := √a * |v| with hV
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := by positivity
  have hU2 : U ^ 2 = b * u ^ 2 := by rw [hU, mul_pow, Real.sq_sqrt hb0.le, sq_abs]
  have hV2 : V ^ 2 = a * v ^ 2 := by rw [hV, mul_pow, Real.sq_sqrt ha0.le, sq_abs]
  have hβa : |β * u * v| = x * U * V := by
    have h1 : |β| = x * (√a * √b) := by
      rw [← Real.sqrt_sq_eq_abs, hβR, Real.sqrt_mul (by linarith), Real.sqrt_mul ha0.le]
    rw [abs_mul, abs_mul, h1, hU, hV]; ring
  have h1 : V ^ 2 + U ^ 2 ≤ 2 * (x * U * V) + m * (a * b) * (R - 1) := by
    have := le_abs_self (-(β * u * v)); rw [abs_neg, hβa] at this
    have h2 : V ^ 2 + U ^ 2 + 2 * (β * u * v) - m * (a * b) * (R - 1) ≤ 0 := by
      rw [hU2, hV2]; nlinarith [hG0, hβR]
    linarith
  have h2 : (V - x * U) ^ 2 ≤ (y * U) ^ 2 := by
    have h3 : m * (a * b) * (R - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp (by positivity))
        (by linarith)
    have : (y * U) ^ 2 = (x ^ 2 - 1) * U ^ 2 := by rw [mul_pow, hy2, hx2]
    rw [this]; nlinarith
  have h4 : V ≤ (x + y) * U := by
    have h5 := (abs_le.1 (abs_le_of_sq_le_sq h2 (by positivity))).2
    linarith
  have h6 : V ^ 2 ≤ (x + y) ^ 2 * U ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hV0 h4 2
  unfold gaugeSq
  rw [hU2, hV2] at h6
  rw [← hv, ← hu, ← hb, ← ha, ← mul_div_assoc, div_le_div_iff₀ hb0 ha0]
  linarith

/-- The factor of `gaugeSq_le` is close to `1` when `coshSq` is. -/
theorem exists_factor {a b : ℝ} (hab : a < b) :
    ∃ κ : ℝ, 1 < κ ∧ ∀ R, 1 ≤ R → R < κ → (√R + √(R - 1)) ^ 2 * a < b := by
  have hc : Continuous fun R : ℝ => (√R + √(R - 1)) ^ 2 * a := by fun_prop
  have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), (√R + √(R - 1)) ^ 2 * a < b :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hab)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨1 + ε, by linarith, fun R h0 h2 => h (by rw [Real.dist_eq, abs_of_nonneg] <;> linarith)⟩

/-- **The gauge at a time-like `p` is minimal at `±p` only.** -/
theorem gaugeSq_gt (hp : Causal.Flat.minkQ (p : 𝕄) < 0) {v : 𝕄} (hv : Causal.Flat.minkQ v < 0)
    (hpv : tpMk p v ≠ 0) : -Causal.Flat.minkQ (p : 𝕄) < gaugeSq p v := by
  have hp' := hp.ne
  set t := Causal.Flat.minkB (p : 𝕄) v / Causal.Flat.minkQ (p : 𝕄) with ht
  set z := v - t • (p : 𝕄) with hz
  have hpz : Causal.Flat.minkB (p : 𝕄) z = 0 := by
    rw [hz, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right,
      ← Causal.Flat.minkQ_eq_minkB, ht]; field_simp; ring
  have hz0 : z ≠ 0 := fun h => hpv ((tpMk_eq_zero_iff p).2 ⟨t, sub_eq_zero.1 h⟩)
  have hzq := Causal.Flat.minkQ_pos_of_orth_timelike hp hpz hz0
  have e : v = z + t • (p : 𝕄) := by rw [hz]; abel
  have h1 : Causal.Flat.minkQ v = Causal.Flat.minkQ z +
      t ^ 2 * Causal.Flat.minkQ (p : 𝕄) := by
    conv_lhs => rw [e]
    rw [Causal.Flat.minkQ_add, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, hpz,
      Causal.Flat.minkQ_smul]; ring
  have h2 : Causal.Flat.minkB (p : 𝕄) v = t * Causal.Flat.minkQ (p : 𝕄) := by
    rw [ht]; field_simp
  rw [gaugeSq, lt_div_iff₀ (by linarith), h2]
  nlinarith [mul_pos_of_neg_of_neg hp (neg_lt_zero.2 hzq)]

end Model

/-! ## 2. Near an apex: the cone coordinates `(s, t)` -/

section Cone

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `𝔞(s, t) = [cos t p + sin t w(s)]`: the point of `HS²` read at `[E s, t] ∈ 𝔢(L)`. -/
def arc (Δ : C.DevData) (s t : ℝ) : HS 2 := arcPt C.pt (Δ.vlift s) t

/-- The gauge at `p` in the cone coordinates. -/
def coneGauge (Δ : C.DevData) (s t : ℝ) : ℝ := gaugeSq C.pt (arcVec C.pt (Δ.vlift s) t)

theorem gaugeSq_arc (Δ : C.DevData) (s t : ℝ) :
    gaugeSq C.pt (arc Δ s t : 𝕄) = coneGauge Δ s t := by
  have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) t
  rw [arc, arcPt, coe_rayNormalize _ hv, gaugeSq_smul _ (inv_ne_zero (norm_ne_zero_iff.2 hv))]
  rfl

theorem minkB_arcVec (Δ : C.DevData) (s t : ℝ) :
    Causal.Flat.minkB (C.pt : 𝕄) (arcVec C.pt (Δ.vlift s) t) =
      Real.cos t * Causal.Flat.minkQ (C.pt : 𝕄) + Real.sin t * Δ.photonB s := by
  rw [arcVec, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB]; rfl

theorem minkQ_arcVec (Δ : C.DevData) (s t : ℝ) :
    Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) =
      Real.cos t ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) +
        2 * (Real.cos t * Real.sin t * Δ.photonB s) + Real.sin t ^ 2 * Δ.photonQ s := by
  rw [arcVec, Causal.Flat.minkQ_add, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul]
  simp only [GammaLinkCircle.DevData.photonB, GammaLinkCircle.DevData.photonQ]
  ring

theorem minkQ_arc_neg_iff (Δ : C.DevData) (s t : ℝ) :
    Causal.Flat.minkQ (arc Δ s t : 𝕄) < 0 ↔
      Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) < 0 := by
  have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) t
  rw [arc, arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul]
  have : 0 < ‖arcVec C.pt (Δ.vlift s) t‖⁻¹ ^ 2 := by
    have := norm_pos_iff.2 hv; positivity
  exact ⟨fun h => neg_of_mul_neg_right h this.le, fun h => mul_neg_of_pos_of_neg this h⟩

theorem coneGauge_add_int (Δ : C.DevData) (s t : ℝ) (n : ℤ) :
    coneGauge Δ (s + n) t = coneGauge Δ s t := by
  unfold coneGauge gaugeSq
  rw [minkB_arcVec, minkB_arcVec, minkQ_arcVec, minkQ_arcVec, Δ.photonB_add_int, Δ.photonQ_add_int]

theorem tpMk_arcVec_ne (Δ : C.DevData) (s : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    tpMk C.pt (arcVec C.pt (Δ.vlift s) t) ≠ 0 := by
  rw [tpMk_arcVec]
  exact smul_ne_zero (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne' (Δ.tpMk_vlift_ne s)

/-- The values of a `1`-periodic family are taken on `[0, 1]`. -/
theorem exists_mem_Icc_of_periodic {V : ℝ → ℝ → ℝ} (per : ∀ s t (n : ℤ), V (s + n) t = V s t)
    (s : ℝ) : ∃ s' ∈ Icc (0 : ℝ) 1, ∀ t, V s t = V s' t :=
  ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun t => by
    rw [← per (Int.fract s) t ⌊s⌋, Int.fract_add_floor]⟩

/-- **Small near height `0`, uniformly.** -/
theorem level_small {V : ℝ → ℝ → ℝ} {v₀ δ : ℝ} (hδ : 0 < δ)
    (per : ∀ s t (n : ℤ), V (s + n) t = V s t)
    (hc : ContinuousOn (Function.uncurry V) (univ ×ˢ Icc 0 δ)) (h0 : ∀ s, V s 0 = v₀)
    {m : ℝ} (hm : v₀ < m) : ∃ η : ℝ, 0 < η ∧ ∀ s t, 0 ≤ t → t < η → V s t < m := by
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), s),
      V z.2 (projIcc 0 δ hδ.le z.1) < m := by
    intro s _
    have hcont : Continuous fun z : ℝ × ℝ => V z.2 (projIcc 0 δ hδ.le z.1) :=
      hc.comp_continuous (f := fun z : ℝ × ℝ => (z.2, ((projIcc 0 δ hδ.le z.1 : Icc 0 δ) : ℝ)))
        (continuous_snd.prodMk (continuous_subtype_val.comp
          (continuous_projIcc.comp continuous_fst))) fun z => ⟨trivial, Subtype.coe_prop _⟩
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    show V s (projIcc 0 δ hδ.le 0) < m
    rw [projIcc_left, h0]; exact hm
  have h := IsCompact.eventually_forall_of_forall_eventually
    (P := fun t s => V s (projIcc 0 δ hδ.le t) < m) isCompact_Icc hP
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min ε δ, lt_min hε hδ, fun s t ht0 ht => ?_⟩
  obtain ⟨s', hs', he⟩ := exists_mem_Icc_of_periodic per s
  have := h (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact ht.trans_le (min_le_left _ _)) s' hs'
  rw [projIcc_of_mem _ ⟨ht0, (ht.trans_le (min_le_right _ _)).le⟩] at this
  rw [he]; exact this

/-- **The levels of a gauge**: from a small height, a gauge multiplied by a factor close to `1` does
not reach its values at height `δ`. -/
theorem level_trap {V : ℝ → ℝ → ℝ} {v₀ δ : ℝ} (hδ : 0 < δ)
    (per : ∀ s t (n : ℤ), V (s + n) t = V s t)
    (hc : ContinuousOn (Function.uncurry V) (univ ×ˢ Icc 0 δ)) (h0 : ∀ s, V s 0 = v₀)
    (hlt : ∀ s, v₀ < V s δ) : ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 1 < κ ∧ ∀ s₁ s t₁ R, 0 ≤ t₁ → t₁ < η →
      1 ≤ R → R < κ → (√R + √(R - 1)) ^ 2 * V s₁ t₁ < V s δ := by
  have hcδ : ContinuousOn (fun s => V s δ) (Icc (0 : ℝ) 1) :=
    hc.comp (f := fun s => (s, δ)) (by fun_prop) fun s _ => ⟨trivial, hδ.le, le_rfl⟩
  obtain ⟨s₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcδ
  obtain ⟨m, hm0, hm1⟩ := exists_between (hlt s₀)
  obtain ⟨η, hη, hsm⟩ := level_small hδ per hc h0 hm0
  obtain ⟨κ, hκ, hf⟩ := exists_factor hm1
  refine ⟨η, hη, κ, hκ, fun s₁ s t₁ R ht0 ht hR hRκ => ?_⟩
  obtain ⟨s', hs', he⟩ := exists_mem_Icc_of_periodic per s
  calc (√R + √(R - 1)) ^ 2 * V s₁ t₁ ≤ (√R + √(R - 1)) ^ 2 * m :=
        mul_le_mul_of_nonneg_left (hsm s₁ t₁ ht0 ht).le (sq_nonneg _)
    _ < V s₀ δ := hf R hR hRκ
    _ ≤ V s' δ := hmin hs'
    _ = V s δ := (he δ).symm

/-- **No escape through the height `δ`**: along a path of time-like directions in the cone
coordinates, from a point of small height one does not reach, at small hyperbolic distance, the
height `δ`. -/
def NoEscape (Δ : C.DevData) (δ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 1 < κ ∧ ∀ S T : ℝ → ℝ, Continuous S →
    (∀ r, 0 < T r ∧ T r ≤ δ ∧ Causal.Flat.minkQ (arc Δ (S r) (T r) : 𝕄) < 0) →
    ∀ r₁ r₂, T r₁ < η → coshSq (arc Δ (S r₁) (T r₁)) (arc Δ (S r₂) (T r₂)) < κ → T r₂ ≠ δ

theorem noEscape_of_gauge {Δ : C.DevData} {v₀ δ : ℝ} (hp : Causal.Flat.minkQ (C.pt : 𝕄) ≤ 0)
    (hδ : 0 < δ) (hc : ContinuousOn (Function.uncurry (coneGauge Δ)) (univ ×ˢ Icc 0 δ))
    (h0 : ∀ s, coneGauge Δ s 0 = v₀) (hlt : ∀ s, v₀ < coneGauge Δ s δ) : NoEscape Δ δ := by
  obtain ⟨η, hη, κ, hκ, h⟩ := level_trap hδ (coneGauge_add_int Δ) hc h0 hlt
  refine ⟨η, hη, κ, hκ, fun S T _ hT r₁ r₂ h1 h2 he => ?_⟩
  have h3 := gaugeSq_le hp (hT r₁).2.2 (hT r₂).2.2
  rw [gaugeSq_arc, gaugeSq_arc] at h3
  have h4 := h (S r₁) (S r₂) (T r₁) _ (hT r₁).1.le h1
    (one_le_coshSq (hT r₁).2.2 (hT r₂).2.2) h2
  rw [he] at h3
  rw [he] at h4
  exact absurd h3 (not_le.2 h4)

/-- **At a time-like apex**: no escape through any small height. -/
theorem noEscape_timelike (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → NoEscape Δ δ := by
  have hQc : Continuous fun z : ℝ × ℝ =>
      Causal.Flat.minkQ (arcVec C.pt (Δ.vlift z.1) z.2) := by
    have h1 := Δ.continuous_photonB
    have h2 := Δ.continuous_photonQ
    simp only [minkQ_arcVec]; fun_prop
  obtain ⟨δ₀, hδ₀, hneg⟩ := level_small
    (V := fun s t => Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t)) one_pos
    (fun s t n => by simp only [minkQ_arcVec, Δ.photonB_add_int, Δ.photonQ_add_int])
    hQc.continuousOn (v₀ := Causal.Flat.minkQ (C.pt : 𝕄))
    (fun s => by simp only [minkQ_arcVec, Real.cos_zero, Real.sin_zero]; ring) hp
  refine ⟨min δ₀ Real.pi, lt_min hδ₀ Real.pi_pos, fun δ hδ hδ' => ?_⟩
  have h1 := hδ'.trans_le (min_le_left _ _)
  refine noEscape_of_gauge (v₀ := -Causal.Flat.minkQ (C.pt : 𝕄)) hp.le hδ ?_ (fun s => ?_)
    fun s => gaugeSq_gt hp (hneg s δ hδ.le h1)
      (tpMk_arcVec_ne Δ s hδ (hδ'.trans_le (min_le_right _ _)))
  · have hB : Continuous fun z : ℝ × ℝ =>
        Causal.Flat.minkB (C.pt : 𝕄) (arcVec C.pt (Δ.vlift z.1) z.2) := by
      have h1 := Δ.continuous_photonB
      simp only [minkB_arcVec]; fun_prop
    refine ContinuousOn.div (hB.pow 2).continuousOn hQc.neg.continuousOn fun z hz => ?_
    exact (neg_pos.2 (hneg z.1 z.2 hz.2.1 (hz.2.2.trans_lt h1))).ne'
  · unfold coneGauge gaugeSq
    rw [minkB_arcVec, minkQ_arcVec, Real.cos_zero, Real.sin_zero]
    rw [div_eq_iff (by simpa using hp.ne)]; ring

/-- The gauge at a light-like apex, `t ∈ [0, π[`. -/
theorem coneGauge_null (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (s : ℝ) {t : ℝ}
    (h0 : 0 ≤ t) (hπ : t < Real.pi) : coneGauge Δ s t =
      Real.sin t * Δ.photonB s ^ 2 / (-PhotonSides.lightF Δ.photonB Δ.photonQ s t) := by
  unfold coneGauge gaugeSq
  rw [minkB_arcVec, minkQ_arcVec, hp]
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · have hs := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    rw [PhotonSides.lightF, show (Real.cos t * 0 + Real.sin t * Δ.photonB s) ^ 2 =
      Real.sin t * (Real.sin t * Δ.photonB s ^ 2) by ring,
      show -(Real.cos t ^ 2 * 0 + 2 * (Real.cos t * Real.sin t * Δ.photonB s) +
        Real.sin t ^ 2 * Δ.photonQ s) = Real.sin t * -(2 * Real.cos t * Δ.photonB s +
          Real.sin t * Δ.photonQ s) by ring, mul_div_mul_left _ _ hs]

/-- **At a light-like apex whose directions are all on the hyperbolic side** (the cusps): the gauge
is continuous up to height `0`, where it vanishes, and positive above. -/
theorem coneGauge_cusp (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hB : ∀ s, Δ.photonB s < 0) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ →
      ContinuousOn (Function.uncurry (coneGauge Δ)) (univ ×ˢ Icc 0 δ) ∧
        (∀ s, coneGauge Δ s 0 = 0) ∧ ∀ s, 0 < coneGauge Δ s δ := by
  have cB := Δ.continuous_photonB
  have cQ := Δ.continuous_photonQ
  obtain ⟨h₀, hh0, hF⟩ := PhotonSides.exists_ht_neg_of_neg cB cQ Δ.photonB_add_int
    Δ.photonQ_add_int hB
  refine ⟨min h₀ Real.pi, lt_min hh0 Real.pi_pos, fun δ hδ hδ' => ?_⟩
  have hδ1 := hδ'.trans_le (min_le_left _ _)
  have hδ2 := hδ'.trans_le (min_le_right _ _)
  have hF' : ∀ s t, 0 ≤ t → t ≤ δ → PhotonSides.lightF Δ.photonB Δ.photonQ s t < 0 := by
    intro s t h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · have := hB s
      simp only [PhotonSides.lightF, Real.cos_zero, Real.sin_zero]; linarith
    · exact hF s t h0 (h1.trans_lt hδ1)
  refine ⟨?_, fun s => ?_, fun s => ?_⟩
  · refine ContinuousOn.congr (f := fun z : ℝ × ℝ => Real.sin z.2 * Δ.photonB z.1 ^ 2 /
      (-PhotonSides.lightF Δ.photonB Δ.photonQ z.1 z.2)) ?_
      fun z hz => coneGauge_null Δ hp z.1 hz.2.1 (hz.2.2.trans_lt hδ2)
    refine ContinuousOn.div (by fun_prop) (PhotonSides.continuous_lightF cB cQ).neg.continuousOn
      fun z hz => (neg_pos.2 (hF' _ _ hz.2.1 hz.2.2)).ne'
  · rw [coneGauge_null Δ hp s le_rfl Real.pi_pos, Real.sin_zero, zero_mul, zero_div]
  · rw [coneGauge_null Δ hp s hδ.le hδ2]
    have := Real.sin_pos_of_pos_of_lt_pi hδ hδ2
    have h1 := (hB s).ne
    exact div_pos (by positivity) (neg_pos.2 (hF' s δ hδ.le le_rfl))

/-- The sign of `B(p, w(·))`: always negative, or somewhere zero, or always positive. -/
theorem photonB_cases (Δ : C.DevData) :
    (∀ s, Δ.photonB s < 0) ∨ (∃ s, Δ.photonB s = 0) ∨ ∀ s, 0 < Δ.photonB s := by
  by_cases h0 : ∃ s, Δ.photonB s = 0
  · exact Or.inr (Or.inl h0)
  push Not at h0
  have key : ∀ s s', ¬ (Δ.photonB s < 0 ∧ 0 < Δ.photonB s') := fun s s' h => by
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge Δ.continuous_photonB
      ⟨s, h.1.le⟩ ⟨s', h.2.le⟩
    exact h0 u hu
  rcases lt_or_gt_of_ne (h0 0) with h | h
  · exact Or.inl fun s => lt_of_le_of_ne (not_lt.1 fun h' => key 0 s ⟨h, h'⟩) (h0 s)
  · exact Or.inr (Or.inr fun s => lt_of_le_of_ne (not_lt.1 fun h' => key s 0 ⟨h', h⟩) (h0 s).symm)

/-- A light-like apex: the time-like points of small height have `B(p, w(s)) < 0`. -/
theorem photonB_neg_of_minkQ_arc (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ s t, 0 < t → t < h₀ → Causal.Flat.minkQ (arc Δ s t : 𝕄) < 0 →
      Δ.photonB s < 0 := by
  have cB := Δ.continuous_photonB
  obtain ⟨h₀, hh0, h1, h⟩ := PhotonSides.exists_ht_pos cB Δ.continuous_photonQ
    (J := Icc 0 1 ∩ {s | 0 ≤ Δ.photonB s})
    (isCompact_Icc.inter_right (isClosed_le continuous_const cB)) fun s hs => ⟨hs.2, fun h =>
      minkQ_pos_of_minkB_eq_zero hp h (Δ.tpMk_vlift_ne s)⟩
  refine ⟨h₀, hh0, fun s t ht0 ht hq => ?_⟩
  by_contra hB
  push Not at hB
  have hfB : Δ.photonB (Int.fract s) = Δ.photonB s := by
    rw [← Δ.photonB_add_int (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  have hfQ : Δ.photonQ (Int.fract s) = Δ.photonQ s := by
    rw [← Δ.photonQ_add_int (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  have h2 := h (Int.fract s) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by
    show 0 ≤ Δ.photonB (Int.fract s); rw [hfB]; exact hB⟩ t ht0 ht
  rw [PhotonSides.lightF, hfB, hfQ] at h2
  rw [minkQ_arc_neg_iff, minkQ_arcVec, hp] at hq
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
  nlinarith [mul_pos hs h2]

/-- A path that avoids the zeros `s₀ + ℤ` stays between two of them. -/
theorem exists_mem_Icc_of_avoid {S : ℝ → ℝ} (hS : Continuous S) {s₀ : ℝ}
    (h : ∀ r, ∀ n : ℤ, S r ≠ s₀ + n) : ∃ n : ℤ, ∀ r, S r ∈ Icc (s₀ + n) (s₀ + n + 1) := by
  set n := ⌊S 0 - s₀⌋
  have h1 : s₀ + n ≤ S 0 := by have := Int.floor_le (S 0 - s₀); linarith
  have h2 : S 0 ≤ s₀ + n + 1 := by have := Int.lt_floor_add_one (S 0 - s₀); linarith
  refine ⟨n, fun r => ⟨?_, ?_⟩⟩
  · by_contra hr
    push Not at hr
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hS ⟨r, hr.le⟩ ⟨0, h1⟩
    exact h u n hu
  · by_contra hr
    push Not at hr
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hS ⟨0, h2⟩ ⟨r, hr.le⟩
    exact h u (n + 1) (by rw [hu]; push_cast; ring)

theorem arc_add_int (Δ : C.DevData) (s t : ℝ) (n : ℤ) :
    arc Δ (s + n) t = ((Δ.hol ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) • arc Δ s t := by
  rw [arc, arc, smul_arcPt _ _ (Δ.tpMk_vlift_ne s), Δ.vlift_add_int]

theorem continuous_arc (Δ : C.DevData) : Continuous fun z : ℝ × ℝ => arc Δ z.1 z.2 :=
  continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := fun q : 𝕄 × ℝ => arcPt C.pt q.1 q.2)
      (f := fun z : ℝ × ℝ => (Δ.vlift z.1, z.2)) (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne z.1) z.2)
      ((Δ.continuous_vlift.comp continuous_fst).prodMk continuous_snd).continuousAt

/-- **At a light-like apex with a direction tangent to `∂ℍ²`**: between two consecutive such
directions the points at bounded distance from a point near `p` are near `p`. -/
theorem noEscape_tangent (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {s₀ : ℝ}
    (hs₀ : Δ.photonB s₀ = 0) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → NoEscape Δ δ := by
  obtain ⟨h₀, hh0, hneg⟩ := photonB_neg_of_minkQ_arc Δ hp
  refine ⟨min h₀ Real.pi, lt_min hh0 Real.pi_pos, fun δ hδ hδ' => ?_⟩
  have hδ1 := hδ'.trans_le (min_le_left _ _)
  have hδ2 := hδ'.trans_le (min_le_right _ _)
  have cQ : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  have ca := continuous_arc Δ
  set J := Icc s₀ (s₀ + 1)
  set G : ℝ → ℝ × ℝ → ℝ := fun t₁ z => Causal.Flat.minkB (arc Δ z.1 t₁ : 𝕄) (arc Δ z.2 δ : 𝕄) ^ 2 -
    2 * (Causal.Flat.minkQ (arc Δ z.1 t₁ : 𝕄) * Causal.Flat.minkQ (arc Δ z.2 δ : 𝕄)) with hG
  have cG : Continuous fun q : ℝ × (ℝ × ℝ) => G q.1 q.2 := by
    have c1 : Continuous fun q : ℝ × (ℝ × ℝ) => arc Δ q.2.1 q.1 :=
      ca.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.2.1, q.1)) (by fun_prop)
    have c2 : Continuous fun q : ℝ × (ℝ × ℝ) => arc Δ q.2.2 δ :=
      ca.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.2.2, δ)) (by fun_prop)
    have c1' := continuous_subtype_val.comp c1
    have c2' := continuous_subtype_val.comp c2
    have cB : Continuous fun q : ℝ × (ℝ × ℝ) =>
        Causal.Flat.minkB (arc Δ q.2.1 q.1 : 𝕄) (arc Δ q.2.2 δ : 𝕄) := by
      simp only [Causal.Flat.minkB]
      exact ((continuous_fst.comp c1').mul (continuous_fst.comp c2')).neg.add
        ((continuous_snd.comp c1').inner (continuous_snd.comp c2'))
    exact (cB.pow 2).sub (continuous_const.mul ((cQ.comp c1).mul (cQ.comp c2)))
  have hK : IsCompact (J ×ˢ (J ∩ {s | Causal.Flat.minkQ (arc Δ s δ : 𝕄) ≤ 0})) :=
    isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_le
      (cQ.comp (ca.comp (f := fun s : ℝ => (s, δ)) (by fun_prop))) continuous_const))
  have hP : ∀ z ∈ J ×ˢ (J ∩ {s | Causal.Flat.minkQ (arc Δ s δ : 𝕄) ≤ 0}),
      ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 ((0 : ℝ), z), 0 < G q.1 q.2 := by
    rintro z ⟨-, -, hz⟩
    refine continuousAt_const.eventually_lt cG.continuousAt ?_
    have e : arc Δ z.1 0 = C.pt := arcPt_zero _ _
    show 0 < G 0 z
    simp only [hG, e, hp, zero_mul, mul_zero, sub_zero]
    refine sq_pos_iff.2 fun h => ?_
    have := minkQ_pos_of_minkB_eq_zero hp h
      (tpMk_arcPt_ne_zero C.pt (Δ.tpMk_vlift_ne z.2) hδ hδ2)
    exact absurd this (not_lt.2 hz)
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    (IsCompact.eventually_forall_of_forall_eventually (P := fun t z => 0 < G t z) hK hP)
  refine ⟨η, hη, 2, one_lt_two, fun S T hS hT r₁ r₂ h1 h2 he => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_Icc_of_avoid hS (s₀ := s₀) fun r n hrn => by
    have := hneg (S r) (T r) (hT r).1 ((hT r).2.1.trans_lt hδ1) (hT r).2.2
    rw [hrn, Δ.photonB_add_int, hs₀] at this
    exact lt_irrefl _ this
  have hsh : ∀ r t, arc Δ (S r) t =
      ((Δ.hol ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) • arc Δ (S r - n) t := fun r t => by
    rw [← arc_add_int, sub_add_cancel]
  have hJ : ∀ r, S r - n ∈ J := fun r => ⟨by linarith [(hn r).1], by linarith [(hn r).2]⟩
  have q1 := (hT r₁).2.2
  have q2 := (hT r₂).2.2
  rw [he] at h2 q2
  rw [hsh] at q1 q2
  rw [hsh r₁, hsh r₂, coshSq_smul] at h2
  rw [PositiveEvery.minkQ_smul_lt_zero_iff] at q1 q2
  have h3 := h (y := T r₁) (by rw [Real.dist_eq, sub_zero, abs_of_pos (hT r₁).1]; exact h1)
    (S r₁ - n, S r₂ - n) ⟨hJ r₁, hJ r₂, q2.le⟩
  rw [coshSq, div_lt_iff₀ (mul_pos_of_neg_of_neg q1 q2)] at h2
  simp only [hG] at h3
  linarith

/-- **At a light-like apex**: no escape through any small height, whatever the type of the link. -/
theorem noEscape_null (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → NoEscape Δ δ := by
  rcases photonB_cases Δ with hB | ⟨s₀, hs₀⟩ | hB
  · obtain ⟨δ₀, hδ₀, h⟩ := coneGauge_cusp Δ hp hB
    refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h δ hδ hδ'
    exact noEscape_of_gauge hp.le hδ h1 h2 h3
  · exact noEscape_tangent Δ hp hs₀
  · obtain ⟨h₀, hh0, h⟩ := photonB_neg_of_minkQ_arc Δ hp
    refine ⟨h₀, hh0, fun δ _ hδ' => ⟨1, one_pos, 2, one_lt_two, fun S T _ hT r₁ _ _ _ => ?_⟩⟩
    exact absurd (h _ _ (hT r₁).1 ((hT r₁).2.1.trans_lt hδ') (hT r₁).2.2) (hB _).not_gt

/-- **A light-like apex is at infinite distance**: a path of time-like directions in the cone
coordinates, whose height tends to `0` along a filter, has no limit in `ℍ²₊ ∪ ℍ²₋`. -/
theorem no_limit_null (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ S T : ℝ → ℝ, Continuous S →
      (∀ r, 0 < T r ∧ T r < δ₀ ∧ Causal.Flat.minkQ (arc Δ (S r) (T r) : 𝕄) < 0) →
      ∀ (l : Filter ℝ) [l.NeBot], Tendsto T l (𝓝 0) → ∀ σ : HS 2,
        Causal.Flat.minkQ (σ : 𝕄) < 0 → ¬ Tendsto (fun r => arc Δ (S r) (T r)) l (𝓝 σ) := by
  rcases photonB_cases Δ with hB | ⟨s₀, hs₀⟩ | hB
  · obtain ⟨δ₀, hδ₀, h⟩ := coneGauge_cusp Δ hp hB
    refine ⟨δ₀, hδ₀, fun S T _ hT l _ hTl σ hσ hlim => ?_⟩
    obtain ⟨h1, h2, -⟩ := h (δ₀ / 2) (by linarith) (by linarith)
    have hpos : 0 < gaugeSq C.pt (σ : 𝕄) := by
      refine div_pos (sq_pos_iff.2 fun h0 => ?_) (by linarith)
      rw [Causal.Flat.minkB_comm] at h0
      have := Causal.Flat.minkQ_pos_of_orth_timelike hσ h0 (raySphere_ne_zero _)
      rw [hp] at this
      exact lt_irrefl _ this
    have hcg : ContinuousAt (fun τ : HS 2 => gaugeSq C.pt (τ : 𝕄)) σ := by
      refine ContinuousAt.div (Continuous.continuousAt ?_) (Continuous.continuousAt ?_)
        (by linarith : (0 : ℝ) < -Causal.Flat.minkQ (σ : 𝕄)).ne'
      · simp only [Causal.Flat.minkB]; fun_prop
      · exact (Causal.Flat.continuous_minkQ.comp continuous_subtype_val).neg
    have h3 := hcg.tendsto.comp hlim
    obtain ⟨η, hη, hsm⟩ := level_small (by linarith : 0 < δ₀ / 2) (coneGauge_add_int Δ) h1 h2
      (half_pos hpos)
    obtain ⟨r, hr1, hr2⟩ := ((hTl.eventually (gt_mem_nhds hη)).and
      (h3.eventually (lt_mem_nhds (half_lt_self hpos)))).exists
    have := hsm (S r) (T r) (hT r).1.le hr1
    rw [← gaugeSq_arc] at this
    exact lt_asymm this hr2
  · obtain ⟨h₀, hh0, hneg⟩ := photonB_neg_of_minkQ_arc Δ hp
    refine ⟨h₀, hh0, fun S T hS hT l _ hTl σ hσ hlim => ?_⟩
    obtain ⟨n, hn⟩ := exists_mem_Icc_of_avoid hS (s₀ := s₀) fun r n hrn => by
      have := hneg (S r) (T r) (hT r).1 (hT r).2.1 (hT r).2.2
      rw [hrn, Δ.photonB_add_int, hs₀] at this
      exact lt_irrefl _ this
    have := tendsto_nhds_unique hlim (tendsto_arcPt_of_bounded Δ.continuous_vlift Δ.tpMk_vlift_ne
      (Eventually.of_forall hn) hTl)
    rw [this, hp] at hσ
    exact lt_irrefl _ hσ
  · obtain ⟨h₀, hh0, h⟩ := photonB_neg_of_minkQ_arc Δ hp
    refine ⟨h₀, hh0, fun S T _ hT l _ _ σ _ _ => ?_⟩
    exact absurd (h _ _ (hT 0).1 (hT 0).2.1 (hT 0).2.2) (hB _).not_gt

end Cone

/-! ## 3. A path of `Σ` read along a path of `HS²` -/

section Reading

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {c : ℝ → HS 2} {ℓ : ℝ → M}
  {K : ℝ → OpenPartialHomeomorph M (HS 2) → Causal.Flat.lorentz 2 → Prop}

/-- **A coherent reading of `ℓ` along `c`**: a relation `K t e G` (« near `t` the chart `e` reads `ℓ`
as `G • c`, and `G` is its value at `t` ») such that every chart has a value at every `t ∈ [0, 1[`,
a value stays one near `t`, and two charts with values `G`, `G′` at `t` differ near `ℓ t` by
`G′ G⁻¹`. -/
structure IsCoherentReading (A : SingularHSStructure M) (c : ℝ → HS 2) (ℓ : ℝ → M)
    (K : ℝ → OpenPartialHomeomorph M (HS 2) → Causal.Flat.lorentz 2 → Prop) : Prop where
  exists_value : ∀ t ∈ Ico (0 : ℝ) 1, ∀ e ∈ A.atlas, ℓ t ∈ e.source → ∃ G, K t e G
  eventually : ∀ t ∈ Ico (0 : ℝ) 1, ∀ e ∈ A.atlas, ℓ t ∈ e.source → ∀ G, K t e G →
    ∀ᶠ t' in 𝓝[Ico 0 1] t, e (ℓ t') = G • c t' ∧ K t' e G
  change : ∀ t ∈ Ico (0 : ℝ) 1, ∀ e ∈ A.atlas, ℓ t ∈ e.source → ∀ e' ∈ A.atlas, ℓ t ∈ e'.source →
    ∀ G G', K t e G → K t e' G' → ∀ᶠ y in 𝓝 (ℓ t), e' y = (G' * G⁻¹) • e y

/-- A value that exists everywhere, is unique and persists is constant. -/
theorem exists_const {X α : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    {P : X → α → Prop} (hex : ∀ x, ∃ a, P x a) (hun : ∀ x a a', P x a → P x a' → a = a')
    (hev : ∀ x a, P x a → ∀ᶠ x' in 𝓝 x, P x' a) : ∃ a, ∀ x, P x a := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ := hex x₀
  have hcl : IsClopen {x | P x a} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => hev x a hx⟩
    obtain ⟨a', ha'⟩ := hex x
    filter_upwards [hev x a' ha'] with x' h1 h2
    exact hx (hun x' a' a h1 h2 ▸ ha')
  have := hcl.eq_univ ⟨x₀, ha⟩
  exact ⟨a, fun x => show x ∈ {x | P x a} by rw [this]; trivial⟩

/-- Rigidity in a chart. -/
theorem eq_of_chart {X : Type*} [TopologicalSpace X] {e : OpenPartialHomeomorph X (HS 2)} {x : X}
    (hx : x ∈ e.source) {g h : Causal.Flat.lorentz 2} (hgh : ∀ᶠ y in 𝓝 x, g • e y = h • e y) :
    g = h := by
  obtain ⟨W, hWs, hW, hxW⟩ := eventually_nhds_iff.1 (hgh.and (e.open_source.mem_nhds hx))
  refine eq_of_eqOn (e.isOpen_image_of_subset_source hW fun y hy => (hWs y hy).2)
    ⟨e x, x, hxW, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hWs y hy).1

theorem IsCoherentReading.unique (hK : IsCoherentReading A c ℓ K) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hx : ℓ t ∈ e.source)
    {G G' : Causal.Flat.lorentz 2} (h : K t e G) (h' : K t e G') : G = G' := by
  have h1 := hK.change t ht e he hx e he hx G G' h h'
  have : (1 : Causal.Flat.lorentz 2) = G' * G⁻¹ :=
    eq_of_chart hx (h1.mono fun y hy => by rw [one_smul]; exact hy)
  rw [eq_comm, mul_inv_eq_one] at this
  exact this.symm

theorem IsCoherentReading.self (hK : IsCoherentReading A c ℓ K) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hx : ℓ t ∈ e.source)
    {G : Causal.Flat.lorentz 2} (h : K t e G) : e (ℓ t) = G • c t :=
  ((hK.eventually t ht e he hx G h).self_of_nhdsWithin ht).1

/-- **In one chart, one element.** -/
theorem IsCoherentReading.exists_one (hK : IsCoherentReading A c ℓ K) {I : Set ℝ}
    (hI : IsPreconnected I) (hne : I.Nonempty) (hI1 : I ⊆ Ico 0 1)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hx : ∀ t ∈ I, ℓ t ∈ e.source) :
    ∃ G, ∀ t ∈ I, K t e G := by
  haveI := hne.to_subtype
  haveI := Subtype.preconnectedSpace hI
  obtain ⟨G, hG⟩ := exists_const (X := I) (P := fun t G => K t e G)
    (fun t => hK.exists_value t (hI1 t.2) e he (hx t t.2))
    (fun t G G' h h' => hK.unique (hI1 t.2) he (hx t t.2) h h')
    (fun t G h => by
      have h1 := (hK.eventually t (hI1 t.2) e he (hx t t.2) G h).mono fun _ h => h.2
      have h2 : Tendsto (fun t' : I => (t' : ℝ)) (𝓝 t) (𝓝[Ico 0 1] (t : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall fun t' => hI1 t'.2⟩
      exact h2.eventually h1)
  exact ⟨G, fun t ht => hG ⟨t, ht⟩⟩

/-! ## 4. The lift to the cone coordinates near a point of `Σ` -/

/-- **A cone chart at `y`** (`y` singular or regular): `φ` carries a neighbourhood of `y` into
`𝔢(L)`, `y ↦ p̄`, and off the apices the charts of `A` and of `𝔢(L)` differ by `SO₀(1,2)`. -/
structure ConeChart (A : SingularHSStructure M) (y : M) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)) : Prop where
  mem_source : y ∈ φ.source
  ht_eq : BiSusp.ht (φ y) = 0
  reads : ∀ y' ∈ φ.source, φ y' ∉ BiSusp.poles L → ∀ e ∈ A.atlas, y' ∈ e.source →
    ∀ χ ∈ Δ.suspAtlas, φ y' ∈ χ.source →
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y'' in 𝓝 y', χ (φ y'') = g • e y''

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
  {φ : OpenPartialHomeomorph M (BiSusp L)} {y : M}

/-- Rigidity in the cone coordinates. -/
theorem eq_of_arc (Δ : C.DevData) {s : ℝ} {t : Icc (0 : ℝ) Real.pi} (h0 : 0 < (t : ℝ))
    (hπ : (t : ℝ) < Real.pi) {g h : Causal.Flat.lorentz 2}
    (hgh : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), g • arc Δ z.1 z.2 = h • arc Δ z.1 z.2) :
    g = h := by
  have hnp : BiSusp.mk (Δ.E s) t ∉ BiSusp.poles L := by
    rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ⟨h0, hπ⟩
  obtain ⟨χ, hχ, hq⟩ := mem_support.1
    (show BiSusp.mk (Δ.E s) t ∈ support Δ.suspAtlas by rw [Δ.support_suspAtlas]; exact hnp)
  obtain ⟨b, hb⟩ := Δ.eventually_chart_lift' (X := ℝ × Icc (0 : ℝ) Real.pi) (x₀ := (s, t)) hχ
    (ŝ := Prod.fst) continuous_fst (τ := Prod.snd) h0 hπ hq
  have hop : IsOpenMap (Prod.map Δ.E (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi)) :=
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  have hle : 𝓝 (BiSusp.mk (Δ.E s) t) ≤
      map (fun z : ℝ × Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E z.1) z.2) (𝓝 (s, t)) := by
    rw [← BiSusp.mk'_eq_mk (Δ.E s, t), BiSusp.nhds_mk (q := (Δ.E s, t)) ⟨trivial, h0, hπ⟩]
    calc map BiSusp.mk' (𝓝 (Δ.E s, t))
        ≤ map BiSusp.mk' (map (Prod.map Δ.E id) (𝓝 (s, t))) := map_mono (hop.nhds_le (s, t))
      _ = _ := by rw [map_map]; rfl
  have h1 : g * (b : Causal.Flat.lorentz 2)⁻¹ = h * (b : Causal.Flat.lorentz 2)⁻¹ := by
    refine eq_of_chart hq (hle ?_)
    show ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), _
    filter_upwards [hgh, hb] with z h1 h2
    rw [h2, mul_smul, mul_smul, inv_smul_smul]
    exact h1
  exact mul_right_cancel h1

/-- **The lift**: a path of `Σ` in a cone chart, off the apices, read along `c`, is
`[E (S r), T r]` with `𝔞(S r, T r) = g • c` for **one** `g ∈ SO₀(1,2)`. -/
theorem ConeChart.exists_lift (h : ConeChart A y Δ φ) (hK : IsCoherentReading A c ℓ K)
    (hℓ : ContinuousOn ℓ (Ico 0 1)) (hs : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∉ A.sing) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρ1 : ∀ r, ρ r ∈ Ico (0 : ℝ) 1) (hφ : ∀ r, ℓ (ρ r) ∈ φ.source)
    (hnp : ∀ r, φ (ℓ (ρ r)) ∉ BiSusp.poles L) :
    ∃ (S : ℝ → ℝ) (g : Causal.Flat.lorentz 2), Continuous S ∧
      ∀ r, arc Δ (S r) (BiSusp.ht (φ (ℓ (ρ r)))) = g • c (ρ r) := by
  have hℓρ : Continuous fun r => ℓ (ρ r) := hℓ.comp_continuous hρ hρ1
  have hZ : Continuous fun r => φ (ℓ (ρ r)) := φ.continuousOn.comp_continuous hℓρ hφ
  obtain ⟨S, τ, hS, hτ, hτ0, hZe⟩ := Δ.exists_lift_sheet hZ hnp
  set m : ℝ × Icc (0 : ℝ) Real.pi → BiSusp L := fun z => BiSusp.mk (Δ.E z.1) z.2 with hm
  have hmc : Continuous m := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk continuous_snd)
  have hsymm : ∀ r, Tendsto (fun z => φ.symm (m z)) (𝓝 (S r, τ r)) (𝓝 (ℓ (ρ r))) := fun r => by
    have h1 : φ.symm (m (S r, τ r)) = ℓ (ρ r) := by
      rw [hm]; show φ.symm (BiSusp.mk (Δ.E (S r)) (τ r)) = _
      rw [← hZe r, φ.left_inv (hφ r)]
    have h2 : m (S r, τ r) ∈ φ.target := by
      show BiSusp.mk (Δ.E (S r)) (τ r) ∈ _
      rw [← hZe r]; exact φ.map_source (hφ r)
    rw [← h1]
    exact (φ.continuousAt_symm h2).tendsto.comp hmc.continuousAt
  have htar : ∀ r, ∀ᶠ z in 𝓝 (S r, τ r), m z ∈ φ.target := fun r =>
    hmc.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (by
      show BiSusp.mk (Δ.E (S r)) (τ r) ∈ _
      rw [← hZe r]; exact φ.map_source (hφ r)))
  have key : ∃ g, ∀ r, ∃ e ∈ A.atlas, ℓ (ρ r) ∈ e.source ∧ ∃ G, K (ρ r) e G ∧
      ∀ᶠ z in 𝓝 (S r, τ r), e (φ.symm (m z)) = (G * g⁻¹) • arc Δ z.1 z.2 := by
    refine exists_const (X := ℝ) (P := fun r g => ∃ e ∈ A.atlas, ℓ (ρ r) ∈ e.source ∧
      ∃ G, K (ρ r) e G ∧ ∀ᶠ z in 𝓝 (S r, τ r), e (φ.symm (m z)) = (G * g⁻¹) • arc Δ z.1 z.2) ?_ ?_ ?_
    · intro r
      obtain ⟨e, he, hx⟩ := A.exists_chart (hs _ (hρ1 r))
      obtain ⟨G, hG⟩ := hK.exists_value _ (hρ1 r) e he hx
      obtain ⟨χ, hχ, hq⟩ := mem_support.1
        (show φ (ℓ (ρ r)) ∈ support Δ.suspAtlas by rw [Δ.support_suspAtlas]; exact hnp r)
      obtain ⟨a, ha⟩ := h.reads _ (hφ r) (hnp r) e he hx χ hχ hq
      rw [hZe r] at hq
      obtain ⟨b, hb⟩ := Δ.eventually_chart_lift' (X := ℝ × Icc (0 : ℝ) Real.pi) (x₀ := (S r, τ r)) hχ
        (ŝ := Prod.fst) continuous_fst (τ := Prod.snd) (hτ0 r).1 (hτ0 r).2 hq
      refine ⟨(b : Causal.Flat.lorentz 2)⁻¹ * a * G, e, he, hx, G, hG, ?_⟩
      filter_upwards [(hsymm r).eventually ha, hb, htar r] with z h1 h2 h3
      rw [φ.right_inv h3] at h1
      have h4 : a • e (φ.symm (m z)) = (b : Causal.Flat.lorentz 2) • arc Δ z.1 z.2 := h1.symm.trans h2
      rw [show G * ((b : Causal.Flat.lorentz 2)⁻¹ * a * G)⁻¹ = a⁻¹ * b by group, mul_smul, ← h4,
        inv_smul_smul]
    · rintro r g g' ⟨e, he, hx, G, hG, hz⟩ ⟨e', he', hx', G', hG', hz'⟩
      have hch := (hsymm r).eventually (hK.change _ (hρ1 r) e he hx e' he' hx' G G' hG hG')
      have : g⁻¹ = g'⁻¹ := by
        refine eq_of_arc Δ (s := S r) (hτ0 r).1 (hτ0 r).2 ?_
        filter_upwards [hz, hz', hch] with z h1 h2 h3
        rw [h1, h2, ← mul_smul, show G' * G⁻¹ * (G * g⁻¹) = G' * g⁻¹ by group, mul_smul, mul_smul] at h3
        exact (MulAction.injective G' h3).symm
      exact inv_injective this
    · rintro r g ⟨e, he, hx, G, hG, hz⟩
      have h1 : Tendsto ρ (𝓝 r) (𝓝[Ico 0 1] ρ r) :=
        tendsto_nhdsWithin_iff.2 ⟨hρ.continuousAt, Eventually.of_forall hρ1⟩
      filter_upwards [h1.eventually (hK.eventually _ (hρ1 r) e he hx G hG),
        hℓρ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx),
        (hS.prodMk hτ).continuousAt.eventually (eventually_eventually_nhds.2 hz)] with r' h2 h3 h4
      exact ⟨e, he, h3, G, h2.2, h4⟩
  obtain ⟨g, hg⟩ := key
  refine ⟨S, g, hS, fun r => ?_⟩
  obtain ⟨e, he, hx, G, hG, hz⟩ := hg r
  have h1 := hz.self_of_nhds
  rw [show φ.symm (m (S r, τ r)) = ℓ (ρ r) by
    show φ.symm (BiSusp.mk (Δ.E (S r)) (τ r)) = _
    rw [← hZe r, φ.left_inv (hφ r)], hK.self (hρ1 r) he hx hG, mul_smul] at h1
  have h2 := MulAction.injective G h1
  rw [h2, smul_inv_smul, hZe r, BiSusp.ht_mk]

/-! ## 5. The path stays near an accumulation point -/

/-- **The path stays below the height `δ`** from some time on, if it comes below a small height and
cannot reach the height `δ` from there. -/
theorem stay {N : Set M} (hN : IsOpen N) {θ : M → ℝ} (hθ : ContinuousOn θ N) {δ η κ : ℝ}
    (hcl : IsClosed (N ∩ {y | θ y ≤ δ})) (hℓ : ContinuousOn ℓ (Ico 0 1))
    (hacc : ∃ᶠ t in 𝓝[<] (1 : ℝ), ℓ t ∈ N ∧ θ (ℓ t) < min η δ)
    (hosc : ∀ᶠ t₁ in 𝓝[<] (1 : ℝ), ∀ t ∈ Ico t₁ 1, coshSq (c t₁) (c t) < κ)
    (key : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < 1 → (∀ t ∈ Icc t₁ t₂, ℓ t ∈ N ∧ θ (ℓ t) ≤ δ) →
      θ (ℓ t₁) < η → coshSq (c t₁) (c t₂) < κ → θ (ℓ t₂) ≠ δ) :
    ∃ t₁ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₁ 1, ℓ t ∈ N ∧ θ (ℓ t) < δ := by
  have h01 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 :=
    Ico_mem_nhdsLT zero_lt_one
  obtain ⟨t₁, ⟨hN1, hθ1⟩, hosc1, ht₁⟩ := (hacc.and_eventually (hosc.and h01)).exists
  refine ⟨t₁, ht₁, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, hbad⟩ := hcon
  have hW : IsOpen (N ∩ θ ⁻¹' Iio δ) := hθ.isOpen_inter_preimage hN isOpen_Iio
  have hsub : Icc t₁ u ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht₁.1.trans ht.1, ht.2.trans_lt hu.2⟩
  have hBc : IsCompact (Icc t₁ u ∩ ℓ ⁻¹' (N ∩ θ ⁻¹' Iio δ)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      ((hℓ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl) inter_subset_left
  obtain ⟨t₂, ⟨ht₂, hb₂⟩, hleast⟩ := hBc.exists_isLeast
    ⟨u, ⟨hu.1, le_rfl⟩, fun hw => absurd hw.2 (not_lt.2 (hbad hw.1))⟩
  have hgood : ∀ t ∈ Ico t₁ t₂, ℓ t ∈ N ∧ θ (ℓ t) < δ := fun t ht => by
    by_contra h
    exact absurd (hleast ⟨⟨ht.1, ht.2.le.trans ht₂.2⟩, h⟩) (not_le.2 ht.2)
  have hne : t₁ ≠ t₂ := fun h => hb₂ (h ▸ ⟨hN1, hθ1.trans_le (min_le_right _ _)⟩)
  have hlt := lt_of_le_of_ne ht₂.1 hne
  have hF : ℓ t₂ ∈ N ∩ {y | θ y ≤ δ} := by
    have h1 : ContinuousWithinAt ℓ (Ico t₁ t₂) t₂ :=
      (hℓ t₂ (hsub ht₂)).mono fun t ht => hsub ⟨ht.1, ht.2.le.trans ht₂.2⟩
    have h2 := h1.mem_closure (t := N ∩ {y | θ y ≤ δ})
      (by rw [closure_Ico hne]; exact ⟨hlt.le, le_rfl⟩)
      fun t ht => ⟨(hgood t ht).1, (hgood t ht).2.le⟩
    rwa [hcl.closure_eq] at h2
  have h3 : θ (ℓ t₂) = δ := le_antisymm hF.2 (not_lt.1 fun h => hb₂ ⟨hF.1, h⟩)
  refine key t₁ t₂ ht₁.1 ht₂.1 (hsub ht₂).2 (fun t ht => ?_) (hθ1.trans_le (min_le_left _ _))
    (hosc1 t₂ ⟨ht₂.1, (hsub ht₂).2⟩) h3
  rcases ht.2.lt_or_eq with h | rfl
  · exact ⟨(hgood t ⟨ht.1, h⟩).1, (hgood t ⟨ht.1, h⟩).2.le⟩
  · exact hF

/-- The hyperbolic oscillation of `c` on `[t, 1[` tends to `0`. -/
theorem eventually_osc (hc : ContinuousWithinAt c (Icc 0 1) 1)
    (hq : Causal.Flat.minkQ (c 1 : 𝕄) < 0) {κ : ℝ} (hκ : 1 < κ) :
    ∀ᶠ t₁ in 𝓝[<] (1 : ℝ), ∀ t ∈ Ico t₁ 1, coshSq (c t₁) (c t) < κ := by
  have h1 : ∀ᶠ z : HS 2 × HS 2 in 𝓝 (c 1, c 1), coshSq z.1 z.2 < κ :=
    (continuousAt_coshSq hq hq).eventually_lt continuousAt_const (by rw [coshSq_self hq]; exact hκ)
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, h2⟩ := Filter.mem_prod_self_iff.1 h1
  obtain ⟨a, ha, hUa⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' zero_lt_one).1
    (show c ⁻¹' U ∈ 𝓝[≤] (1 : ℝ) by
      rw [← nhdsWithin_Icc_eq_nhdsLE (zero_lt_one : (0 : ℝ) < 1)]; exact hc hU)
  filter_upwards [Ioo_mem_nhdsLT (show max a 0 < (1 : ℝ) from max_lt ha zero_lt_one)] with t₁ ht₁ t ht
  have h3 := (le_max_left a 0).trans_lt ht₁.1
  exact h2 (mk_mem_prod (hUa ⟨h3, ht₁.2.le⟩) (hUa ⟨h3.trans_le ht.1, ht.2.le⟩))

end Reading

/-! ## 6. Every point of `closure H` has a cone chart -/

section Charts

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {y : M}

/-- The chart of a link at `p̄` is a cone chart. -/
theorem coneChart_of_link {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hy : y ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ)
    (h0 : BiSusp.ht (φ y) = 0) : ConeChart A y Δ φ :=
  ⟨hy, h0, fun y' hy' hnp e he hye χ hχ hq =>
    hφ.2 y' hy' (fun hs => hnp ((hφ.1 y' hy').2 hs)) e he hye χ hχ hq⟩

/-- **A regular point has a cone chart**, through the regular link. -/
theorem exists_coneChart_of_regular {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    (hy : y ∈ e.source) : ∃ (Δ : (GammaLinkCircle.regular (e y)).DevData)
      (φ : OpenPartialHomeomorph M (BiSusp (Link (e y)))), ConeChart A y Δ φ := by
  obtain ⟨Δ⟩ := (GammaLinkCircle.regular (e y)).nonempty_devData
  haveI := (GammaLinkCircle.regular (e y)).nonempty
  obtain ⟨F, hFN, -, hF⟩ := Δ.regular_susp
  have hval : ∀ y', (e.trans F.symm.toOpenPartialHomeomorph) y' = F.symm (e y') := fun _ => rfl
  refine ⟨Δ, e.trans F.symm.toOpenPartialHomeomorph, by simpa using hy, ?_, ?_⟩
  · rw [hval, show F.symm (e y) = BiSusp.north (Link (e y)) from (F.symm_apply_eq).2 hFN.symm]; rfl
  · intro y' hy' _ e' he' hye' χ hχ hq
    have hye : y' ∈ e.source := by simpa using hy'
    obtain ⟨a, ha⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e' he' e he) hye' hye
    obtain ⟨g, hg⟩ := hF χ hχ _ hq
    have hc : ContinuousAt (e.trans F.symm.toOpenPartialHomeomorph) y' :=
      (e.trans F.symm.toOpenPartialHomeomorph).continuousAt hy'
    refine ⟨g⁻¹ * a, ?_⟩
    filter_upwards [ha, hc.eventually hg] with y'' h1 h2
    rw [hval, F.apply_symm_apply] at h2
    rw [mul_smul, ← h1, h2, hval, inv_smul_smul]

end Charts

/-! ## 7. The path near an accumulation point: apices and regular points -/

section Limit

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {c : ℝ → HS 2} {ℓ : ℝ → M}
  {K : ℝ → OpenPartialHomeomorph M (HS 2) → Causal.Flat.lorentz 2 → Prop} {y : M}

/-- A path that stays in every small neighbourhood `{θ < δ}` converges. -/
theorem tendsto_of_stay {N : Set M} {θ : M → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hb : ∀ U ∈ 𝓝 y, ∃ δ, 0 < δ ∧ ∀ y' ∈ N, θ y' < δ → y' ∈ U)
    (h : ∀ δ, 0 < δ → δ < δ₀ → ∃ t₁ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₁ 1, ℓ t ∈ N ∧ θ (ℓ t) < δ) :
    Tendsto ℓ (𝓝[<] 1) (𝓝 y) := by
  intro U hU
  obtain ⟨δ, hδ, hsub⟩ := hb U hU
  obtain ⟨t₁, ht₁, hs⟩ := h (min δ (δ₀ / 2)) (lt_min hδ (by linarith))
    ((min_le_right _ _).trans_lt (by linarith))
  show ∀ᶠ t in 𝓝[<] (1 : ℝ), ℓ t ∈ U
  filter_upwards [Ico_mem_nhdsLT ht₁.2] with t ht
  exact hsub _ (hs t ht).1 ((hs t ht).2.trans_le (min_le_left _ _))

section Cone

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
  {φ : OpenPartialHomeomorph M (BiSusp L)}

theorem ConeChart.notMem_poles (h : ConeChart A y Δ φ) {y' : M} (hy' : y' ∈ φ.source) (hne : y' ≠ y)
    (hπ : BiSusp.ht (φ y') < Real.pi) : φ y' ∉ BiSusp.poles L := by
  haveI := C.nonempty
  rintro (h0 | h0)
  · exact hne (φ.injOn hy' h.mem_source
      ((BiSusp.eq_north_of_ht h0).trans (BiSusp.eq_north_of_ht h.ht_eq).symm))
  · exact hπ.ne h0

/-- **Near an apex the path stays near it.** -/
theorem ConeChart.stay [T2Space M] (h : ConeChart A y Δ φ) (hK : IsCoherentReading A c ℓ K)
    (hc : ContinuousOn c (Icc 0 1)) (hq : ∀ t ∈ Icc (0 : ℝ) 1, Causal.Flat.minkQ (c t : 𝕄) < 0)
    (hℓ : ContinuousOn ℓ (Ico 0 1)) (hs : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∉ A.sing)
    (hne : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ≠ y) (hacc : MapClusterPt y (𝓝[<] 1) ℓ) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi) (hδt : {q : BiSusp L | BiSusp.ht q ≤ δ} ⊆ φ.target)
    (hno : NoEscape Δ δ) :
    ∃ t₁ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₁ 1, ℓ t ∈ φ.source ∧ BiSusp.ht (φ (ℓ t)) < δ := by
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  obtain ⟨η, hη, κ, hκ, hno⟩ := hno
  have hθ : ContinuousOn (fun y' => BiSusp.ht (φ y')) φ.source :=
    BiSusp.continuous_ht.comp_continuousOn φ.continuousOn
  have hcl : IsClosed (φ.source ∩ {y' | BiSusp.ht (φ y') ≤ δ}) := by
    have e : φ.source ∩ {y' | BiSusp.ht (φ y') ≤ δ} = φ.symm '' {q | BiSusp.ht q ≤ δ} := by
      ext y'
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨φ y', h2, φ.left_inv h1⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨φ.map_target (hδt hq), ?_⟩
        show BiSusp.ht (φ (φ.symm q)) ≤ δ
        rw [φ.right_inv (hδt hq)]; exact hq
    rw [e]
    exact ((isClosed_le BiSusp.continuous_ht continuous_const).isCompact.image_of_continuousOn
      (φ.continuousOn_symm.mono hδt)).isClosed
  have hU : φ.source ∩ (fun y' => BiSusp.ht (φ y')) ⁻¹' Iio (min η δ) ∈ 𝓝 y :=
    (hθ.isOpen_inter_preimage φ.open_source isOpen_Iio).mem_nhds
      ⟨h.mem_source, by show BiSusp.ht (φ y) < _; rw [h.ht_eq]; exact lt_min hη hδ⟩
  refine HypComplete.stay φ.open_source hθ hcl hℓ (hacc.frequently hU)
    (eventually_osc (hc 1 ⟨zero_le_one, le_rfl⟩) (hq 1 ⟨zero_le_one, le_rfl⟩) hκ) ?_
  intro t₁ t₂ h0 h12 h1 hin hη1 hosc
  set ρ : ℝ → ℝ := fun r => projIcc t₁ t₂ h12 r with hρ
  have hρI : ∀ r, ρ r ∈ Icc t₁ t₂ := fun r => Subtype.coe_prop _
  have hρ1 : ∀ r, ρ r ∈ Ico (0 : ℝ) 1 := fun r => ⟨h0.trans (hρI r).1, (hρI r).2.trans_lt h1⟩
  have hnp : ∀ r, φ (ℓ (ρ r)) ∉ BiSusp.poles L := fun r =>
    h.notMem_poles (hin _ (hρI r)).1 (hne _ (hρ1 r)) ((hin _ (hρI r)).2.trans_lt hδπ)
  obtain ⟨S, g, hS, hg⟩ := h.exists_lift hK hℓ hs
    (show Continuous ρ from continuous_subtype_val.comp continuous_projIcc) hρ1 (fun r => (hin _ (hρI r)).1) hnp
  have e1 : ρ t₁ = t₁ := by rw [hρ]; simp
  have e2 : ρ t₂ = t₂ := by rw [hρ]; simp
  have := hno S (fun r => BiSusp.ht (φ (ℓ (ρ r)))) hS (fun r =>
    ⟨(BiSusp.notMem_poles_iff.1 (hnp r)).1, (hin _ (hρI r)).2, by
      rw [hg r, PositiveEvery.minkQ_smul_lt_zero_iff]
      exact hq _ ⟨(hρ1 r).1, (hρ1 r).2.le⟩⟩) t₁ t₂ (by rw [e1]; exact hη1)
    (by rw [hg, hg, coshSq_smul, e1, e2]; exact hosc)
  rwa [e2] at this

/-- **At a time-like apex the path converges to the apex.** -/
theorem ConeChart.tendsto [T2Space M] (h : ConeChart A y Δ φ) (hK : IsCoherentReading A c ℓ K)
    (hc : ContinuousOn c (Icc 0 1)) (hq : ∀ t ∈ Icc (0 : ℝ) 1, Causal.Flat.minkQ (c t : 𝕄) < 0)
    (hℓ : ContinuousOn ℓ (Ico 0 1)) (hs : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∉ A.sing)
    (hne : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ≠ y) (hacc : MapClusterPt y (𝓝[<] 1) ℓ)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : Tendsto ℓ (𝓝[<] 1) (𝓝 y) := by
  haveI := C.nonempty
  have hN : φ y = BiSusp.north L := BiSusp.eq_north_of_ht h.ht_eq
  obtain ⟨δ₀, hδ₀, hno⟩ := noEscape_timelike Δ hp
  obtain ⟨δ₁, hδ₁, hδ₁π, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ.target)
    (by rw [← hN]; exact φ.open_target.mem_nhds (φ.map_source h.mem_source))
  refine tendsto_of_stay (N := φ.source) (θ := fun y' => BiSusp.ht (φ y')) (lt_min hδ₀ hδ₁)
    (fun U hU => ?_) fun δ hδ hδ' => ?_
  · obtain ⟨δ, hδ, -, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ '' (U ∩ φ.source)) (by
      rw [← hN]
      exact φ.image_mem_nhds h.mem_source (inter_mem hU (φ.open_source.mem_nhds h.mem_source)))
    refine ⟨δ, hδ, fun y' hy' hlt => ?_⟩
    obtain ⟨y'', hy'', he⟩ := hsub hlt
    rw [← φ.injOn hy''.2 hy' he]; exact hy''.1
  · have h1 := hδ'.trans_le (min_le_right _ _)
    exact h.stay hK hc hq hℓ hs hne hacc hδ (h1.trans hδ₁π) (fun q hq => hsub (hq.trans_lt h1))
      (hno δ hδ (hδ'.trans_le (min_le_left _ _)))

/-- **A photon is not an accumulation point.** -/
theorem ConeChart.no_cluster [T2Space M] (h : ConeChart A y Δ φ) (hK : IsCoherentReading A c ℓ K)
    (hc : ContinuousOn c (Icc 0 1)) (hq : ∀ t ∈ Icc (0 : ℝ) 1, Causal.Flat.minkQ (c t : 𝕄) < 0)
    (hℓ : ContinuousOn ℓ (Ico 0 1)) (hs : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∉ A.sing)
    (hne : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ≠ y) (hacc : MapClusterPt y (𝓝[<] 1) ℓ)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) : False := by
  haveI := C.nonempty
  have hN : φ y = BiSusp.north L := BiSusp.eq_north_of_ht h.ht_eq
  obtain ⟨δ₀, hδ₀, hno⟩ := noEscape_null Δ hp
  obtain ⟨δ₂, hδ₂, hnl⟩ := no_limit_null Δ hp
  obtain ⟨δ₁, hδ₁, hδ₁π, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ.target)
    (by rw [← hN]; exact φ.open_target.mem_nhds (φ.map_source h.mem_source))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  have h0 := hδ'.trans_le (min_le_left _ _)
  have h1 := hδ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := hδ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t₁, ht₁, hst⟩ := h.stay hK hc hq hℓ hs hne hacc hδ (h1.trans hδ₁π)
    (fun q hq => hsub (hq.trans_lt h1)) (hno δ hδ h0)
  -- a surjective parameter `ℝ → [t₁, 1[`
  have ht₁' : 0 < 1 - t₁ := by linarith [ht₁.2]
  set ρ : ℝ → ℝ := fun r => 1 - (1 - t₁) / (1 + |r|) with hρ
  have hpos : ∀ r : ℝ, 0 < 1 + |r| := fun r => by positivity
  have hρc : Continuous ρ :=
    continuous_const.sub (continuous_const.div (by fun_prop) fun r => (hpos r).ne')
  have hρI : ∀ r, ρ r ∈ Ico t₁ 1 := fun r => by
    have h3 : (1 - t₁) / (1 + |r|) ≤ 1 - t₁ :=
      div_le_self ht₁'.le (by linarith [abs_nonneg r])
    have h4 : 0 < (1 - t₁) / (1 + |r|) := div_pos ht₁' (hpos r)
    exact ⟨by simp only [hρ]; linarith, by simp only [hρ]; linarith⟩
  set u : ℝ → ℝ := fun t => (1 - t₁) / (1 - t) - 1 with hu
  have hρu : ∀ t ∈ Ico t₁ 1, ρ (u t) = t := fun t ht => by
    have h3 : 0 < 1 - t := by linarith [ht.2]
    have h4 : 0 ≤ u t := by
      simp only [hu]; rw [sub_nonneg, one_le_div h3]; linarith [ht.1]
    simp only [hρ]
    rw [abs_of_nonneg h4]
    simp only [hu]
    rw [add_sub_cancel, div_div_cancel₀ ht₁'.ne']; ring
  have hρ1 : ∀ r, ρ r ∈ Ico (0 : ℝ) 1 := fun r => ⟨ht₁.1.trans (hρI r).1, (hρI r).2⟩
  have hnp : ∀ r, φ (ℓ (ρ r)) ∉ BiSusp.poles L := fun r =>
    h.notMem_poles (hst _ (hρI r)).1 (hne _ (hρ1 r)) ((hst _ (hρI r)).2.trans (h1.trans hδ₁π))
  obtain ⟨S, g, hS, hg⟩ := h.exists_lift hK hℓ hs hρc hρ1 (fun r => (hst _ (hρI r)).1) hnp
  obtain ⟨F, hF, hFy⟩ := mapClusterPt_iff_ultrafilter.1 hacc
  have hF1 : ∀ᶠ t in (F : Filter ℝ), t ∈ Ico t₁ 1 := hF (Ico_mem_nhdsLT ht₁.2)
  refine hnl S (fun r => BiSusp.ht (φ (ℓ (ρ r)))) hS (fun r =>
    ⟨(BiSusp.notMem_poles_iff.1 (hnp r)).1, (hst _ (hρI r)).2.trans h2, by
      rw [hg r, PositiveEvery.minkQ_smul_lt_zero_iff]
      exact hq _ ⟨(hρ1 r).1, (hρ1 r).2.le⟩⟩) (map u F) ?_ (g • c 1) ?_ ?_
  · rw [tendsto_map'_iff]
    have h3 : Tendsto (fun t => BiSusp.ht (φ (ℓ t))) F (𝓝 0) := by
      exact ((BiSusp.continuous_ht.continuousAt.tendsto.comp
        (φ.continuousAt h.mem_source)).comp hFy).mono_right (congrArg 𝓝 h.ht_eq).le
    refine h3.congr' ?_
    filter_upwards [hF1] with t ht
    show _ = BiSusp.ht (φ (ℓ (ρ (u t))))
    rw [hρu t ht]
  · rw [PositiveEvery.minkQ_smul_lt_zero_iff]; exact hq 1 ⟨zero_le_one, le_rfl⟩
  · rw [tendsto_map'_iff]
    have h3 : Tendsto (fun t => g • c t) F (𝓝 (g • c 1)) := by
      refine ((continuous_const_smul g).tendsto (c 1)).comp ?_
      have h4 : Tendsto c (𝓝[Ico t₁ 1] 1) (𝓝 (c 1)) :=
        (hc 1 ⟨zero_le_one, le_rfl⟩).mono fun t ht => ⟨ht₁.1.trans ht.1, ht.2.le⟩
      refine h4.mono_left (le_inf (hF.trans nhdsWithin_le_nhds) (le_principal_iff.2 hF1))
    refine h3.congr' ?_
    filter_upwards [hF1] with t ht
    show _ = arc Δ (S (u t)) (BiSusp.ht (φ (ℓ (ρ (u t)))))
    rw [hg, hρu t ht]

end Cone

/-- The levels of the gauge around a regular time-like point. -/
theorem regular_trap {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 1 < κ ∧ ∀ σ τ : HS 2,
      Causal.Flat.minkQ (σ : 𝕄) < 0 → Causal.Flat.minkQ (τ : 𝕄) < 0 → dist σ p < η →
        coshSq σ τ < κ → dist τ p ≠ δ := by
  have cQ : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (cQ.continuousAt.eventually_lt
    continuousAt_const hp)
  have hcg : ∀ σ : HS 2, Causal.Flat.minkQ (σ : 𝕄) < 0 →
      ContinuousAt (fun τ : HS 2 => gaugeSq p (τ : 𝕄)) σ := fun σ hσ => by
    refine ContinuousAt.div (Continuous.continuousAt ?_) cQ.neg.continuousAt
      (by linarith : (0 : ℝ) < -Causal.Flat.minkQ (σ : 𝕄)).ne'
    simp only [Causal.Flat.minkB]; fun_prop
  have hself : gaugeSq p (p : 𝕄) = -Causal.Flat.minkQ (p : 𝕄) := by
    rw [gaugeSq, ← Causal.Flat.minkQ_eq_minkB, div_eq_iff (by linarith)]; ring
  have hd := dist_pos.2 (neg_ne_self_hs p)
  refine ⟨min ε (dist (-p) p), lt_min hε hd, fun δ hδ hδ' => ?_⟩
  have h1 := hδ'.trans_le (min_le_left _ _)
  have h2 := hδ'.trans_le (min_le_right _ _)
  have hgt : ∀ τ ∈ Metric.sphere p δ, -Causal.Flat.minkQ (p : 𝕄) < gaugeSq p (τ : 𝕄) := by
    intro τ hτ
    have hτ' : dist τ p = δ := hτ
    refine gaugeSq_gt hp (hball (by rw [hτ']; exact h1)) ((tpMk_ne_zero_iff p).2 ⟨?_, ?_⟩)
    · rintro rfl; rw [dist_self] at hτ'; exact hδ.ne hτ'
    · rintro rfl; exact h2.ne' hτ'
  obtain ⟨b, hb, hmin⟩ : ∃ b, -Causal.Flat.minkQ (p : 𝕄) < b ∧
      ∀ τ ∈ Metric.sphere p δ, b ≤ gaugeSq p (τ : 𝕄) := by
    rcases (Metric.sphere p δ).eq_empty_or_nonempty with he | hne
    · exact ⟨_, lt_add_one _, by simp [he]⟩
    · obtain ⟨τ₀, hτ₀, hmin⟩ := (isCompact_sphere p δ).exists_isMinOn hne
        (f := fun τ : HS 2 => gaugeSq p (τ : 𝕄)) fun τ hτ => (hcg τ (hball (by
          rw [show dist τ p = δ from hτ]; exact h1))).continuousWithinAt
      exact ⟨_, hgt τ₀ hτ₀, fun τ hτ => hmin hτ⟩
  obtain ⟨m, hm0, hm1⟩ := exists_between hb
  obtain ⟨κ, hκ, hf⟩ := exists_factor hm1
  obtain ⟨η, hη, hsm⟩ := Metric.eventually_nhds_iff.1 ((hcg p hp).eventually_lt
    continuousAt_const (by rw [hself]; exact hm0))
  refine ⟨η, hη, κ, hκ, fun σ τ hσ hτ h3 h4 h5 => ?_⟩
  have h6 := gaugeSq_le hp.le hσ hτ
  have h7 := hf _ (one_le_coshSq hσ hτ) h4
  have h8 := mul_le_mul_of_nonneg_left (hsm h3).le
    (sq_nonneg (√(coshSq σ τ) + √(coshSq σ τ - 1)))
  linarith [hmin τ h5]

/-- **At a regular point of `ℍ²(Σ)` the path converges.** -/
theorem tendsto_regular [T2Space M] (hK : IsCoherentReading A c ℓ K)
    (hc : ContinuousOn c (Icc 0 1)) (hq : ∀ t ∈ Icc (0 : ℝ) 1, Causal.Flat.minkQ (c t : 𝕄) < 0)
    (hℓ : ContinuousOn ℓ (Ico 0 1)) (hacc : MapClusterPt y (𝓝[<] 1) ℓ)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hy : y ∈ e.source)
    (hp : Causal.Flat.minkQ (e y : 𝕄) < 0) : Tendsto ℓ (𝓝[<] 1) (𝓝 y) := by
  obtain ⟨δ₀, hδ₀, htrap⟩ := regular_trap hp
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.1 e.open_target (e y) (e.map_source hy)
  have hθ : ContinuousOn (fun y' => dist (e y') (e y)) e.source :=
    (continuous_id.dist continuous_const).comp_continuousOn e.continuousOn
  refine tendsto_of_stay (N := e.source) (θ := fun y' => dist (e y') (e y)) (lt_min hδ₀ hδ₁)
    (fun U hU => ?_) fun δ hδ hδ' => ?_
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (e.image_mem_nhds hy (inter_mem hU (e.open_source.mem_nhds hy)))
    refine ⟨δ, hδ, fun y' hy' hlt => ?_⟩
    obtain ⟨y'', hy'', he⟩ := hsub hlt
    rw [← e.injOn hy''.2 hy' he]; exact hy''.1
  · obtain ⟨η, hη, κ, hκ, htr⟩ := htrap δ hδ (hδ'.trans_le (min_le_left _ _))
    have h1 := hδ'.trans_le (min_le_right _ _)
    have hbt : Metric.closedBall (e y) δ ⊆ e.target := fun σ hσ =>
      hsub ((Metric.mem_closedBall.1 hσ).trans_lt h1)
    have hcl : IsClosed (e.source ∩ {y' | dist (e y') (e y) ≤ δ}) := by
      have e' : e.source ∩ {y' | dist (e y') (e y) ≤ δ} =
          e.symm '' Metric.closedBall (e y) δ := by
        ext y'
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨e y', h2, e.left_inv h1⟩
        · rintro ⟨q, hq, rfl⟩
          refine ⟨e.map_target (hbt hq), ?_⟩
          show dist (e (e.symm q)) (e y) ≤ δ
          rw [e.right_inv (hbt hq)]; exact hq
      rw [e']
      exact ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hbt)).isClosed
    have hU : e.source ∩ (fun y' => dist (e y') (e y)) ⁻¹' Iio (min η δ) ∈ 𝓝 y :=
      (hθ.isOpen_inter_preimage e.open_source isOpen_Iio).mem_nhds
        ⟨hy, by show dist (e y) (e y) < _; rw [dist_self]; exact lt_min hη hδ⟩
    refine stay e.open_source hθ hcl hℓ (hacc.frequently hU)
      (eventually_osc (hc 1 ⟨zero_le_one, le_rfl⟩) (hq 1 ⟨zero_le_one, le_rfl⟩) hκ) ?_
    intro t₁ t₂ h0 h12 h1 hin hη1 hosc
    have hI : Icc t₁ t₂ ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨h0.trans ht.1, ht.2.trans_lt h1⟩
    obtain ⟨G, hG⟩ := hK.exists_one isPreconnected_Icc ⟨t₁, le_rfl, h12⟩ hI he
      fun t ht => (hin t ht).1
    have r1 : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, h12⟩
    have r2 : t₂ ∈ Icc t₁ t₂ := ⟨h12, le_rfl⟩
    have e1 := hK.self (hI r1) he (hin _ r1).1 (hG _ r1)
    have e2 := hK.self (hI r2) he (hin _ r2).1 (hG _ r2)
    refine htr (e (ℓ t₁)) (e (ℓ t₂)) ?_ ?_ hη1 (by rw [e1, e2, coshSq_smul]; exact hosc)
    · rw [e1, PositiveEvery.minkQ_smul_lt_zero_iff]; exact hq _ ⟨(hI r1).1, (hI r1).2.le⟩
    · rw [e2, PositiveEvery.minkQ_smul_lt_zero_iff]; exact hq _ ⟨(hI r2).1, (hI r2).2.le⟩

end Limit

/-! ## 8. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {b : Bool} {H : Set M}
  {c : ℝ → HS 2} {ℓ : ℝ → M}

/-- **The general form**: a path of `H ∖ 𝒮` with a coherent reading along `c` converges in `H`, and
near its limit, if regular, each chart reads it by one element. -/
theorem exists_limit_of_coherent {K : ℝ → OpenPartialHomeomorph M (HS 2) →
    Causal.Flat.lorentz 2 → Prop} (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hcpt : IsCompact (closure H)) (hc : ContinuousOn c (Icc 0 1))
    (hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ HS.piece 2 (hypPiece b)) (hℓ : ContinuousOn ℓ (Ico 0 1))
    (hℓH : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∈ H \ A.sing) (hK : IsCoherentReading A c ℓ K) :
    ∃ y ∈ H, Tendsto ℓ (𝓝[<] 1) (𝓝 y) ∧ ∀ e ∈ A.atlas, y ∈ e.source →
      ∃ G : Causal.Flat.lorentz 2, (∀ᶠ t in 𝓝[<] (1 : ℝ), K t e G ∧ e (ℓ t) = G • c t) ∧
        e y = G • c 1 := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, Causal.Flat.minkQ (c t : 𝕄) < 0 := fun t ht =>
    minkQ_lt_zero_of_mem_hypPiece (hcb t ht)
  have hs : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∉ A.sing := fun t ht => (hℓH t ht).2
  have hHh := PhotonSides.hypRegions_subset hH
  obtain ⟨y, hyc, hacc⟩ : ∃ y ∈ closure H, MapClusterPt y (𝓝[<] 1) ℓ := by
    refine hcpt (f := map ℓ (𝓝[<] (1 : ℝ))) (le_principal_iff.2 ?_)
    have : Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
    show ∀ᶠ t in 𝓝[<] (1 : ℝ), ℓ t ∈ closure H
    filter_upwards [this] with t ht using subset_closure (hℓH t ht).1
  have hphH : ∀ z ∈ A.photonPart, z ∉ H := fun z hz hzH => by
    refine hz (Or.inl ?_)
    have := hHh hzH
    cases b
    · exact Or.inr this
    · exact Or.inl this
  have hnoph : y ∉ A.photonPart := fun hph => by
    have hne : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ≠ y := fun t ht h => hphH y hph (h ▸ (hℓH t ht).1)
    by_cases hys : y ∈ A.sing
    · obtain ⟨L, _, C, hC⟩ := hA.hasApexLinks y hys
      have hp := hC.mem_photonPart_iff_minkQ.1 hph
      obtain ⟨Δ, φ, hyφ, hφ, h0⟩ := hC
      exact (coneChart_of_link hyφ hφ h0).no_cluster hK hc hq hℓ hs hne hacc hp
    · obtain ⟨e, he, hye⟩ := A.exists_chart hys
      obtain ⟨Δ, φ, hφ⟩ := exists_coneChart_of_regular he hye
      refine hφ.no_cluster hK hc hq hℓ hs hne hacc ((HS.minkQ_eq_zero_iff_mem_bd _).2 ?_)
      exact (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hys).1 hph e he hye
  have hyH : y ∈ H := by
    by_contra hyH
    refine hnoph (RegionFrontier.frontier_hypRegion_subset_photonPart hH ⟨hyc, fun h => hyH (interior_subset h)⟩)
  have hlim : Tendsto ℓ (𝓝[<] 1) (𝓝 y) := by
    rcases hHh hyH with hr | ⟨L, _, C, hC, hp⟩
    · obtain ⟨e, he, hye, hd⟩ := hr
      exact tendsto_regular hK hc hq hℓ hacc he hye (minkQ_lt_zero_of_mem_hypPiece hd)
    · have hys := hC.mem_sing
      obtain ⟨Δ, φ, hyφ, hφ, h0⟩ := hC
      exact (coneChart_of_link hyφ hφ h0).tendsto hK hc hq hℓ hs
        (fun t ht h => hs t ht (h ▸ hys)) hacc (minkQ_lt_zero_of_mem_hypPiece hp)
  refine ⟨y, hyH, hlim, fun e he hye => ?_⟩
  obtain ⟨a₀, ha₀, hae₀⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1
    (hlim (e.open_source.mem_nhds hye))
  obtain ⟨a, haa, ha⟩ := exists_between (show a₀ < 1 from ha₀)
  have hae : ∀ t ∈ Ico a 1, ℓ t ∈ e.source := fun t ht => hae₀ ⟨haa.trans_le ht.1, ht.2⟩
  have hI : Ico (max a 0) 1 ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨(le_max_right _ _).trans ht.1, ht.2⟩
  have hIe : ∀ t ∈ Ico (max a 0) 1, ℓ t ∈ e.source := fun t ht =>
    hae t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have hlt : max a 0 < (1 : ℝ) := max_lt ha zero_lt_one
  obtain ⟨G, hG⟩ := hK.exists_one isPreconnected_Ico ⟨_, le_rfl, hlt⟩ hI he hIe
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), K t e G ∧ e (ℓ t) = G • c t := by
    filter_upwards [Ico_mem_nhdsLT hlt] with t ht
    exact ⟨hG t ht, hK.self (hI ht) he (hIe t ht) (hG t ht)⟩
  refine ⟨G, hev, tendsto_nhds_unique ((e.continuousAt hye).tendsto.comp hlim) ?_⟩
  have h1 : Tendsto c (𝓝[<] 1) (𝓝 (c 1)) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT (zero_lt_one : (0 : ℝ) < 1)]
    exact (hc 1 ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self
  exact (((continuous_const_smul G).tendsto (c 1)).comp h1).congr' (hev.mono fun t h => h.2.symm)

/-- **The hypotheses on the pair of paths `(c, ℓ)`**, as the target first stated them: `c` is continuous
on `[0, 1]` with values in `ℍ²_b`; `ℓ` is continuous on `[0, 1[` with values in `H ∖ 𝒮`; near every
`t ∈ [0, 1[` every chart `e` of `A` at `ℓ t` reads `e (ℓ t′) = G • c t′`, `G ∈ SO₀(1,2)`. -/
structure IsReadAlong (A : SingularHSStructure M) (b : Bool) (H : Set M) (c : ℝ → HS 2)
    (ℓ : ℝ → M) : Prop where
  continuousOn_path : ContinuousOn c (Icc 0 1)
  mem_hyp : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ HS.piece 2 (hypPiece b)
  continuousOn_lift : ContinuousOn ℓ (Ico 0 1)
  mem_region : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∈ H \ A.sing
  reads : ∀ t ∈ Ico (0 : ℝ) 1, ∀ e ∈ A.atlas, ℓ t ∈ e.source →
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ t' in 𝓝[Ico 0 1] t, e (ℓ t') = G • c t'

/-- An element of `SO₀(1,2)` that fixes two different points of `ℍ²_b` is `1`. -/
theorem eq_one_of_fix_two {σ τ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b))
    (hτ : τ ∈ HS.piece 2 (hypPiece b)) (hne : σ ≠ τ) {h : Causal.Flat.lorentz 2} (h1 : h • σ = σ)
    (h2 : h • τ = τ) : h = 1 := by
  have key : ∀ σ : HS 2, σ ∈ HS.piece 2 (hypPiece b) → h • σ = σ → (h : 𝕄 ≃ₗ[ℝ] 𝕄) σ = σ := by
    intro σ hσ h1
    have hQ := minkQ_lt_zero_of_mem_hypPiece hσ
    have e1 := PositiveEvery.minkQ_smul_eq h σ
    have e2 := coe_hs_smul h σ
    rw [h1] at e1 e2
    have h0 := moveFactor_pos h σ
    have h3 : (‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) σ‖⁻¹) ^ 2 = 1 := by
      have : ((‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) σ‖⁻¹) ^ 2 - 1) * Causal.Flat.minkQ (σ : 𝕄) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hQ.ne
    have h4 : ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) σ‖⁻¹ = 1 := by
      rcases sq_eq_one_iff.1 h3 with h | h
      · exact h
      · linarith
    rw [h4, one_smul] at e2
    exact e2.symm
  refine eq_one_of_apply_eq_self_of_linearIndependent ?_ (key σ hσ h1) (key τ hτ h2)
  rw [LinearIndependent.pair_iff' (raySphere_ne_zero σ)]
  intro a ha
  have hn := congrArg norm ha
  rw [norm_smul, norm_raySphere, norm_raySphere, mul_one, Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).1 hn with rfl | rfl
  · exact hne (Subtype.ext (by rw [← ha, one_smul]))
  · have hτ' : τ = -σ := Subtype.ext (by rw [← ha, coe_neg_sphere, neg_one_smul])
    have h3 := HS.region_eq_of_mem hτ
    rw [hτ'] at h3
    cases b
    · have h4 : -σ ∈ HS.piece 2 .hypMinus := hτ' ▸ hτ
      have h5 := HS.region_eq_of_mem (HS.neg_mem_hypMinus_iff.1 h4)
      rw [HS.region_eq_of_mem hσ] at h5
      exact absurd h5 (by decide)
    · have h4 : -σ ∈ HS.piece 2 .hypMinus := HS.neg_mem_hypMinus_iff.2 hσ
      have h5 := HS.region_eq_of_mem h4
      rw [h3] at h5
      exact absurd h5 (by decide)

/-- If `c` is constant near no `t ∈ [0, 1[`, the readings are coherent. -/
theorem IsReadAlong.coherent (h : IsReadAlong A b H c ℓ)
    (hnc : ∀ t ∈ Ico (0 : ℝ) 1, ∃ᶠ t' in 𝓝[Ico 0 1] t, c t' ≠ c t) :
    IsCoherentReading A c ℓ fun t e G => ∀ᶠ t' in 𝓝[Ico 0 1] t, e (ℓ t') = G • c t' := by
  refine ⟨h.reads, fun t _ e _ _ G hG => ?_, fun t ht e he hx e' he' hx' G G' hG hG' => ?_⟩
  · exact hG.and (eventually_eventually_nhdsWithin.2 hG)
  · obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx hx'
    have h1 := ((h.continuousOn_lift t ht).eventually hg).and (hG.and hG')
    have h2 : ∀ᶠ t' in 𝓝[Ico 0 1] t, (G'⁻¹ * (g * G)) • c t' = c t' := by
      filter_upwards [h1] with t' ht'
      rw [mul_smul, mul_smul, ← ht'.2.1, ← ht'.1, ht'.2.2, inv_smul_smul]
    obtain ⟨t', hne, hf, ht'⟩ := ((hnc t ht).and_eventually
      (h2.and eventually_mem_nhdsWithin)).exists
    have := eq_one_of_fix_two (h.mem_hyp t' ⟨ht'.1, ht'.2.le⟩) (h.mem_hyp t ⟨ht.1, ht.2.le⟩) hne hf
      (h2.self_of_nhdsWithin ht)
    have hgG : g = G' * G⁻¹ := by
      rw [inv_mul_eq_one] at this
      rw [this]; group
    rw [← hgG]; exact hg

/-- **Completeness of a hyperbolic region of compact closure, along paths**: `A` a singular
HS-surface, `H` a hyperbolic region of sign `b` with compact closure, `(c, ℓ)` as in `IsReadAlong`,
**and `c` constant near no `t ∈ [0, 1[`**. Then `ℓ` converges at `1⁻` to a point `y` of `H`, and if
`y` is regular every chart `e` at `y` has `e (ℓ t) = G • c t` for `t < 1` near `1` and one `G`, and
`e y = G • c 1`. -/
theorem exists_limit (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hcpt : IsCompact (closure H)) (h : IsReadAlong A b H c ℓ)
    (hnc : ∀ t ∈ Ico (0 : ℝ) 1, ∃ᶠ t' in 𝓝[Ico 0 1] t, c t' ≠ c t) :
    ∃ y ∈ H, Tendsto ℓ (𝓝[<] 1) (𝓝 y) ∧ ∀ e ∈ A.atlas, y ∈ e.source →
      ∃ G : Causal.Flat.lorentz 2, (∀ᶠ t in 𝓝[<] (1 : ℝ), e (ℓ t) = G • c t) ∧ e y = G • c 1 := by
  obtain ⟨y, hy, hl, hr⟩ := exists_limit_of_coherent hA hH hcpt h.continuousOn_path h.mem_hyp
    h.continuousOn_lift h.mem_region (h.coherent hnc)
  refine ⟨y, hy, hl, fun e he hye => ?_⟩
  obtain ⟨G, hG, hG1⟩ := hr e he hye
  exact ⟨G, hG.mono fun t ht => ht.2, hG1⟩

/-- **Completeness, for an HS-map** (`HypExpDisc.IsHSMap`): `j` an HS-map on an open `S` with `j(S) ⊆ H`, `c` a path of
`ℍ²_b`, continuous on `[0, 1]`, with `c t ∈ S` for `t < 1`; no other condition on `c`. Then `j ∘ c`
converges at `1⁻` to a point `y` of `H`, and if `y` is regular every chart `e` at `y` has one `G` with
`e ∘ j = G •` near `c t`, for every `t < 1` near `1`, and `e y = G • c 1`. -/
theorem exists_limit_hsMap (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hcpt : IsCompact (closure H)) {j : HS 2 → M} {S : Set (HS 2)} (hS : IsOpen S)
    (hj : HypExpDisc.IsHSMap A S j) (hjH : MapsTo j S H) (hc : ContinuousOn c (Icc 0 1))
    (hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ HS.piece 2 (hypPiece b))
    (hcS : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ S) :
    ∃ y ∈ H, Tendsto (fun t => j (c t)) (𝓝[<] 1) (𝓝 y) ∧ ∀ e ∈ A.atlas, y ∈ e.source →
      ∃ G : Causal.Flat.lorentz 2,
        (∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ᶠ σ in 𝓝 (c t), e (j σ) = G • σ) ∧ e y = G • c 1 := by
  have hcI : ContinuousOn c (Ico 0 1) := hc.mono Ico_subset_Icc_self
  have hK : IsCoherentReading A c (fun t => j (c t)) fun t e G =>
      ∀ᶠ σ in 𝓝 (c t), e (j σ) = G • σ := by
    refine ⟨fun t ht e he hx => ?_, fun t ht e _ _ G hG => ?_, fun t ht e he hx e' he' hx' G G' hG
      hG' => ?_⟩
    · exact hj.reading hS (hcS t ht) he hx
    · have h1 := (hcI t ht).eventually (hG.and (eventually_eventually_nhds.2 hG))
      exact h1.mono fun t' h => ⟨h.1, h.2⟩
    · obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx hx'
      have h1 := (hj.continuousAt hS (hcS t ht)).eventually hg
      have h2 : g * G = G' := by
        refine HypExpDisc.lorentz_eq_of_eventually (σ := c t) ?_
        filter_upwards [h1, hG, hG'] with σ h3 h4 h5
        show (g * G) • σ = G' • σ
        rw [mul_smul, ← h4, ← h3, h5]
      rw [← h2, mul_inv_cancel_right]; exact hg
  obtain ⟨y, hy, hl, hr⟩ := exists_limit_of_coherent hA hH hcpt hc hcb
    (hj.1.comp hcI hcS) (fun t ht => ⟨hjH (hcS t ht), (hj.2 _ (hcS t ht)).1⟩) hK
  refine ⟨y, hy, hl, fun e he hye => ?_⟩
  obtain ⟨G, hG, hG1⟩ := hr e he hye
  exact ⟨G, hG.mono fun t ht => ht.1, hG1⟩

end Main

/-! ## 9. The statement without the condition on `c` is false -/

section Zigzag

/-- The point `(1, 0, 0)` of `ℍ²₊`, or its opposite. -/
def basePt (b : Bool) : HS 2 := cond b (HS.pole 2) (-HS.pole 2)

/-- The geodesic `u ↦ B_u o` of `ℍ²_b`, `B_u` the boosts along `x₂`. -/
def geo (b : Bool) (u : ℝ) : HS 2 := HS.boost (1 : Fin 2) u • basePt b

theorem basePt_mem (b : Bool) : basePt b ∈ HS.piece 2 (hypPiece b) := by
  cases b
  · exact HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus
  · exact HS.pole_mem_hypPlus

theorem geo_mem (b : Bool) (u : ℝ) : geo b u ∈ HS.piece 2 (hypPiece b) :=
  (HS.smul_mem_piece_iff _).2 (basePt_mem b)

/-- `B_a` translates the geodesic. -/
theorem geo_add (b : Bool) (a u : ℝ) : geo b (u + a) = HS.boost (1 : Fin 2) a • geo b u := by
  rw [geo, geo, ← mul_smul, ← boost_one_add, add_comm]

/-- The half-turn about `o` reverses the geodesic. -/
theorem geo_neg (b : Bool) (u : ℝ) : geo b (-u) = TorusSwap.rotPi • geo b u := by
  rw [geo, geo, TorusSwap.rotPi_smul_boost_smul]
  congr 1
  cases b
  · show -HS.pole 2 = TorusSwap.rotPi • -HS.pole 2
    rw [hs_smul_neg, TorusSwap.rotPi_smul_pole]
  · exact TorusSwap.rotPi_smul_pole.symm

theorem coe_geo (b : Bool) (u : ℝ) : ∃ ε : ℝ, ε ^ 2 = 1 ∧
    (basePt b : 𝕄) = mink3 ε 0 0 ∧
      (geo b u : 𝕄) = ‖mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)‖⁻¹ •
        mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε) := by
  have key : ∀ ε : ℝ, (basePt b : 𝕄) = mink3 ε 0 0 →
      (geo b u : 𝕄) = ‖mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)‖⁻¹ •
        mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε) := fun ε h => by
    rw [geo, coe_hs_smul, h, boost_one_mink3]
    simp
  have hp : (HS.pole 2 : 𝕄) = mink3 1 0 0 :=
    mink3_ext (by simp [HS.pole]) (by simp [HS.pole]) (by simp [HS.pole])
  cases b
  · refine ⟨-1, by norm_num, ?_, ?_⟩
    · show ((-HS.pole 2 : HS 2) : 𝕄) = _
      rw [coe_neg_sphere, hp]
      exact mink3_ext (by simp) (by simp) (by simp)
    · refine key _ ?_
      show ((-HS.pole 2 : HS 2) : 𝕄) = _
      rw [coe_neg_sphere, hp]
      exact mink3_ext (by simp) (by simp) (by simp)
  · exact ⟨1, by norm_num, hp, key _ hp⟩

theorem coshSq_geo (b : Bool) (u : ℝ) : coshSq (basePt b) (geo b u) = Real.cosh u ^ 2 := by
  obtain ⟨ε, hε, h1, h2⟩ := coe_geo b u
  have hv : mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε) ≠ 0 := fun h => by
    rw [h, smul_zero] at h2; exact raySphere_ne_zero _ h2
  have hc := Real.cosh_sq u
  unfold coshSq
  rw [h1, h2, Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_smul, mul_pow, mul_left_comm,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.2 hv)))]
  have hQ1 : Causal.Flat.minkQ (mink3 ε 0 0) = -1 := by
    rw [minkQ_two]; simp [hε]
  have hQ2 : Causal.Flat.minkQ (mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)) = -1 := by
    rw [minkQ_two]; simp; rw [mul_pow, mul_pow, hε, hc]; ring
  have hB : Causal.Flat.minkB (mink3 ε 0 0) (mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)) =
      -Real.cosh u := by
    rw [minkB_two]; simp; linear_combination Real.cosh u * hε
  rw [hQ1, hQ2, hB]; norm_num

theorem continuous_geo (b : Bool) : Continuous (geo b) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hε : ∃ ε : ℝ, ∀ u, (geo b u : 𝕄) = ‖mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)‖⁻¹ •
        mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε) := by
    obtain ⟨ε, -, h1, -⟩ := coe_geo b 0
    refine ⟨ε, fun u => ?_⟩
    obtain ⟨ε', -, h1', h2⟩ := coe_geo b u
    have : ε' = ε := by
      have := congrArg Prod.fst (h1'.symm.trans h1); simpa using this
    rw [← this]; exact h2
  obtain ⟨ε, hε⟩ := hε
  have hv : mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε) ≠ 0 := fun h => by
    have := hε u; rw [h, smul_zero] at this; exact raySphere_ne_zero _ this
  have hm : Continuous fun u : ℝ => mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε) :=
    continuous_mink3 (by fun_prop) continuous_const (by fun_prop)
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine ContinuousAt.congr (f := fun u => ‖mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)‖⁻¹ •
    mink3 (Real.cosh u * ε) 0 (Real.sinh u * ε)) ?_ (Eventually.of_forall fun u => (hε u).symm)
  exact (hm.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv)).smul hm.continuousAt

theorem geo_injective (b : Bool) : Function.Injective (geo b) := by
  intro u v h
  have h1 : geo b (u - v) = basePt b := by
    have h2 := geo_add b (-v) u
    rw [h, ← geo_add, add_neg_cancel, ← sub_eq_add_neg] at h2
    rw [h2, geo, boost_one_zero, one_smul]
  have h3 := coshSq_geo b (u - v)
  rw [h1, coshSq_self (minkQ_lt_zero_of_mem_hypPiece (basePt_mem b))] at h3
  have h4 : Real.cosh (u - v) = 1 := by nlinarith [Real.one_le_cosh (u - v)]
  by_contra hne
  exact (Real.one_lt_cosh.2 (sub_ne_zero.2 hne)).ne' h4

/-- A path going to infinity on the geodesic has no limit in `ℍ²₊ ∪ ℍ²₋`. -/
theorem geo_no_limit (b : Bool) {f : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] (hf : Tendsto f l atTop)
    {y : HS 2} (hy : Causal.Flat.minkQ (y : 𝕄) < 0) : ¬ Tendsto (fun t => geo b (f t)) l (𝓝 y) := by
  intro h
  have h1 : Tendsto (fun t => coshSq (basePt b) (geo b (f t))) l (𝓝 (coshSq (basePt b) y)) :=
    (continuousAt_coshSq (minkQ_lt_zero_of_mem_hypPiece (basePt_mem b)) hy).tendsto.comp
      (f := fun t => (basePt b, geo b (f t))) (tendsto_const_nhds.prodMk_nhds h)
  simp only [coshSq_geo] at h1
  refine not_tendsto_nhds_of_tendsto_atTop ?_ _ h1
  refine tendsto_atTop_mono (fun t => ?_) hf
  have h2 := Real.one_le_cosh (f t)
  have h3 : f t ≤ Real.cosh (f t) := by
    rw [← Real.cosh_abs]
    exact (le_abs_self _).trans ((Real.self_le_sinh_iff.2 (abs_nonneg _)).trans
      (Real.sinh_lt_cosh _).le)
  nlinarith

/-- `v ↦ min(1, max(0, v))`. -/
def ramp (v : ℝ) : ℝ := max 0 (min 1 v)

theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop
theorem ramp_nonneg (v : ℝ) : 0 ≤ ramp v := le_max_left _ _
theorem ramp_le_one (v : ℝ) : ramp v ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem ramp_of_nonpos {v : ℝ} (h : v ≤ 0) : ramp v = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem ramp_of_one_le {v : ℝ} (h : 1 ≤ v) : ramp v = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem ramp_mono : Monotone ramp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

/-- `2 (1 + 1/2 + ⋯ + 1/n)`. -/
def harm (n : ℕ) : ℝ := 2 * ∑ m ∈ Finset.range n, 1 / ((m : ℝ) + 1)

/-- On `[n, n + 1]`: from `0` to `1/(n+1)` and back to `0`, constant in between and at both ends. -/
def zig (x : ℝ) : ℝ := 1 / ((⌊x⌋₊ : ℝ) + 1) *
  (ramp (6 * (x - ⌊x⌋₊) - 1) - ramp (6 * (x - ⌊x⌋₊) - 4))

/-- On `[n, n + 1]`: the same path, unfolded. -/
def zag (x : ℝ) : ℝ := harm ⌊x⌋₊ + 1 / ((⌊x⌋₊ : ℝ) + 1) *
  (ramp (6 * (x - ⌊x⌋₊) - 1) + ramp (6 * (x - ⌊x⌋₊) - 4))

theorem zig_zag_eq (n : ℕ) {x : ℝ} (h1 : (n : ℝ) - 1 / 6 < x) (h2 : x < n + 1) :
    zig x = 1 / ((n : ℝ) + 1) * (ramp (6 * (x - n) - 1) - ramp (6 * (x - n) - 4)) ∧
      zag x = harm n + 1 / ((n : ℝ) + 1) * (ramp (6 * (x - n) - 1) + ramp (6 * (x - n) - 4)) := by
  rcases le_or_gt (n : ℝ) x with h | h
  · have hf : ⌊x⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h)).2 ⟨h, h2⟩
    simp only [zig, zag, hf, and_self]
  · rcases n with _ | m
    · have hf : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (by simpa using h.le)
      simp only [zig, zag, hf, and_self]
    · push_cast at h h1
      have hx : (m : ℝ) ≤ x := by linarith
      have hf : ⌊x⌋₊ = m := (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hx)).2 ⟨hx, h⟩
      simp only [zig, zag, hf]
      push_cast
      rw [ramp_of_one_le (v := 6 * (x - m) - 1) (by linarith),
        ramp_of_one_le (v := 6 * (x - m) - 4) (by linarith),
        ramp_of_nonpos (v := 6 * (x - (m + 1)) - 1) (by linarith),
        ramp_of_nonpos (v := 6 * (x - (m + 1)) - 4) (by linarith)]
      refine ⟨by ring, ?_⟩
      rw [harm, harm, Finset.sum_range_succ]; ring

theorem eventually_zig_zag_eq {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ x' in 𝓝 x,
    (⌊x⌋₊ : ℝ) - 1 / 6 < x' ∧ x' < ⌊x⌋₊ + 1 :=
  Ioo_mem_nhds (by have := Nat.floor_le hx; linarith) (Nat.lt_floor_add_one x)

theorem continuousAt_zig {x : ℝ} (hx : 0 ≤ x) : ContinuousAt zig x := by
  refine ContinuousAt.congr ?_ ((eventually_zig_zag_eq hx).mono fun x' h =>
    (zig_zag_eq _ h.1 h.2).1.symm)
  have := continuous_ramp
  exact Continuous.continuousAt (by fun_prop)

theorem continuousAt_zag {x : ℝ} (hx : 0 ≤ x) : ContinuousAt zag x := by
  refine ContinuousAt.congr ?_ ((eventually_zig_zag_eq hx).mono fun x' h =>
    (zig_zag_eq _ h.1 h.2).2.symm)
  have := continuous_ramp
  exact Continuous.continuousAt (by fun_prop)

/-- **Near every `x ≥ 0`, `zag = ± zig + a`.** -/
theorem zag_eq_zig {x : ℝ} (hx : 0 ≤ x) : (∃ a, ∀ᶠ x' in 𝓝 x, zag x' = zig x' + a) ∨
    ∃ a, ∀ᶠ x' in 𝓝 x, zag x' = -zig x' + a := by
  set n := ⌊x⌋₊
  rcases lt_or_ge x (n + 1 / 2) with h | h
  · refine Or.inl ⟨harm n, ?_⟩
    filter_upwards [eventually_zig_zag_eq hx, gt_mem_nhds h] with x' h1 h2
    obtain ⟨e1, e2⟩ := zig_zag_eq n h1.1 h1.2
    rw [e1, e2, ramp_of_nonpos (v := 6 * (x' - n) - 4) (by linarith)]; ring
  · refine Or.inr ⟨harm n + 2 * (1 / ((n : ℝ) + 1)), ?_⟩
    filter_upwards [eventually_zig_zag_eq hx, lt_mem_nhds (show (n : ℝ) + 2 / 5 < x by linarith)]
      with x' h1 h2
    obtain ⟨e1, e2⟩ := zig_zag_eq n h1.1 h1.2
    rw [e1, e2, ramp_of_one_le (v := 6 * (x' - n) - 1) (by linarith)]; ring

theorem tendsto_zig : Tendsto zig atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 / ((⌊x⌋₊ : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_nat_floor_atTop
  refine squeeze_zero (fun x => ?_) (fun x => ?_) h1
  · exact mul_nonneg (by positivity) (sub_nonneg.2 (ramp_mono (by linarith)))
  · refine mul_le_of_le_one_right (by positivity) ?_
    linarith [ramp_le_one (6 * (x - ⌊x⌋₊) - 1), ramp_nonneg (6 * (x - ⌊x⌋₊) - 4)]

theorem tendsto_zag : Tendsto zag atTop atTop := by
  have h1 : Tendsto harm atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop two_pos
  refine tendsto_atTop_mono (fun x => ?_) (h1.comp tendsto_nat_floor_atTop)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (ramp_nonneg _) (ramp_nonneg _)))

theorem tendsto_div_one_sub : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (show t < 1 from ht)
  have h2 := h1.inv_tendsto_nhdsGT_zero
  simp only [div_eq_mul_inv]
  exact Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) h2

/-- **Without a condition on `c` the statement is false**, on `HS²` itself, for both signs: there is a
pair `(c, ℓ)` with all the properties of `IsReadAlong`, `H = ℍ²_b`, whose `ℓ` has no limit in `H`. The
path `c` goes back and forth along a geodesic, by `1, 1/2, 1/3, …`, with a stop at each turn; at each
stop `ℓ` turns by a half-turn, and goes on straight ahead, to infinity. -/
theorem exists_path_without_limit (b : Bool) : ∃ (c : ℝ → HS 2) (ℓ : ℝ → HS 2),
    IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧
      HS.piece 2 (hypPiece b) ∈ (SingularHSStructure.ofHSSurface (HS 2)).hypRegions b ∧
      IsCompact (closure (HS.piece 2 (hypPiece b))) ∧
      IsReadAlong (SingularHSStructure.ofHSSurface (HS 2)) b (HS.piece 2 (hypPiece b)) c ℓ ∧
      ¬ ∃ y ∈ HS.piece 2 (hypPiece b), Tendsto ℓ (𝓝[<] 1) (𝓝 y) := by
  have hx0 : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ t / (1 - t) := fun t ht =>
    div_nonneg ht.1 (by linarith [ht.2])
  have hxc : ∀ t ∈ Ico (0 : ℝ) 1, ContinuousAt (fun t : ℝ => t / (1 - t)) t := fun t ht =>
    continuousAt_id.div (by fun_prop) (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne'
  set c : ℝ → HS 2 := fun t => if t < 1 then geo b (zig (t / (1 - t))) else geo b 0 with hc
  set ℓ : ℝ → HS 2 := fun t => geo b (zag (t / (1 - t))) with hℓ
  have hc1 : ∀ t < 1, c t = geo b (zig (t / (1 - t))) := fun t ht => if_pos ht
  have hcc : ∀ t ∈ Ico (0 : ℝ) 1, ContinuousAt c t := fun t ht => by
    refine ContinuousAt.congr (f := fun t => geo b (zig (t / (1 - t)))) ?_ ?_
    · exact (continuous_geo b).continuousAt.comp
        (ContinuousAt.comp (f := fun t : ℝ => t / (1 - t)) (continuousAt_zig (hx0 t ht)) (hxc t ht))
    · filter_upwards [gt_mem_nhds ht.2] with t' ht' using (hc1 t' ht').symm
  refine ⟨c, ℓ, isSingularHSSurface_ofHSSurface _, ?_, isClosed_closure.isCompact,
    ⟨fun t ht => ?_, fun t _ => ?_, fun t ht => ?_, fun t _ => ⟨geo_mem b _, notMem_empty _⟩,
      fun t ht e he _ => ?_⟩, ?_⟩
  · rw [SingularHSStructure.hypRegions_ofHSSurface_hs2]; rfl
  · rcases ht.2.lt_or_eq with h | rfl
    · exact (hcc t ⟨ht.1, h⟩).continuousWithinAt
    · have h1 : ContinuousWithinAt c (Iio 1) 1 := by
        show Tendsto c (𝓝[<] 1) (𝓝 (c 1))
        rw [show c 1 = geo b 0 from if_neg (lt_irrefl _)]
        refine Tendsto.congr' ?_ (((continuous_geo b).tendsto 0).comp
          (tendsto_zig.comp tendsto_div_one_sub))
        filter_upwards [self_mem_nhdsWithin] with t ht using (hc1 t ht).symm
      rw [← continuousWithinAt_insert_self, Iio_insert] at h1
      exact h1.mono fun t ht => ht.2
  · simp only [hc]; split_ifs <;> exact geo_mem b _
  · exact ((continuous_geo b).continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => t / (1 - t))
      (continuousAt_zag (hx0 t ht)) (hxc t ht))).continuousWithinAt
  · have he' : e = OpenPartialHomeomorph.refl (HS 2) := chartedSpaceSelf_atlas.1 he
    subst he'
    show ∃ G : Causal.Flat.lorentz 2, ∀ᶠ t' in 𝓝[Ico 0 1] t, ℓ t' = G • c t'
    have hlt : ∀ᶠ t' in 𝓝 t, t' < 1 := gt_mem_nhds ht.2
    rcases zag_eq_zig (hx0 t ht) with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨HS.boost (1 : Fin 2) a, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      filter_upwards [hlt, (hxc t ht).eventually ha] with t' h1 h2
      rw [hc1 t' h1, ← geo_add, ← h2]
    · refine ⟨HS.boost (1 : Fin 2) a * TorusSwap.rotPi, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      filter_upwards [hlt, (hxc t ht).eventually ha] with t' h1 h2
      rw [hc1 t' h1, mul_smul, ← geo_neg, ← geo_add, ← h2]
  · rintro ⟨y, hy, hl⟩
    exact geo_no_limit b (tendsto_zag.comp tendsto_div_one_sub)
      (minkQ_lt_zero_of_mem_hypPiece hy) hl

end Zigzag

/-! ## 10. The limit of an HS-map at a boundary point of its open set -/

section Within

/-- **Infinitely many short paths make one path**: points `σ n` joined successively in sets `U n` that
shrink to `x` lie on one path that ends at `x`. -/
theorem exists_concat {X : Type*} [TopologicalSpace X] {x : X} {σ : ℕ → X} {U : ℕ → Set X}
    (hU : ∀ O ∈ 𝓝 x, ∃ N, ∀ n ≥ N, U n ⊆ O) (hJ : ∀ n, JoinedIn (U n) (σ n) (σ (n + 1))) :
    ∃ c : ℝ → X, ContinuousOn c (Icc 0 1) ∧ c 1 = x ∧ (∀ t ∈ Ico (0 : ℝ) 1, ∃ n, c t ∈ U n) ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[<] 1) ∧ ∀ n, c (u n) = σ n := by
  set q : ∀ n, Path (σ n) (σ (n + 1)) := fun n => (hJ n).somePath
  set d : ℝ → X := fun r => (q ⌊r⌋₊).extend (r - ⌊r⌋₊) with hd
  have hdf : ∀ (n : ℕ) (r : ℝ), ⌊r⌋₊ = n → d r = (q n).extend (r - n) := by
    rintro _ r rfl; rfl
  have hdn : ∀ n : ℕ, ∀ r ∈ Icc (n : ℝ) (n + 1), d r = (q n).extend (r - n) := by
    intro n r hr
    rcases hr.2.lt_or_eq with h | rfl
    · have hf : ⌊r⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hr.1)).2 ⟨hr.1, h⟩
      exact hdf n r hf
    · have hf : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
      rw [hdf _ _ hf, show ((n + 1 : ℕ) : ℝ) = n + 1 by push_cast; ring, sub_self, add_sub_cancel_left,
        Path.extend_zero, Path.extend_one]
  have hdw : ∀ (n : ℕ) (r : ℝ), ContinuousWithinAt d (Icc (n : ℝ) (n + 1)) r := by
    intro n r
    by_cases hr : r ∈ Icc (n : ℝ) (n + 1)
    · exact (((q n).continuous_extend.comp (continuous_id.sub continuous_const)).continuousOn.congr
        (f := fun r => (q n).extend (r - n)) (hdn n)) r hr
    · exact continuousWithinAt_of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  have hdc : ContinuousOn d (Ici 0) := by
    intro r hr
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ r from hr)
    have h2 := Nat.lt_floor_add_one r
    generalize ⌊r⌋₊ = n at h1 h2
    rcases n with _ | m
    · refine (hdw 0 r).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h2)] with r' h3 h4
      exact ⟨by simpa using h3, h4.le⟩
    · push_cast at h1 h2
      refine (((hdw m r).union (hdw (m + 1) r)).mono_of_mem_nhdsWithin ?_)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : (m : ℝ) < r) h2)] with r' h3
      push_cast
      rcases le_total r' (m + 1) with h4 | h4
      · exact Or.inl ⟨h3.1.le, h4⟩
      · exact Or.inr ⟨h4, h3.2.le⟩
  have hdU : ∀ r, 0 ≤ r → d r ∈ U ⌊r⌋₊ := fun r hr => by
    have h1 : r - ⌊r⌋₊ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le hr], by linarith [Nat.lt_floor_add_one r]⟩
    show (q ⌊r⌋₊).extend (r - ⌊r⌋₊) ∈ _
    rw [Path.extend_apply _ h1]
    exact (hJ _).somePath_mem _
  have hx0 : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ t / (1 - t) := fun t ht =>
    div_nonneg ht.1 (by linarith [ht.2])
  set c : ℝ → X := fun t => if t < 1 then d (t / (1 - t)) else x with hc
  have hc1 : ∀ t < 1, c t = d (t / (1 - t)) := fun t ht => if_pos ht
  have hcx : c 1 = x := if_neg (lt_irrefl _)
  have hcI : ContinuousOn c (Ico 0 1) := by
    refine (hdc.comp (f := fun t : ℝ => t / (1 - t)) ?_ hx0).congr fun t ht => hc1 t ht.2
    exact continuousOn_id.div (by fun_prop) fun t ht => by linarith [ht.2] |> ne_of_gt
  have hu1 : ∀ n : ℕ, (n : ℝ) / (n + 1) < 1 := fun n => by
    rw [div_lt_one (by positivity)]; linarith
  refine ⟨c, fun t ht => ?_, hcx, fun t ht => ⟨_, by rw [hc1 t ht.2]; exact hdU _ (hx0 t ht)⟩,
    fun n => (n : ℝ) / (n + 1), ?_, fun n => ?_⟩
  · rcases ht.2.lt_or_eq with h | rfl
    · refine (hcI t ⟨ht.1, h⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h)] with t' h1 h2
      exact ⟨h1.1, h2⟩
    · have h1 : ContinuousWithinAt c (Iio 1) 1 := by
        show Tendsto c (𝓝[<] 1) (𝓝 (c 1))
        rw [hcx]
        intro O hO
        obtain ⟨N, hN⟩ := hU O hO
        show ∀ᶠ t in 𝓝[<] (1 : ℝ), c t ∈ O
        filter_upwards [Ico_mem_nhdsLT zero_lt_one,
          tendsto_div_one_sub.eventually_ge_atTop (N : ℝ)] with t h1 h2
        rw [hc1 t h1.2]
        exact hN _ (Nat.le_floor h2) (hdU _ (hx0 t h1))
      rw [← continuousWithinAt_insert_self, Iio_insert] at h1
      exact h1.mono fun t ht => ht.2
  · exact tendsto_nhdsWithin_iff.2 ⟨tendsto_natCast_div_add_atTop 1, Eventually.of_forall hu1⟩
  · have e : (n : ℝ) / (n + 1) / (1 - n / (n + 1)) = n := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    show c ((n : ℝ) / (n + 1)) = σ n
    rw [hc1 _ (hu1 n), e, hdn n n ⟨le_rfl, by linarith⟩, sub_self, Path.extend_zero]

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {b : Bool} {H : Set M}

/-- **The limit within an open set**: `j` an HS-map on an open `S ⊆ HS²` with `j(S) ⊆ H`,
`X ∈ closure S` a point of `ℍ²_b` with arbitrarily small open neighbourhoods `W` such that `W ∩ S` is
connected. Then `j` has a limit `y ∈ H` at `X` within `S`, and if `y` is regular every chart `e` at `y`
has one `G ∈ SO₀(1,2)` with `e ∘ j = G •` on `S` near `X`, and `e y = G • X`. -/
theorem exists_limit_within (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hcpt : IsCompact (closure H)) {j : HS 2 → M} {S : Set (HS 2)} (hS : IsOpen S)
    (hj : HypExpDisc.IsHSMap A S j) (hjH : MapsTo j S H) {X : HS 2}
    (hX : X ∈ HS.piece 2 (hypPiece b)) (hXS : X ∈ closure S)
    (hloc : ∀ V ∈ 𝓝 X, ∃ W, IsOpen W ∧ X ∈ W ∧ W ⊆ V ∧ IsPreconnected (W ∩ S)) :
    ∃ y ∈ H, Tendsto j (𝓝[S] X) (𝓝 y) ∧ ∀ e ∈ A.atlas, y ∈ e.source →
      ∃ G : Causal.Flat.lorentz 2, (∀ᶠ σ in 𝓝[S] X, e (j σ) = G • σ) ∧ e y = G • X := by
  haveI := hA.1.t2Space
  haveI hNB : (𝓝[S] X).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hXS
  have hpc := (isOpen_piece_hypPiece b).mem_nhds hX
  obtain ⟨B, hB⟩ := (𝓝 X).exists_antitone_basis
  choose W hWo hXW hWB hWc using fun n => hloc _ (inter_mem (hB.1.mem_of_mem (i := n) trivial) hpc)
  set V : ℕ → Set (HS 2) := fun n => ⋂ k ∈ Iic n, W k
  have hV : ∀ n, V n ∩ S ∈ 𝓝[S] X := fun n => inter_mem (nhdsWithin_le_nhds
    ((biInter_mem (finite_Iic n)).2 fun k _ => (hWo k).mem_nhds (hXW k))) self_mem_nhdsWithin
  have hVW : ∀ {m n σ}, σ ∈ V n → m ≤ n → σ ∈ W m := fun h hm => mem_iInter₂.1 h _ hm
  -- along every sequence in the `V n ∩ S`, a limit
  have key : ∀ σ : ℕ → HS 2, (∀ n, σ n ∈ V n ∩ S) →
      ∃ y ∈ H, Tendsto (fun n => j (σ n)) atTop (𝓝 y) := by
    intro σ hσ
    obtain ⟨c, hc, hcX, hcU, u, hu, hcu⟩ := exists_concat (x := X) (σ := σ) (U := fun n => W n ∩ S)
      (fun O hO => by
        obtain ⟨N, -, hN⟩ := hB.1.mem_iff.1 hO
        exact ⟨N, fun n hn τ hτ => hN (hB.2 hn (hWB n hτ.1).1)⟩)
      fun n => by
        have h1 : σ n ∈ W n ∩ S := ⟨hVW (hσ n).1 le_rfl, (hσ n).2⟩
        have h2 : σ (n + 1) ∈ W n ∩ S := ⟨hVW (hσ (n + 1)).1 n.le_succ, (hσ (n + 1)).2⟩
        exact ((((hWo n).inter hS).isConnected_iff_isPathConnected.1
          ⟨⟨_, h1⟩, hWc n⟩).joinedIn _ h1 _ h2)
    obtain ⟨y, hy, hl, -⟩ := exists_limit_hsMap hA hH hcpt hS hj hjH hc (fun t ht => by
      rcases ht.2.lt_or_eq with h | rfl
      · obtain ⟨n, hn⟩ := hcU t ⟨ht.1, h⟩; exact (hWB n hn.1).2
      · rw [hcX]; exact hX) fun t ht => by obtain ⟨n, hn⟩ := hcU t ht; exact hn.2
    exact ⟨y, hy, (hl.comp hu).congr fun n => by rw [Function.comp_apply, hcu]⟩
  choose σ₀ hσ₀ using fun n => hNB.nonempty_of_mem (hV n)
  obtain ⟨y, hy, hy0⟩ := key σ₀ hσ₀
  have hlim : Tendsto j (𝓝[S] X) (𝓝 y) := by
    intro O hO
    by_contra hcon
    have hfr : ∃ᶠ σ in 𝓝[S] X, j σ ∉ O := not_eventually.1 hcon
    choose τ hτ hτO using fun n => (((hfr.and_eventually (hV n)).exists).imp
      fun _ h => ⟨h.2, h.1⟩ : ∃ σ, σ ∈ V n ∩ S ∧ j σ ∉ O)
    obtain ⟨y', -, hy'⟩ := key (fun n => if Even n then σ₀ n else τ n) fun n => by
      split_ifs
      · exact hσ₀ n
      · exact hτ n
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := 
      tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
    have h3 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := 
      tendsto_atTop_mono (fun n => show 2 * n ≤ 2 * n + 1 by omega) h2
    have h4 : y' = y := by
      refine tendsto_nhds_unique (hy'.comp h2) ((hy0.comp h2).congr fun n => ?_)
      simp
    obtain ⟨n, hn⟩ := ((hy'.comp h3).eventually (h4 ▸ hO)).exists
    have h5 : ¬ Even (2 * n + 1) := by simp
    simp only [Function.comp_apply, h5, if_false] at hn
    exact hτO _ hn
  refine ⟨y, hy, hlim, fun e he hye => ?_⟩
  obtain ⟨V', hV', hVe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hlim (e.open_source.mem_nhds hye))
  obtain ⟨W', hWo', hXW', hWV', hWc'⟩ := hloc V' hV'
  have hWS : W' ∩ S ∈ 𝓝[S] X :=
    inter_mem (nhdsWithin_le_nhds (hWo'.mem_nhds hXW')) self_mem_nhdsWithin
  obtain ⟨G, hG⟩ := (hj.mono inter_subset_right).exists_eqOn (hWo'.inter hS) hWc'
    (hNB.nonempty_of_mem hWS) he fun σ hσ => hVe ⟨hWV' hσ.1, hσ.2⟩
  have hev : ∀ᶠ σ in 𝓝[S] X, e (j σ) = G • σ := mem_of_superset hWS hG
  exact ⟨G, hev, tendsto_nhds_unique ((e.continuousAt hye).tendsto.comp hlim)
    ((((continuous_const_smul G).tendsto X).mono_left nhdsWithin_le_nhds).congr'
      (hev.mono fun _ h => h.symm))⟩

/-- `B_C = {σ ∈ ℍ²_b : B(σ, p)²/(−Q(σ)) < C}`. For a light-like `p` it is the set `B_c`, `C = c²`, of
the points whose gauge `|B(σ, p)|/√(−Q(σ))` is less than `c` (a horodisc). -/
def horoball (b : Bool) (p : HS 2) (C : ℝ) : Set (HS 2) :=
  {σ | σ ∈ HS.piece 2 (hypPiece b) ∧ gaugeSq p (σ : 𝕄) < C}

theorem continuousOn_gaugeSq (b : Bool) (p : HS 2) :
    ContinuousOn (fun σ : HS 2 => gaugeSq p (σ : 𝕄)) (HS.piece 2 (hypPiece b)) := by
  refine ContinuousOn.div (Continuous.continuousOn ?_)
    (Causal.Flat.continuous_minkQ.comp continuous_subtype_val).neg.continuousOn fun σ hσ =>
      (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hσ)).ne'
  simp only [Causal.Flat.minkB]; fun_prop

theorem isOpen_horoball (b : Bool) (p : HS 2) (C : ℝ) : IsOpen (horoball b p C) :=
  (continuousOn_gaugeSq b p).isOpen_inter_preimage (isOpen_piece_hypPiece b) isOpen_Iio

/-- The cone over a horodisc of `ℍ²₊` is convex. -/
theorem convex_horoCone (p : HS 2) {C : ℝ} (hC : 0 ≤ C) : Convex ℝ {v : 𝕄 |
    Causal.Flat.IsFutureTimelike v ∧
      Causal.Flat.minkB (p : 𝕄) v ^ 2 < C * -Causal.Flat.minkQ v} := by
  rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
  refine ⟨Causal.Flat.convex_isFutureTimelike (d := 2) hv hw ha hb hab, ?_⟩
  have h1 := Causal.Flat.minkQ_mul_le_minkB_sq (w := w) hv.2
  have h2 := Causal.Flat.minkB_neg_of_isFutureTimelike hv ⟨hw.1.le, hw.2.le⟩
    fun h => hw.1.ne' (by rw [h]; rfl)
  rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right]
  set x := Causal.Flat.minkB (p : 𝕄) v
  set y := Causal.Flat.minkB (p : 𝕄) w
  set m := Causal.Flat.minkB v w
  set q := -Causal.Flat.minkQ v with hq
  set r := -Causal.Flat.minkQ w with hr
  have hq0 : 0 < q := neg_pos.2 hv.2
  have hr0 : 0 < r := neg_pos.2 hw.2
  have h3 : x * y ≤ C * -m := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hC (by linarith)) |>.2
    calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
      _ ≤ (C * q) * (C * r) := mul_le_mul hv'.le hw'.le (sq_nonneg _) (by positivity)
      _ ≤ (C * -m) ^ 2 := by
        have : q * r ≤ m ^ 2 := by rw [hq, hr]; linarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg C)]
  have h4 : a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 < a ^ 2 * (C * q) + b ^ 2 * (C * r) := by
    rcases ha.eq_or_lt with rfl | ha
    · have : 0 < b := by linarith
      nlinarith [mul_lt_mul_of_pos_left hw' (pow_pos this 2)]
    · nlinarith [mul_lt_mul_of_pos_left hv' (pow_pos ha 2),
        mul_le_mul_of_nonneg_left hw'.le (sq_nonneg b)]
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hb)
  have e : C * -(a ^ 2 * Causal.Flat.minkQ v + 2 * (a * (b * m)) + b ^ 2 * Causal.Flat.minkQ w) =
      a ^ 2 * (C * q) + b ^ 2 * (C * r) + 2 * (a * b * (C * -m)) := by rw [hq, hr]; ring
  rw [e]
  nlinarith

/-- The cone over `horoball b p C` is convex. -/
theorem convex_cone_horoball (b : Bool) (p : HS 2) {C : ℝ} (hC : 0 ≤ C) : ∃ K : Set 𝕄, Convex ℝ K ∧
    (∀ v ∈ K, ∀ c : ℝ, 0 < c → c • v ∈ K) ∧ ∀ σ : HS 2, σ ∈ horoball b p C ↔ (σ : 𝕄) ∈ K := by
  have hK := convex_horoCone p hC
  set K := {v : 𝕄 | Causal.Flat.IsFutureTimelike v ∧
    Causal.Flat.minkB (p : 𝕄) v ^ 2 < C * -Causal.Flat.minkQ v} with hKdef
  have hs : ∀ v ∈ K, ∀ c : ℝ, 0 < c → c • v ∈ K := by
    rintro v ⟨h1, h2⟩ c hc
    refine ⟨(HS.isFutureTimelike_smul_iff hc).2 h1, ?_⟩
    rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_smul]
    nlinarith [mul_lt_mul_of_pos_left h2 (pow_pos hc 2)]
  cases b
  · refine ⟨-K, hK.neg, fun v hv c hc => ?_, fun σ => ?_⟩
    · rw [Set.mem_neg, ← smul_neg]; exact hs _ hv c hc
    · refine and_congr_right fun hσ => ?_
      have hQ : Causal.Flat.minkQ (σ : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := false) hσ
      rw [gaugeSq, div_lt_iff₀ (neg_pos.2 hQ), Causal.Flat.minkB_neg_right, neg_sq,
        Causal.Flat.minkQ_neg]
  · refine ⟨K, hK, hs, fun σ => and_congr_right fun hσ => ?_⟩
    have hQ : Causal.Flat.minkQ (σ : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hσ
    rw [gaugeSq, div_lt_iff₀ (neg_pos.2 hQ)]

/-- **A set of rays over a convex cone meets small neighbourhoods of every point in connected sets**
(the argument of `HypExpDisc.exists_nhds_isPreconnected`). -/
theorem exists_nhds_cone {S : Set (HS 2)} {K : Set 𝕄} (hK : Convex ℝ K)
    (hKs : ∀ v ∈ K, ∀ c : ℝ, 0 < c → c • v ∈ K) (hKm : ∀ σ : HS 2, σ ∈ S ↔ (σ : 𝕄) ∈ K)
    {w : HS 2} {V : Set (HS 2)} (hV : V ∈ 𝓝 w) :
    ∃ W, IsOpen W ∧ w ∈ W ∧ W ⊆ V ∧ IsPreconnected (W ∩ S) := by
  have hw0 : (w : 𝕄) ≠ 0 := raySphere_ne_zero w
  have h1 : rayNormalize w ⁻¹' V ∈ 𝓝 (w : 𝕄) :=
    (continuousAt_rayNormalize w hw0).preimage_mem_nhds (by rwa [rayNormalize_raySphere])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (isOpen_ne.mem_nhds hw0))
  have hrn : ∀ {σ : HS 2} {c : ℝ}, 0 < c → rayNormalize w (c • (σ : 𝕄)) = σ := fun {σ c} hc => by
    rw [rayNormalize_smul_of_pos w (raySphere_ne_zero σ) hc, rayNormalize_raySphere]
  refine ⟨⋃ c : {c : ℝ // 0 < c}, {σ : HS 2 | (c : ℝ) • (σ : 𝕄) ∈ Metric.ball (w : 𝕄) r},
    isOpen_iUnion fun c => (Metric.isOpen_ball (x := (w : 𝕄)) (ε := r)).preimage
      (continuous_subtype_val.const_smul (c : ℝ) : Continuous fun σ : HS 2 => (c : ℝ) • (σ : 𝕄)),
    mem_iUnion.2 ⟨⟨1, one_pos⟩, by simpa using hr⟩, fun σ hσ => ?_, ?_⟩
  · obtain ⟨⟨c, hc⟩, h⟩ := mem_iUnion.1 hσ
    have := (hball h).1
    rwa [mem_preimage, hrn hc] at this
  · have h2 : IsPreconnected (rayNormalize w '' (Metric.ball (w : 𝕄) r ∩ K)) :=
      ((convex_ball _ _).inter hK).isPreconnected.image _ fun v hv =>
        (continuousAt_rayNormalize w (hball hv.1).2).continuousWithinAt
    convert h2 using 1
    ext σ
    constructor
    · rintro ⟨h, hσ⟩
      obtain ⟨⟨c, hc⟩, h⟩ := mem_iUnion.1 h
      exact ⟨c • (σ : 𝕄), ⟨h, hKs _ ((hKm σ).1 hσ) c hc⟩, hrn hc⟩
    · rintro ⟨v, ⟨hv, hvK⟩, rfl⟩
      have hv0 : v ≠ 0 := (hball hv).2
      refine ⟨mem_iUnion.2 ⟨⟨‖v‖, norm_pos_iff.2 hv0⟩, ?_⟩, (hKm _).2 ?_⟩
      · show ‖v‖ • (rayNormalize w v : 𝕄) ∈ Metric.ball (w : 𝕄) r
        rwa [coe_rayNormalize w hv0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
      · rw [coe_rayNormalize w hv0]
        exact hKs v hvK _ (inv_pos.2 (norm_pos_iff.2 hv0))

/-- The points of `ℍ²_b` on the horocycle are in the closure of the horodisc (`p` light-like). -/
theorem mem_closure_horoball {p X : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (hX : X ∈ HS.piece 2 (hypPiece b)) {C : ℝ} (hXC : gaugeSq p (X : 𝕄) = C) :
    X ∈ closure (horoball b p C) := by
  have hQ := minkQ_lt_zero_of_mem_hypPiece hX
  set β := Causal.Flat.minkB (p : 𝕄) (X : 𝕄) with hβ
  have hβ0 : β ≠ 0 := fun h0 => by
    rw [hβ, Causal.Flat.minkB_comm] at h0
    have := Causal.Flat.minkQ_pos_of_orth_timelike hQ h0 (raySphere_ne_zero _)
    rw [hp] at this
    exact lt_irrefl _ this
  set f : ℝ → 𝕄 := fun ε => (X : 𝕄) + (-(ε * β)) • (p : 𝕄) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : f 0 = X := by simp [hf]
  have h1 : Tendsto (fun ε => rayNormalize X (f ε)) (𝓝[>] 0) (𝓝 X) := by
    have h2 : ContinuousAt (fun ε => rayNormalize X (f ε)) 0 :=
      ContinuousAt.comp (g := rayNormalize X) (f := f) (by rw [hf0]; exact continuousAt_rayNormalize X (raySphere_ne_zero X))
        hfc.continuousAt
    have h3 := h2.tendsto
    rw [hf0, rayNormalize_raySphere] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually ((isOpen_piece_hypPiece b).mem_nhds hX), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hfc.continuousAt.eventually_ne (by rw [hf0]; exact raySphere_ne_zero X))]
    with ε h2 h3 h4
  have h3' : 0 < ε := h3
  refine ⟨h2, ?_⟩
  rw [coe_rayNormalize _ h4, gaugeSq_smul _ (inv_ne_zero (norm_ne_zero_iff.2 h4)), ← hXC]
  have e1 : Causal.Flat.minkB (p : 𝕄) (f ε) = β := by
    simp only [hf]
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB,
      hp, mul_zero, add_zero]
  have e2 : Causal.Flat.minkQ (f ε) = Causal.Flat.minkQ (X : 𝕄) - 2 * ε * β ^ 2 := by
    simp only [hf]
    rw [Causal.Flat.minkQ_add, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, ← hβ,
      Causal.Flat.minkQ_smul, hp]; ring
  rw [gaugeSq, gaugeSq, e1, e2, ← hβ]
  have h5 : 0 < β ^ 2 := by positivity
  exact div_lt_div_of_pos_left h5 (by linarith) (by nlinarith)

/-- **The limit at a point of the horocycle**: `p ∈ ∂ℍ²₊ ∪ ∂ℍ²₋`, `j` an HS-map on the horodisc
`B_C ⊆ ℍ²_b` with values in `H`, `X ∈ ℍ²_b` with gauge `C`. Then `j` has a limit `y ∈ H` at `X` within
`B_C`; if `y` is regular every chart `e` at `y` has one `G ∈ SO₀(1,2)` with `e ∘ j = G •` on `B_C` near
`X`, and `e y = G • X`. -/
theorem exists_limit_horoball (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hcpt : IsCompact (closure H)) {j : HS 2 → M} {p : HS 2}
    (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {C : ℝ} (hj : HypExpDisc.IsHSMap A (horoball b p C) j)
    (hjH : MapsTo j (horoball b p C) H) {X : HS 2} (hX : X ∈ HS.piece 2 (hypPiece b))
    (hXC : gaugeSq p (X : 𝕄) = C) :
    ∃ y ∈ H, Tendsto j (𝓝[horoball b p C] X) (𝓝 y) ∧ ∀ e ∈ A.atlas, y ∈ e.source →
      ∃ G : Causal.Flat.lorentz 2, (∀ᶠ σ in 𝓝[horoball b p C] X, e (j σ) = G • σ) ∧
        e y = G • X := by
  have hC : 0 ≤ C := hXC ▸ gaugeSq_nonneg (minkQ_lt_zero_of_mem_hypPiece hX)
  obtain ⟨K, hK, hKs, hKm⟩ := convex_cone_horoball b p hC
  exact exists_limit_within hA hH hcpt (isOpen_horoball b p C) hj hjH hX
    (mem_closure_horoball hp hX hXC) fun V hV => exists_nhds_cone hK hKs hKm hV

/-- **Instance**: `HS²`, the identity, the horodisc at the light-like point `p` through the base point
`o` of `ℍ²_b`: every hypothesis of `exists_limit_horoball` holds (with `instance_hs2` for `H = ℍ²_b`). -/
theorem instance_horoball (b : Bool) : ∃ p : HS 2, Causal.Flat.minkQ (p : 𝕄) = 0 ∧ ∃ C : ℝ, 0 < C ∧
    HypExpDisc.IsHSMap (SingularHSStructure.ofHSSurface (HS 2)) (horoball b p C) id ∧
      MapsTo id (horoball b p C) (HS.piece 2 (hypPiece b)) ∧
      basePt b ∈ HS.piece 2 (hypPiece b) ∧ gaugeSq p (basePt b : 𝕄) = C := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .bdPlus
  have hp0 := (HS.minkQ_eq_zero_iff_mem_bd p).2 (Or.inl hp)
  have hQ := minkQ_lt_zero_of_mem_hypPiece (basePt_mem b)
  refine ⟨p, hp0, _, ?_, ⟨continuousOn_id, fun σ _ => ⟨notMem_empty _, fun e he _ => ⟨1, ?_⟩⟩⟩,
    fun _ h => h.1, basePt_mem b, rfl⟩
  · refine div_pos (sq_pos_iff.2 fun h0 => ?_) (neg_pos.2 hQ)
    rw [Causal.Flat.minkB_comm] at h0
    have := Causal.Flat.minkQ_pos_of_orth_timelike hQ h0 (raySphere_ne_zero _)
    rw [hp0] at this
    exact lt_irrefl _ this
  · have he' : e = OpenPartialHomeomorph.refl (HS 2) := chartedSpaceSelf_atlas.1 he
    subst he'
    exact Eventually.of_forall fun t' => (one_smul _ _).symm

end Within

/-! ## 11. Instances -/

section Instances

/-- An injective path on `[0, 1[` is constant near no time. -/
theorem frequently_ne {c : ℝ → HS 2} (hc : InjOn c (Ico 0 1)) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∃ᶠ t' in 𝓝[Ico 0 1] t, c t' ≠ c t := by
  intro t ht
  have h1 : ∀ᶠ t' in 𝓝[>] t, t' ∈ Ico (0 : ℝ) 1 ∧ c t' ≠ c t := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with t' ht'
    have h2 : t' ∈ Ico (0 : ℝ) 1 := ⟨ht.1.trans ht'.1.le, ht'.2⟩
    exact ⟨h2, fun h => ht'.1.ne' (hc h2 ht h)⟩
  refine Frequently.filter_mono (h1.mono fun t' h => h.2).frequently ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.2 (h1.mono fun t' h => h.1))

/-- **Instance `HS²`**, `H = ℍ²_b`, both signs: the geodesic `t ↦ B_t o`, `ℓ = c`. Every hypothesis of
`exists_limit` holds. The limit is the regular point `B_1 o`. -/
theorem instance_hs2 (b : Bool) :
    IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧
      HS.piece 2 (hypPiece b) ∈ (SingularHSStructure.ofHSSurface (HS 2)).hypRegions b ∧
      IsCompact (closure (HS.piece 2 (hypPiece b))) ∧
      IsReadAlong (SingularHSStructure.ofHSSurface (HS 2)) b (HS.piece 2 (hypPiece b)) (geo b)
        (geo b) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∃ᶠ t' in 𝓝[Ico 0 1] t, geo b t' ≠ geo b t) ∧
      Tendsto (geo b) (𝓝[<] 1) (𝓝 (geo b 1)) := by
  refine ⟨isSingularHSSurface_ofHSSurface _, ?_, isClosed_closure.isCompact,
    ⟨(continuous_geo b).continuousOn, fun t _ => geo_mem b t, (continuous_geo b).continuousOn,
      fun t _ => ⟨geo_mem b t, notMem_empty _⟩, fun t _ e he _ => ⟨1, ?_⟩⟩,
    frequently_ne (geo_injective b).injOn,
    ((continuous_geo b).tendsto 1).mono_left nhdsWithin_le_nhds⟩
  · rw [SingularHSStructure.hypRegions_ofHSSurface_hs2]; rfl
  · have he' : e = OpenPartialHomeomorph.refl (HS 2) := chartedSpaceSelf_atlas.1 he
    subst he'
    exact Eventually.of_forall fun t' => (one_smul _ _).symm

/-- **Instance `HS²`, for an HS-map**: the identity of `ℍ²_b`, both signs. With
`instance_hs2` every hypothesis of `exists_limit_hsMap` holds, for `c t = B_t o`. -/
theorem instance_hsMap (b : Bool) : IsOpen (HS.piece 2 (hypPiece b)) ∧
    HypExpDisc.IsHSMap (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 (hypPiece b)) id ∧
      MapsTo id (HS.piece 2 (hypPiece b)) (HS.piece 2 (hypPiece b)) := by
  refine ⟨isOpen_piece_hypPiece b, ⟨continuousOn_id, fun σ _ => ⟨notMem_empty _, fun e he _ =>
    ⟨1, ?_⟩⟩⟩, fun _ h => h⟩
  have he' : e = OpenPartialHomeomorph.refl (HS 2) := chartedSpaceSelf_atlas.1 he
  subst he'
  exact Eventually.of_forall fun t' => (one_smul _ _).symm

/-- **Instance with a singular limit**: the suspension of an elliptic circle of any cone angle `θ > 0`
at a point `p ∈ ℍ²_b`, both signs `b`, `H` the hyperbolic region of `p̄`: a segment ending at `p`, and
its lift. Every hypothesis of `exists_limit` holds, and the limit is the singular point `p̄`. -/
theorem instance_suspension (b : Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (H : Set (BiSusp L)) (c : ℝ → HS 2) (ℓ : ℝ → BiSusp L), C.coneAngle = θ ∧
      IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ H ∈ Δ.suspStructure.hypRegions b ∧
      IsCompact (closure H) ∧ IsReadAlong Δ.suspStructure b H c ℓ ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∃ᶠ t' in 𝓝[Ico 0 1] t, c t' ≠ c t) ∧
      ∃ y ∈ H, y ∈ Δ.suspStructure.sing ∧ Tendsto ℓ (𝓝[<] 1) (𝓝 y) := by
  have hq := minkQ_lt_zero_of_mem_hypPiece (basePt_mem b)
  obtain ⟨L, _, C, hpt, hang, -⟩ := exists_elliptic_coneAngle hq hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  have hp : C.pt ∈ HS.piece 2 (hypPiece b) := hpt ▸ basePt_mem b
  have harc : Continuous fun t : ℝ => arc Δ 0 t :=
    (continuous_arc Δ).comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), arc Δ 0 t ∈ HS.piece 2 (hypPiece b) :=
    harc.continuousAt.preimage_mem_nhds ((isOpen_piece_hypPiece b).mem_nhds (by
      rw [show arc Δ 0 0 = C.pt from arcPt_zero _ _]; exact hp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨h, hh0, hh⟩ := exists_between (lt_min hε Real.pi_pos)
  have hhε := hh.trans_le (min_le_left _ _)
  have hhπ := hh.trans_le (min_le_right _ _)
  have hht : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * h ∧ (1 - t) * h ≤ h := fun t ht =>
    ⟨mul_nonneg (by linarith [ht.2]) hh0.le,
      mul_le_of_le_one_left hh0.le (by linarith [ht.1])⟩
  have hht' : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (1 - t) * h ∧ (1 - t) * h < Real.pi := fun t ht =>
    ⟨mul_pos (by linarith [ht.2]) hh0, (hht t ⟨ht.1, ht.2.le⟩).2.trans_lt hhπ⟩
  set c : ℝ → HS 2 := fun t => arc Δ 0 ((1 - t) * h) with hcdef
  have hcc : Continuous c := harc.comp (by fun_prop)
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ HS.piece 2 (hypPiece b) := fun t ht => by
    obtain ⟨h1, h2⟩ := hht t ht
    exact hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]; exact h2.trans_lt hhε)
  set τ : ℝ → Icc (0 : ℝ) Real.pi := fun t => projIcc 0 Real.pi Real.pi_pos.le ((1 - t) * h)
    with hτ
  have hτc : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτv : ∀ t ∈ Icc (0 : ℝ) 1, (τ t : ℝ) = (1 - t) * h := fun t ht => by
    simp only [hτ]
    rw [coe_projIcc_of_mem ⟨(hht t ht).1, (hht t ht).2.trans hhπ.le⟩]
  set ℓ : ℝ → BiSusp L := fun t => BiSusp.mk (Δ.E 0) (τ t) with hℓ
  have hℓc : Continuous ℓ := BiSusp.continuous_mk'.comp (continuous_const.prodMk hτc)
  have hℓ1 : ℓ 1 = BiSusp.north L := BiSusp.eq_north_of_ht (by
    show BiSusp.ht (BiSusp.mk (Δ.E 0) (τ 1)) = 0
    rw [BiSusp.ht_mk, hτv 1 ⟨zero_le_one, le_rfl⟩, sub_self, zero_mul])
  have hnp : ∀ t ∈ Ico (0 : ℝ) 1, ℓ t ∉ BiSusp.poles L := fun t ht => by
    rw [BiSusp.notMem_poles_iff]
    show 0 < BiSusp.ht (BiSusp.mk _ _) ∧ BiSusp.ht (BiSusp.mk _ _) < _
    rw [BiSusp.ht_mk, hτv t ⟨ht.1, ht.2.le⟩]; exact hht' t ht
  have hN : BiSusp.north L ∈ Δ.suspStructure.hypPart b :=
    Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ Δ.suspStructure.hypPart b := fun t ht => by
    rcases ht.2.lt_or_eq with h1 | rfl
    · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, h1⟩
      obtain ⟨χ, hχ, hxq⟩ := mem_support.1
        (show ℓ t ∈ support Δ.suspAtlas by rw [Δ.support_suspAtlas]; exact hnp t ht')
      refine Or.inl ⟨χ, hχ, hxq, ?_⟩
      have h2 := hτv t ht
      rw [HS.mem_piece_iff_region, PhotonSides.region_suspAtlas Δ (by rw [h2]; exact (hht' t ht').1)
        (by rw [h2]; exact (hht' t ht').2) hχ hxq, h2]
      exact HS.region_eq_of_mem (hcm t ht)
    · rw [hℓ1]; exact hN
  set H := connectedComponentIn (Δ.suspStructure.hypPart b) (BiSusp.north L) with hH
  have hℓH : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ H := fun t ht =>
    (isPreconnected_Icc.image ℓ hℓc.continuousOn).subset_connectedComponentIn
      ⟨1, ⟨zero_le_one, le_rfl⟩, hℓ1⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hreg t ht) ⟨t, ht, rfl⟩
  refine ⟨L, inferInstance, C, Δ, H, c, ℓ, hang, Δ.isSingularHSSurface, ⟨_, hN, rfl⟩,
    isClosed_closure.isCompact, ⟨hcc.continuousOn, hcm, hℓc.continuousOn,
      fun t ht => ⟨hℓH t ⟨ht.1, ht.2.le⟩, hnp t ht⟩, fun t ht e he hx => ?_⟩, frequently_ne ?_,
    BiSusp.north L, mem_connectedComponentIn hN, Or.inl rfl, ?_⟩
  · have h2 := hτv t ⟨ht.1, ht.2.le⟩
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' he (ŝ := fun _ : ℝ => (0 : ℝ)) continuous_const
      (x₀ := t) (τ := τ) (by rw [h2]; exact (hht' t ht).1) (by rw [h2]; exact (hht' t ht).2) hx
    refine ⟨g, ?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hg, eventually_mem_nhdsWithin]
      with t' h3 h4
    rw [hτv t' ⟨h4.1, h4.2.le⟩] at h3
    exact h3
  · intro t ht t' ht' he
    have h3 := congrArg (fun y : HS 2 => arcAngle C.pt (y : 𝕄) (Δ.vlift 0)) he
    simp only [hcdef, arc] at h3
    rw [arcAngle_arcPt _ (Δ.tpMk_vlift_ne 0) (hht' t ht).1 (hht' t ht).2,
      arcAngle_arcPt _ (Δ.tpMk_vlift_ne 0) (hht' t' ht').1 (hht' t' ht').2] at h3
    have := mul_right_cancel₀ hh0.ne' h3
    linarith
  · rw [← hℓ1]; exact (hℓc.tendsto 1).mono_left nhdsWithin_le_nhds

end Instances

end GX.HypComplete
