import GX.Lorentz.RegularMetric

/-!
# BBS § 6.3: « continuous » is needed in the definition of a time function

Target `T-bbs-s6-continuous-needed` (`roadmap/roadmap.toml`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N75 § 4). `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. It proves the ground of DEC-340 (a), said « by hand » in the findings of the rows
`bbsthm:stabletime` and `bbslem:singstable`. No label is marked. **0 `sorry`**, standard axioms only.

> As in the regular case, we can define time functions as maps $T: M \to \RR$ which are strictly increasing along any
> future oriented causal curve. (l.2375–2376)
>
> A Lorentzian manifold $(M, g)$ admits a time function if and only if it is \textit{stably causal.} Moreover, when a time
> function exists, then there is a smooth time function. (l.2395–2398)
>
> […] Therefore, $(M, g_0)$ admits a smooth time function if and only if $(M^\ast, g_0)$ admits a time function. (l.2425–2426)

## Main declarations

* **`slitCylinder_continuous_needed`**: on `(−dt² + dx² + dy²)/y²`, `y > 0`, `t` of period 4, less `{t = 0, x ≤ 1}` and `{t = 2, x ≥ −1}`,
  a function increases strictly along every causal curve (`slitTime`); no continuous one does; the metric is not stably causal. So, with the
  printed words alone (`IncreasesAlong`), the two sentences of l.2395–2398 are false.
* **`slitAdS_singstable_continuous_needed`**, **`slitAdS_stabletime_continuous_needed`**: the same on `slitAdS`, the open set of the
  quadric `AdS₃` which is left by `{x₀ t = 0, |y| ≤ 1 + √2}` and `{x₀² = t², |y| ≥ √2 − 1}` (`x₀`, `t`, `y` being here the coordinates of the quadric), with the curves, the smooth structure, the metric
  and the stable causality of record. It has no singular line, so `M* = M`. With the printed words alone (`IncreasesFor`) the second
  sentence of `bbslem:singstable` is false, and the first sentence of `bbsthm:stabletime` is false on an AdS spacetime.
* The first spacetime: `slitCylinder`, an open set of `ℂ × ℝ`, the point `(t, x, y)` being `(y e^{iπt/2}, x)` (`polar`).
  `polar_mem_iff`: the slits; `polar_eq_iff`: the period; `polar_arg`: every point has coordinates; `slitMetric`, a `LorentzMetric`;
  **`slitMetric_polar`**: in these coordinates it is `(−dt² + dx² + dy²)/y²`; `slitField`: `∂_t`.
* The plane `(t, x)`: `Gate`, off the slits; `timeF`: `t ∈ [0, 4)`, with 4 added where `0 ≤ t < 2`, `x > 1 − t`; **`timeF_local`**: it
  increases strictly, locally, along `|Δx| ≤ Δt`; **`no_continuous`**: a function periodic in `t` that increases along the segments
  of slope `|Δx| ≤ Δt` off the slits is not continuous; the proof uses light-like ones.
* `isTimeFunction_iff_increasesAlong`, `isTimeFunctionFor_iff_increasesFor`: the time functions of record are the printed ones that are
  continuous.

## The proof

A causal curve that crosses `t = 0` does it at an `x > 1`, so it has `x > 1 − t` until `t = 2`, where it meets the slit; one that crosses
`t = 2` does it at an `x < −1` and meets the slit of `t = 4`. The function `timeF` jumps on `x = 1 − t`, `0 < t < 2`, upwards along the
causal curves, `x + t` being non-decreasing on them; at every other point it is `t` plus a constant, near the point. That is local, and the increase
from one end of a curve to the other follows (`eq_or_rel_of_locally`). No continuous `T`: `(1, −ε) ≤ (3, −ε)` through `t = 2`,
`x = −1 − ε`, and `(3, ε) ≤ (5, ε)` through `t = 4`, `x = 1 + ε`; at the limit `T(1, 0) ≤ T(3, 0) ≤ T(5, 0) = T(1, 0)`. But
`T(1, 0) < T(3/2, −1/2) ≤ T(3, 0)`, the first two points being on a light-like segment.

For `slitMetric` the causal curves are the continuous ones of DEC-340 (b): they are locally chronological for `g − k g(V, ·)²`, of slope
`λ → 1` when `k → 0`, hence `|Δx| ≤ Δt` (`slitCurve_local`). « Not stably causal » is then the half « stably causal ⇒
time function » of `GX.MetricDomination.LorentzMetric.bbsthm_stabletime`.

In `AdS₃`, `t = 8θ/π`, `x = 8ρ/π − 2`, `ρ = arctan |y| ∈ [0, π/2)` the distance to the pole of the hemisphere (`adsPlane`): `ũAdS₃` is
conformal to `−dθ²` plus the metric of the hemisphere. The period of `t` is 16, so there are eight slits, four of each kind. With the
period 4, `x` would have to go beyond `[−1, 1]`, that is a 1-Lipschitz function to vary by more than `π` on the hemisphere, of diameter `π`.

## Hypothesis checklist

| the paper | here |
|---|---|
| « strictly increasing along any future oriented causal curve » (l.2375–2376) | ✓ `IncreasesAlong`, `IncreasesFor`: the clause of `IsTimeFunction`, `IsTimeFunctionFor`, without `Continuous`; between two parameters where the curve is not constant, DEC-338 (b), DEC-340 (a) |
| the causal curves | ✓ those of record, DEC-340 (b) for a metric, DEC-255 (a) for a singular structure. These classes contain the `C¹` future causal curves, so the function increases along these too |
| « Lorentzian manifold », « time oriented » (l.2395, l.497) | ✓ `slitMetric`, `restrictedMetric`, `C^∞`; `slitField`, `V` |
| « stably causal » (l.2389–2391, l.2411–2412) | ✓ `LorentzMetric.IsStablyCausal`, `GX.SingularDomination.IsStablyCausalFor` |
| `M` of § 6, `M*`, « smooth » on `M` (l.2425–2426) | ✓ `slitStructure`, κ = −1, `IsParticleStructure`; `regOpens`; `smoothStructureB ofRecord`, DEC-345, DEC-346 |

## SCOPE (disclosed)

* **(a)** That `(−dt² + dx² + dy²)/y²` has curvature −1, so that `slitCylinder` is an AdS spacetime too, is by hand: with
  `t ∈ ℝ` and no slit it is the half-space model of an open part of `AdS₃`, and `t ↦ t + 4` is an isometry of it. Nothing here uses it; the words « AdS spacetime » are for `slitAdS`.
* **(b)** That the two spacetimes are connected is by hand: each layer between two consecutive slits is connected, and is joined to the next by the
  opening between them.
* **(c)** The definitions of record are not changed: « continuous » is DEC-340 (a). Nothing is said of what the authors mean. It is
  the usual convention, and « As in the regular case » (l.2375) and « the usual notions of causality (causal curves, future, past, time
  functions...) in regular Lorentzian manifolds still hold » (l.2267–2268) may be taken to point to it. What is proved false is the
  theorem with the words of l.2375–2376 alone; with the usual convention it is true.
* **(d)** That `slitTime` is not continuous follows from the theorem and is not stated apart. The volume of the past, another such function by
  the findings of `bbslem:singstable`, is not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open Bundle Set Filter Topology Metric TopologicalSpace Relation

namespace GX.ContinuousNeeded

/-! ## 1. The two slits in the plane `(t, x)`, and the function -/

section Plane

/-- `(t, x)` is off the slits `{t ≡ 0 mod 4, x ≤ 1}` and `{t ≡ 2 mod 4, x ≥ −1}`. -/
def Gate (q : ℝ × ℝ) : Prop := (∀ n : ℤ, q.1 = 4 * n → 1 < q.2) ∧ ∀ n : ℤ, q.1 = 4 * n + 2 → q.2 < -1

/-- The representative of `t` mod 4 in `[0, 4)`. -/
def res (t : ℝ) : ℝ := t - 4 * ⌊t / 4⌋

/-- **The function**: `t` in `[0, 4)`, with 4 added on `{0 ≤ t < 2, x > 1 − t}`, the points that a future causal curve reaches from
`t = 0` before `t = 2`. -/
def timeF (q : ℝ × ℝ) : ℝ := if res q.1 < 2 ∧ 1 < res q.1 + q.2 then res q.1 + 4 else res q.1

theorem res_eq {t : ℝ} {n : ℤ} (h0 : 4 * n ≤ t) (h1 : t < 4 * n + 4) : res t = t - 4 * n := by
  have : ⌊t / 4⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [res, this]

theorem res_add (t : ℝ) (n : ℤ) : res (t + 4 * n) = res t := by
  have h : (t + 4 * n) / 4 = t / 4 + n := by ring
  rw [res, res, h, Int.floor_add_intCast]; push_cast; ring

theorem timeF_add (t x : ℝ) (n : ℤ) : timeF (t + 4 * n, x) = timeF (t, x) := by
  simp only [timeF, res_add]

theorem gate_of_between {q : ℝ × ℝ} (m : ℤ) (h0 : 2 * m < q.1) (h1 : q.1 < 2 * m + 2) : Gate q := by
  constructor <;> intro n hn <;> exfalso <;> rw [hn] at h0 h1
  · have a : 2 * m < 4 * n := by exact_mod_cast h0
    have b : 4 * n < 2 * m + 2 := by exact_mod_cast h1
    omega
  · have a : 2 * m < 4 * n + 2 := by exact_mod_cast h0
    have b : 4 * n + 2 < 2 * m + 2 := by exact_mod_cast h1
    omega

theorem gate_zero {q : ℝ × ℝ} (m : ℤ) (h : q.1 = 4 * m) (hx : 1 < q.2) : Gate q := by
  refine ⟨fun _ _ => hx, fun n hn => ?_⟩
  rw [h] at hn
  have : 4 * m = 4 * n + 2 := by exact_mod_cast hn
  omega

theorem gate_two {q : ℝ × ℝ} (m : ℤ) (h : q.1 = 4 * m + 2) (hx : q.2 < -1) : Gate q := by
  refine ⟨fun n hn => ?_, fun _ _ => hx⟩
  rw [h] at hn
  have : 4 * m + 2 = 4 * n := by exact_mod_cast hn
  omega

/-- **The function increases strictly, locally, along the relation `|Δx| ≤ Δt`**, at every point off the slits. -/
theorem timeF_local {q : ℝ × ℝ} (hq : Gate q) : ∃ δ > 0, ∀ a b : ℝ × ℝ, |a.1 - q.1| < δ → |a.2 - q.2| < δ → |b.1 - q.1| < δ →
    |b.2 - q.2| < δ → a.1 < b.1 → |b.2 - a.2| ≤ b.1 - a.1 → timeF a < timeF b := by
  obtain ⟨t, x⟩ := q
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊t / 4⌋ := ⟨_, rfl⟩
  have h0 : 4 * n ≤ t := by have := Int.floor_le (t / 4); rw [← hn] at this; linarith
  have h1 : t < 4 * n + 4 := by have := Int.lt_floor_add_one (t / 4); rw [← hn] at this; linarith
  rcases h0.eq_or_lt with h0 | h0
  · -- on `t = 0`: the function is `t + 4` near the point
    have hx : 1 < x := hq.1 n h0.symm
    refine ⟨min 1 ((x - 1) / 2), lt_min one_pos (by linarith), fun a b h1 h2 h3 h4 h5 _ => ?_⟩
    have key : ∀ a : ℝ × ℝ, |a.1 - t| < min 1 ((x - 1) / 2) → |a.2 - x| < min 1 ((x - 1) / 2) →
        timeF a = a.1 - 4 * n + 4 := fun a h1 h2 => by
      have h1 := abs_lt.1 (h1.trans_le (min_le_left _ _))
      have h1' := abs_lt.1 (h2.trans_le (min_le_right _ _))
      by_cases h : a.1 < 4 * n
      · have e : res a.1 = a.1 - 4 * (n - 1 : ℤ) := res_eq (by push_cast; linarith) (by push_cast; linarith)
        push_cast at e
        rw [timeF, if_neg (fun h' => by linarith [h'.1]), e]; ring
      · have e : res a.1 = a.1 - 4 * n := res_eq (not_lt.1 h) (by linarith)
        rw [timeF, if_pos ⟨by linarith, by linarith [not_lt.1 h]⟩, e]
    rw [key a h1 h2, key b h3 h4]; linarith
  rcases lt_trichotomy t (4 * n + 2) with h2 | h2 | h2
  · -- between `t = 0` and `t = 2`
    refine ⟨min (t - 4 * n) (4 * n + 2 - t), lt_min (by linarith) (by linarith), fun a b k1 _ k3 _ k5 k6 => ?_⟩
    have ea := abs_lt.1 (k1.trans_le (min_le_left _ _)); have ea' := abs_lt.1 (k1.trans_le (min_le_right _ _))
    have eb := abs_lt.1 (k3.trans_le (min_le_left _ _)); have eb' := abs_lt.1 (k3.trans_le (min_le_right _ _))
    simp only at ea ea' eb eb'
    have k7 := (abs_le.1 k6).1
    simp only [timeF, res_eq (t := a.1) (n := n) (by linarith) (by linarith), res_eq (t := b.1) (n := n) (by linarith) (by linarith)]
    split_ifs with c1 c2 c2
    · linarith
    · exact absurd ⟨by linarith, by linarith [c1.2]⟩ c2
    · linarith
    · linarith
  · -- on `t = 2`
    have hx : x < -1 := hq.2 n h2
    refine ⟨min 1 ((-1 - x) / 2), lt_min one_pos (by linarith), fun a b k1 k2 k3 k4 k5 _ => ?_⟩
    have key : ∀ a : ℝ × ℝ, |a.1 - t| < min 1 ((-1 - x) / 2) → |a.2 - x| < min 1 ((-1 - x) / 2) →
        timeF a = a.1 - 4 * n := fun a h1 h2 => by
      have h1 := abs_lt.1 (h1.trans_le (min_le_left _ _))
      have h1' := abs_lt.1 (h2.trans_le (min_le_right _ _))
      have e : res a.1 = a.1 - 4 * n := res_eq (by linarith) (by linarith)
      rw [timeF, e, if_neg]
      rintro ⟨c1, c2⟩; linarith
    rw [key a k1 k2, key b k3 k4]; linarith
  · -- between `t = 2` and `t = 4`
    refine ⟨min (t - (4 * n + 2)) (4 * n + 4 - t), lt_min (by linarith) (by linarith), fun a b k1 _ k3 _ k5 _ => ?_⟩
    have ea := abs_lt.1 (k1.trans_le (min_le_left _ _)); have ea' := abs_lt.1 (k1.trans_le (min_le_right _ _))
    have eb := abs_lt.1 (k3.trans_le (min_le_left _ _)); have eb' := abs_lt.1 (k3.trans_le (min_le_right _ _))
    simp only at ea ea' eb eb'
    simp only [timeF, res_eq (t := a.1) (n := n) (by linarith) (by linarith), res_eq (t := b.1) (n := n) (by linarith) (by linarith)]
    rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]; linarith

/-- **No continuous function increases along the segments of slope `|Δx| ≤ Δt`, `Δx ≠ 0`, off the slits**, if it is periodic in `t`,
of some period `4k`. The segments used are light-like. Only `|x| < 2` is used. -/
theorem no_continuous (h : ℝ × ℝ → ℝ) (k : ℕ) (hk : 0 < k) (hper : ∀ t x, |x| < 2 → h (t + 4 * k, x) = h (t, x))
    (hc : ∀ q, Gate q → |q.2| < 2 → ContinuousAt h q)
    (hm : ∀ a b : ℝ × ℝ, |a.2| < 2 → |b.2| < 2 → a.1 < b.1 → |b.2 - a.2| ≤ b.1 - a.1 → a.2 ≠ b.2 →
      (∀ u ∈ Icc (0 : ℝ) 1, Gate (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2))) → h a < h b) : False := by
  -- one step through a gate, from the abscissa `x₀` at the time `t₀`
  have lim : ∀ (t₀ x₀ t₁ x₁ s : ℝ), Gate (t₀, x₀) → |x₀| < 2 → Gate (t₁, x₁) → |x₁| < 2 →
      (∀ ε : ℝ, 0 < ε → ε < 1 / 4 → h (t₀, x₀ + s * ε) < h (t₁, x₁ + s * ε)) → h (t₀, x₀) ≤ h (t₁, x₁) := by
    intro t₀ x₀ t₁ x₁ s g0 b0 g1 b1 hlt
    have key : ∀ t x, Gate (t, x) → |x| < 2 → Tendsto (fun ε : ℝ => h (t, x + s * ε)) (𝓝[>] 0) (𝓝 (h (t, x))) := by
      intro t x g b
      have h1 : Tendsto (fun ε : ℝ => (t, x + s * ε)) (𝓝[>] 0) (𝓝 (t, x)) := by
        have : Continuous fun ε : ℝ => (t, x + s * ε) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      exact (hc _ g b).tendsto.comp h1
    refine le_of_tendsto_of_tendsto (key _ _ g0 b0) (key _ _ g1 b1) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε using (hlt ε hε.1 hε.2).le
  have down : ∀ (m : ℤ) (a ε : ℝ), 0 ≤ a → a < 1 → 0 < ε → ε < 1 / 4 →
      h (4 * m + 1 + a, -a + -1 * ε) < h (4 * m + 3, 0 + -1 * ε) := by
    intro m a ε ha0 ha h0 h1
    refine (hm _ (4 * m + 2, -1 - ε) ?_ ?_ ?_ ?_ ?_ ?_).trans (hm _ _ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · simp only; linarith
    · rw [abs_le]; constructor <;> simp only <;> linarith
    · intro h; simp only at h; linarith
    · intro u hu
      rcases hu.2.eq_or_lt with rfl | hu1
      · exact gate_two m (by simp only; ring) (by simp only; linarith)
      · exact gate_of_between (2 * m) (by push_cast; nlinarith [hu.1]) (by push_cast; nlinarith [hu.1])
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · simp only; linarith
    · rw [abs_le]; constructor <;> simp only <;> linarith
    · intro h; simp only at h; linarith
    · intro u hu
      rcases hu.1.eq_or_lt with rfl | hu1
      · exact gate_two m (by simp only; ring) (by simp only; linarith)
      · exact gate_of_between (2 * m + 1) (by push_cast; nlinarith [hu.2]) (by push_cast; nlinarith [hu.2])
  have up : ∀ (m : ℤ) (ε : ℝ), 0 < ε → ε < 1 / 4 → h (4 * m + 3, 0 + 1 * ε) < h (4 * m + 5, 0 + 1 * ε) := by
    intro m ε h0 h1
    refine (hm _ (4 * m + 4, 1 + ε) ?_ ?_ ?_ ?_ ?_ ?_).trans (hm _ _ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · simp only; linarith
    · rw [abs_le]; constructor <;> simp only <;> linarith
    · intro h; simp only at h; linarith
    · intro u hu
      rcases hu.2.eq_or_lt with rfl | hu1
      · exact gate_zero (m + 1) (by push_cast; ring) (by simp only; linarith)
      · exact gate_of_between (2 * m + 1) (by push_cast; nlinarith [hu.1]) (by push_cast; nlinarith [hu.1])
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · simp only; linarith
    · rw [abs_le]; constructor <;> simp only <;> linarith
    · intro h; simp only at h; linarith
    · intro u hu
      rcases hu.1.eq_or_lt with rfl | hu1
      · exact gate_zero (m + 1) (by push_cast; ring) (by simp only; linarith)
      · exact gate_of_between (2 * m + 2) (by push_cast; nlinarith [hu.2]) (by push_cast; nlinarith [hu.2])
  have godd : ∀ (m : ℤ) (x : ℝ), Gate ((2 * m + 1 : ℝ), x) := fun m x =>
    gate_of_between m (by simp only; linarith) (by simp only; linarith)
  have b0 : |(0 : ℝ)| < 2 := by norm_num
  have s1 : ∀ m : ℤ, h (4 * m + 1, 0) ≤ h (4 * m + 3, 0) := fun m => by
    refine lim _ _ _ _ (-1) ?_ b0 ?_ b0 fun ε h0 h1 => ?_
    · have := godd (2 * m) 0; push_cast at this; convert this using 2; ring
    · have := godd (2 * m + 1) 0; push_cast at this; convert this using 2; ring
    · simpa using down m 0 ε le_rfl one_pos h0 h1
  have s2 : ∀ m : ℤ, h (4 * m + 3, 0) ≤ h (4 * m + 5, 0) := fun m => by
    refine lim _ _ _ _ 1 ?_ b0 ?_ b0 fun ε h0 h1 => up m ε h0 h1
    · have := godd (2 * m + 1) 0; push_cast at this; convert this using 2; ring
    · have := godd (2 * m + 2) 0; push_cast at this; convert this using 2; ring
  have s3 : h (3 / 2, -1 / 2) ≤ h (3, 0) := by
    refine lim _ _ _ _ (-1) (gate_of_between 0 (by norm_num) (by norm_num)) (by rw [abs_lt]; norm_num) ?_ b0 fun ε h0 h1 => ?_
    · have := godd 1 0; norm_num at this; exact this
    · have := down 0 (1 / 2) ε (by norm_num) (by norm_num) h0 h1
      norm_num at this ⊢; exact this
  have s4 : h (1, 0) < h (3 / 2, -1 / 2) := by
    refine hm _ _ b0 (by rw [abs_lt]; norm_num) (by norm_num) (by rw [abs_le]; norm_num) (by norm_num) fun u hu => ?_
    exact gate_of_between 0 (by norm_num; linarith [hu.1]) (by norm_num; linarith [hu.2])
  have s5 : ∀ j : ℕ, h (3, 0) ≤ h (4 * j + 3, 0) := fun j => by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have e1 : 4 * ((j : ℤ) : ℝ) + 5 = 4 * ((j + 1 : ℤ) : ℝ) + 1 := by push_cast; ring
      have e2 : 4 * ((j + 1 : ℕ) : ℝ) + 3 = 4 * ((j + 1 : ℤ) : ℝ) + 3 := by push_cast; ring
      refine ih.trans ((s2 j).trans ?_)
      rw [e1, e2]; exact s1 (j + 1)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have s6 := (s5 j).trans (s2 j)
  have s7 := hper 1 0 b0
  have e : (1 : ℝ) + 4 * ((j + 1 : ℕ) : ℝ) = 4 * ((j : ℤ) : ℝ) + 5 := by push_cast; ring
  rw [e] at s7
  linarith

end Plane


/-! ## 2. The metric `(−dt² + dx² + dy²)/y²`, `y > 0`, `t` of period 4, less the two slits -/

section Metric

open scoped ContDiff Manifold
open GX.MetricDomination
open scoped GX.MetricDomination.LorentzMetric

/-- `f ↦ f*B` for a form `B x` that varies: `GX.MetricDomination.contMDiff_pullback` with a `C^∞` field `x ↦ B x` of forms. -/
theorem contMDiff_pullback_var {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : X → F →L[ℝ] F →L[ℝ] ℝ} (hB : ContMDiff I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ B) {φ : X → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (pullbackForm (I := I) (B x) φ x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have h1 := (hφ x₀).mfderiv_const (m := ∞) (by simp)
  set D := inTangentCoordinates I 𝓘(ℝ, F) id φ (mfderiv I 𝓘(ℝ, F) φ) x₀ with hD
  have h2 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x ↦ ((ContinuousLinearMap.compL ℝ E F ℝ).flip (D x)).comp ((B x).comp (D x))) x₀ :=
    (ContMDiffAt.clm_comp (contMDiffAt_const (c := (ContinuousLinearMap.compL ℝ E F ℝ).flip)
      |>.clm_apply h1) ((hB x₀).clm_comp h1))
  have hU : ∀ᶠ x in nhds x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  refine h2.congr_of_eventuallyEq (hU.mono fun x hx ↦ ?_)
  ext v w
  refine (inCoordinates_apply_eq₂ (F₁ := E) (E₁ := fun x : X ↦ TangentSpace I x) (F₂ := E)
    (E₂ := fun x : X ↦ TangentSpace I x) (F₃ := ℝ) (E₃ := fun _ : X ↦ ℝ)
    (by simpa using hx) (by simpa using hx) (by simp)).trans ?_
  simp [hD, ContinuousLinearMap.inCoordinates, inTangentCoordinates, pullbackForm_apply]
  rfl

/-- The model space of the example: `(z, x)`, `z = y e^{iπt/2}`. -/
local notation "𝕎" => ℂ × ℝ

/-- **The spacetime**: `(z, x) ∈ ℂ × ℝ`, `z = y e^{iπt/2}`, less `{t = 0, x ≤ 1}`, `{t = 2, x ≥ −1}` and `y = 0`
(`mem_slitCylinder`, `polar_mem_iff`, `ne_zero_of_mem`). -/
def slitCylinder : Opens (ℂ × ℝ) :=
  ⟨({p | p.1.im = 0 ∧ 0 ≤ p.1.re ∧ p.2 ≤ 1} ∪ {p | p.1.im = 0 ∧ p.1.re ≤ 0 ∧ -1 ≤ p.2})ᶜ, by
    have h1 : Continuous fun p : ℂ × ℝ => p.1.im := Complex.continuous_im.comp continuous_fst
    have h2 : Continuous fun p : ℂ × ℝ => p.1.re := Complex.continuous_re.comp continuous_fst
    refine (IsClosed.union ?_ ?_).isOpen_compl
    · exact (isClosed_eq h1 continuous_const).inter ((isClosed_le continuous_const h2).inter (isClosed_le continuous_snd continuous_const))
    · exact (isClosed_eq h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter (isClosed_le continuous_const continuous_snd))⟩

/-- The coordinates `(t, x, y)`: `(t, x, y) ↦ (y e^{iπt/2}, x)`. -/
def polar (t x y : ℝ) : ℂ × ℝ := (y * Complex.exp ((Real.pi / 2 * t : ℝ) * Complex.I), x)

theorem mem_slitCylinder {p : 𝕎} : p ∈ slitCylinder ↔ ¬ (p.1.im = 0 ∧ 0 ≤ p.1.re ∧ p.2 ≤ 1) ∧ ¬ (p.1.im = 0 ∧ p.1.re ≤ 0 ∧ -1 ≤ p.2) :=
  not_or

theorem ne_zero_of_mem {p : 𝕎} (h : p ∈ slitCylinder) : p.1 ≠ 0 := fun h0 => by
  obtain ⟨h1, h2⟩ := mem_slitCylinder.1 h
  simp only [h0, Complex.zero_im, Complex.zero_re, le_rfl, true_and, not_le] at h1 h2
  linarith

theorem polar_re (t x y : ℝ) : (polar t x y).1.re = y * Real.cos (Real.pi / 2 * t) := by
  simp only [polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem polar_im (t x y : ℝ) : (polar t x y).1.im = y * Real.sin (Real.pi / 2 * t) := by
  simp only [polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **The spacetime in the coordinates `(t, x, y)`, `y > 0`**: the two slits are removed. -/
theorem polar_mem_iff {t x y : ℝ} (hy : 0 < y) : polar t x y ∈ slitCylinder ↔ Gate (t, x) := by
  rw [mem_slitCylinder, polar_re, polar_im]
  show ¬ (_ ∧ _ ∧ x ≤ 1) ∧ ¬ (_ ∧ _ ∧ -1 ≤ x) ↔ _
  have hsin : y * Real.sin (Real.pi / 2 * t) = 0 ↔ ∃ m : ℤ, t = 2 * m := by
    rw [mul_eq_zero, or_iff_right hy.ne', Real.sin_eq_zero_iff]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    have := Real.pi_pos
    have h2 : Real.pi * (t - 2 * m) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_left this.ne']
  have hc0 : ∀ n : ℤ, Real.cos (Real.pi / 2 * (4 * n)) = 1 := fun n => by
    rw [show Real.pi / 2 * (4 * n) = n * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
  have hc2 : ∀ n : ℤ, Real.cos (Real.pi / 2 * (4 * n + 2)) = -1 := fun n => by
    rw [show Real.pi / 2 * (4 * n + 2) = Real.pi + n * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · simp only at hn ⊢
      by_contra hx
      exact h1 ⟨hsin.2 ⟨2 * n, by rw [hn]; push_cast; ring⟩, by rw [hn, hc0]; linarith, not_lt.1 hx⟩
    · simp only at hn ⊢
      by_contra hx
      exact h2 ⟨hsin.2 ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩, by rw [hn, hc2]; linarith, not_lt.1 hx⟩
  · rintro ⟨h1, h2⟩
    constructor <;> rintro ⟨h3, h4, h5⟩ <;> obtain ⟨m, rfl⟩ := hsin.1 h3 <;> rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
    · have := h1 n (by push_cast; ring); simp only at this; linarith
    · rw [show (2 : ℝ) * ((2 * n + 1 : ℤ) : ℝ) = 4 * n + 2 by push_cast; ring, hc2] at h4; linarith
    · rw [show (2 : ℝ) * ((2 * n : ℤ) : ℝ) = 4 * n by push_cast; ring, hc0] at h4; linarith
    · have := h2 n (by push_cast; ring); simp only at this; linarith

/-- Every point off the axis `z = 0` has coordinates `(t, x, y)`, `y > 0`. -/
theorem polar_arg {p : 𝕎} : polar (2 / Real.pi * p.1.arg) p.2 ‖p.1‖ = p := by
  have hπ := Real.pi_pos
  refine Prod.ext ?_ rfl
  rw [polar, show Real.pi / 2 * (2 / Real.pi * p.1.arg) = p.1.arg by field_simp]
  exact Complex.norm_mul_exp_arg_mul_I p.1

/-- **`t` has the period 4**: two points `(t, x, y)`, `y > 0`, are the same if and only if `t′ − t ∈ 4ℤ`, `x = x′`, `y = y′`. -/
theorem polar_eq_iff {t x y t' x' y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    polar t x y = polar t' x' y' ↔ (∃ n : ℤ, t' = t + 4 * n) ∧ x = x' ∧ y = y' := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    have h1 : (y * Complex.exp ((Real.pi / 2 * t : ℝ) * Complex.I) : ℂ) = y' * Complex.exp ((Real.pi / 2 * t' : ℝ) * Complex.I) :=
      congrArg Prod.fst h
    have h2 : y = y' := by
      have := congrArg norm h1
      rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hy'.le] at this
    subst h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hy.ne') h1).symm
    refine ⟨⟨n, ?_⟩, congrArg Prod.snd h, rfl⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    have h4 : Real.pi * (t' - t - 4 * n) = 0 := by linarith
    linarith [(mul_eq_zero.1 h4).resolve_left hπ.ne']
  · rintro ⟨⟨n, rfl⟩, rfl, rfl⟩
    refine Prod.ext ?_ rfl
    show (y * Complex.exp _ : ℂ) = y * Complex.exp _
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    push_cast; ring

/-- `dt` at `(z, x)`: `(2/π) Im(z̄ dz)/|z|²`. -/
def dtForm (p : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℝ :=
  (2 / Real.pi / Complex.normSq p.1) • (p.1.re • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
    p.1.im • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))

/-- `dy/y` at `(z, x)`: `Re(z̄ dz)/|z|²`. -/
def dyForm (p : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℝ :=
  (1 / Complex.normSq p.1) • (p.1.re • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    p.1.im • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))

theorem dtForm_apply (p v : 𝕎) : dtForm p v = 2 / Real.pi / Complex.normSq p.1 * (p.1.re * v.1.im - p.1.im * v.1.re) := rfl

theorem dyForm_apply (p v : 𝕎) : dyForm p v = 1 / Complex.normSq p.1 * (p.1.re * v.1.re + p.1.im * v.1.im) := rfl

/-- The form `(−dt² + dx² + dy²)/y²`, `y² = |z|²`. -/
def slitForm (p : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℝ :=
  (1 / Complex.normSq p.1) • ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℂ ℝ) -
    (dtForm p).smulRight (dtForm p)) + (dyForm p).smulRight (dyForm p)

theorem slitForm_apply (p v w : 𝕎) : slitForm p v w =
    (v.2 * w.2 - dtForm p v * dtForm p w) / Complex.normSq p.1 + dyForm p v * dyForm p w := by
  simp [slitForm]; ring

theorem contDiffAt_slitForm {p : 𝕎} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ slitForm p := by
  have h0 : Complex.normSq p.1 ≠ 0 := (Complex.normSq_pos.2 hp).ne'
  have hn : ContDiffAt ℝ ∞ (fun p : 𝕎 => Complex.normSq p.1) p := by
    have : (fun p : 𝕎 => Complex.normSq p.1) = fun p : 𝕎 => p.1.re * p.1.re + p.1.im * p.1.im := by
      funext p; exact Complex.normSq_apply _
    rw [this]
    have h1 : ContDiff ℝ ∞ fun p : 𝕎 => p.1.re := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).contDiff
    have h2 : ContDiff ℝ ∞ fun p : 𝕎 => p.1.im := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).contDiff
    exact ((h1.mul h1).add (h2.mul h2)).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun p : 𝕎 => p.1.re) p := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : 𝕎 => p.1.im) p := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ dtForm p := (contDiffAt_const.div hn h0).smul ((h1.smul contDiffAt_const).sub (h2.smul contDiffAt_const))
  have hy : ContDiffAt ℝ ∞ dyForm p := (contDiffAt_const.div hn h0).smul ((h1.smul contDiffAt_const).add (h2.smul contDiffAt_const))
  have sq : ∀ {f : 𝕎 → 𝕎 →L[ℝ] ℝ}, ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ (fun p => (f p).smulRight (f p)) p := fun {f} hf =>
    ((ContinuousLinearMap.smulRightL ℝ 𝕎 (𝕎 →L[ℝ] ℝ)).contDiff.contDiffAt.comp p hf).clm_apply hf
  exact ((contDiffAt_const.div hn h0).smul (contDiffAt_const.sub (sq ht))).add (sq hy)

/-- The differential of the inclusion of an open set of a normed space is the identity: the tangent spaces are the space. -/
theorem hasMFDerivAt_incl {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Opens W} (x : U) :
    HasMFDerivAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : U → W) x (ContinuousLinearMap.id ℝ W) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine ((hasFDerivAt_id (𝕜 := ℝ) (extChartAt 𝓘(ℝ, W) x x)).hasFDerivWithinAt).congr_of_eventuallyEq ?_ ?_
  · refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, W)) x] with y hy
    have := (extChartAt 𝓘(ℝ, W) x).right_inv hy
    simpa [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq] using this
  · have := (extChartAt 𝓘(ℝ, W) x).left_inv (mem_extChartAt_source x)
    simp [writtenInExtChartAt]
    rfl

theorem slitForm_pos_sq {p : 𝕎} (hp : p.1 ≠ 0) (v : 𝕎) (h : dtForm p v = 0) (hv : v ≠ 0) : 0 < slitForm p v v := by
  have hn := Complex.normSq_pos.2 hp
  have hπ := Real.pi_pos
  rw [slitForm_apply, h, mul_zero, sub_zero]
  have h1 : 0 ≤ v.2 * v.2 / Complex.normSq p.1 := div_nonneg (mul_self_nonneg _) hn.le
  rcases (add_nonneg h1 (mul_self_nonneg (dyForm p v))).eq_or_lt with h2 | h2
  · exfalso
    have h3 : dyForm p v = 0 := mul_self_eq_zero.1 (by linarith [mul_self_nonneg (dyForm p v)])
    have h4 : v.2 = 0 := by
      have : v.2 * v.2 / Complex.normSq p.1 = 0 := by linarith [mul_self_nonneg (dyForm p v)]
      exact mul_self_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right hn.ne')
    rw [dyForm_apply] at h3
    rw [dtForm_apply] at h
    have h5 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    have h6 := (mul_eq_zero.1 h).resolve_left (by positivity)
    rw [Complex.normSq_apply] at hn
    have h7 : v.1.re = 0 := by
      have : (p.1.re * p.1.re + p.1.im * p.1.im) * v.1.re = 0 := by linear_combination p.1.re * h5 - p.1.im * h6
      exact (mul_eq_zero.1 this).resolve_left hn.ne'
    have h8 : v.1.im = 0 := by
      have : (p.1.re * p.1.re + p.1.im * p.1.im) * v.1.im = 0 := by linear_combination p.1.im * h5 + p.1.re * h6
      exact (mul_eq_zero.1 this).resolve_left hn.ne'
    exact hv (Prod.ext (Complex.ext h7 h8) h4)
  · exact h2

/-- The vector `∂_t` at `(z, x)`: `(iπz/2, 0)`. -/
def dirT (p : ℂ × ℝ) : ℂ × ℝ := ((Real.pi / 2 : ℝ) * Complex.I * p.1, 0)

theorem dtForm_dirT {p : 𝕎} (hp : p.1 ≠ 0) : dtForm p (dirT p) = 1 := by
  have hn := (Complex.normSq_pos.2 hp).ne'
  have hπ := Real.pi_pos.ne'
  have e1 : (dirT p).1.im = Real.pi / 2 * p.1.re := by simp [dirT]
  have e2 : (dirT p).1.re = -(Real.pi / 2 * p.1.im) := by simp [dirT]
  rw [dtForm_apply, e1, e2, div_mul_eq_mul_div, div_eq_one_iff_eq hn, Complex.normSq_apply]
  field_simp
  ring

theorem dyForm_dirT (p : 𝕎) : dyForm p (dirT p) = 0 := by
  have e1 : (dirT p).1.im = Real.pi / 2 * p.1.re := by simp [dirT]
  have e2 : (dirT p).1.re = -(Real.pi / 2 * p.1.im) := by simp [dirT]
  rw [dyForm_apply, e1, e2]; ring

theorem slitForm_dirT {p : 𝕎} (hp : p.1 ≠ 0) (v : 𝕎) : slitForm p (dirT p) v = -(dtForm p v / Complex.normSq p.1) := by
  rw [slitForm_apply, dtForm_dirT hp, dyForm_dirT]
  simp [dirT]; ring

/-- **The metric `(−dt² + dx² + dy²)/y²`** of `slitCylinder` (`slitMetric_polar`). A tangent vector at a point is a vector of `ℂ × ℝ`. -/
def slitMetric : LorentzMetric 𝓘(ℝ, ℂ × ℝ) slitCylinder where
  val p := show ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℝ from slitForm (p : ℂ × ℝ)
  symm p v w := by
    show slitForm (p : 𝕎) v w = slitForm (p : 𝕎) w v
    rw [slitForm_apply, slitForm_apply]; ring
  signature p := by
    have hp := ne_zero_of_mem p.2
    have hn := Complex.normSq_pos.2 hp
    refine ⟨dirT p, ?_, fun v h hv => ?_⟩
    · show slitForm (p : 𝕎) (dirT p) (dirT p) < 0
      rw [slitForm_dirT hp, dtForm_dirT hp]
      exact neg_neg_of_pos (by positivity)
    · have h1 : slitForm (p : 𝕎) (dirT p) v = 0 := h
      rw [slitForm_dirT hp, neg_eq_zero] at h1
      exact slitForm_pos_sq hp v ((div_eq_zero_iff.1 h1).resolve_right hn.ne') hv
  smooth := by
    have h1 : ContMDiff 𝓘(ℝ, 𝕎) 𝓘(ℝ, 𝕎 →L[ℝ] 𝕎 →L[ℝ] ℝ) ∞ fun p : slitCylinder => slitForm (p : 𝕎) := fun p =>
      contMDiffAt_subtype_iff.2 (contDiffAt_slitForm (ne_zero_of_mem p.2)).contMDiffAt
    have h2 := contMDiff_pullback_var h1 (contMDiff_subtype_val (I := 𝓘(ℝ, 𝕎)) (n := ∞) (U := slitCylinder))
    refine h2.congr fun p => ?_
    have h3 : (pullbackForm (I := 𝓘(ℝ, 𝕎)) (slitForm (p : 𝕎)) (Subtype.val : slitCylinder → 𝕎) p : 𝕎 →L[ℝ] 𝕎 →L[ℝ] ℝ) =
        slitForm (p : 𝕎) := by
      unfold pullbackForm
      rw [(hasMFDerivAt_incl p).mfderiv]
      rfl
    exact congrArg (TotalSpace.mk' (𝕎 →L[ℝ] 𝕎 →L[ℝ] ℝ)
      (E := fun x : slitCylinder ↦ TangentSpace 𝓘(ℝ, 𝕎) x →L[ℝ] TangentSpace 𝓘(ℝ, 𝕎) x →L[ℝ] ℝ) p) h3.symm

theorem slitMetric_val (p : slitCylinder) (v w : 𝕎) : slitMetric.val p v w =
    (v.2 * w.2 - dtForm p v * dtForm p w) / Complex.normSq (p : 𝕎).1 + dyForm p v * dyForm p w := slitForm_apply _ _ _

/-- The coordinates `(t, x, y)` as one map. -/
def polarMap (q : ℝ × ℝ × ℝ) : ℂ × ℝ := polar q.1 q.2.1 q.2.2

theorem contDiff_polarMap : ContDiff ℝ ∞ polarMap := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((Real.pi / 2 * q.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (h2.mul (h1.mul contDiff_const).cexp).prodMk (contDiff_fst.comp contDiff_snd)

theorem polarMap_velocity {t x y : ℝ} (hy : 0 < y) (a : ℝ × ℝ × ℝ) :
    (fderiv ℝ polarMap (t, x, y) a).2 = a.2.1 ∧ dtForm (polar t x y) (fderiv ℝ polarMap (t, x, y) a) = a.1 ∧
      dyForm (polar t x y) (fderiv ℝ polarMap (t, x, y) a) = a.2.2 / y ∧ Complex.normSq (polar t x y).1 = y ^ 2 := by
  have hπ := Real.pi_pos
  set E : ℂ := Complex.exp ((Real.pi / 2 * t : ℝ) * Complex.I) with hE
  have hd : fderiv ℝ polarMap (t, x, y) a = ((a.2.2 + y * (Real.pi / 2 * a.1 : ℝ) * Complex.I) * E, a.2.1) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((Real.pi / 2 * q.1 : ℝ) * Complex.I : ℂ))
        (Complex.I • Complex.ofRealCLM.comp ((Real.pi / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (t, x, y) := by
      have : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Real.pi / 2 * q.1) ((Real.pi / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (t, x, y) :=
        hasFDerivAt_fst.const_mul _
      exact (Complex.ofRealCLM.hasFDerivAt.comp _ this).mul_const Complex.I
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (t, x, y) :=
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
    have h3 := (h2.mul h1.cexp).prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).comp (t, x, y) (hasFDerivAt_snd (𝕜 := ℝ)))
    have h4 : HasFDerivAt polarMap _ (t, x, y) := h3
    refine (congrArg (fun L => L a) h4.fderiv).trans ?_
    refine Prod.ext ?_ ?_
    · simp [hE]; ring
    · simp
  have h0 : (polar t x y).1 = y * E := rfl
  have hE1 : E.re * E.re + E.im * E.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hE, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hnn : Complex.normSq (y * E) = y ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply E, hE1]; ring
  rw [hd]
  refine ⟨rfl, ?_, ?_, by rw [h0, hnn]⟩
  · rw [dtForm_apply, h0, hnn]
    simp
    field_simp
    linear_combination Real.pi * y * a.1 * hE1
  · rw [dyForm_apply, h0, hnn]
    simp
    field_simp
    linear_combination 2 * a.2.2 * hE1

/-- **In the coordinates `(t, x, y)`, `y > 0`, the metric is `(−dt² + dx² + dy²)/y²`**: `v`, `w` are the images, by the differential of
`(t, x, y) ↦ (y e^{iπt/2}, x)`, of the vectors `(a₁, a₂, a₃)` and `(b₁, b₂, b₃)`. -/
theorem slitMetric_polar {t x y : ℝ} (hy : 0 < y) (h : polar t x y ∈ slitCylinder) (a b : ℝ × ℝ × ℝ) :
    slitMetric.val ⟨polar t x y, h⟩ (fderiv ℝ polarMap (t, x, y) a) (fderiv ℝ polarMap (t, x, y) b) =
      (-(a.1 * b.1) + a.2.1 * b.2.1 + a.2.2 * b.2.2) / y ^ 2 := by
  obtain ⟨a1, a2, a3, a4⟩ := polarMap_velocity (t := t) (x := x) hy a
  obtain ⟨b1, b2, b3, -⟩ := polarMap_velocity (t := t) (x := x) hy b
  refine (slitMetric_val _ _ _).trans ?_
  simp only [a1, a2, a3, a4, b1, b2, b3]
  field_simp
  ring

/-- **The time orientation** `∂_t`. -/
def slitField (p : slitCylinder) : TangentSpace 𝓘(ℝ, ℂ × ℝ) p := dirT (p : ℂ × ℝ)

theorem contMDiff_slitField : ContMDiff 𝓘(ℝ, 𝕎) (𝓘(ℝ, 𝕎).prod 𝓘(ℝ, 𝕎)) ∞
    fun p : slitCylinder => (⟨p, slitField p⟩ : TangentBundle 𝓘(ℝ, 𝕎) slitCylinder) := by
  have h1 : ContMDiff 𝓘(ℝ, 𝕎) (𝓘(ℝ, 𝕎).prod 𝓘(ℝ, 𝕎)) ∞ fun p : 𝕎 => (⟨p, dirT p⟩ : TangentBundle 𝓘(ℝ, 𝕎) 𝕎) := by
    intro p
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have : ContDiff ℝ ∞ dirT := (contDiff_const.mul contDiff_fst).prodMk contDiff_const
    refine this.contMDiff.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show (trivializationAt 𝕎 (TangentSpace 𝓘(ℝ, 𝕎)) p ⟨z, dirT z⟩).2 = _
    rw [trivializationAt_model_space_apply]
  have hinv : ∀ p : slitCylinder, (mfderiv 𝓘(ℝ, 𝕎) 𝓘(ℝ, 𝕎) (Subtype.val : slitCylinder → 𝕎) p).IsInvertible := fun p =>
    ⟨ContinuousLinearEquiv.refl ℝ 𝕎, (hasMFDerivAt_incl p).mfderiv.symm⟩
  intro p
  have h2 := ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (h1 (p : 𝕎))
    (contMDiff_subtype_val (I := 𝓘(ℝ, 𝕎)) (n := ∞) (U := slitCylinder) p) (hinv p) (by simp)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  refine congrArg (TotalSpace.mk q) ?_
  show dirT (q : 𝕎) = (mfderiv 𝓘(ℝ, 𝕎) 𝓘(ℝ, 𝕎) (Subtype.val : slitCylinder → 𝕎) q).inverse (dirT (q : 𝕎))
  rw [(hasMFDerivAt_incl q).mfderiv]
  exact (congrArg (fun L : 𝕎 →L[ℝ] 𝕎 => L (dirT (q : 𝕎))) (ContinuousLinearMap.inverse_id (R := ℝ) (M := 𝕎))).symm

theorem slitMetric_isTimeOrientation : slitMetric.IsTimeOrientation slitField :=
  ⟨contMDiff_slitField.continuous, fun p => by
    have hp := ne_zero_of_mem p.2
    show slitForm (p : 𝕎) (dirT p) (dirT p) < 0
    rw [slitForm_dirT hp, dtForm_dirT hp]
    exact neg_neg_of_pos (div_pos one_pos (Complex.normSq_pos.2 hp))⟩

/-! ## 3. Its causal curves, its discontinuous time function, and why there is no continuous one -/

/-- **« Strictly increasing along any future oriented causal curve »** (l.2375–2376), the words alone: continuity is not asked. The
causal curves are those of `LorentzMetric.IsTimeFunction`. -/
def IncreasesAlong {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (T : X → ℝ) : Prop :=
  ∀ (J : Set ℝ) (c : ℝ → X), g.IsCausalCurveOn V J c → ∀ r ∈ J, ∀ r' ∈ J, (∃ s ∈ Icc r r', c s ≠ c r) → T (c r) < T (c r')

/-- The time functions of record (DEC-340 (a)) are the printed ones that are continuous. -/
theorem isTimeFunction_iff_increasesAlong {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {g : LorentzMetric I X}
    {V : ∀ x : X, TangentSpace I x} {T : X → ℝ} : g.IsTimeFunction V T ↔ Continuous T ∧ IncreasesAlong g V T := Iff.rfl

/-- **The function of `slitCylinder`**: `t ∈ [0, 4)`, with 4 added where `0 ≤ t < 2`, `x > 1 − t`. -/
def slitTime (p : slitCylinder) : ℝ := timeF (2 / Real.pi * (p : ℂ × ℝ).1.arg, (p : ℂ × ℝ).2)

theorem slitTime_eq {p : slitCylinder} {t x y : ℝ} (hy : 0 < y) (h : polar t x y = p) : slitTime p = timeF (t, x) := by
  obtain ⟨⟨n, hn⟩, hx, -⟩ := (polar_eq_iff hy (norm_pos_iff.2 (ne_zero_of_mem p.2))).1 (h.trans polar_arg.symm)
  rw [slitTime, hn, timeF_add, hx]

/-- A function on `slitCylinder` that is the restriction of a differentiable one. -/
theorem dreal_incl {f : 𝕎 → ℝ} {L : 𝕎 →L[ℝ] ℝ} {p : slitCylinder} (hf : HasFDerivAt f L p) :
    MDifferentiableAt 𝓘(ℝ, 𝕎) 𝓘(ℝ, ℝ) (fun q : slitCylinder => f q) p ∧
      ∀ v : 𝕎, LorentzMetric.dreal (I := 𝓘(ℝ, 𝕎)) (fun q : slitCylinder => f q) p v = L v := by
  have h := hf.hasMFDerivAt.comp p (hasMFDerivAt_incl p)
  refine ⟨h.mdifferentiableAt, fun v => ?_⟩
  exact congrArg (fun L : 𝕎 →L[ℝ] ℝ => L v) h.mfderiv

/-- The branch of `t` near a point `p₀`. -/
def branch (p₀ p : ℂ × ℝ) : ℝ := 2 / Real.pi * p₀.1.arg + 2 / Real.pi * (p.1 / p₀.1).arg

theorem polar_branch {p₀ : 𝕎} (h0 : p₀.1 ≠ 0) (p : 𝕎) : polar (branch p₀ p) p.2 ‖p.1‖ = p := by
  have hπ := Real.pi_pos.ne'
  refine Prod.ext ?_ rfl
  rw [polar, branch, show Real.pi / 2 * (2 / Real.pi * p₀.1.arg + 2 / Real.pi * (p.1 / p₀.1).arg) =
    p₀.1.arg + (p.1 / p₀.1).arg by field_simp]
  have h1 := Complex.norm_mul_exp_arg_mul_I p₀.1
  have h2 := Complex.norm_mul_exp_arg_mul_I (p.1 / p₀.1)
  have h3 : p.1 = p₀.1 * (p.1 / p₀.1) := by field_simp
  have h4 : (‖p.1‖ : ℂ) = ‖p₀.1‖ * ‖p.1 / p₀.1‖ := by
    rw [← Complex.ofReal_mul, ← norm_mul, ← h3]
  show (‖p.1‖ : ℂ) * _ = p.1
  rw [h4]
  conv_rhs => rw [h3]
  have h5 : Complex.exp (((p₀.1.arg + (p.1 / p₀.1).arg : ℝ) : ℂ) * Complex.I) =
      Complex.exp (p₀.1.arg * Complex.I) * Complex.exp ((p.1 / p₀.1).arg * Complex.I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [h5]
  linear_combination (‖p.1 / p₀.1‖ * Complex.exp ((p.1 / p₀.1).arg * Complex.I)) * h1 + p₀.1 * h2

theorem branch_self {p₀ : 𝕎} (h0 : p₀.1 ≠ 0) : branch p₀ p₀ = 2 / Real.pi * p₀.1.arg := by
  rw [branch, div_self h0, Complex.arg_one, mul_zero, add_zero]

theorem hasFDerivAt_branch {p₀ p : 𝕎} (h0 : p₀.1 ≠ 0) (h : p.1 / p₀.1 ∈ Complex.slitPlane) :
    HasFDerivAt (branch p₀) (dtForm p) p := by
  have hp : p.1 ≠ 0 := fun h' => by rw [h', zero_div] at h; exact Complex.zero_notMem_slitPlane h
  have k : HasFDerivAt (fun q : 𝕎 => q.1 / p₀.1) (p₀.1⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (p₀.1⁻¹)
  have h1 := HasFDerivAt.comp (g := Complex.log) p ((Complex.hasStrictDerivAt_log h).hasDerivAt.hasFDerivAt.restrictScalars ℝ) k
  have h2 := ((Complex.imCLM.hasFDerivAt.comp p h1).const_mul (2 / Real.pi)).const_add (2 / Real.pi * p₀.1.arg)
  have e : branch p₀ = fun x : 𝕎 => 2 / Real.pi * p₀.1.arg + 2 / Real.pi * (Complex.imCLM ∘ Complex.log ∘ fun q : 𝕎 => q.1 / p₀.1) x :=
    funext fun x => by simp [branch, Complex.log_im]
  rw [e]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h4 : (v.1 / p.1).im = 1 / Complex.normSq p.1 * (p.1.re * v.1.im - p.1.im * v.1.re) := by
    rw [Complex.div_im]; ring
  rw [dtForm_apply]
  have h5 : p₀.1⁻¹ * v.1 * (p.1 / p₀.1)⁻¹ = v.1 / p.1 := by field_simp
  have h6 : 2 / Real.pi * (p₀.1⁻¹ * v.1 * (p.1 / p₀.1)⁻¹).im =
      2 / Real.pi / Complex.normSq p.1 * (p.1.re * v.1.im - p.1.im * v.1.re) := by rw [h5, h4]; ring
  exact h6

/-- **Locally the causal curves satisfy `|Δx| ≤ Δt`**, `t` being the branch at the point, and `Δt > 0` if they are not constant. -/
theorem slitCurve_local {J : Set ℝ} {c : ℝ → slitCylinder} (hc : slitMetric.IsCausalCurveOn slitField J c) {s₀ : ℝ} (hs₀ : s₀ ∈ J)
    {δ : ℝ} (hδ : 0 < δ) : ∃ N ∈ 𝓝 s₀, (∀ s ∈ J ∩ N, |branch (c s₀) (c s) - branch (c s₀) (c s₀)| < δ ∧ |(c s : 𝕎).2 - (c s₀ : 𝕎).2| < δ) ∧
      ∀ s ∈ J ∩ N, ∀ t ∈ J ∩ N, s < t → c s = c t ∨ branch (c s₀) (c s) < branch (c s₀) (c t) ∧
        |(c t : 𝕎).2 - (c s : 𝕎).2| ≤ branch (c s₀) (c t) - branch (c s₀) (c s) := by
  set p₀ : 𝕎 := (c s₀).1 with hp₀
  have h0 : p₀.1 ≠ 0 := ne_zero_of_mem (c s₀).2
  have hn0 := Complex.normSq_pos.2 h0
  have hsl : p₀.1 / p₀.1 ∈ Complex.slitPlane := by rw [div_self h0]; exact Complex.one_mem_slitPlane
  have hev : ∀ᶠ p : 𝕎 in 𝓝 p₀, p.1 / p₀.1 ∈ Complex.slitPlane ∧ Complex.normSq p₀.1 / 2 < Complex.normSq p.1 ∧
      |branch p₀ p - branch p₀ p₀| < δ ∧ |p.2 - p₀.2| < δ := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact (show Continuous fun p : 𝕎 => p.1 / p₀.1 from continuous_fst.div_const _).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hsl)
    · exact (Complex.continuous_normSq.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (half_lt_self hn0))
    · have := (((hasFDerivAt_branch h0 hsl).continuousAt.sub (continuousAt_const (y := branch p₀ p₀))).abs).eventually_lt_const (u := δ) (by simpa using hδ)
      exact this
    · have : ContinuousAt (fun p : 𝕎 => |p.2 - p₀.2|) p₀ := by fun_prop
      exact this.eventually_lt_const (by simpa using hδ)
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.mem_nhds_iff.1 hev
  have hU' : IsOpen (Subtype.val ⁻¹' U : Set slitCylinder) := hUo.preimage continuous_subtype_val
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hc.continuousOn s₀ hs₀ (hU'.mem_nhds hpU))
  have hmem : ∀ s ∈ J ∩ ball s₀ ε, (c s : 𝕎) ∈ U := fun s hs => hεs ⟨hs.2, hs.1⟩
  refine ⟨ball s₀ ε, ball_mem_nhds _ hε, fun s hs => (hU (hmem s hs)).2.2, fun s hs t ht hst => ?_⟩
  have hmaps : MapsTo c (Icc s t) (Subtype.val ⁻¹' U) := fun r hr =>
    hmem r ⟨hc.ordConnected.out hs.1 ht.1 hr, (convex_ball s₀ ε).ordConnected.out hs.2 ht.2 hr⟩
  by_cases hne : c s = c t
  · exact .inl hne
  refine .inr ?_
  -- the estimate for the metrics `g − k g(V, ·)²`
  have key : ∀ lam : ℝ, 1 < lam → branch p₀ (c s) < branch p₀ (c t) ∧
      |(c t : 𝕎).2 - (c s : 𝕎).2| ≤ lam * (branch p₀ (c t) - branch p₀ (c s)) := fun lam hl => by
    have hl0 : 0 < lam ^ 2 - 1 := by nlinarith
    have hk : 0 < (lam ^ 2 - 1) * (Complex.normSq p₀.1 / 2) := by positivity
    obtain ⟨m, hm, hmv⟩ := LorentzMetric.exists_dominates_val slitMetric_isTimeOrientation contMDiff_slitField hk
    have hch := (hc.eq_or_chron hm hU' hs.1 ht.1 hst.le hmaps).resolve_left hne
    -- the future time-like vectors of the wider metric
    have hcone : ∀ p ∈ (Subtype.val ⁻¹' U : Set slitCylinder), ∀ v : 𝕎, m.IsTimelike (x := p) v → m.val p (slitField p) v < 0 →
        0 < dtForm p v ∧ |v.2| < lam * dtForm p v := fun p hp v h1 h2 => by
      have hp0 := ne_zero_of_mem p.2
      have hn := Complex.normSq_pos.2 hp0
      have hnl := (hU hp).2.1
      set n := Complex.normSq (p : 𝕎).1 with hndef
      have e0 : ∀ w : 𝕎, slitMetric.val p (slitField p) w = -(dtForm p w / n) := fun w => slitForm_dirT hp0 w
      have e1 : slitMetric.val p (slitField p) (slitField p) = -(1 / n) := (e0 _).trans (by
        rw [show dtForm (p : 𝕎) (slitField p) = 1 from dtForm_dirT hp0])
      have h1' : m.val p v v < 0 := h1
      rw [hmv, slitMetric_val, e0] at h1'
      rw [hmv, e0, e1] at h2
      set τ := dtForm (p : 𝕎) v with hτ
      have h3 : 0 < τ := by
        by_contra hτ0
        have a1 : 0 ≤ -(τ / n) := by rw [← neg_div]; exact div_nonneg (by linarith) hn.le
        have a2 : 0 ≤ 1 / n * -(τ / n) := mul_nonneg (by positivity) a1
        nlinarith [mul_nonneg hk.le a2]
      refine ⟨h3, abs_lt_of_sq_lt_sq ?_ (by positivity)⟩
      have h4 : v.2 * v.2 / n < τ * τ / n + (lam ^ 2 - 1) * (Complex.normSq p₀.1 / 2) * (τ / n * (τ / n)) := by
        rw [sub_div] at h1'
        nlinarith [mul_self_nonneg (dyForm (p : 𝕎) v)]
      have h5 : (lam ^ 2 - 1) * (Complex.normSq p₀.1 / 2) * (τ / n * (τ / n)) ≤ (lam ^ 2 - 1) * (τ * τ / n) := by
        have : Complex.normSq p₀.1 / 2 * (τ / n * (τ / n)) ≤ n * (τ / n * (τ / n)) :=
          mul_le_mul_of_nonneg_right hnl.le (mul_self_nonneg _)
        have e : n * (τ / n * (τ / n)) = τ * τ / n := by field_simp
        rw [mul_assoc, ← e]
        exact mul_le_mul_of_nonneg_left this hl0.le
      have h6 : v.2 * v.2 / n < lam ^ 2 * (τ * τ) / n := by
        have : lam ^ 2 * (τ * τ) / n = τ * τ / n + (lam ^ 2 - 1) * (τ * τ / n) := by ring
        rw [this]; linarith
      have h7 := (div_lt_div_iff_of_pos_right hn).1 h6
      nlinarith
    have hb : ∀ p ∈ (Subtype.val ⁻¹' U : Set slitCylinder), HasFDerivAt (branch p₀) (dtForm p) (p : 𝕎) := fun p hp =>
      hasFDerivAt_branch h0 (hU hp).1
    have hx : ∀ p : 𝕎, HasFDerivAt (Prod.snd : 𝕎 → ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) p := fun p => hasFDerivAt_snd
    have l1 : branch p₀ (c s) < branch p₀ (c t) :=
      hch.lt (f := fun q : slitCylinder => branch p₀ q) (fun p hp => (dreal_incl (hb p hp)).1) fun p hp v h1 h2 => by
        rw [(dreal_incl (hb p hp)).2]; exact (hcone p hp v h1 h2).1
    have l2 : lam * branch p₀ (c s) - (c s : 𝕎).2 < lam * branch p₀ (c t) - (c t : 𝕎).2 :=
      hch.lt (f := fun q : slitCylinder => lam * branch p₀ q - (q : 𝕎).2)
        (fun p hp => (dreal_incl (f := fun q : 𝕎 => lam * branch p₀ q - q.2) (((hb p hp).const_mul lam).sub (hx p))).1) fun p hp v h1 h2 => by
        rw [(dreal_incl (f := fun q : 𝕎 => lam * branch p₀ q - q.2) (((hb p hp).const_mul lam).sub (hx p))).2]
        have := (abs_lt.1 (hcone p hp v h1 h2).2).2
        show 0 < lam * dtForm (p : 𝕎) v - (v : 𝕎).2
        linarith
    have l3 : lam * branch p₀ (c s) + (c s : 𝕎).2 < lam * branch p₀ (c t) + (c t : 𝕎).2 :=
      hch.lt (f := fun q : slitCylinder => lam * branch p₀ q + (q : 𝕎).2)
        (fun p hp => (dreal_incl (f := fun q : 𝕎 => lam * branch p₀ q + q.2) (((hb p hp).const_mul lam).add (hx p))).1) fun p hp v h1 h2 => by
        rw [(dreal_incl (f := fun q : 𝕎 => lam * branch p₀ q + q.2) (((hb p hp).const_mul lam).add (hx p))).2]
        have := (abs_lt.1 (hcone p hp v h1 h2).2).1
        show 0 < lam * dtForm (p : 𝕎) v + (v : 𝕎).2
        linarith
    exact ⟨l1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hl := (key 2 (by norm_num)).1
  refine ⟨hl, le_of_forall_pos_le_add fun η hη => ?_⟩
  have hd : 0 < branch p₀ (c t) - branch p₀ (c s) := sub_pos.2 hl
  refine ((key (1 + η / (branch p₀ (c t) - branch p₀ (c s))) (by have := div_pos hη hd; linarith)).2).trans (le_of_eq ?_)
  field_simp

/-- **A function strictly increasing along every causal curve**, not continuous. -/
theorem slitTime_increasesAlong : IncreasesAlong slitMetric slitField slitTime := by
  have key : ∀ (J : Set ℝ) (c : ℝ → slitCylinder), slitMetric.IsCausalCurveOn slitField J c → ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      c s = c t ∨ slitTime (c s) < slitTime (c t) := fun J c hc s hs t ht hst => by
    have hJ : Icc s t ⊆ J := hc.ordConnected.out hs ht
    refine LorentzMetric.eq_or_rel_of_locally (R := fun a b => slitTime a < slitTime b) (fun h h' => h.trans h') hst fun s₀ h0 => ?_
    have hp0 := ne_zero_of_mem (c s₀).2
    have hG : Gate (branch (c s₀) (c s₀), (c s₀ : 𝕎).2) := by
      rw [← polar_mem_iff (norm_pos_iff.2 hp0), polar_branch hp0]; exact (c s₀).2
    obtain ⟨δ, hδ, hloc⟩ := timeF_local hG
    obtain ⟨N, hN, h1, h2⟩ := slitCurve_local hc (hJ h0) hδ
    refine ⟨N, hN, fun a ha b hb hab => (h2 a ⟨hJ ha.1, ha.2⟩ b ⟨hJ hb.1, hb.2⟩ hab).imp id fun h3 => ?_⟩
    have ka := h1 a ⟨hJ ha.1, ha.2⟩
    have kb := h1 b ⟨hJ hb.1, hb.2⟩
    rw [slitTime_eq (norm_pos_iff.2 (ne_zero_of_mem (c a).2)) (polar_branch hp0 (c a)),
      slitTime_eq (norm_pos_iff.2 (ne_zero_of_mem (c b).2)) (polar_branch hp0 (c b))]
    exact hloc _ _ ka.1 ka.2 kb.1 kb.2 h3.1 h3.2
  intro J c hc r hr r' hr' ⟨s, hs, hne⟩
  have hsJ := hc.ordConnected.out hr hr' hs
  have h1 := (key J c hc r hr s hsJ hs.1).resolve_left (Ne.symm hne)
  rcases key J c hc s hsJ r' hr' hs.2 with h2 | h2
  · rwa [← h2]
  · exact h1.trans h2

/-- A curve in an open set of a normed space is `C¹` as soon as it is in the space. -/
theorem contMDiffOn_of_incl {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Opens W} {f : ℝ → U} {s : Set ℝ}
    (h : ContDiffOn ℝ 1 (fun r => (f r : W)) s) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, W) 1 f s := by
  intro r hr
  have hv : ∀ q : U, (chartAt W (f r)) q = (q : W) := fun q => by simp [TopologicalSpace.Opens.chartAt_eq]
  have ht : ∀ q : U, (q : W) ∈ (chartAt W (f r)).target := fun q => by
    rw [← hv q]; exact (chartAt W (f r)).map_source (by simp [TopologicalSpace.Opens.chartAt_eq])
  have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, W)) (n := 1) (x := f r)).comp (contMDiffOn_iff_contDiffOn.2 h) fun u _ => ht (f u)
  have h2 : ∀ u, f u = (chartAt W (f r)).symm (f u : W) := fun u => by
    have := (chartAt W (f r)).left_inv (x := f u) (by simp [TopologicalSpace.Opens.chartAt_eq])
    rw [hv] at this; exact this.symm
  exact (h1 r hr).congr (fun u _ => h2 u) (h2 r)

/-- **The straight segments of the plane `(t, x)`, `y = 1`, of slope `|Δx| ≤ Δt`, off the slits, are future causal arcs.** -/
theorem exists_arc {a b : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : |b.2 - a.2| ≤ b.1 - a.1)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, Gate (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2))) (ha : polar a.1 a.2 1 ∈ slitCylinder)
    (hb : polar b.1 b.2 1 ∈ slitCylinder) : ∃ c, slitMetric.IsCausalArc slitField univ c ⟨_, ha⟩ ⟨_, hb⟩ := by
  classical
  set c₀ : ℝ → 𝕎 := fun u => polarMap (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2), 1) with hc₀
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, c₀ u ∈ slitCylinder := fun u hu => (polar_mem_iff one_pos).2 (hG u hu)
  set c : ℝ → slitCylinder := fun u => if h : c₀ u ∈ slitCylinder then ⟨c₀ u, h⟩ else ⟨_, ha⟩ with hc
  have hcv : ∀ u ∈ Icc (0 : ℝ) 1, (c u : 𝕎) = c₀ u := fun u hu => by simp only [hc, dif_pos (hm u hu)]
  have hd : ∀ u, HasDerivAt c₀ (fderiv ℝ polarMap (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2), 1) (b.1 - a.1, b.2 - a.2, 0)) u := fun u => by
    have k1 : HasDerivAt (fun u : ℝ => (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2), (1 : ℝ))) (b.1 - a.1, b.2 - a.2, 0) u := by
      refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      · simpa using ((hasDerivAt_id u).mul_const (b.1 - a.1)).const_add a.1
      · simpa using ((hasDerivAt_id u).mul_const (b.2 - a.2)).const_add a.2
    exact ((contDiff_polarMap.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u k1
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕎) 1 c (Icc 0 1) := by
    refine contMDiffOn_of_incl (ContDiffOn.congr (f := c₀) ?_ hcv)
    have : ContDiff ℝ ∞ c₀ := contDiff_polarMap.comp (by fun_prop)
    exact (this.of_le (by simp)).contDiffOn
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕎) c (Icc 0 1) u (1 : ℝ) : 𝕎) =
      fderiv ℝ polarMap (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2), 1) (b.1 - a.1, b.2 - a.2, 0) := fun u hu => by
    have k1 := (hasMFDerivAt_incl (c u)).comp_hasMFDerivWithinAt u ((hC u hu).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] 𝕎, L = mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕎) c (Icc 0 1) u := ⟨_, rfl⟩
    have k2 : HasFDerivWithinAt (fun u => (c u : 𝕎)) L (Icc 0 1) u := by rw [hL]; exact k1.hasFDerivWithinAt
    have k3 := k2.hasDerivWithinAt.congr_of_mem (fun r hr => (hcv r hr).symm) hu
    exact (congrArg (fun L : ℝ →L[ℝ] 𝕎 => L 1) hL).symm.trans ((uniqueDiffOn_Icc one_pos u hu).eq_deriv _ k3 (hd u).hasDerivWithinAt)
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1, slitMetric.IsCausal (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕎) c (Icc 0 1) u (1 : ℝ)) ∧
      slitMetric.val (c u) (slitField (c u)) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕎) c (Icc 0 1) u (1 : ℝ)) < 0 := fun u hu => by
    set w : 𝕎 := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕎) c (Icc 0 1) u (1 : ℝ) with hw
    obtain ⟨v1, v2, v3, v4⟩ := polarMap_velocity (t := a.1 + u * (b.1 - a.1)) (x := a.2 + u * (b.2 - a.2)) one_pos (b.1 - a.1, b.2 - a.2, 0)
    rw [← hv u hu] at v1 v2 v3
    have hcu : (c u : 𝕎) = polar (a.1 + u * (b.1 - a.1)) (a.2 + u * (b.2 - a.2)) 1 := hcv u hu
    rw [← hcu] at v2 v3 v4
    have hsq : (b.2 - a.2) * (b.2 - a.2) ≤ (b.1 - a.1) * (b.1 - a.1) := by
      have := abs_le.1 h2; nlinarith
    refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
    · have h' : w = 0 := h
      have : dtForm (c u : 𝕎) w = 0 := by rw [h', map_zero]
      rw [v2] at this; simp only at this; linarith
    · refine (slitMetric_val (c u) w w).trans_le ?_
      rw [v1, v2, v3, v4]; norm_num; linarith
    · refine (slitForm_dirT (ne_zero_of_mem (c u).2) w).trans_lt ?_
      rw [v2, v4]; norm_num; linarith
  refine ⟨c, hC, ?_, ?_, mapsTo_univ _ _, fun u hu => (hvel u hu).1, fun u hu => (hvel u hu).2⟩
  · refine Subtype.ext ((hcv 0 (by simp)).trans ?_); simp [hc₀, polarMap]
  · refine Subtype.ext ((hcv 1 (by simp)).trans ?_); simp [hc₀, polarMap]

/-- **There is no continuous time function on `slitCylinder`.** -/
theorem slitMetric_no_isTimeFunction : ¬ ∃ T : slitCylinder → ℝ, slitMetric.IsTimeFunction slitField T := by
  rintro ⟨T, hT⟩
  set T' : 𝕎 → ℝ := Function.extend Subtype.val T 0 with hT'
  have hv : ∀ p : slitCylinder, T' p = T p := fun p => Subtype.val_injective.extend_apply _ _ _
  have hcont : ∀ p ∈ slitCylinder, ContinuousAt T' p := fun p hp => by
    refine (slitCylinder.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).1 ?_
    have : T' ∘ (Subtype.val : slitCylinder → 𝕎) = T := funext hv
    have h := hT.1.continuousAt (x := ⟨p, hp⟩)
    rw [← this] at h; exact h
  refine no_continuous (fun q => T' (polar q.1 q.2 1)) 1 one_pos (fun t x _ => ?_) (fun q hq _ => ?_) fun a b _ _ h1 h2 _ hG => ?_
  · exact congrArg T' ((polar_eq_iff one_pos one_pos).2 ⟨⟨-1, by push_cast; ring⟩, rfl, rfl⟩)
  · refine ContinuousAt.comp (f := fun q : ℝ × ℝ => polar q.1 q.2 1) (hcont _ ((polar_mem_iff one_pos).2 hq)) ?_
    have : Continuous fun q : ℝ × ℝ => polarMap (q.1, q.2, 1) := contDiff_polarMap.continuous.comp (by fun_prop)
    exact this.continuousAt
  · have ha : polar a.1 a.2 1 ∈ slitCylinder := (polar_mem_iff one_pos).2 (by simpa using hG 0 (by simp))
    have hb : polar b.1 b.2 1 ∈ slitCylinder := (polar_mem_iff one_pos).2 (by simpa using hG 1 (by simp))
    obtain ⟨c, hc⟩ := exists_arc h1 h2 hG ha hb
    have := hT.lt_of_arc slitMetric_isTimeOrientation hc
    rw [← hv, ← hv] at this
    exact this

/-- **`slitCylinder` is not stably causal**: every wider metric has a periodic time-like curve. -/
theorem slitMetric_isStablyCausal_false : ¬ slitMetric.IsStablyCausal := fun h =>
  haveI : LocallyCompactSpace slitCylinder := ChartedSpace.locallyCompactSpace (ℂ × ℝ) slitCylinder
  slitMetric_no_isTimeFunction ((LorentzMetric.bbsthm_stabletime slitMetric_isTimeOrientation).1.1 h)

/-- **« Continuous » is needed in `bbsthm:stabletime`.** On `(−dt² + dx² + dy²)/y²`, `y > 0`, `t` of period 4, less the slits
`{t = 0, x ≤ 1}` and `{t = 2, x ≥ −1}`, a function increases strictly along every causal curve, no continuous one does, and the metric is
not stably causal: with « strictly increasing along any future oriented causal curve » alone, both sentences are false. -/
theorem slitCylinder_continuous_needed :
    (∃ F : slitCylinder → ℝ, IncreasesAlong slitMetric slitField F) ∧
      (¬ ∃ T : slitCylinder → ℝ, slitMetric.IsTimeFunction slitField T) ∧ ¬ slitMetric.IsStablyCausal ∧
      ¬ (slitMetric.IsStablyCausal ↔ ∃ F : slitCylinder → ℝ, IncreasesAlong slitMetric slitField F) ∧
      ¬ ((∃ F : slitCylinder → ℝ, IncreasesAlong slitMetric slitField F) →
        ∃ F : slitCylinder → ℝ, IncreasesAlong slitMetric slitField F ∧ ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ F) :=
  ⟨⟨_, slitTime_increasesAlong⟩, slitMetric_no_isTimeFunction, slitMetric_isStablyCausal_false,
    fun h => slitMetric_isStablyCausal_false (h.2 ⟨_, slitTime_increasesAlong⟩), fun h => by
      obtain ⟨F, h1, h2⟩ := h ⟨_, slitTime_increasesAlong⟩
      exact slitMetric_no_isTimeFunction ⟨F, h2.continuous, h1⟩⟩

end Metric

/-! ## 4. The same in `AdS₃`: the quadric less eight slits -/

section AdS

open scoped ContDiff Manifold
open GX.SurgeryKey GX.SingularChartStructure GX.AdSCover GX.TimeAcrossLines GX.MetricDomination GX.InextensibleCurves
open GX.ExponentAtlas GX.RegularMetric GX.AcausalSlice
open scoped GX.MetricDomination.LorentzMetric

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)
local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

/-- **The spacetime**, an open set of the quadric `AdS₃ = {−x₀² − t² + |y|² = −1}`: `AdS₃` less `{x₀ t = 0, |y| ≤ 1 + √2}` and
`{x₀² = t², |y| ≥ √2 − 1}`. -/
def slitAdS : Opens (kModel (-1) 2) :=
  ⟨({q | (q : KAmb 2).1 * (q : KAmb 2).2.1 = 0 ∧ ‖(q : KAmb 2).2.2‖ ≤ 1 + √2} ∪
      {q | (q : KAmb 2).1 ^ 2 = (q : KAmb 2).2.1 ^ 2 ∧ √2 - 1 ≤ ‖(q : KAmb 2).2.2‖})ᶜ, by
    have h0 : Continuous fun q : kModel (-1) 2 => (q : KAmb 2).1 := continuous_fst.comp continuous_subtype_val
    have h1 : Continuous fun q : kModel (-1) 2 => (q : KAmb 2).2.1 := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have h2 : Continuous fun q : kModel (-1) 2 => ‖(q : KAmb 2).2.2‖ :=
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).norm
    exact (((isClosed_eq (h0.mul h1) continuous_const).inter (isClosed_le h2 continuous_const)).union
      ((isClosed_eq (h0.pow 2) (h1.pow 2)).inter (isClosed_le continuous_const h2))).isOpen_compl⟩

/-- The coordinates `(t, x)` on `ũAdS₃`: `t = 8θ/π` and `x = 8ρ/π − 2`, `ρ = arctan |y| ∈ [0, π/2)` being the distance to the pole of the
hemisphere. The metric is conformal to `−dθ²` plus that of the hemisphere, so `|Δx| ≤ Δt` along the future causal curves. -/
def adsPlane (z : AdSCover 2) : ℝ × ℝ := (8 / Real.pi * z.angle, 8 / Real.pi * Real.arctan ‖z.space‖ - 2)

theorem continuous_adsPlane : Continuous adsPlane :=
  (continuous_const.mul continuous_angle).prodMk ((continuous_const.mul (Real.continuous_arctan.comp continuous_space.norm)).sub
    continuous_const)

theorem tan_eq_sin_div {a : ℝ} (h : Real.cos a ≠ 0) : Real.tan a = Real.sin (2 * a) / (1 + Real.cos (2 * a)) := by
  rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp; ring

theorem arctan_sqrt_two_sub : Real.arctan (√2 - 1) = Real.pi / 8 := by
  have hπ := Real.pi_pos
  refine Real.arctan_eq_of_tan_eq ?_ ⟨by linarith, by linarith⟩
  rw [tan_eq_sin_div (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : 0 < √2 := by positivity
  rw [div_eq_iff (by positivity)]; linear_combination (-1 / 2) * h2

theorem arctan_sqrt_two_add : Real.arctan (1 + √2) = 3 * Real.pi / 8 := by
  have hπ := Real.pi_pos
  refine Real.arctan_eq_of_tan_eq ?_ ⟨by linarith, by linarith⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : 0 < √2 := by positivity
  rw [tan_eq_sin_div (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne',
    show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h4 : 1 + -(√2 / 2) ≠ 0 := by nlinarith
  rw [div_eq_iff h4]; linear_combination (1 / 2) * h2

/-- **The slits in the coordinates `(t, x)`.** -/
theorem adsCover_mem_slitAdS {z : AdSCover 2} : adsCover z ∈ slitAdS ↔ Gate (adsPlane z) := by
  have hπ := Real.pi_pos
  have hr := adsRad_pos z.space
  have e0 : ((adsCover z : kModel (-1) 2) : KAmb 2).1 = adsRad z.space * Real.cos z.angle := rfl
  have e1 : ((adsCover z : kModel (-1) 2) : KAmb 2).2.1 = adsRad z.space * Real.sin z.angle := rfl
  have e2 : ((adsCover z : kModel (-1) 2) : KAmb 2).2.2 = z.space := rfl
  have h : adsCover z ∈ slitAdS ↔ ¬ ((adsCover z : KAmb 2).1 * (adsCover z : KAmb 2).2.1 = 0 ∧ ‖(adsCover z : KAmb 2).2.2‖ ≤ 1 + √2) ∧
      ¬ ((adsCover z : KAmb 2).1 ^ 2 = (adsCover z : KAmb 2).2.1 ^ 2 ∧ √2 - 1 ≤ ‖(adsCover z : KAmb 2).2.2‖) := not_or
  have k0 : (adsCover z : KAmb 2).1 * (adsCover z : KAmb 2).2.1 = 0 ↔ ∃ n : ℤ, (adsPlane z).1 = 4 * n := by
    rw [e0, e1]
    have : adsRad z.space * Real.cos z.angle * (adsRad z.space * Real.sin z.angle) =
      adsRad z.space ^ 2 / 2 * Real.sin (2 * z.angle) := by rw [Real.sin_two_mul]; ring
    rw [this, mul_eq_zero, or_iff_right (by positivity), Real.sin_eq_zero_iff]
    refine exists_congr fun n => ?_
    show _ ↔ 8 / Real.pi * z.angle = _
    rw [div_mul_eq_mul_div, div_eq_iff hπ.ne']
    constructor <;> intro h <;> linarith
  have k1 : (adsCover z : KAmb 2).1 ^ 2 = (adsCover z : KAmb 2).2.1 ^ 2 ↔ ∃ n : ℤ, (adsPlane z).1 = 4 * n + 2 := by
    rw [e0, e1, ← sub_eq_zero]
    have : (adsRad z.space * Real.cos z.angle) ^ 2 - (adsRad z.space * Real.sin z.angle) ^ 2 =
      adsRad z.space ^ 2 * Real.cos (2 * z.angle) := by rw [Real.cos_two_mul']; ring
    rw [this, mul_eq_zero, or_iff_right (by positivity), Real.cos_eq_zero_iff]
    refine exists_congr fun n => ?_
    show _ ↔ 8 / Real.pi * z.angle = _
    rw [div_mul_eq_mul_div, div_eq_iff hπ.ne']
    constructor <;> intro h <;> linarith
  have l0 : 1 < (adsPlane z).2 ↔ ¬ ‖(adsCover z : KAmb 2).2.2‖ ≤ 1 + √2 := by
    rw [e2, not_le, ← Real.arctan_strictMono.lt_iff_lt (a := 1 + √2), arctan_sqrt_two_add]
    show 1 < 8 / Real.pi * Real.arctan ‖z.space‖ - 2 ↔ _
    rw [lt_sub_iff_add_lt, div_mul_eq_mul_div, lt_div_iff₀ hπ]
    constructor <;> intro h <;> linarith
  have l1 : (adsPlane z).2 < -1 ↔ ¬ √2 - 1 ≤ ‖(adsCover z : KAmb 2).2.2‖ := by
    rw [e2, not_le, ← Real.arctan_strictMono.lt_iff_lt (b := √2 - 1), arctan_sqrt_two_sub]
    show 8 / Real.pi * Real.arctan ‖z.space‖ - 2 < -1 ↔ _
    rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hπ]
    constructor <;> intro h <;> linarith
  rw [h, k0, k1, not_and, not_and, ← l0, ← l1]
  exact and_congr ⟨fun h n hn => h ⟨n, hn⟩, fun h ⟨n, hn⟩ => h n hn⟩ ⟨fun h n hn => h ⟨n, hn⟩, fun h ⟨n, hn⟩ => h n hn⟩

/-- **The function** on `AdS₃`: `timeF` of the coordinates `(t, x)` of any point of `ũAdS₃` above. -/
def adsTimeF (q : kModel (-1) 2) : ℝ := timeF (adsPlane (Function.surjInv surjective_adsCover q))

theorem adsTimeF_adsCover (z : AdSCover 2) : adsTimeF (adsCover z) = timeF (adsPlane z) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, n, hn⟩ := adsCover_eq_iff.1 (Function.surjInv_eq surjective_adsCover (adsCover z)).symm
  set w := Function.surjInv surjective_adsCover (adsCover z) with hw
  have : adsPlane w = ((adsPlane z).1 + 4 * ((4 * n : ℤ) : ℝ), (adsPlane z).2) := by
    refine Prod.ext ?_ ?_
    · show 8 / Real.pi * w.angle = 8 / Real.pi * z.angle + _
      rw [hn]; push_cast; field_simp; ring
    · show 8 / Real.pi * Real.arctan ‖w.space‖ - 2 = 8 / Real.pi * Real.arctan ‖z.space‖ - 2
      rw [h1]
  rw [adsTimeF, ← hw, this, timeF_add]

/-- The distance to the pole. -/
theorem adsSphDist_pole (z : AdSCover 2) : adsSphDist (mk 0 0) z = Real.arctan ‖z.space‖ := by
  have hπ := Real.pi_pos
  refine Real.injOn_cos ⟨adsSphDist_nonneg _ _, adsSphDist_le_pi _ _⟩
    ⟨Real.arctan_nonneg.2 (norm_nonneg _), by linarith [Real.arctan_lt_pi_div_two ‖z.space‖]⟩ ?_
  rw [cos_adsSphDist, Real.cos_arctan]
  simp [adsRad]

theorem abs_adsPlane_le (z w : AdSCover 2) : |(adsPlane w).2 - (adsPlane z).2| ≤ 8 / Real.pi * adsSphDist z w := by
  have hπ := Real.pi_pos
  have h1 := adsSphDist_triangle (mk 0 0) z w
  have h2 := adsSphDist_triangle (mk 0 0) w z
  rw [adsSphDist_comm w z] at h2
  rw [adsSphDist_pole, adsSphDist_pole] at h1 h2
  have e : (adsPlane w).2 - (adsPlane z).2 = 8 / Real.pi * (Real.arctan ‖w.space‖ - Real.arctan ‖z.space‖) := by
    show 8 / Real.pi * Real.arctan ‖w.space‖ - 2 - (8 / Real.pi * Real.arctan ‖z.space‖ - 2) = _
    ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

open Relation in
/-- **Along the causal curves of record of `AdS₃` that stay off the slits the function increases strictly.** -/
theorem adsTimeF_lt {C : Causal.Causality (kModel (-1) 2)} (hC : C.toPrecausality = adsQuadricStructure.precausality)
    {p q : kModel (-1) 2} (h : C.le slitAdS p q) (hne : p ≠ q) : adsTimeF p < adsTimeF q := by
  have hπ := Real.pi_pos
  have key : ∀ p q, CurveJoin (adsQuadricStructure.IsCurve (KLe (-1))) slitAdS p q → p = q ∨ adsTimeF p < adsTimeF q := by
    rintro _ _ ⟨γ, hγ, hγO, rfl, rfl⟩
    refine LorentzMetric.eq_or_rel_of_locally (R := fun a b => adsTimeF a < adsTimeF b) (fun h h' => h.trans h') zero_le_one
      fun s₀ hs₀ => ?_
    obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 s₀ hs₀ (notMem_empty _)
    obtain rfl := mem_singleton_iff.1 he
    obtain ⟨z₀, hz₀⟩ := surjective_adsCover (γ s₀)
    obtain ⟨σ, hσ, hσe⟩ := isCoveringMap_adsCover.isLocalHomeomorph z₀
    have hG : Gate (adsPlane z₀) := adsCover_mem_slitAdS.1 (hz₀ ▸ hγO s₀ hs₀)
    obtain ⟨δ, hδ, hloc⟩ := timeF_local hG
    -- a neighbourhood of `z₀` where the relation is read in the coordinates
    have hW : IsOpen {p : AdSCover 2 × AdSCover 2 | -1 < kPolar (-1) (adsCover p.1 : KAmb 2) (adsCover p.2 : KAmb 2) ∧
        |p.2.angle - p.1.angle| < Real.pi} := (isOpen_lt continuous_const continuous_kPolar_adsCover).inter
      (isOpen_lt ((continuous_angle.comp continuous_snd).sub (continuous_angle.comp continuous_fst)).abs continuous_const)
    have hm : (z₀, z₀) ∈ {p : AdSCover 2 × AdSCover 2 | -1 < kPolar (-1) (adsCover p.1 : KAmb 2) (adsCover p.2 : KAmb 2) ∧
        |p.2.angle - p.1.angle| < Real.pi} := by
      refine ⟨?_, by simp [hπ]⟩
      show -1 < kPolar (-1) (adsCover z₀ : KAmb 2) (adsCover z₀ : KAmb 2)
      rw [kPolar_adsCover, sub_self, adsSphDist_self]; norm_num
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hm)
    have hδ' : ∀ᶠ z in 𝓝 z₀, |(adsPlane z).1 - (adsPlane z₀).1| < δ ∧ |(adsPlane z).2 - (adsPlane z₀).2| < δ := by
      refine Filter.Eventually.and ?_ ?_
      · exact ((continuous_fst.comp continuous_adsPlane).sub continuous_const).abs.continuousAt.eventually_lt_const (by simpa using hδ)
      · exact ((continuous_snd.comp continuous_adsPlane).sub continuous_const).abs.continuousAt.eventually_lt_const (by simpa using hδ)
    have hσ0 : σ z₀ = γ s₀ := by rw [← hσe]; exact hz₀
    have hst : γ s₀ ∈ σ.target := hσ0 ▸ σ.map_source hσ
    have hs0 : σ.symm (γ s₀) = z₀ := by rw [← hσ0, σ.left_inv hσ]
    have hζ : ContinuousWithinAt (fun s => σ.symm (γ s)) (Icc 0 1) s₀ :=
      (σ.continuousAt_symm hst).comp_continuousWithinAt (hγ.1 s₀ hs₀)
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] s₀, γ s ∈ σ.target ∧ σ.symm (γ s) ∈ u ∧ σ.symm (γ s) ∈ v ∧
        |(adsPlane (σ.symm (γ s))).1 - (adsPlane z₀).1| < δ ∧ |(adsPlane (σ.symm (γ s))).2 - (adsPlane z₀).2| < δ := by
      have hζ' : Tendsto (fun s => σ.symm (γ s)) (𝓝[Icc 0 1] s₀) (𝓝 z₀) := by rw [← hs0]; exact hζ
      exact ((hγ.1 s₀ hs₀).eventually (σ.open_target.mem_nhds hst)).and
        ((hζ'.eventually hu).and ((hζ'.eventually hv).and (hζ'.eventually hδ')))
    obtain ⟨ε', hε', hN⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨Ioo (s₀ - ε) (s₀ + ε) ∩ ball s₀ ε', inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (ball_mem_nhds _ hε'),
      fun a ha b hb hab => ?_⟩
    obtain ⟨a1, a2, -, a4, a5⟩ := hN ⟨ha.2.2, ha.1⟩
    obtain ⟨b1, -, b3, b4, b5⟩ := hN ⟨hb.2.2, hb.1⟩
    have hR : KLe (-1) (γ a : KAmb 2) (γ b : KAmb 2) := (hw a ⟨ha.2.1, ha.1⟩).2 b ⟨hb.2.1, hb.1⟩ hab
    set za := σ.symm (γ a) with hza
    set zb := σ.symm (γ b) with hzb
    have ea : adsCover za = γ a := by rw [hσe]; exact σ.right_inv a1
    have eb : adsCover zb = γ b := by rw [hσe]; exact σ.right_inv b1
    obtain ⟨c1, c2⟩ := huv (show (za, zb) ∈ u ×ˢ v from ⟨a2, b3⟩)
    simp only at c1 c2
    rw [← ea, ← eb] at hR ⊢
    have hang : 0 ≤ zb.angle - za.angle := by
      have h3 := ((kle_neg_one_iff (adsCover za).2 (adsCover zb).2).1 hR).2.2
      rw [adsTime_adsCover] at h3
      by_contra hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hn) (abs_lt.1 c2).1
      have := mul_neg_of_pos_of_neg (mul_pos (adsRad_pos za.space) (adsRad_pos zb.space)) this
      linarith
    have hd := (kle_adsCover_iff c1 hang (abs_lt.1 c2).2).1 hR
    rcases hang.eq_or_lt with h0 | h0
    · left
      have h1 : adsSphDist za zb = 0 := le_antisymm (by linarith) (adsSphDist_nonneg _ _)
      have h2 : za.space = zb.space := (AdSHemi.adsSphDist_eq_zero_iff za.space zb.space).1 h1
      rw [AdSCover.ext_iff'.2 ⟨by linarith, h2⟩]
    · right
      rw [adsTimeF_adsCover, adsTimeF_adsCover]
      have e : (adsPlane zb).1 - (adsPlane za).1 = 8 / Real.pi * (zb.angle - za.angle) := by
        show 8 / Real.pi * zb.angle - 8 / Real.pi * za.angle = _
        ring
      refine hloc _ _ a4 a5 b4 b5 (sub_pos.1 ?_) ((abs_adsPlane_le za zb).trans ?_)
      · rw [e]; positivity
      · rw [e]; exact mul_le_mul_of_nonneg_left hd (by positivity)
  have h' : p = q ∨ adsTimeF p < adsTimeF q := by
    have h1 := (le_iff_of_toPrecausality hC slitAdS p q).1 h
    clear h hne
    induction h1 with
    | single h => exact key _ _ h
    | tail _ h ih =>
      rcases ih with rfl | ih
      · exact key _ _ h
      · rcases key _ _ h with rfl | h2
        · exact .inr ih
        · exact .inr (ih.trans h2)
  exact h'.resolve_left hne

theorem norm_single_one : ‖(EuclideanSpace.single 0 1 : 𝔼)‖ = 1 := by simp

/-- The point of `ũAdS₃` of coordinates `(t, x)`, `|x| < 2`, on a fixed ray `ℝ₊ e` of the space coordinate. -/
def adsRay (t x : ℝ) : AdSCover 2 := mk (Real.pi / 8 * t) (Real.tan (Real.pi / 8 * (x + 2)) • EuclideanSpace.single 0 1)

theorem ray_angle_mem {x : ℝ} (hx : |x| < 2) : 0 < Real.pi / 8 * (x + 2) ∧ Real.pi / 8 * (x + 2) < Real.pi / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  constructor <;> nlinarith

theorem norm_adsRay {t x : ℝ} (hx : |x| < 2) : ‖(adsRay t x).space‖ = Real.tan (Real.pi / 8 * (x + 2)) := by
  obtain ⟨h1, h2⟩ := ray_angle_mem hx
  show ‖Real.tan _ • (EuclideanSpace.single 0 1 : 𝔼)‖ = _
  rw [norm_smul, norm_single_one, mul_one, Real.norm_of_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2).le]

theorem adsPlane_adsRay {t x : ℝ} (hx : |x| < 2) : adsPlane (adsRay t x) = (t, x) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := ray_angle_mem hx
  rw [adsPlane, norm_adsRay hx, Real.arctan_tan (by linarith) h2]
  refine Prod.ext ?_ ?_
  · show 8 / Real.pi * (Real.pi / 8 * t) = t
    field_simp
  · show 8 / Real.pi * (Real.pi / 8 * (x + 2)) - 2 = x
    field_simp; ring

/-- Along the ray the distance is the difference of the coordinates `ρ = π(x + 2)/8`. -/
theorem adsSphDist_adsRay {t x t' x' : ℝ} (hx : |x| < 2) (hx' : |x'| < 2) :
    adsSphDist (adsRay t x) (adsRay t' x') = Real.pi / 8 * |x' - x| := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := ray_angle_mem hx
  obtain ⟨h1', h2'⟩ := ray_angle_mem hx'
  have hr : ∀ t x : ℝ, |x| < 2 → adsRad (adsRay t x).space = (Real.cos (Real.pi / 8 * (x + 2)))⁻¹ := fun t x hx => by
    obtain ⟨k1, k2⟩ := ray_angle_mem hx
    have h := Real.cos_arctan (Real.tan (Real.pi / 8 * (x + 2)))
    rw [Real.arctan_tan (by linarith) k2, one_div] at h
    rw [h, inv_inv, adsRad, norm_adsRay hx]
  have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne'
  have hc' := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2'⟩).ne'
  have e : Real.pi / 8 * |x' - x| = |Real.pi / 8 * (x' + 2) - Real.pi / 8 * (x + 2)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 8)]; ring_nf
  rw [e]
  refine Real.injOn_cos ⟨adsSphDist_nonneg _ _, adsSphDist_le_pi _ _⟩ ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩ ?_
  rw [cos_adsSphDist, hr t x hx, hr t' x' hx', Real.cos_abs, Real.cos_sub]
  have hi : inner ℝ (adsRay t x).space (adsRay t' x').space = Real.tan (Real.pi / 8 * (x + 2)) * Real.tan (Real.pi / 8 * (x' + 2)) := by
    show inner ℝ (Real.tan _ • (EuclideanSpace.single 0 1 : 𝔼)) (Real.tan _ • (EuclideanSpace.single 0 1 : 𝔼)) = _
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_single_one]; simp
  rw [hi, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  generalize Real.pi / 8 * (x + 2) = α at *
  generalize Real.pi / 8 * (x' + 2) = β at *
  field_simp

/-- **The straight segments of the plane `(t, x)`, of slope `|Δx| ≤ Δt`, off the slits, are causal curves of record.** -/
theorem adsRay_le {C : Causal.Causality (kModel (-1) 2)} (hC : C.toPrecausality = adsQuadricStructure.precausality)
    {a b : ℝ × ℝ} (ha : |a.2| < 2) (hb : |b.2| < 2) (h1 : a.1 < b.1) (h2 : |b.2 - a.2| ≤ b.1 - a.1)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, Gate (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2))) :
    C.le slitAdS (adsCover (adsRay a.1 a.2)) (adsCover (adsRay b.1 b.2)) := by
  have hπ := Real.pi_pos
  set γ : ℝ → AdSCover 2 := fun u => adsRay (a.1 + u * (b.1 - a.1)) (a.2 + u * (b.2 - a.2)) with hγ
  have hx : ∀ u ∈ Icc (0 : ℝ) 1, |a.2 + u * (b.2 - a.2)| < 2 := fun u hu => by
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have e : a.2 + u * (b.2 - a.2) = (1 - u) * a.2 + u * b.2 := by ring
    rw [e, abs_lt]
    rcases hu.1.eq_or_lt with rfl | h0
    · constructor <;> linarith
    · constructor <;> nlinarith [hu.2]
  have hcont : ContinuousOn γ (Icc 0 1) := by
    refine continuous_mk.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) (ContinuousOn.smul ?_ continuousOn_const))
    refine Real.continuousOn_tan_Ioo.comp (by fun_prop) fun u hu => ?_
    obtain ⟨k1, k2⟩ := ray_angle_mem (hx u hu)
    exact ⟨by linarith, k2⟩
  have hcurve : AdSCover.IsCausalCurve (KLe (-1)) γ := by
    refine ⟨hcont, fun s hs => ?_⟩
    obtain ⟨δ, hδ, hW⟩ := exists_parWin_near_diag hcont hs
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    obtain ⟨hP, habs⟩ := hW s₁ h₁ s₂ h₂
    have e1 : (γ s₂).angle - (γ s₁).angle = Real.pi / 8 * ((s₂ - s₁) * (b.1 - a.1)) := by
      show Real.pi / 8 * (a.1 + s₂ * (b.1 - a.1)) - Real.pi / 8 * (a.1 + s₁ * (b.1 - a.1)) = _
      ring
    have h0 : 0 < s₂ - s₁ := sub_pos.2 h12
    have e2 : adsSphDist (γ s₁) (γ s₂) = Real.pi / 8 * ((s₂ - s₁) * |b.2 - a.2|) := by
      rw [hγ, adsSphDist_adsRay (hx s₁ h₁.2) (hx s₂ h₂.2)]
      rw [show a.2 + s₂ * (b.2 - a.2) - (a.2 + s₁ * (b.2 - a.2)) = (s₂ - s₁) * (b.2 - a.2) by ring, abs_mul, abs_of_pos h0]
    refine (kle_adsCover_iff hP ?_ (abs_lt.1 habs).2).2 ?_
    · rw [e1]; have := sub_pos.2 h1; positivity
    · rw [e1, e2]; gcongr
  have hq : adsQuadricStructure.IsCurve (KLe (-1)) fun s => adsCover (γ s) := by
    refine ⟨continuous_adsCover.comp_continuousOn hcurve.1, fun s hs _ => ?_, fun s _ hl => absurd hl.1 (notMem_empty _)⟩
    obtain ⟨ε, hε, hw⟩ := hcurve.2 s hs
    exact ⟨_, mem_singleton _, ε, hε, fun t ht => ⟨trivial, fun t' ht' h => hw t ht t' ht' h⟩⟩
  refine (le_iff_of_toPrecausality hC _ _ _).2 (.single ⟨_, hq, fun u hu => ?_, ?_, ?_⟩)
  · exact adsCover_mem_slitAdS.2 (by rw [hγ]; simp only; rw [adsPlane_adsRay (hx u hu)]; exact hG u hu)
  · simp [hγ]
  · simp [hγ]

/-- **« Strictly increasing along any future oriented causal curve »** (l.2375–2376) for a singular structure `A`, the words alone:
continuity is not asked. The causal curves are those of `GX.TimeAcrossLines.IsTimeFunctionFor`. -/
def IncreasesFor {κ : ℝ} {M : Type*} [TopologicalSpace M] (A : SingularKStructure κ M) (T : M → ℝ) : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → M), IsCausalCurveOver A I γ → ∀ r ∈ I, ∀ r' ∈ I, (∃ s ∈ Icc r r', γ s ≠ γ r) → T (γ r) < T (γ r')

/-- The time functions of record (DEC-340 (a)) are the printed ones that are continuous. -/
theorem isTimeFunctionFor_iff_increasesFor {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {T : M → ℝ} :
    IsTimeFunctionFor A T ↔ Continuous T ∧ IncreasesFor A T := Iff.rfl

theorem increasesFor_of_le {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} (hκ : κ ≤ 0) {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} (h : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) : IncreasesFor A T :=
  fun _ _ hγ _ hr _ hr' hs => SmoothTimeFunction.lt_along_curve h ((causalCurveIn_iff hκ hC).2 hγ) hr hr' hs

/-- **The AdS structure** of `slitAdS`, that of the quadric. It has no singular line. -/
def slitStructure : SingularKStructure (-1) slitAdS := adsQuadricStructure.restrictOpens slitAdS

theorem slitStructure_sing : slitStructure.sing = ∅ := rfl

theorem slitStructure_isParticleStructure : slitStructure.IsParticleStructure := fun _ hx => absurd hx (notMem_empty _)

/-- The Causality of record of the quadric. -/
def quadricC : Causal.Causality (kModel (-1) 2) :=
  adsQuadricStructure.adsParticleCausality fun _ hx => absurd hx (notMem_empty _)

theorem quadricC_record : quadricC.toPrecausality = adsQuadricStructure.precausality :=
  adsQuadricStructure.adsParticleCausality_toPrecausality _

/-- The Causality of record of `slitAdS`. -/
def slitC : Causal.Causality slitAdS := (quadricC.restrict slitAdS).toSubtype

theorem slitC_record : slitC.toPrecausality = slitStructure.precausality := toPrecausality_restrict_toSubtype quadricC_record

/-- **A function strictly increasing along every causal curve of `slitAdS`.** -/
theorem slitStructure_increasesFor : IncreasesFor slitStructure fun q : slitAdS => adsTimeF q :=
  increasesFor_of_le (by norm_num) slitC_record fun x y h hne =>
    adsTimeF_lt quadricC_record ((le_restrict_iff x y).1 h) (Subtype.coe_injective.ne hne)

/-- **No continuous one**: `slitAdS` has no time function in the sense of record. -/
theorem slitStructure_no_isTimeFunctionFor : ¬ ∃ T : slitAdS → ℝ, IsTimeFunctionFor slitStructure T := by
  rintro ⟨T, hT⟩
  have hπ := Real.pi_pos
  obtain ⟨hTc, hTl⟩ := (isTimeFunctionFor_iff (by norm_num) slitC_record).1 hT
  set T' : kModel (-1) 2 → ℝ := Function.extend Subtype.val T 0 with hT'
  have hv : ∀ p : slitAdS, T' p = T p := fun p => Subtype.val_injective.extend_apply _ _ _
  have hcont : ∀ p ∈ slitAdS, ContinuousAt T' p := fun p hp => by
    refine (slitAdS.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).1 ?_
    have : T' ∘ (Subtype.val : slitAdS → kModel (-1) 2) = T := funext hv
    have h := hTc.continuousAt (x := ⟨p, hp⟩)
    rw [← this] at h; exact h
  have hmem : ∀ q : ℝ × ℝ, Gate q → |q.2| < 2 → adsCover (adsRay q.1 q.2) ∈ slitAdS := fun q hq hx =>
    adsCover_mem_slitAdS.2 (by rw [adsPlane_adsRay hx]; exact hq)
  refine no_continuous (fun q => T' (adsCover (adsRay q.1 q.2))) 4 (by norm_num) (fun t x _ => ?_) (fun q hq hx => ?_)
    fun a b ha hb h1 h2 hne hG => ?_
  · refine congrArg T' (adsCover_eq_iff.2 ⟨rfl, -1, ?_⟩)
    show Real.pi / 8 * t = Real.pi / 8 * (t + 4 * (4 : ℕ)) + 2 * Real.pi * (-1 : ℤ)
    push_cast; ring
  · refine ContinuousAt.comp (f := fun q : ℝ × ℝ => adsCover (adsRay q.1 q.2)) (hcont _ (hmem q hq hx)) ?_
    refine continuous_adsCover.continuousAt.comp (continuous_mk.continuousAt.comp (ContinuousAt.prodMk (by fun_prop)
      (ContinuousAt.smul ?_ continuousAt_const)))
    obtain ⟨k1, k2⟩ := ray_angle_mem hx
    refine ContinuousAt.comp (f := fun q : ℝ × ℝ => Real.pi / 8 * (q.2 + 2)) (Real.continuousAt_tan.2
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, k2⟩).ne') (by fun_prop)
  · have ha' := hmem a (by simpa using hG 0 (by simp)) ha
    have hb' := hmem b (by simpa using hG 1 (by simp)) hb
    have h3 := hTl ⟨_, ha'⟩ ⟨_, hb'⟩ ((le_restrict_iff _ _).2 (adsRay_le quadricC_record ha hb h1 h2 hG)) fun h => by
      obtain ⟨h4, -⟩ := adsCover_eq_iff.1 (congrArg Subtype.val h)
      have h5 := congrArg (fun y : 𝔼 => 8 / Real.pi * Real.arctan ‖y‖ - 2) h4
      have h6 : (adsPlane (adsRay a.1 a.2)).2 = (adsPlane (adsRay b.1 b.2)).2 := h5
      rw [adsPlane_adsRay ha, adsPlane_adsRay hb] at h6
      exact hne h6
    rw [← hv, ← hv] at h3
    exact h3

/-- **« Continuous » is needed in the second sentence of `bbslem:singstable`** (l.2425–2426), on an open set of `AdS₃`, a Hausdorff
and second countable AdS spacetime without singular line, so `M* = M`. With « strictly increasing along any future oriented causal curve »
alone, « `(M, g₀)` admits a smooth time function if and only if `(M*, g₀)` admits a time function » is false: the right side is true
and the left side false. In the reading of record both sides are false. -/
theorem slitAdS_singstable_continuous_needed :
    T2Space slitAdS ∧ SecondCountableTopology slitAdS ∧ slitStructure.sing = ∅ ∧
      letI := smoothStructureB ofRecord slitStructure_isParticleStructure
      (∃ F : slitStructure.regOpens → ℝ, IncreasesFor (slitStructure.restrictOpens slitStructure.regOpens) F) ∧
        (¬ ∃ T : slitAdS → ℝ, IncreasesFor slitStructure T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ∧
        (¬ ∃ T : slitStructure.regOpens → ℝ, IsTimeFunctionFor (slitStructure.restrictOpens slitStructure.regOpens) T) ∧
        ¬ ((∃ T : slitAdS → ℝ, IncreasesFor slitStructure T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ↔
          ∃ F : slitStructure.regOpens → ℝ, IncreasesFor (slitStructure.restrictOpens slitStructure.regOpens) F) := by
  obtain ⟨-, h1, h2, -⟩ := adsQuadric_instance
  haveI : T2Space slitAdS := inferInstance
  haveI : SecondCountableTopology slitAdS := inferInstance
  refine ⟨inferInstance, inferInstance, slitStructure_sing, ?_⟩
  letI := smoothStructureB ofRecord slitStructure_isParticleStructure
  have a1 : ∃ F : slitStructure.regOpens → ℝ, IncreasesFor (slitStructure.restrictOpens slitStructure.regOpens) F := by
    refine ⟨fun q => adsTimeF (q : slitAdS), increasesFor_of_le (by norm_num) (toPrecausality_restrict_toSubtype slitC_record)
      fun x y h hne => ?_⟩
    have h3 := slitC.le_mono le_top ((le_restrict_iff x y).1 h)
    exact adsTimeF_lt quadricC_record ((le_restrict_iff _ _).1 h3) (Subtype.coe_injective.ne (Subtype.coe_injective.ne hne))
  have a2 : ¬ ∃ T : slitAdS → ℝ, IncreasesFor slitStructure T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T := fun ⟨T, h3, h4⟩ =>
    slitStructure_no_isTimeFunctionFor ⟨T, h4.continuous, h3⟩
  exact ⟨a1, a2, fun h => slitStructure_no_isTimeFunctionFor (((timeFunction_tfae slitStructure_isParticleStructure).out 1 2).2 h),
    fun h => a2 (h.2 a1)⟩

/-- **The same with the metric**: `g₀` on `M* = M` is a `C^∞` Lorentzian metric, that of `AdS₃` in the charts, with a `C^∞` time orientation
`V`; a function increases strictly along every causal curve of `(g₀, V)`, no continuous one does; `g₀` is not stably causal, on `M` or on `M*`.
So the first sentence of `bbslem:singstable` holds here, and that of `bbsthm:stabletime`, with the printed words, is false on an AdS spacetime. -/
theorem slitAdS_stabletime_continuous_needed :
    letI := smoothStructureB ofRecord slitStructure_isParticleStructure
    haveI := isManifoldB ofRecord slitStructure_isParticleStructure
    ¬ SingularDomination.IsStablyCausalFor ofRecord slitStructure_isParticleStructure ∧
      ¬ (restrictedMetric ofRecord slitStructure_isParticleStructure).IsStablyCausal ∧
      ∃ V : ∀ x : slitStructure.regOpens, TangentSpace 𝓜 x,
        (restrictedMetric ofRecord slitStructure_isParticleStructure).IsTimeOrientation V ∧
        (∃ F : slitStructure.regOpens → ℝ, IncreasesAlong (restrictedMetric ofRecord slitStructure_isParticleStructure) V F) ∧
        (¬ ∃ T : slitStructure.regOpens → ℝ, (restrictedMetric ofRecord slitStructure_isParticleStructure).IsTimeFunction V T) ∧
        ¬ ((restrictedMetric ofRecord slitStructure_isParticleStructure).IsStablyCausal ↔
          ∃ F : slitStructure.regOpens → ℝ, IncreasesAlong (restrictedMetric ofRecord slitStructure_isParticleStructure) V F) := by
  obtain ⟨h1, h2, -, a1, -, a3, -⟩ := slitAdS_singstable_continuous_needed
  letI := smoothStructureB ofRecord slitStructure_isParticleStructure
  haveI := isManifoldB ofRecord slitStructure_isParticleStructure
  haveI : LocallyCompactSpace slitStructure.regOpens := ChartedSpace.locallyCompactSpace (ℝ × ℂ) slitStructure.regOpens
  have hs := (isAdsSmooth_smoothStructureB ofRecord slitStructure_isParticleStructure).restrictOpens slitStructure.regOpens
  have b1 : ¬ (restrictedMetric ofRecord slitStructure_isParticleStructure).IsStablyCausal := fun h =>
    slitStructure_no_isTimeFunctionFor ((regMetric_isStablyCausal_iff slitStructure_isParticleStructure
      (isAdsSmooth_smoothStructureB ofRecord slitStructure_isParticleStructure)).1 h)
  obtain ⟨V, hVs, hV⟩ := exists_isFutureField hs (sing_regOpens slitStructure)
  obtain ⟨F, hF⟩ := a1
  have hF' : IncreasesAlong (restrictedMetric ofRecord slitStructure_isParticleStructure) V F := fun J c hc r hr r' hr' hne =>
    hF J c ((isCausalCurveOver_iff (hs := hs) (h0 := sing_regOpens slitStructure) hV hVs).2 ⟨⟨r, hr⟩, hc⟩) r hr r' hr' hne
  refine ⟨fun h => b1 ((bbslem_singstable_ofRecord slitStructure_isParticleStructure).1.1 h), b1, V,
    hV.isTimeOrientation (hs := hs) (h0 := sing_regOpens slitStructure) hVs.continuous, ⟨F, hF'⟩, fun ⟨T, hT⟩ => ?_, fun h => b1 (h.2 ⟨F, hF'⟩)⟩
  exact a3 ⟨T, (isTimeFunctionFor_iff (hs := hs) (h0 := sing_regOpens slitStructure) hV hVs.continuous).2 hT⟩

end AdS

end GX.ContinuousNeeded
