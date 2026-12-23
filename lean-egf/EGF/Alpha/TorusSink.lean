import EGF.Alpha.Liouville
import EGF.Alpha.DensityTails
import EGF.DefEGF
import EGF.ToriMinimal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A floor on measurable weights is not enough on 𝕋²: a sink at a common fixed point of the moves

`theo:universality_true` — `main.tex:775` (statement `main.tex:775–776`). Not marked: the label is
marked in `EGF/Universality.lean` (`EGF.main_universality`); this file bounds what its conclusion
can be derived from, see SCOPE.

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients, then for any probability distributions $\Finit,\Fterm \ll \lambda$
> with density in $L^2(\lambda)$ and any $\varepsilon>0$, there exists
> $\foutstar\in L^2(\lambda)$ such that the generative flow
> $(\ForwardPolicyStar,\foutstar)$ from $\Finit$ to $\Fterm$ is such that
> $\delta\Finit(\Statespace)+\delta\Fterm(\Statespace)<\varepsilon$. (`main.tex:775–776`)

v2 (l.904 at `dd23fb9`, C-29) assumes « a finite invariant measure $\widehat\lambda$ equivalent to
$\lambda$ for which it is ergodic ».

**The example.** `𝒮 = 𝕋²`, `λ` the Haar probability, moves `Φᵢ(u) = Aᵢu + bᵢ`,
`A = (S, S⁻¹, T, T⁻¹)`, with a common fixed point `c` (`bᵢ = c − Aᵢc`; `b = 0` for `c = 0`), a floor
`0 < a < 1/11`. Let `(x, y)` be the representative of `u − c` in `(−1/2, 1/2]²`. Where
`max(|x|, |y|) < 1/4`: if `|x| ≥ |y|`, weight `1 − 3a` on the shear `(x ∓ y, y)` which gives
`|x| − |y|`, `a` on the three others; if `|x| < |y|`, `(1 − 2a)/2` on each of `S^{±1}`, `a` on each
of `T^{±1}`. Elsewhere `1/4` each. The policy runs the subtractive Euclid algorithm towards `c`.
With `Nₖ` the sup norm after `k` steps of that algorithm, `p > 2` and `θ ≥ 0` depending on `a`,
`W = ∑ₖ Nₖᵖ + θ N₀ᵖ 𝟙_{|x| < |y|}`, and `g = min(1, 4ᵖ W)` is superharmonic.

## What is proved (no `sorry`)

| | |
|---|---|
| **`torus_weights_bounded_below_not_universal`** | every `0 < a < 1/11`, every `c ∈ 𝕋²`, moves with common fixed point `c`, the measurable weights above, all `≥ a`: moves `λ`-preserving, stable under inverse, group ergodic for `λ`; policy ergodic for `λ`; every flow with it is an EGF of record (`IsEGFErgodic`); a measurable `g`, `0 ≤ g ≤ 1`, superharmonic at every point, not a.e. constant; the policy and the family `{π} × L²₊(λ)` not universal; for all `r, η > 0` a pair with bounded densities, `F_init` within `r` of `c`, `F_term` at distance `≥ 1/4`, errors `≥ 2 − η` for every finite `F_out`; no finite invariant `ν ≪ λ`, `ν ≠ 0`; weights in none of the three classes of `EGF/Alpha/Torus.lean`, at any uniform gap `0 < g ≤ 1/4`; uniform weights on the same moves: universal |
| `torus_weights_one_div_twentyone` | the planned numbers: `b = 0`, `a = 1/21`, weights `6/7`, `19/42`, `1/21` near `0` and `1/4` elsewhere, `p = 3`, `θ = 1/2`, `g = min(1, 64 W)` |
| `TorusWeightFloorUniversal`, **`not_torusWeightFloorUniversal`** | the positive form (`𝕋²`, moves `S^{±1}x + bᵢ`, `T^{±1}x + bᵢ`, measurable weights `≥ a`), false for every `a < 1/11` if the four moves have a common fixed point |
| `torusWeightFloorUniversal_of_near_quarter` | the same form, true for `a > 1/4 − 1807/1132800` (`≈ 0.2484`), every `b` (vacuous for `a > 1/4`) |
| `TorusSink.drift_ge`, `.drift_lt`, `.exists_tilt_iff` | the drift of `W` in the plane, values `∞` allowed, for `0 ≤ a ≤ 1/3`, resp. `0 ≤ a ≤ 1/2`: where `\|x\| ≥ \|y\|` it is `≤ 0` if `(1 − a)θ + (3 + 2ᵖ)a ≤ 1`, where `\|x\| < \|y\|` if `2ᵖa ≤ (1 − a)θ` (`p, θ ≥ 0`); for `0 ≤ a < 1` some `θ ≥ 0` meets both iff `(3 + 2·2ᵖ)a ≤ 1` (`1/19` at `p = 3`, `1/11` as `p → 2`) |
| `TorusSink.radius_sq_le`, `.exists_energy_le`, `.exists_volume_dioph_ne_zero` | `0 < κ ≤ 1`: at a `κ`-Diophantine point of `(0,1)²`, `Nₖ² ≤ 4/(κ(k + 2))`, so `∑ₖ Nₖᵖ` is bounded on these points for `p > 2`; for some such `κ` they are not null |
| `TorusSink.sum_steer_sinkE_le`, `.volume_sink_le_ne_zero` | on `𝕋²`, `c = 0`, `0 ≤ a ≤ 1/4`, `p, θ ≥ 0` with the two conditions: `g` superharmonic at every point; for `p > 2`, `θ ≥ 0`: `g ≤ δ` on a non-null set within `r` of `0`, all `r, δ > 0` |
| `TorusSink.steer_coe`, `.eq_shift_iff`, `.weights_eq_softmax` | the weights in the chart `\|x\|, \|y\| < 1/4`; the translations covered: `bᵢ = c − Aᵢc` for all `i` iff `c` is fixed by the four moves; for `0 < a ≤ 1/4` the weights are the softmax of measurable logits in `[log a, 0]` |

## Hypothesis checklist

| hypothesis of the positive results | in the example (`0 < a < 1/11`, common fixed point `c`) |
|---|---|
| `λ` finite; `𝒮` a compact connected manifold; the paper's minimal four moves (`main.tex:293`) | ✓ `𝕋²`, Haar probability; ⚠ translations `bᵢ = c − Aᵢc` only |
| moves preserving `λ`, stable under inverse, group ergodic for `λ` (`IsEGFErgodic`) | ✓ |
| weights measurable, `> 0`, sum `1`; policy ergodic for `λ` | ✓ `≥ a`; piecewise constant, not continuous |
| a finite invariant `λ̂ ≪ λ`, `λ̂ ≠ 0` (Theorem B.1 of v2; `IsEGFPolicy.isUniversalPolicy_of_invariant`) | ✗ **this one fails** |
| the three classes of `EGF/Alpha/Torus.lean` (`InTorusAlphaClass`) | ✗ none, at any uniform gap `0 < g ≤ 1/4` |
| two moves `T, T⁻¹`, `T` ergodic (`isUniversalPolicy_of_stepMoves`) | ✗ four moves |
| a non-zero finite invariant `μ ≪ λ`, for the moments of `1/h` under `αᵢ ≥ a` (`EGF/Alpha/DensityTails.lean`) | ✗ there is none, so that result says nothing here |
| bounded superharmonic functions constant (`universal_iff_superharmonic_const`, necessary) | ✗ `g` |

## SCOPE (disclosed)

The label is not marked. No statement of the paper or of v2 is refuted: in v2 an ergodic policy, no
measure named, is one ergodic for a finite invariant measure equivalent to `λ` (l.240). Read with
« ergodic for `λ` », v2 l.292 would be false, for the paper's own four moves at these translations.
They are few: `c ↦ (c − Aᵢc)ᵢ` is injective (by hand), a subtorus of dimension `2` of `(𝕋²)⁴`,
inside the paired translations, of dimension `4` (`TorusSink.moves_symm_mem`). The weights are
measurable and piecewise constant, discontinuous at `c`, across the sectors and at the edge of the
box `max(|x|, |y|) < 1/4` (read off `TorusSink.steer`, not a separate statement). **Continuous**
weights bounded below stay open on `𝕋²`: near `c` they are close to constant weights, for which `c`
repels (by hand, not proved here), so this mechanism does not reach them. Translations for which the
four moves have no common fixed point stay open, as do the sphere and floors from `1/11` to
`1/4 − 1807/1132800`: `1/11` is the limit of this construction, not claimed optimal. Other moves are
not treated here (two inverse moves: `EGF/Alpha/Liouville.lean`).
Whether a σ-finite invariant measure equivalent to `λ` exists is not treated. `∑ₖ Nₖᵖ` is shown
finite on a non-null set only, not a.e. The errors are bounded below for every finite outflow,
`≪ λ` or not; those of `IsUniversalPolicy` have bounded densities.

Deviations from the plan: every floor `a < 1/11`, with an exponent `p > 2` depending on `a`, in
place of `a = 1/21`, `p = 3`; any common fixed point `c` in place of `0`; the set of Diophantine
points is non-null for some `κ`, not made explicit. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-torus-sink` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TorusSink

/-! ## The subtractive Euclid algorithm on the plane -/

/-- One step of the subtractive Euclid algorithm on `(|x|, |y|)`: `(N, n) ↦ (N − n, n)`, `N` the
larger and `n` the smaller of `|x|`, `|y|`. -/
def euclid (z : ℝ × ℝ) : ℝ × ℝ := (max |z.1| |z.2| - min |z.1| |z.2|, min |z.1| |z.2|)

/-- The sup norm `N = max(|x|, |y|)`. -/
def radius (z : ℝ × ℝ) : ℝ := max |z.1| |z.2|

/-- **The energy** `V(z) = ∑ₖ Nₖᵖ ∈ [0, ∞]`, `Nₖ` the sup norm after `k` steps of the algorithm. -/
noncomputable def energy (p : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (radius (euclid^[k] z) ^ p)

/-- **The superharmonic function of the plane** `W = V + θ Nᵖ 𝟙_{|x| < |y|}`. -/
noncomputable def tilted (p θ : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  energy p z + if |z.1| < |z.2| then ENNReal.ofReal (θ * radius z ^ p) else 0

theorem radius_nonneg (z : ℝ × ℝ) : 0 ≤ radius z := (abs_nonneg _).trans (le_max_left _ _)

theorem measurable_radius : Measurable radius := by unfold radius; fun_prop

theorem measurable_euclid : Measurable euclid := by unfold euclid; fun_prop

theorem measurable_energy (p : ℝ) : Measurable (energy p) :=
  Measurable.tsum fun k =>
    ((measurable_radius.comp (measurable_euclid.iterate k)).pow_const p).ennreal_ofReal

theorem measurable_tilted (p θ : ℝ) : Measurable (tilted p θ) :=
  (measurable_energy p).add (Measurable.ite
    (measurableSet_lt (f := fun z : ℝ × ℝ => |z.1|) (g := fun z => |z.2|) (by fun_prop)
      (by fun_prop))
    ((measurable_radius.pow_const p).const_mul θ).ennreal_ofReal measurable_const)

/-- `V(z) = Nᵖ + V(euclid z)`. -/
theorem energy_eq (p : ℝ) (z : ℝ × ℝ) :
    energy p z = ENNReal.ofReal (radius z ^ p) + energy p (euclid z) := by
  unfold energy
  rw [tsum_eq_zero_add' (f := fun k : ℕ => ENNReal.ofReal (radius (euclid^[k] z) ^ p))
    ENNReal.summable]
  simp only [Function.iterate_zero, id, Function.iterate_succ_apply]

/-- `V(x, y) = V(y, x)`. -/
theorem energy_swap (p x y : ℝ) : energy p (x, y) = energy p (y, x) := by
  rw [energy_eq, energy_eq p (y, x)]
  simp only [euclid, radius, max_comm |x|, min_comm |x|]

/-- `V(N, n) = Nᵖ + V(N − n, n)` for `0 ≤ n ≤ N`. -/
theorem energy_pair (p : ℝ) {N n : ℝ} (h0 : 0 ≤ n) (h : n ≤ N) :
    energy p (N, n) = ENNReal.ofReal (N ^ p) + energy p (N - n, n) := by
  rw [energy_eq]
  simp only [euclid, radius, abs_of_nonneg h0, abs_of_nonneg (h0.trans h), max_eq_left h,
    min_eq_right h]

theorem radius_pow_le_energy (p : ℝ) (z : ℝ × ℝ) :
    ENNReal.ofReal (radius z ^ p) ≤ energy p z := by rw [energy_eq]; exact le_self_add

theorem tilted_le (p θ : ℝ) (z : ℝ × ℝ) :
    tilted p θ z ≤ energy p z + ENNReal.ofReal (θ * radius z ^ p) := by
  unfold tilted; split_ifs
  · exact le_rfl
  · exact add_le_add le_rfl zero_le

/-- A convex combination of four bounds `v + xᵢ`, `v ∈ [0, ∞]`. -/
theorem sum_four_le {c x : Fin 4 → ℝ} {f : Fin 4 → ℝ≥0∞} {v : ℝ≥0∞} {y : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, f i ≤ v + ENNReal.ofReal (x i))
    (hy : ∑ i, c i * x i ≤ y) : ∑ i, ENNReal.ofReal (c i) * f i ≤ v + ENNReal.ofReal y := by
  calc ∑ i, ENNReal.ofReal (c i) * f i
      ≤ ∑ i, ENNReal.ofReal (c i) * (v + ENNReal.ofReal (x i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (hf i) _
    _ = v + ENNReal.ofReal (∑ i, c i * x i) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hc i, hc1, ENNReal.ofReal_one, one_mul,
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i) (hx i)]
        simp only [ENNReal.ofReal_mul (hc _)]
    _ ≤ _ := by gcongr

/-- `(N + n)ᵖ ≤ 2ᵖ Nᵖ` for `0 ≤ n ≤ N`. -/
theorem add_rpow_le {p N n : ℝ} (hp : 0 ≤ p) (h0 : 0 ≤ n) (h : n ≤ N) :
    (N + n) ^ p ≤ 2 ^ p * N ^ p := by
  rw [← Real.mul_rpow (by norm_num) (h0.trans h)]
  exact Real.rpow_le_rpow (by linarith) (by linarith) hp

/-- **The drift where `|x| ≥ |y|`** (`N = |x|`, `n = |y|`): the images under `S^{±1}` have absolute
values `(n, N)`, the shear with weight `1 − 3a` gives `(N − n, n)`, the other `(N + n, n)`; `W` does
not increase on average if `(1 − a)θ + (3 + 2ᵖ)a ≤ 1` (`p, θ ≥ 0`, `0 ≤ a ≤ 1/3`). Values `∞` are
allowed. -/
theorem drift_ge {p θ a N n : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (ha3 : 3 * a ≤ 1)
    (h1 : (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1) (h0 : 0 ≤ n) (h : n ≤ N) :
    ENNReal.ofReal a * tilted p θ (n, N) + ENNReal.ofReal a * tilted p θ (n, N) +
      ENNReal.ofReal a * tilted p θ (N + n, n) + ENNReal.ofReal (1 - 3 * a) * tilted p θ (N - n, n)
        ≤ tilted p θ (N, n) := by
  have hN : 0 ≤ N := h0.trans h
  have hM : 0 ≤ N ^ p := Real.rpow_nonneg hN p
  have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
  have e1 : tilted p θ (N, n) = energy p (N - n, n) + ENNReal.ofReal (N ^ p) := by
    simp only [tilted, abs_of_nonneg h0, abs_of_nonneg hN, not_lt.2 h, if_false, add_zero]
    rw [energy_pair p h0 h, add_comm]
  have e2 : tilted p θ (n, N) ≤ energy p (N - n, n) + ENNReal.ofReal ((1 + θ) * N ^ p) := by
    refine (tilted_le _ _ _).trans_eq ?_
    rw [energy_swap, energy_pair p h0 h, one_add_mul, ENNReal.ofReal_add hM (by positivity)]
    simp only [radius, abs_of_nonneg h0, abs_of_nonneg hN, max_eq_right h]
    ring
  have e3 : tilted p θ (N + n, n) ≤
      energy p (N - n, n) + ENNReal.ofReal ((2 ^ p + 1) * N ^ p) := by
    have hle : n ≤ N + n := by linarith
    simp only [tilted, abs_of_nonneg h0, abs_of_nonneg (h0.trans hle), not_lt.2 hle, if_false,
      add_zero]
    rw [energy_pair p h0 hle, add_sub_cancel_right, energy_pair p h0 h, add_one_mul,
      ENNReal.ofReal_add (by positivity) hM, add_comm (energy p (N - n, n)), ← add_assoc]
    gcongr
    exact add_rpow_le hp h0 h
  have e4 : tilted p θ (N - n, n) ≤ energy p (N - n, n) + ENNReal.ofReal (θ * N ^ p) := by
    have hr : radius (N - n, n) ≤ N := by
      simp only [radius, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h)]
      exact max_le (by linarith) h
    refine (tilted_le _ _ _).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_nonneg _) hr hp) hθ
  have := sum_four_le (c := ![a, a, a, 1 - 3 * a])
    (x := ![(1 + θ) * N ^ p, (1 + θ) * N ^ p, (2 ^ p + 1) * N ^ p, θ * N ^ p])
    (f := ![tilted p θ (n, N), tilted p θ (n, N), tilted p θ (N + n, n), tilted p θ (N - n, n)])
    (v := energy p (N - n, n)) (y := N ^ p) (by simp [Fin.forall_fin_succ, ha, ha3])
    (by simp [Fin.sum_univ_four]; ring)
    (by simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_, ?_⟩ <;> positivity)
    (by simp only [Fin.forall_fin_succ]; simpa using ⟨e2, e3, e4⟩)
    (by simp [Fin.sum_univ_four]; nlinarith)
  rw [e1]
  simpa [Fin.sum_univ_four] using this

/-- **The drift where `|x| < |y|`** (`N = |y|`, `n = |x|`): the images under `S^{±1}` have absolute
values `(N, n)`, the two shears give `(N − n, N)` and `(N + n, N)`; `W` does not increase on average
if `2ᵖ a ≤ (1 − a)θ` (`p, θ ≥ 0`, `0 ≤ a ≤ 1/2`). Values `∞` are allowed. -/
theorem drift_lt {p θ a N n : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (ha2 : 2 * a ≤ 1)
    (h2 : 2 ^ p * a ≤ (1 - a) * θ) (h0 : 0 ≤ n) (h : n < N) :
    ENNReal.ofReal ((1 - 2 * a) / 2) * tilted p θ (N, n) +
      ENNReal.ofReal ((1 - 2 * a) / 2) * tilted p θ (N, n) +
      ENNReal.ofReal a * tilted p θ (N + n, N) + ENNReal.ofReal a * tilted p θ (N - n, N)
        ≤ tilted p θ (n, N) := by
  have hN : 0 ≤ N := h0.trans h.le
  have hM : 0 ≤ N ^ p := Real.rpow_nonneg hN p
  have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
  have e1 : tilted p θ (n, N) = energy p (N, n) + ENNReal.ofReal (θ * N ^ p) := by
    simp only [tilted, abs_of_nonneg h0, abs_of_nonneg hN, h, if_true, radius, max_eq_right h.le]
    rw [energy_swap]
  have e2 : tilted p θ (N, n) ≤ energy p (N, n) + ENNReal.ofReal 0 := by
    simp only [tilted, abs_of_nonneg h0, abs_of_nonneg hN, not_lt.2 h.le, if_false]
    simp
  have e3 : tilted p θ (N + n, N) ≤ energy p (N, n) + ENNReal.ofReal (2 ^ p * N ^ p) := by
    have hle : N ≤ N + n := by linarith
    simp only [tilted, abs_of_nonneg hN, abs_of_nonneg (hN.trans hle), not_lt.2 hle, if_false,
      add_zero]
    rw [energy_pair p hN hle, add_sub_cancel_left, energy_swap, add_comm]
    gcongr
    exact add_rpow_le hp h0 h.le
  have e4 : tilted p θ (N - n, N) ≤ energy p (N, n) + ENNReal.ofReal (θ * N ^ p) := by
    refine (tilted_le _ _ _).trans_eq ?_
    rw [energy_swap, energy_pair p (sub_nonneg.2 h.le) (by linarith : N - n ≤ N), sub_sub_cancel,
      energy_swap p n, ← energy_pair p h0 h.le]
    simp only [radius, abs_of_nonneg hN, abs_of_nonneg (sub_nonneg.2 h.le),
      max_eq_right (by linarith : N - n ≤ N)]
  have := sum_four_le (c := ![(1 - 2 * a) / 2, (1 - 2 * a) / 2, a, a])
    (x := ![0, 0, 2 ^ p * N ^ p, θ * N ^ p])
    (f := ![tilted p θ (N, n), tilted p θ (N, n), tilted p θ (N + n, N), tilted p θ (N - n, N)])
    (v := energy p (N, n)) (y := θ * N ^ p) (by simp [Fin.forall_fin_succ, ha]; linarith)
    (by simp [Fin.sum_univ_four]; ring)
    (by simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_⟩ <;> positivity)
    (by simp only [Fin.forall_fin_succ]; simpa using ⟨by simpa using e2, e3, e4⟩)
    (by simp [Fin.sum_univ_four]; nlinarith)
  rw [e1]
  simpa [Fin.sum_univ_four] using this

/-! ## The energy is finite at Diophantine points -/

/-- After `k` steps from a point of the closed quadrant, the point is recovered by an integer
matrix with entries `≥ 0`, determinant `±1` and sum of entries `≥ k + 2`. -/
theorem exists_matrix {z : ℝ × ℝ} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) (k : ℕ) :
    0 ≤ (euclid^[k] z).1 ∧ 0 ≤ (euclid^[k] z).2 ∧ ∃ a b c d : ℕ,
      z.1 = a * (euclid^[k] z).1 + b * (euclid^[k] z).2 ∧
      z.2 = c * (euclid^[k] z).1 + d * (euclid^[k] z).2 ∧
      ((a * d - b * c : ℤ) = 1 ∨ (a * d - b * c : ℤ) = -1) ∧ k + 2 ≤ a + b + c + d := by
  induction k with
  | zero => exact ⟨h1, h2, 1, 0, 0, 1, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hX, hY, a, b, c, d, e1, e2, hdet, hk⟩ := ih
    rw [Function.iterate_succ_apply']
    set X := (euclid^[k] z).1
    set Y := (euclid^[k] z).2
    have hac : 1 ≤ a + c := by
      by_contra hcon
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
      simp at hdet
    have hbd : 1 ≤ b + d := by
      by_contra hcon
      obtain ⟨rfl, rfl⟩ : b = 0 ∧ d = 0 := by omega
      simp at hdet
    rcases le_total Y X with h | h
    · have e : euclid (euclid^[k] z) = (X - Y, Y) := by
        change (max |X| |Y| - min |X| |Y|, min |X| |Y|) = _
        rw [abs_of_nonneg hX, abs_of_nonneg hY, max_eq_left h, min_eq_right h]
      rw [e]
      refine ⟨sub_nonneg.2 h, hY, a, a + b, c, c + d, ?_, ?_, ?_, by omega⟩
      · push_cast; linarith
      · push_cast; linarith
      · push_cast
        rcases hdet with hd | hd
        · left; linarith
        · right; linarith
    · have e : euclid (euclid^[k] z) = (Y - X, X) := by
        change (max |X| |Y| - min |X| |Y|, min |X| |Y|) = _
        rw [abs_of_nonneg hX, abs_of_nonneg hY, max_eq_right h, min_eq_left h]
      rw [e]
      refine ⟨sub_nonneg.2 h, hX, b, a + b, d, c + d, ?_, ?_, ?_, by omega⟩
      · push_cast; linarith
      · push_cast; linarith
      · push_cast
        rcases hdet with hd | hd
        · right; linarith
        · left; linarith

/-- The `κ`-Diophantine points of the open unit square: `|m x − l y| max(m, l)² ≥ κ` for all
naturals `(m, l) ≠ (0, 0)`. -/
def dioph (κ : ℝ) : Set (ℝ × ℝ) :=
  {z | z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
    ∀ m l : ℕ, (m ≠ 0 ∨ l ≠ 0) → κ ≤ |m * z.1 - l * z.2| * (max m l : ℝ) ^ 2}

/-- **Decay at a `κ`-Diophantine point**, `0 < κ ≤ 1`: `Nₖ² ≤ 4/(κ(k + 2))`. -/
theorem radius_sq_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {z : ℝ × ℝ} (hz : z ∈ dioph κ) (k : ℕ) :
    radius (euclid^[k] z) ^ 2 ≤ 4 / κ * ((k : ℝ) + 2)⁻¹ := by
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, hd⟩ := hz
  obtain ⟨hX, hY, a, b, c, d, e1, e2, hdet, hk⟩ := exists_matrix h1.le h2.le k
  unfold radius
  set X := (euclid^[k] z).1
  set Y := (euclid^[k] z).2
  rw [abs_of_nonneg hX, abs_of_nonneg hY]
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra! hcon
    obtain ⟨rfl, rfl⟩ := hcon
    simp at hdet
  have hbd : b ≠ 0 ∨ d ≠ 0 := by
    by_contra! hcon
    obtain ⟨rfl, rfl⟩ := hcon
    simp at hdet
  have hdet' : |(a * d - b * c : ℝ)| = 1 := by
    rcases hdet with h | h
    · rw [show (a * d - b * c : ℝ) = ((a * d - b * c : ℤ) : ℝ) by push_cast; ring, h]; simp
    · rw [show (a * d - b * c : ℝ) = ((a * d - b * c : ℤ) : ℝ) by push_cast; ring, h]; simp
  have k1 : |(c : ℝ) * z.1 - a * z.2| = Y := by
    rw [e1, e2, show (c : ℝ) * (a * X + b * Y) - a * (c * X + d * Y) = -((a * d - b * c) * Y) by
      ring, abs_neg, abs_mul, hdet', one_mul, abs_of_nonneg hY]
  have k2 : |(d : ℝ) * z.1 - b * z.2| = X := by
    rw [e1, e2, show (d : ℝ) * (a * X + b * Y) - b * (c * X + d * Y) = (a * d - b * c) * X by
      ring, abs_mul, hdet', one_mul, abs_of_nonneg hX]
  have g1 := hd c a hac.symm
  have g2 := hd d b hbd.symm
  rw [k1] at g1
  rw [k2] at g2
  set A : ℝ := max (c : ℝ) a with hA
  set B : ℝ := max (d : ℝ) b with hB
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have b0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hA1 : 1 ≤ A := by
    rcases hac with h | h
    · exact le_max_of_le_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
    · exact le_max_of_le_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
  have hB1 : 1 ≤ B := by
    rcases hbd with h | h
    · exact le_max_of_le_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
    · exact le_max_of_le_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
  have hXA : X * A ≤ 1 := by
    rcases max_choice (c : ℝ) a with h | h <;> rw [hA, h] <;>
      nlinarith [mul_nonneg a0 hX, mul_nonneg b0 hY, mul_nonneg c0 hX, mul_nonneg d0 hY]
  have hYB : Y * B ≤ 1 := by
    rcases max_choice (d : ℝ) b with h | h <;> rw [hB, h] <;>
      nlinarith [mul_nonneg a0 hX, mul_nonneg b0 hY, mul_nonneg c0 hX, mul_nonneg d0 hY]
  have hsum : (k : ℝ) + 2 ≤ 2 * (A + B) := by
    have : ((k + 2 : ℕ) : ℝ) ≤ ((a + b + c + d : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    linarith [le_max_left (c : ℝ) a, le_max_right (c : ℝ) a, le_max_left (d : ℝ) b,
      le_max_right (d : ℝ) b]
  have hBA : κ * B ≤ A ^ 2 := by
    calc κ * B ≤ Y * A ^ 2 * B := mul_le_mul_of_nonneg_right g1 (by linarith)
      _ = Y * B * A ^ 2 := by ring
      _ ≤ 1 * A ^ 2 := mul_le_mul_of_nonneg_right hYB (sq_nonneg _)
      _ = _ := one_mul _
  have hAB : κ * A ≤ B ^ 2 := by
    calc κ * A ≤ X * B ^ 2 * A := mul_le_mul_of_nonneg_right g2 (by linarith)
      _ = X * A * B ^ 2 := by ring
      _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right hXA (sq_nonneg _)
      _ = _ := one_mul _
  have key : ∀ x C D : ℝ, 0 ≤ x → 1 ≤ C → x * C ≤ 1 → κ * D ≤ C ^ 2 → k + 2 ≤ 2 * (C + D) →
      x ^ 2 ≤ 4 / κ * ((k : ℝ) + 2)⁻¹ := by
    intro x C D hx hC hxC hD hs
    have hk0 : (0 : ℝ) < k + 2 := by positivity
    have u1 : κ * (k + 2) ≤ 4 * C ^ 2 := by nlinarith
    have u2 : (x * C) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hx (by linarith)) hxC
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (mul_pos hκ hk0)]
    calc x ^ 2 * (κ * (k + 2)) ≤ x ^ 2 * (4 * C ^ 2) := mul_le_mul_of_nonneg_left u1 (sq_nonneg _)
      _ = 4 * (x * C) ^ 2 := by ring
      _ ≤ 4 := by linarith
  rcases max_choice X Y with h | h <;> rw [h]
  · exact key X A B hX hA1 hXA hBA hsum
  · exact key Y B A hY hB1 hYB hAB (by linarith)

/-- **`V` is bounded on the `κ`-Diophantine points**, for every exponent `p > 2`,
`0 < κ ≤ 1`. -/
theorem exists_energy_le {p κ : ℝ} (hp : 2 < p) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ dioph κ, energy p z ≤ ENNReal.ofReal C := by
  have hs : Summable fun k : ℕ => (4 / κ) ^ (p / 2) * (((k : ℝ) + 2) ^ (p / 2))⁻¹ := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 2).2 (Real.summable_nat_rpow_inv.2 (by linarith : 1 < p / 2))
    simpa using this
  have h0 : ∀ k : ℕ, 0 ≤ (4 / κ) ^ (p / 2) * (((k : ℝ) + 2) ^ (p / 2))⁻¹ := fun k => by positivity
  refine ⟨∑' k : ℕ, (4 / κ) ^ (p / 2) * (((k : ℝ) + 2) ^ (p / 2))⁻¹, tsum_nonneg h0,
    fun z hz => ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  have e : radius (euclid^[k] z) ^ p = (radius (euclid^[k] z) ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_nonneg _)]; congr 1; push_cast; ring
  rw [e, ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (sq_nonneg _) (radius_sq_le hκ hκ1 hz k) (by linarith)

/-- The strip `|P x − r y| < δ` over `0 < y < 1` has area at most `2δ/P`, for `P > 0`. -/
theorem volume_strip_le {P r δ : ℝ} (hP : 0 < P) :
    volume {z : ℝ × ℝ | z.2 ∈ Ioo (0 : ℝ) 1 ∧ |P * z.1 - r * z.2| < δ} ≤
      ENNReal.ofReal (2 * δ / P) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo (0 : ℝ) 1 ∧ |P * z.1 - r * z.2| < δ} :=
    (measurable_snd measurableSet_Ioo).inter
      (measurableSet_lt (f := fun z : ℝ × ℝ => |P * z.1 - r * z.2|) (by fun_prop) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  calc _ ≤ ∫⁻ y : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * δ / P)) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hy]
          refine (measure_mono (t := Ioo ((r * y - δ) / P) ((r * y + δ) / P)) ?_).trans_eq ?_
          · rintro x ⟨-, hx⟩
            have := abs_lt.1 hx
            constructor
            · rw [div_lt_iff₀ hP]; linarith
            · rw [lt_div_iff₀ hP]; linarith
          · rw [Real.volume_Ioo]; congr 1; field_simp; ring
        · rw [indicator_of_notMem hy]
          refine (measure_mono_null (t := ∅) ?_ measure_empty).le
          rintro x ⟨hx, -⟩
          exact hy hx
    _ = _ := by simp [lintegral_indicator_const measurableSet_Ioo]

/-- The same strip over `0 < x < 1`. -/
theorem volume_strip_le' {P r δ : ℝ} (hP : 0 < P) :
    volume {z : ℝ × ℝ | z.1 ∈ Ioo (0 : ℝ) 1 ∧ |r * z.1 - P * z.2| < δ} ≤
      ENNReal.ofReal (2 * δ / P) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo (0 : ℝ) 1 ∧ |P * z.1 - r * z.2| < δ} :=
    (measurable_snd measurableSet_Ioo).inter
      (measurableSet_lt (f := fun z : ℝ × ℝ => |P * z.1 - r * z.2|) (by fun_prop) measurable_const)
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).measure_preimage hm.nullMeasurableSet
  refine (Eq.le ?_).trans (h.trans_le (volume_strip_le (r := r) (δ := δ) hP))
  congr 1
  ext z
  simp only [mem_setOf_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap]
  rw [abs_sub_comm]

/-- **For some `0 < κ ≤ 1` the `κ`-Diophantine points are not null.** -/
theorem exists_volume_dioph_ne_zero : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ volume (dioph κ) ≠ 0 := by
  set f : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hfs : Summable f := by
    have := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
    simpa using this
  have hF : Summable fun q : ℕ × ℕ => 16 * (f q.1 * f q.2) :=
    (hfs.mul_of_nonneg hfs hf0 hf0).mul_left 16
  have hF0 : ∀ q : ℕ × ℕ, 0 ≤ 16 * (f q.1 * f q.2) := fun q =>
    mul_nonneg (by norm_num) (mul_nonneg (hf0 _) (hf0 _))
  set T := ∑' q : ℕ × ℕ, 16 * (f q.1 * f q.2) with hT
  have hT0 : 0 ≤ T := tsum_nonneg hF0
  have hκ : 0 < 1 / (T + 1) := by positivity
  refine ⟨1 / (T + 1), hκ, (div_le_one (by linarith)).2 (by linarith), fun h0 => ?_⟩
  set κ := 1 / (T + 1) with hκdef
  set bad : ℕ × ℕ → Set (ℝ × ℝ) := fun q =>
    {z | z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ (q.1 ≠ 0 ∨ q.2 ≠ 0) ∧
      |q.1 * z.1 - q.2 * z.2| * (max q.1 q.2 : ℝ) ^ 2 < κ} with hbad
  have hbv : ∀ q, volume (bad q) ≤ ENNReal.ofReal (κ * (16 * (f q.1 * f q.2))) := by
    rintro ⟨m, l⟩
    by_cases hml : m ≠ 0 ∨ l ≠ 0
    swap
    · refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans zero_le
      rintro z ⟨-, h, -⟩
      exact hml h
    set A : ℝ := max (m : ℝ) l with hA
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have l0 : (0 : ℝ) ≤ l := l.cast_nonneg
    have hA1 : 1 ≤ A := by
      rcases hml with h | h
      · exact le_max_of_le_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
      · exact le_max_of_le_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
    have hA0 : 0 < A := by linarith
    have hstep : volume (bad (m, l)) ≤ ENNReal.ofReal (2 * (κ / A ^ 2) / A) := by
      rcases max_choice (m : ℝ) l with h | h
      · have hm : (m : ℝ) = A := h.symm
        refine (measure_mono ?_).trans (volume_strip_le (P := A) (r := l) (δ := κ / A ^ 2) hA0)
        rintro z ⟨hz, -, hlt⟩
        refine ⟨hz.2, ?_⟩
        have h' : |(m : ℝ) * z.1 - l * z.2| * A ^ 2 < κ := hlt
        rw [hm] at h'
        exact (lt_div_iff₀ (by positivity)).2 h'
      · have hl : (l : ℝ) = A := h.symm
        refine (measure_mono ?_).trans (volume_strip_le' (P := A) (r := m) (δ := κ / A ^ 2) hA0)
        rintro z ⟨hz, -, hlt⟩
        refine ⟨hz.1, ?_⟩
        have h' : |(m : ℝ) * z.1 - l * z.2| * A ^ 2 < κ := hlt
        rw [hl] at h'
        exact (lt_div_iff₀ (by positivity)).2 h'
    refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : ((m : ℝ) + 1) ^ (3 / 2 : ℝ) * ((l : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 8 * A ^ 3 := by
      have t1 : ((m : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ (2 * A) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith [le_max_left (m : ℝ) l]) (by norm_num)
      have t2 : ((l : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ (2 * A) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith [le_max_right (m : ℝ) l]) (by norm_num)
      calc _ ≤ (2 * A) ^ (3 / 2 : ℝ) * (2 * A) ^ (3 / 2 : ℝ) :=
            mul_le_mul t1 t2 (by positivity) (by positivity)
        _ = (2 * A) ^ (3 : ℕ) := by
            rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]; norm_num
        _ = _ := by ring
    have hpos : 0 < ((m : ℝ) + 1) ^ (3 / 2 : ℝ) * ((l : ℝ) + 1) ^ (3 / 2 : ℝ) := by positivity
    have : 2 * (κ / A ^ 2) / A = κ * (16 * (8 * A ^ 3)⁻¹) := by field_simp; norm_num
    rw [this]
    simp only [hf]
    rw [← mul_inv]
    gcongr
  have hsq : volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hcov : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ dioph κ ∪ ⋃ q, bad q := by
    intro z hz
    by_cases h : z ∈ dioph κ
    · exact Or.inl h
    · right
      simp only [dioph, mem_setOf_eq, hz, true_and, not_forall, not_le] at h
      obtain ⟨m, l, hml, hlt⟩ := h
      exact mem_iUnion.2 ⟨(m, l), hz, hml, hlt⟩
  have hsum : ∑' q : ℕ × ℕ, ENNReal.ofReal (κ * (16 * (f q.1 * f q.2))) =
      ENNReal.ofReal (κ * T) := by
    rw [hT, ← tsum_mul_left]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg hκ.le (hF0 q)) (hF.mul_left κ)).symm
  clear_value T f
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (κ * T) := by
    calc (1 : ℝ≥0∞) = volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := hsq.symm
      _ ≤ volume (dioph κ) + volume (⋃ q, bad q) := (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ 0 + ∑' q, ENNReal.ofReal (κ * (16 * (f q.1 * f q.2))) :=
          add_le_add h0.le ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hbv))
      _ = ENNReal.ofReal (κ * T) := by
          rw [zero_add, hsum]
  have hlt : κ * T < 1 := by
    rw [hκdef, one_div, inv_mul_lt_iff₀ (by linarith)]; linarith
  rw [← ENNReal.ofReal_one] at this
  linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le hT0)).1 this]

/-- `V(tz) = tᵖ V(z)` for `t ≥ 0`. -/
theorem energy_smul {p t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    energy p (t • z) = ENNReal.ofReal (t ^ p) * energy p z := by
  have h1 : ∀ w : ℝ × ℝ, euclid (t • w) = t • euclid w := fun w => by
    simp only [euclid, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      ← mul_max_of_nonneg _ _ ht, ← mul_min_of_nonneg _ _ ht, Prod.smul_mk, mul_sub]
  have h2 : ∀ k : ℕ, euclid^[k] (t • z) = t • euclid^[k] z := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h1]
  have h3 : ∀ w : ℝ × ℝ, radius (t • w) = t * radius w := fun w => by
    simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      ← mul_max_of_nonneg _ _ ht]
  unfold energy
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [h2, h3, Real.mul_rpow ht (radius_nonneg _), ENNReal.ofReal_mul (by positivity)]

/-- **`V` is arbitrarily small on non-null sets arbitrarily close to `0`**, for `p > 2`. -/
theorem volume_small_energy_ne_zero {p r ε : ℝ} (hp : 2 < p) (hr : 0 < r) (hε : 0 < ε) :
    volume {z : ℝ × ℝ | z ∈ Ioo (0 : ℝ) r ×ˢ Ioo (0 : ℝ) r ∧
      energy p z ≤ ENNReal.ofReal ε} ≠ 0 := by
  obtain ⟨κ, hκ, hκ1, hvol⟩ := exists_volume_dioph_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_energy_le hp hκ hκ1
  obtain ⟨t, ht, htr, htC⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ t ^ p * C ≤ ε := by
    have hp0 : 0 < p := by linarith
    refine ⟨min r ((ε / (C + 1)) ^ p⁻¹), by positivity, min_le_left _ _, ?_⟩
    have h1 : (min r ((ε / (C + 1)) ^ p⁻¹)) ^ p ≤ ε / (C + 1) := by
      calc _ ≤ ((ε / (C + 1)) ^ p⁻¹) ^ p :=
            Real.rpow_le_rpow (by positivity) (min_le_right _ _) hp0.le
        _ = _ := Real.rpow_inv_rpow (by positivity) hp0.ne'
    calc _ ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right h1 hC0
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  intro h0
  refine hvol (measure_mono_null (t := (t • ·) ⁻¹' _) ?_
    ((Measure.addHaar_preimage_smul volume ht.ne' _).trans (by rw [h0, mul_zero])))
  intro z hz
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -⟩ := id hz
  refine ⟨⟨⟨mul_pos ht a1, ?_⟩, mul_pos ht b1, ?_⟩, ?_⟩
  · change t * z.1 < r; nlinarith
  · change t * z.2 < r; nlinarith
  · rw [energy_smul ht.le]
    calc _ ≤ ENNReal.ofReal (t ^ p) * ENNReal.ofReal C := mul_le_mul_right (hC z hz) _
      _ = ENNReal.ofReal (t ^ p * C) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal htC

/-! ## From the plane to the torus -/

/-- `(‖u₀‖, ‖u₁‖)`: the absolute values of the coordinates of the representative of `u ∈ 𝕋²` in
`(−1/2, 1/2]²`. -/
noncomputable def normPair (u : UnitAddTorus (Fin 2)) : ℝ × ℝ := (‖u 0‖, ‖u 1‖)

theorem measurable_normPair : Measurable normPair :=
  ((measurable_pi_apply 0).norm).prodMk ((measurable_pi_apply 1).norm)

theorem radius_normPair (u : UnitAddTorus (Fin 2)) : radius (normPair u) = max ‖u 0‖ ‖u 1‖ := by
  simp [radius, normPair]

/-- `‖x mod 1‖ = |x|` for `|x| ≤ 1/2`. -/
theorem norm_coe {x : ℝ} (h : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).2 (by simpa using h)

/-- Every point of the circle has a representative of absolute value its norm. -/
theorem exists_rep (u : UnitAddCircle) : ∃ x : ℝ, (x : UnitAddCircle) = u ∧ |x| = ‖u‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨x - round x, ?_, (UnitAddCircle.norm_eq (x := x)).symm⟩
  rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
  exact ⟨round x, by simp⟩

/-- **The chart**: for `‖u‖, ‖v‖ < 1/4`, `‖u − v‖` and `‖u + v‖` are `|‖u‖ − ‖v‖|` and `‖u‖ + ‖v‖`,
in one order or the other. -/
theorem norm_sub_add {u v : UnitAddCircle} (hu : ‖u‖ < 1 / 4) (hv : ‖v‖ < 1 / 4) :
    (‖u - v‖ = |‖u‖ - ‖v‖| ∧ ‖u + v‖ = ‖u‖ + ‖v‖) ∨
      (‖u - v‖ = ‖u‖ + ‖v‖ ∧ ‖u + v‖ = |‖u‖ - ‖v‖|) := by
  obtain ⟨x, rfl, hx⟩ := exists_rep u
  obtain ⟨y, rfl, hy⟩ := exists_rep v
  rw [← hx] at hu ⊢
  rw [← hy] at hv ⊢
  have h1 := abs_lt.1 hu
  have h2 := abs_lt.1 hv
  rw [← AddCircle.coe_sub, ← AddCircle.coe_add, norm_coe (abs_le.2 ⟨by linarith, by linarith⟩),
    norm_coe (abs_le.2 ⟨by linarith, by linarith⟩)]
  rcases abs_cases x with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases y with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rw [e1, e2]
  · left; exact ⟨rfl, abs_of_nonneg (by linarith)⟩
  · right; exact ⟨by rw [abs_of_nonneg (by linarith)]; ring, by rw [sub_neg_eq_add]⟩
  · right; exact ⟨by rw [abs_of_neg (by linarith)]; ring, by rw [← abs_neg]; congr 1; ring⟩
  · left; exact ⟨by rw [← abs_neg]; congr 1; ring, by rw [abs_of_neg (by linarith)]; ring⟩

/-- A non-null set of the square `(0, 1/2]²` of the plane, seen on the torus. -/
theorem volume_normPair_preimage_ne_zero {A B : Set (ℝ × ℝ)}
    (hAs : A ⊆ Ioc (0 : ℝ) (1 / 2) ×ˢ Ioc (0 : ℝ) (1 / 2)) (hAB : A ⊆ B) (hB : MeasurableSet B)
    (hA : volume A ≠ 0) : volume (normPair ⁻¹' B) ≠ 0 := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 1) with hν
  have hmk : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)) ν volume := by
    simpa [hν] using UnitAddCircle.measurePreserving_mk 0
  have h1 : MeasurePreserving (Prod.map (fun x : ℝ => (x : UnitAddCircle))
      (fun x : ℝ => (x : UnitAddCircle))) (ν.prod ν) volume := hmk.prod hmk
  have h2 := ((volume_preserving_finTwoArrow UnitAddCircle).symm _).comp h1
  intro h0
  have h3 := h2.measure_preimage (measurable_normPair hB).nullMeasurableSet
  rw [h0] at h3
  refine hA ?_
  have hsub : A ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := hAs.trans
    (prod_mono (Ioc_subset_Ioc_right (by norm_num)) (Ioc_subset_Ioc_right (by norm_num)))
  have h4 : (ν.prod ν) A = volume A := by
    rw [hν, Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.restrict_apply' (measurableSet_Ioc.prod measurableSet_Ioc),
      inter_eq_self_of_subset_left hsub]
  rw [← h4]
  refine measure_mono_null (fun z hz => ?_) h3
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hAs hz
  change (‖(z.1 : UnitAddCircle)‖, ‖(z.2 : UnitAddCircle)‖) ∈ B
  rw [norm_coe (by rwa [abs_of_pos a1]), norm_coe (by rwa [abs_of_pos b1]), abs_of_pos a1,
    abs_of_pos b1]
  exact hAB hz

/-! ## The weights -/

/-- **The steering weights** with floor `a`, for the moves `S, S⁻¹, T, T⁻¹` in this order and the
fixed point `0`. Where `max(‖u₀‖, ‖u₁‖) < 1/4`: if `‖u₁‖ ≤ ‖u₀‖`, weight `1 − 3a` on the shear
giving the smaller `‖u₀ ∓ u₁‖` (`T⁻¹` if they are equal) and `a` on the three others;
if `‖u₀‖ < ‖u₁‖`, `(1 − 2a)/2` on `S`, `S⁻¹` and `a` on `T`, `T⁻¹`. Elsewhere `1/4` each.
See `steer_coe`. -/
noncomputable def steer (a : ℝ) (i : Fin 4) (u : UnitAddTorus (Fin 2)) : ℝ :=
  if max ‖u 0‖ ‖u 1‖ < 1 / 4 then
    if ‖u 1‖ ≤ ‖u 0‖ then
      if ‖u 0 - u 1‖ ≤ ‖u 0 + u 1‖ then ![a, a, a, 1 - 3 * a] i else ![a, a, 1 - 3 * a, a] i
    else ![(1 - 2 * a) / 2, (1 - 2 * a) / 2, a, a] i
  else 1 / 4

/-- **The weights in the chart**: at `(x, y)`, `|x|, |y| < 1/4`, the shear chosen where `|x| ≥ |y|`
is `T⁻¹ : (x, y) ↦ (x − y, y)` if `xy ≥ 0` and `T : (x, y) ↦ (x + y, y)` if `xy < 0`. -/
theorem steer_coe (a : ℝ) (i : Fin 4) {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| < 1 / 4) :
    steer a i ![(x : UnitAddCircle), (y : UnitAddCircle)] =
      if |y| ≤ |x| then
        if 0 ≤ x * y then ![a, a, a, 1 - 3 * a] i else ![a, a, 1 - 3 * a, a] i
      else ![(1 - 2 * a) / 2, (1 - 2 * a) / 2, a, a] i := by
  have h1 := abs_lt.1 hx
  have h2 := abs_lt.1 hy
  have e0 : ‖(![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2)) 0‖ = |x| :=
    norm_coe (by linarith)
  have e1 : ‖(![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2)) 1‖ = |y| :=
    norm_coe (by linarith)
  have e2 : ‖(![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2)) 0 -
      (![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2)) 1‖ = |x - y| :=
    norm_coe (abs_le.2 ⟨by linarith, by linarith⟩)
  have e3 : ‖(![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2)) 0 +
      (![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2)) 1‖ = |x + y| :=
    norm_coe (abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 : |x - y| ≤ |x + y| ↔ 0 ≤ x * y := by
    rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith
  simp only [steer, e0, e1, e2, e3, h3, if_pos (max_lt hx hy)]

theorem measurable_steer (a : ℝ) (i : Fin 4) : Measurable (steer a i) := by
  have h0 : Measurable fun u : UnitAddTorus (Fin 2) => ‖u 0‖ := (measurable_pi_apply 0).norm
  have h1 : Measurable fun u : UnitAddTorus (Fin 2) => ‖u 1‖ := (measurable_pi_apply 1).norm
  have h2 : Measurable fun u : UnitAddTorus (Fin 2) => ‖u 0 - u 1‖ :=
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).norm
  have h3 : Measurable fun u : UnitAddTorus (Fin 2) => ‖u 0 + u 1‖ :=
    ((measurable_pi_apply 0).add (measurable_pi_apply 1)).norm
  unfold steer
  exact Measurable.ite (measurableSet_lt (h0.max h1) measurable_const)
    (Measurable.ite (measurableSet_le h1 h0) (Measurable.ite (measurableSet_le h2 h3)
      measurable_const measurable_const) measurable_const) measurable_const

theorem sum_steer (a : ℝ) (u : UnitAddTorus (Fin 2)) : ∑ i, steer a i u = 1 := by
  unfold steer
  split_ifs <;> simp [Fin.sum_univ_four] <;> ring

/-- `αᵢ ≥ a`, for `a ≤ 1/4`. -/
theorem le_steer {a : ℝ} (ha : a ≤ 1 / 4) (i : Fin 4) (u : UnitAddTorus (Fin 2)) :
    a ≤ steer a i u := by
  unfold steer
  split_ifs <;> fin_cases i <;> simp <;> linarith

/-! ## The superharmonic function of the torus -/

/-- `min(1, 4ᵖ W)`, with values in `[0, ∞]`. -/
noncomputable def sinkE (p θ : ℝ) (u : UnitAddTorus (Fin 2)) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (4 ^ p) * tilted p θ (normPair u))

/-- **The superharmonic function** `g = min(1, 4ᵖ W(‖u₀‖, ‖u₁‖))` of the torus. -/
noncomputable def sink (p θ : ℝ) (u : UnitAddTorus (Fin 2)) : ℝ := (sinkE p θ u).toReal

theorem sinkE_le_one (p θ : ℝ) (u : UnitAddTorus (Fin 2)) : sinkE p θ u ≤ 1 := min_le_left _ _

theorem measurable_sinkE (p θ : ℝ) : Measurable (sinkE p θ) :=
  measurable_const.min (((measurable_tilted p θ).comp measurable_normPair).const_mul _)

theorem measurable_sink (p θ : ℝ) : Measurable (sink p θ) := (measurable_sinkE p θ).ennreal_toReal

theorem sink_mem (p θ : ℝ) (u : UnitAddTorus (Fin 2)) : 0 ≤ sink p θ u ∧ sink p θ u ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using sinkE_le_one p θ u)⟩

/-- `g = 1` where `max(‖u₀‖, ‖u₁‖) ≥ 1/4`, for `p ≥ 0`. -/
theorem sinkE_eq_one {p θ : ℝ} (hp : 0 ≤ p) {u : UnitAddTorus (Fin 2)}
    (h : 1 / 4 ≤ max ‖u 0‖ ‖u 1‖) : sinkE p θ u = 1 := by
  refine min_eq_left ?_
  have h1 : ENNReal.ofReal ((1 / 4) ^ p) ≤ tilted p θ (normPair u) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      ((radius_pow_le_energy p _).trans (le_self_add : _ ≤ tilted p θ _))
    rw [radius_normPair]
    exact Real.rpow_le_rpow (by norm_num) h hp
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (4 ^ p) * ENNReal.ofReal ((1 / 4) ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
    _ ≤ _ := mul_le_mul_right h1 _

/-- The images of `(u₀, u₁)` under `S, S⁻¹, T, T⁻¹`: absolute values of the coordinates. -/
theorem normPair_moves (u : UnitAddTorus (Fin 2)) :
    normPair (torusLin (minimalMoves 0) u) = (‖u 1‖, ‖u 0‖) ∧
    normPair (torusLin (minimalMoves 1) u) = (‖u 1‖, ‖u 0‖) ∧
    normPair (torusLin (minimalMoves 2) u) = (‖u 0 + u 1‖, ‖u 1‖) ∧
    normPair (torusLin (minimalMoves 3) u) = (‖u 0 - u 1‖, ‖u 1‖) := by
  rw [← minimalMovesExplicit_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [normPair, torusLin_apply, minimalMovesExplicit, Fin.sum_univ_two, sub_eq_add_neg]

/-- **`g` is superharmonic at every point of the torus**, for the linear moves `S^{±1}`, `T^{±1}`
and the weights `steer a`, `0 ≤ a ≤ 1/4`, if `p, θ ≥ 0`, `(1 − a)θ + (3 + 2ᵖ)a ≤ 1` and
`2ᵖ a ≤ (1 − a)θ`. -/
theorem sum_steer_sinkE_le {p θ a : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (h1 : (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1) (h2 : 2 ^ p * a ≤ (1 - a) * θ)
    (u : UnitAddTorus (Fin 2)) :
    ∑ i, ENNReal.ofReal (steer a i u) * sinkE p θ (torusLin (minimalMoves i) u) ≤ sinkE p θ u := by
  have hs : ∑ i, ENNReal.ofReal (steer a i u) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => ha.trans (le_steer ha4 i u), sum_steer,
      ENNReal.ofReal_one]
  have hone : ∑ i, ENNReal.ofReal (steer a i u) * sinkE p θ (torusLin (minimalMoves i) u) ≤ 1 := by
    calc _ ≤ ∑ i, ENNReal.ofReal (steer a i u) * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_right (sinkE_le_one _ _ _) _
      _ = 1 := by simp only [mul_one, hs]
  rcases le_or_gt (1 / 4) (max ‖u 0‖ ‖u 1‖) with hN | hN
  · rwa [sinkE_eq_one hp hN]
  refine le_min hone ?_
  have hW : ∑ i, ENNReal.ofReal (steer a i u) *
      tilted p θ (normPair (torusLin (minimalMoves i) u)) ≤ tilted p θ (normPair u) := by
    obtain ⟨m0, m1, m2, m3⟩ := normPair_moves u
    obtain ⟨n0, n1⟩ := max_lt_iff.1 hN
    rw [Fin.sum_univ_four, m0, m1, m2, m3]
    simp only [steer, if_pos hN]
    have hu := norm_nonneg (u 0)
    have hv := norm_nonneg (u 1)
    by_cases hvu : ‖u 1‖ ≤ ‖u 0‖
    · have hd := drift_ge hp hθ ha (by linarith) h1 hv hvu
      have habs : |‖u 0‖ - ‖u 1‖| = ‖u 0‖ - ‖u 1‖ := abs_of_nonneg (sub_nonneg.2 hvu)
      simp only [if_pos hvu]
      rcases norm_sub_add n0 n1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [habs] at e1
        have hc : ‖u 0‖ - ‖u 1‖ ≤ ‖u 0‖ + ‖u 1‖ := by linarith
        simp only [e1, e2, if_pos hc]
        exact hd
      · rw [habs] at e2
        rw [e1, e2]
        split_ifs with hc
        · have h0 : ‖u 1‖ = 0 := by linarith
          have e : ‖u 0‖ - ‖u 1‖ = ‖u 0‖ + ‖u 1‖ := by rw [h0]; ring
          rw [e] at hd ⊢
          exact hd
        · refine le_trans (le_of_eq ?_) hd
          simp only [Matrix.cons_val]
          exact add_right_comm _ _ _
    · have huv := not_le.1 hvu
      have hd := drift_lt hp hθ ha (by linarith) h2 hu huv
      have habs : |‖u 0‖ - ‖u 1‖| = ‖u 1‖ - ‖u 0‖ := by
        rw [abs_of_neg (sub_neg.2 huv)]; ring
      simp only [if_neg hvu]
      rcases norm_sub_add n0 n1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, habs, add_comm ‖u 0‖]
        exact hd
      · rw [e1, e2, habs, add_comm ‖u 0‖]
        refine le_trans (le_of_eq ?_) hd
        simp only [Matrix.cons_val]
        exact add_right_comm _ _ _
  calc _ ≤ ∑ i, ENNReal.ofReal (4 ^ p) * (ENNReal.ofReal (steer a i u) *
          tilted p θ (normPair (torusLin (minimalMoves i) u))) :=
        Finset.sum_le_sum fun i _ => (mul_le_mul_right (min_le_right _ _) _).trans_eq
          (mul_left_comm _ _ _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_right hW _

/-- **`g` is as small as wanted on non-null sets as close to `0` as wanted**, for `p > 2`,
`θ ≥ 0`. -/
theorem volume_sink_le_ne_zero {p θ r δ : ℝ} (hp : 2 < p) (hθ : 0 ≤ θ) (hr : 0 < r) (hδ : 0 < δ) :
    volume {u : UnitAddTorus (Fin 2) | max ‖u 0‖ ‖u 1‖ < r ∧ sink p θ u ≤ δ} ≠ 0 := by
  set K : ℝ := 4 ^ p with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := δ / (K * (1 + θ)) with hε
  have hε0 : 0 < ε := by positivity
  have h := volume_small_energy_ne_zero hp (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2)) hε0
  have hB : MeasurableSet {z : ℝ × ℝ | radius z < r ∧ energy p z ≤ ENNReal.ofReal ε} :=
    (measurableSet_lt measurable_radius measurable_const).inter
      (measurableSet_le (measurable_energy p) measurable_const)
  refine fun h0 => volume_normPair_preimage_ne_zero (B := _) ?_ ?_ hB h (measure_mono_null ?_ h0)
  · rintro z ⟨⟨⟨a1, a2⟩, b1, b2⟩, -⟩
    exact ⟨⟨a1, (a2.trans_le (min_le_right _ _)).le⟩, b1, (b2.trans_le (min_le_right _ _)).le⟩
  · rintro z ⟨⟨⟨a1, a2⟩, b1, b2⟩, hz⟩
    refine ⟨?_, hz⟩
    simp only [radius, abs_of_pos a1, abs_of_pos b1]
    exact max_lt (a2.trans_le (min_le_left _ _)) (b2.trans_le (min_le_left _ _))
  · rintro u ⟨h1, h2⟩
    rw [radius_normPair] at h1
    refine ⟨h1, ENNReal.toReal_le_of_le_ofReal hδ.le ((min_le_right _ _).trans ?_)⟩
    have h3 : ENNReal.ofReal (θ * radius (normPair u) ^ p) ≤ ENNReal.ofReal (θ * ε) := by
      rw [ENNReal.ofReal_mul hθ, ENNReal.ofReal_mul hθ]
      exact mul_le_mul_right ((radius_pow_le_energy p _).trans h2) _
    calc ENNReal.ofReal K * tilted p θ (normPair u)
        ≤ ENNReal.ofReal K * (ENNReal.ofReal ε + ENNReal.ofReal (θ * ε)) :=
          mul_le_mul_right ((tilted_le _ _ _).trans (add_le_add h2 h3)) _
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add hε0.le (by positivity), ← ENNReal.ofReal_mul hK0.le]
          congr 1
          rw [hε]; field_simp

/-- The set `max(‖u₀‖, ‖u₁‖) ≥ 1/4` is not null. -/
theorem volume_far_ne_zero :
    volume {u : UnitAddTorus (Fin 2) | 1 / 4 ≤ max ‖u 0‖ ‖u 1‖} ≠ 0 := by
  have hB : MeasurableSet {z : ℝ × ℝ | 1 / 4 ≤ radius z} :=
    measurableSet_le measurable_const measurable_radius
  have h := volume_normPair_preimage_ne_zero
    (A := Ioc (1 / 4 : ℝ) (1 / 2) ×ˢ Ioc (1 / 4 : ℝ) (1 / 2)) (B := {z | 1 / 4 ≤ radius z})
    (prod_mono (Ioc_subset_Ioc_left (by norm_num)) (Ioc_subset_Ioc_left (by norm_num)))
    (fun z hz => hz.1.1.le.trans ((le_abs_self _).trans (le_max_left _ _))) hB
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num)
  simpa only [preimage_setOf_eq, radius_normPair] using h

/-! ## The policy with a sink at a point `c` -/

/-- The translations `bᵢ = c − Aᵢc`: those for which `c` is fixed by the four moves. -/
noncomputable def shift (c : UnitAddTorus (Fin 2)) (i : Fin 4) : UnitAddTorus (Fin 2) :=
  c - torusLin (minimalMoves i) c

/-- `shift 0 = 0`: zero translations. -/
theorem shift_zero : shift 0 = 0 := by funext i; simp [shift]

/-- **The translations covered**: `b = shift c` iff `c` is a common fixed point of the moves. -/
theorem eq_shift_iff (b : Fin 4 → UnitAddTorus (Fin 2)) (c : UnitAddTorus (Fin 2)) :
    b = shift c ↔ ∀ i, torusAffine (minimalMoves i) (b i) c = c := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [torusAffine_eq, shift, eq_sub_iff_add_eq, add_comm]

/-- In the coordinate `u − c` the moves are linear. -/
theorem move_sub (c : UnitAddTorus (Fin 2)) (i : Fin 4) (u : UnitAddTorus (Fin 2)) :
    torusAffine (minimalMoves i) (shift c i) u - c = torusLin (minimalMoves i) (u - c) := by
  have h : ∀ x y z : UnitAddTorus (Fin 2), x + (z - y) - z = x - y := fun x y z => by abel
  rw [torusAffine_eq, shift, map_sub]; exact h _ _ _

/-- **The weights** `u ↦ steer a i (u − c)`. -/
noncomputable def weights (a : ℝ) (c : UnitAddTorus (Fin 2)) (i : Fin 4)
    (u : UnitAddTorus (Fin 2)) : ℝ := steer a i (u - c)

theorem measurable_weights (a : ℝ) (c : UnitAddTorus (Fin 2)) (i : Fin 4) :
    Measurable (weights a c i) := (measurable_steer a i).comp (measurable_id.sub_const c)

/-- **The policy** `π(u) = ∑ᵢ αᵢ(u) δ_{Φᵢ(u)}`, `Φᵢ(u) = Aᵢu + c − Aᵢc`, `A = (S, S⁻¹, T, T⁻¹)`. -/
noncomputable def policy (a : ℝ) (c : UnitAddTorus (Fin 2)) :
    Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2)) :=
  egfKernel (fun i => torusAffine (minimalMoves i) (shift c i)) (weights a c)
    (fun _ => measurable_torusAffine _ _) (measurable_weights a c)

theorem isEGFPolicy_policy {a : ℝ} (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4) (c : UnitAddTorus (Fin 2)) :
    IsEGFPolicy (policy a c) (fun i => torusAffine (minimalMoves i) (shift c i)) (weights a c) :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i _ => ha.trans (le_steer ha4 i _)) fun _ => sum_steer a _

/-- The weights are the softmax of the logits `log αᵢ`, with values in `[log a, 0]`, for
`0 < a ≤ 1/4`. -/
theorem weights_eq_softmax {a : ℝ} (ha : 0 < a) (ha4 : a ≤ 1 / 4) (c : UnitAddTorus (Fin 2)) :
    weights a c = softmaxWeights (fun i u => Real.log (weights a c i u)) ∧
      ∀ i u, Real.log a ≤ Real.log (weights a c i u) ∧ Real.log (weights a c i u) ≤ 0 := by
  have hpos : ∀ i u, 0 < weights a c i u := fun i u => ha.trans_le (le_steer ha4 i _)
  have hsum : ∀ u, ∑ i, weights a c i u = 1 := fun u => sum_steer a _
  refine ⟨?_, fun i u => ⟨Real.log_le_log ha (le_steer ha4 i _), Real.log_nonpos (hpos i u).le ?_⟩⟩
  · funext i u
    simp only [softmaxWeights, Real.exp_log (hpos _ _), hsum, div_one]
  · rw [← hsum u]
    exact Finset.single_le_sum (fun j _ => (hpos j u).le) (Finset.mem_univ i)

/-- **`∫ g(· − c) dπ(u) ≤ g(u − c)` at every point `u`**, for `p, θ ≥ 0`, `0 ≤ a ≤ 1/4` and the two
drift conditions. -/
theorem integral_sink_le {p θ a : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (h1 : (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1) (h2 : 2 ^ p * a ≤ (1 - a) * θ)
    (c u : UnitAddTorus (Fin 2)) : ∫ v, sink p θ (v - c) ∂(policy a c u) ≤ sink p θ (u - c) := by
  have hm : Measurable fun v : UnitAddTorus (Fin 2) => sink p θ (v - c) :=
    (measurable_sink p θ).comp (measurable_id.sub_const c)
  rw [(isEGFPolicy_policy ha ha4 c).integral_eq_sum_of_measurable hm]
  have h := sum_steer_sinkE_le hp hθ ha ha4 h1 h2 (u - c)
  have h3 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (sinkE_le_one _ _ _)) h
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (sinkE_le_one _ _ _))] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha.trans (le_steer ha4 i _)), weights, sink,
    move_sub]

/-- **The floors reached by this construction**: at the exponent `p`, a tilt
`θ ≥ 0` meeting both drift conditions exists iff `(3 + 2·2ᵖ) a ≤ 1` (`0 ≤ a < 1`); so
`a ≤ 1/19` at `p = 3`. -/
theorem exists_tilt_iff {p a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    (∃ θ : ℝ, 0 ≤ θ ∧ (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1 ∧ 2 ^ p * a ≤ (1 - a) * θ) ↔
      (3 + 2 * 2 ^ p) * a ≤ 1 := by
  have h1 : 0 < 1 - a := by linarith
  refine ⟨fun ⟨θ, _, h2, h3⟩ => by linarith, fun h => ⟨2 ^ p * a / (1 - a), by positivity, ?_, ?_⟩⟩
  · rw [mul_div_cancel₀ _ h1.ne']; linarith
  · rw [mul_div_cancel₀ _ h1.ne']

/-- For every floor `0 < a < 1/11` an exponent `p > 2` and a tilt `θ ≥ 0` meet both conditions. -/
theorem exists_exponent {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 11) :
    ∃ p θ : ℝ, 2 < p ∧ 0 ≤ θ ∧ (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1 ∧ 2 ^ p * a ≤ (1 - a) * θ := by
  have h1 : (4 : ℝ) < (1 / a - 3) / 2 := by
    have : 11 < 1 / a := by rw [lt_div_iff₀ ha]; linarith
    linarith
  have h2 : (2 : ℝ) ^ Real.logb 2 ((1 / a - 3) / 2) = (1 / a - 3) / 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  refine ⟨Real.logb 2 ((1 / a - 3) / 2), ?_⟩
  obtain ⟨θ, h3⟩ := (exists_tilt_iff (p := Real.logb 2 ((1 / a - 3) / 2)) ha.le
    (by linarith : a < 1)).2 (by rw [h2]; field_simp; linarith)
  refine ⟨θ, ?_, h3⟩
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
  norm_num at h1 ⊢
  exact h1

section Consequences

variable {p θ a : ℝ}

/-- `volume` is invariant under `u ↦ u − c`. -/
theorem volume_sub_preimage (c : UnitAddTorus (Fin 2)) {A : Set (UnitAddTorus (Fin 2))}
    (hA : MeasurableSet A) : volume ((· - c) ⁻¹' A) = volume A :=
  (measurePreserving_sub_right volume c).measure_preimage hA.nullMeasurableSet

/-- `g(· − c)` is not a.e. constant, for `p > 2`, `θ ≥ 0`. -/
theorem sink_not_const (hp : 2 < p) (hθ : 0 ≤ θ) (c : UnitAddTorus (Fin 2)) :
    ¬ ∃ k : ℝ, ∀ᵐ u : UnitAddTorus (Fin 2), sink p θ (u - c) = k := by
  rintro ⟨k, hk⟩
  have hm : Measurable fun u : UnitAddTorus (Fin 2) => max ‖u 0‖ ‖u 1‖ :=
    ((measurable_pi_apply 0).norm).max ((measurable_pi_apply 1).norm)
  have h1 := volume_sink_le_ne_zero hp hθ one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := volume_far_ne_zero
  have hA : MeasurableSet
      {u : UnitAddTorus (Fin 2) | max ‖u 0‖ ‖u 1‖ < 1 ∧ sink p θ u ≤ 1 / 2} :=
    (measurableSet_lt hm measurable_const).inter
      (measurableSet_le (measurable_sink p θ) measurable_const)
  rw [← volume_sub_preimage c hA] at h1
  rw [← volume_sub_preimage c (measurableSet_le measurable_const hm)] at h2
  obtain ⟨u, hu, hu'⟩ := (frequently_ae_mem_iff.2 h1).and_eventually hk |>.exists
  obtain ⟨v, hv, hv'⟩ := (frequently_ae_mem_iff.2 h2).and_eventually hk |>.exists
  have h3 : sink p θ (u - c) ≤ 1 / 2 := hu.2
  have h4 : sink p θ (v - c) = 1 := by
    rw [sink, sinkE_eq_one (by linarith) hv, ENNReal.toReal_one]
  linarith

/-- **The blocking pairs**: `F_init` carried by the `r`-neighbourhood of `c`, `F_term` carried by
the points at sup distance `≥ 1/4` of `c`, both `≪ λ` with bounded densities; the errors are
`≥ 2 − η` for every finite outflow, `≪ λ` or not. Here `p > 2`, `θ ≥ 0`, `0 ≤ a ≤ 1/4` and the two
drift conditions hold. -/
theorem exists_pair (hp : 2 < p) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (h1 : (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1) (h2 : 2 ^ p * a ≤ (1 - a) * θ)
    (c : UnitAddTorus (Fin 2)) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ Finit Fterm : Measure (UnitAddTorus (Fin 2)), IsProbabilityMeasure Finit ∧
      IsProbabilityMeasure Fterm ∧ Finit ≪ volume ∧ Fterm ≪ volume ∧
      (∃ C : ℝ≥0, ∀ᵐ s, Finit.rnDeriv volume s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s, Fterm.rnDeriv volume s ≤ C) ∧
      (∀ᵐ u ∂Finit, max ‖u 0 - c 0‖ ‖u 1 - c 1‖ < r) ∧
      (∀ᵐ u ∂Fterm, 1 / 4 ≤ max ‖u 0 - c 0‖ ‖u 1 - c 1‖) ∧
      ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        2 - η ≤ (initialError (policy a c) Fout Finit Fterm Set.univ
          + terminalError (policy a c) Fout Finit Fterm Set.univ).toReal := by
  haveI := (isEGFPolicy_policy ha ha4 c).isMarkovKernel
  have hm : Measurable fun u : UnitAddTorus (Fin 2) => max ‖u 0‖ ‖u 1‖ :=
    ((measurable_pi_apply 0).norm).max ((measurable_pi_apply 1).norm)
  have hsub : Measurable fun u : UnitAddTorus (Fin 2) => u - c := measurable_id.sub_const c
  have hA : MeasurableSet {u : UnitAddTorus (Fin 2) | max ‖u 0‖ ‖u 1‖ < r ∧ sink p θ u ≤ η / 2} :=
    (measurableSet_lt hm measurable_const).inter
      (measurableSet_le (measurable_sink p θ) measurable_const)
  have hB : MeasurableSet {u : UnitAddTorus (Fin 2) | 1 / 4 ≤ max ‖u 0‖ ‖u 1‖} :=
    measurableSet_le measurable_const hm
  have hA0 := volume_sink_le_ne_zero hp hθ hr (half_pos hη)
  have hB0 := volume_far_ne_zero
  rw [← volume_sub_preimage c hA] at hA0
  rw [← volume_sub_preimage c hB] at hB0
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := exists_probability_on volume (hsub hA) hA0
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := exists_probability_on volume (hsub hB) hB0
  refine ⟨P, Q, hP1, hQ1, hP2, hQ2, hP3, hQ3, hP4.mono fun u hu => hu.1, hQ4, fun F hF => ?_⟩
  have hgm : Measurable fun u : UnitAddTorus (Fin 2) => sink p θ (u - c) :=
    (measurable_sink p θ).comp hsub
  have hgb : ∀ u : UnitAddTorus (Fin 2), |sink p θ (u - c)| ≤ 1 := fun u => by
    rw [abs_of_nonneg (sink_mem p θ _).1]; exact (sink_mem p θ _).2
  have h := two_mul_integral_sub_le_errors F (policy a c) hgm (fun u => (sink_mem p θ _).1)
    (fun u => (sink_mem p θ _).2)
    (ae_of_all _ (integral_sink_le (by linarith) hθ ha ha4 h1 h2 c)) P Q F
    Measure.AbsolutelyContinuous.rfl
  have h3 : ∫ u, sink p θ (u - c) ∂Q = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hQ4.mono fun u hu => by
      change sink p θ (u - c) = 1
      rw [sink, sinkE_eq_one (by linarith) hu, ENNReal.toReal_one])]
    simp
  have h4 : ∫ u, sink p θ (u - c) ∂P ≤ η / 2 := by
    calc _ ≤ ∫ _, η / 2 ∂P := integral_mono_ae (integrable_of_measurable_of_abs_le hgm hgb)
          (integrable_const _) (hP4.mono fun u hu => hu.2)
      _ = _ := by simp
  rw [h3] at h
  linarith

/-- The moves preserve `λ`. -/
theorem measurePreserving_move (c : UnitAddTorus (Fin 2)) (i : Fin 4) :
    MeasurePreserving (torusAffine (minimalMoves i) (shift c i)) volume volume :=
  measurePreserving_torusAffine (isUnit_det_minimalMoves i) _

/-- The family of the moves is stable under inverse. -/
theorem moves_symm_mem (c : UnitAddTorus (Fin 2)) (i : Fin 4) :
    ∃ j, torusMoves isUnit_det_minimalMoves (shift c) j =
      (torusMoves isUnit_det_minimalMoves (shift c) i).symm := by
  have hbar : ∀ i, minimalMoves (minimalMovesSwap i) * minimalMoves i = 1 := fun i => by
    rw [minimalMoves_swap]; exact Matrix.nonsing_inv_mul _ (isUnit_det_minimalMoves i)
  refine ⟨minimalMovesSwap i, MeasurableEquiv.ext (funext
    ((isPairedTranslation_iff isUnit_det_minimalMoves hbar (shift c)).1 (fun i => ?_) i))⟩
  rw [shift, shift, minimalMoves_swap, map_sub, ← torusLin_mul,
    Matrix.nonsing_inv_mul _ (isUnit_det_minimalMoves i), torusLin_one]
  abel

/-- The group of the moves is ergodic for `λ`. -/
theorem isGroupErgodic_moves (c : UnitAddTorus (Fin 2)) :
    IsGroupErgodic volume (egfGroup (torusMoves isUnit_det_minimalMoves (shift c))) :=
  isGroupErgodic_minimalMoves (shift c)

/-- The same on the generators. -/
theorem ergodic_moves (c : UnitAddTorus (Fin 2)) {A : Set (UnitAddTorus (Fin 2))}
    (hA : MeasurableSet A) (h : ∀ i, torusAffine (minimalMoves i) (shift c i) ⁻¹' A =ᵐ[volume] A) :
    volume A = 0 ∨ volume Aᶜ = 0 :=
  (isGroupErgodic_egfGroup_iff (Φ := torusMoves isUnit_det_minimalMoves (shift c)) fun i =>
    nonsingular_of_measurePreserving (measurePreserving_torusAffineMEquiv
      isUnit_det_minimalMoves (shift c) i)).1 (isGroupErgodic_moves c) A hA h

theorem weights_pos (ha : 0 < a) (ha4 : a ≤ 1 / 4) (c : UnitAddTorus (Fin 2)) (i : Fin 4)
    (u : UnitAddTorus (Fin 2)) : 0 < weights a c i u := ha.trans_le (le_steer ha4 i _)

/-- **Every flow with this policy is an EGF of record**, `0 < a ≤ 1/4`. -/
theorem isEGFErgodic_of_policy (ha : 0 < a) (ha4 : a ≤ 1 / 4) (c : UnitAddTorus (Fin 2))
    {F : GenerativeFlow (UnitAddTorus (Fin 2))} (hF : F.policy = policy a c) :
    IsEGFErgodic volume F (torusMoves isUnit_det_minimalMoves (shift c)) (weights a c) :=
  ⟨hF ▸ isEGFPolicy_policy ha.le ha4 c, fun i => nonsingular_of_measurePreserving
    (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves (shift c) i),
    isGroupErgodic_moves c⟩

/-- **The policy is ergodic for `λ`**, `0 < a ≤ 1/4`. -/
theorem isKernelErgodic_policy (ha : 0 < a) (ha4 : a ≤ 1 / 4) (c : UnitAddTorus (Fin 2)) :
    IsKernelErgodic (policy a c) volume :=
  (isEGFPolicy_policy ha.le ha4 c).isKernelErgodic (weights_pos ha ha4 c)
    fun _ hA h => ergodic_moves c hA h

/-- `g(· − c)` is a bounded superharmonic function of the policy, under the same conditions. -/
theorem isSuperharmonic_sink (hp : 0 ≤ p) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (h1 : (1 - a) * θ + (3 + 2 ^ p) * a ≤ 1) (h2 : 2 ^ p * a ≤ (1 - a) * θ)
    (c : UnitAddTorus (Fin 2)) :
    IsSuperharmonic volume (policy a c) fun u => sink p θ (u - c) :=
  ⟨(measurable_sink p θ).comp (measurable_id.sub_const c), ⟨1, fun u => by
    rw [abs_of_nonneg (sink_mem p θ _).1]; exact (sink_mem p θ _).2⟩,
    ae_of_all _ (integral_sink_le hp hθ ha ha4 h1 h2 c)⟩

/-- **The policy is not universal**, for every floor `0 < a < 1/11` and every fixed point `c`. -/
theorem not_isUniversalPolicy (ha : 0 < a) (ha' : a < 1 / 11) (c : UnitAddTorus (Fin 2)) :
    ¬ IsUniversalPolicy volume (policy a c) := fun h => by
  obtain ⟨p, θ, hp, hθ, h1, h2⟩ := exists_exponent ha ha'
  haveI := (isEGFPolicy_policy ha.le (by linarith) c).isMarkovKernel
  exact sink_not_const hp hθ c ((universal_iff_superharmonic_const _ _).1 h _
    (isSuperharmonic_sink (by linarith) hθ ha.le (by linarith) h1 h2 c))

/-- **No finite non-zero invariant measure `≪ λ`**, `0 < a < 1/11`. -/
theorem no_invariant (ha : 0 < a) (ha' : a < 1 / 11) (c : UnitAddTorus (Fin 2))
    (ν : Measure (UnitAddTorus (Fin 2))) [IsFiniteMeasure ν] (hac : ν ≪ volume)
    (hinv : ν.bind (policy a c) = ν) : ν = 0 := by
  by_contra hne
  exact not_isUniversalPolicy ha ha' c
    ((isEGFPolicy_policy ha.le (by linarith) c).isUniversalPolicy_of_invariant
      (measurePreserving_move c) (fun i => ae_of_all _ (weights_pos ha (by linarith) c i))
      (fun _ hA h => ergodic_moves c hA h) hinv hac hne)

/-- **The weights lie in none of the three classes** of `EGF/Alpha/Torus.lean`: `λ`-preserving,
edge-symmetric logits, near uniform, at any uniform gap `0 < g ≤ 1/4`; for
`0 < a < 1/11`. -/
theorem not_inTorusAlphaClass (ha : 0 < a) (ha' : a < 1 / 11) (c : UnitAddTorus (Fin 2)) {g : ℝ}
    (hg0 : 0 < g) (hg4 : g ≤ 1 / 4) (hg : HasUniformTorusGap isUnit_det_minimalMoves g) :
    ¬ InTorusAlphaClass isUnit_det_minimalMoves g (shift c) (weights a c) := fun h => by
  haveI := (isEGFPolicy_policy ha.le (by linarith) c).isMarkovKernel
  exact not_isUniversalPolicy ha ha' c (h.isUniversalPolicy hg0 (by simpa using hg4) hg
    (isEGFPolicy_policy ha.le (by linarith) c))

end Consequences

end TorusSink

/-! ## The positive form, its refutation, and floors near `1/4` -/

/-- **The statement in question**, for a floor `a` and translations `b`: every EGF policy of the
minimal four moves `x ↦ S^{±1}x + bᵢ`, `x ↦ T^{±1}x + bᵢ` of `𝕋²` with measurable weights
`αᵢ ≥ a` is universal. -/
def TorusWeightFloorUniversal (a : ℝ) (b : Fin 4 → UnitAddTorus (Fin 2)) : Prop :=
  ∀ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ)
    (π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))),
    (∀ i, Measurable (α i)) → (∀ i u, a ≤ α i u) →
    IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α → IsUniversalPolicy volume π

/-- **It fails for every floor `a < 1/11`** when the four moves have a common fixed point `c`. -/
theorem not_torusWeightFloorUniversal {a : ℝ} (ha : a < 1 / 11)
    {b : Fin 4 → UnitAddTorus (Fin 2)} {c : UnitAddTorus (Fin 2)}
    (hc : ∀ i, torusAffine (minimalMoves i) (b i) c = c) : ¬ TorusWeightFloorUniversal a b :=
  fun H => by
  obtain rfl := (TorusSink.eq_shift_iff b c).2 hc
  have h1 : max a (1 / 21) < 1 / 11 := max_lt ha (by norm_num)
  have h2 : 0 < max a (1 / 21) := lt_max_of_lt_right (by norm_num)
  exact TorusSink.not_isUniversalPolicy h2 h1 c (H _ _ (TorusSink.measurable_weights _ c)
    (fun i u => (le_max_left _ _).trans (TorusSink.le_steer (by linarith) i _))
    (TorusSink.isEGFPolicy_policy h2.le (by linarith) c))

/-- **It holds for floors close to `1/4`**, any translations: `a > 1/4 − 1807/1132800 ≈ 0.2484`
puts the weights in the near-uniform class (`|αᵢ − 1/4| ≤ 3(1/4 − a)`); vacuous for `a > 1/4`. -/
theorem torusWeightFloorUniversal_of_near_quarter {a : ℝ} (ha : 1 / 4 - 1807 / 1132800 < a)
    (b : Fin 4 → UnitAddTorus (Fin 2)) : TorusWeightFloorUniversal a b := by
  intro α π _ hα hπ
  haveI := hπ.isMarkovKernel
  refine InTorusAlphaClass.isUniversalPolicy (hA := isUnit_det_minimalMoves) (b := b) (α := α)
    (Or.inr (Or.inr ⟨fun _ => 3 * (1 / 4 - a), ⟨fun i => ae_of_all _ fun u => ?_, ?_⟩⟩))
    (by norm_num) (by norm_num) hasUniformTorusGap_minimalMoves_sharp hπ
  · have hs := hπ.weight_sum u
    rw [Fin.sum_univ_four] at hs
    have h0 := hα 0 u
    have h1 := hα 1 u
    have h2 := hα 2 u
    have h3 := hα 3 u
    push_cast
    rw [abs_le]
    fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

open TorusSink in
/-- **The example on `𝕋²`.** Let `0 < a < 1/11` and `c ∈ 𝕋²`. The moves are
`Φᵢ(u) = Aᵢu + (c − Aᵢc)`, `A = (S, S⁻¹, T, T⁻¹)`: they fix `c`, preserve `λ`, are stable under
inverse, and their group is ergodic for `λ`. The weights `u ↦ steer a i (u − c)` are measurable, sum
to `1` and are `≥ a`. Every flow with this policy is an EGF of record, and the policy is ergodic for
`λ`. Some measurable `g` with `0 ≤ g ≤ 1` has `∫ g dπ(u) ≤ g(u)` at every `u` and is not
a.e. constant. The policy is not universal, nor is the family `{π} × L²₊(λ)`; for all `r, η > 0`
there are probabilities with bounded densities, `F_init` carried by the points within `r` of `c`,
`F_term` by those at sup distance `≥ 1/4`, whose errors are `≥ 2 − η` for every finite outflow.
No finite non-zero measure `≪ λ` is invariant, in particular `λπ ≠ λ`. The weights lie in
none of the three classes of `EGF/Alpha/Torus.lean`, at any uniform gap `0 < g ≤ 1/4`
(`HasUniformTorusGap`). The same moves with uniform weights are universal. -/
theorem torus_weights_bounded_below_not_universal {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 11)
    (c : UnitAddTorus (Fin 2)) :
    (∀ i, torusAffine (minimalMoves i) (shift c i) c = c) ∧
    (∀ i, MeasurePreserving (torusAffine (minimalMoves i) (shift c i)) volume volume) ∧
    (∀ i, ∃ j, torusMoves isUnit_det_minimalMoves (shift c) j =
      (torusMoves isUnit_det_minimalMoves (shift c) i).symm) ∧
    IsGroupErgodic volume (egfGroup (torusMoves isUnit_det_minimalMoves (shift c))) ∧
    IsEGFPolicy (policy a c) (fun i => torusAffine (minimalMoves i) (shift c i)) (weights a c) ∧
    (∀ i, Measurable (weights a c i)) ∧ (∀ i u, a ≤ weights a c i u) ∧
    (∀ F : GenerativeFlow (UnitAddTorus (Fin 2)), F.policy = policy a c →
      IsEGFErgodic volume F (torusMoves isUnit_det_minimalMoves (shift c)) (weights a c)) ∧
    IsKernelErgodic (policy a c) volume ∧
    (∃ g : UnitAddTorus (Fin 2) → ℝ, Measurable g ∧ (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧
      (∀ u, ∫ v, g v ∂(policy a c u) ≤ g u) ∧ ¬ ∃ k : ℝ, ∀ᵐ u, g u = k) ∧
    ¬ IsUniversalPolicy volume (policy a c) ∧
    ¬ IsUniversalFamilyEps volume (fixedPolicyFamily volume (policy a c)) ∧
    (∀ r η : ℝ, 0 < r → 0 < η → ∃ Finit Fterm : Measure (UnitAddTorus (Fin 2)),
      IsProbabilityMeasure Finit ∧ IsProbabilityMeasure Fterm ∧ Finit ≪ volume ∧ Fterm ≪ volume ∧
      (∃ C : ℝ≥0, ∀ᵐ s, Finit.rnDeriv volume s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s, Fterm.rnDeriv volume s ≤ C) ∧
      (∀ᵐ u ∂Finit, max ‖u 0 - c 0‖ ‖u 1 - c 1‖ < r) ∧
      (∀ᵐ u ∂Fterm, 1 / 4 ≤ max ‖u 0 - c 0‖ ‖u 1 - c 1‖) ∧
      ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        2 - η ≤ (initialError (policy a c) Fout Finit Fterm Set.univ
          + terminalError (policy a c) Fout Finit Fterm Set.univ).toReal) ∧
    (∀ ν : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure ν → ν ≪ volume →
      ν.bind (policy a c) = ν → ν = 0) ∧
    (volume : Measure (UnitAddTorus (Fin 2))).bind (policy a c) ≠ volume ∧
    (∀ g : ℝ, 0 < g → g ≤ 1 / 4 → HasUniformTorusGap isUnit_det_minimalMoves g →
      ¬ InTorusAlphaClass isUnit_det_minimalMoves g (shift c) (weights a c)) ∧
    IsUniversalPolicy volume (torusUniformKernel minimalMoves (shift c)) := by
  have ha4 : a ≤ 1 / 4 := by linarith
  obtain ⟨p, θ, hp, hθ, h1, h2⟩ := exists_exponent ha ha'
  have hsup := isSuperharmonic_sink (by linarith) hθ ha.le ha4 h1 h2 c
  haveI := (isEGFPolicy_policy ha.le ha4 c).isMarkovKernel
  refine ⟨(eq_shift_iff _ c).1 rfl, measurePreserving_move c, moves_symm_mem c,
    isGroupErgodic_moves c, isEGFPolicy_policy ha.le ha4 c, measurable_weights a c,
    fun i u => le_steer ha4 i _, fun F hF => isEGFErgodic_of_policy ha ha4 c hF,
    isKernelErgodic_policy ha ha4 c,
    ⟨fun u => sink p θ (u - c), hsup.1, fun u => sink_mem p θ _,
      integral_sink_le (by linarith) hθ ha.le ha4 h1 h2 c, sink_not_const hp hθ c⟩,
    not_isUniversalPolicy ha ha' c, fun h => ?_,
    fun r η hr hη => exists_pair hp hθ ha.le ha4 h1 h2 c hr hη,
    fun ν _ hac hinv => no_invariant ha ha' c ν hac hinv, fun h => ?_,
    fun g hg0 hg4 hg => not_inTorusAlphaClass ha ha' c hg0 hg4 hg, ?_⟩
  · exact sink_not_const hp hθ c
      ((isUniversalFamilyEps_fixedPolicyFamily_iff_superharmonic _ _).1 h _ hsup)
  · exact IsProbabilityMeasure.ne_zero volume
      (no_invariant ha ha' c volume Measure.AbsolutelyContinuous.rfl h)
  · refine torusWeightFloorUniversal_of_near_quarter (a := 1 / 4) (by norm_num) (shift c)
      (fun _ _ => 1 / ((4 : ℕ) : ℝ)) _ (fun _ => measurable_const) (fun _ _ => by norm_num)
      (isEGFPolicy_torusUniformKernel (by norm_num) minimalMoves (shift c))

open TorusSink in
/-- **The planned numbers**: zero translations, `c = 0`, floor `a = 1/21`, exponent `3`, tilt `1/2`.
At `(x, y)`, `|x|, |y| < 1/4`: `6/7` on the shear giving `|x| − |y|` and `1/21` on the three
others if `|x| ≥ |y|`; `19/42` on `S^{±1}` and `1/21` on `T^{±1}` if `|x| < |y|`; `1/4` each where
`max(|x|, |y|) ≥ 1/4`. The function
`g = min(1, 64 (∑ₖ Nₖ³ + ½N₀³ 𝟙_{|x| < |y|}))` is superharmonic at every point and not
a.e. constant; the policy is not universal. -/
theorem torus_weights_one_div_twentyone :
    (shift 0 = 0) ∧
    (∀ (i : Fin 4) (x y : ℝ), |x| < 1 / 4 → |y| < 1 / 4 →
      weights (1 / 21) 0 i ![(x : UnitAddCircle), (y : UnitAddCircle)] =
        if |y| ≤ |x| then
          if 0 ≤ x * y then ![1 / 21, 1 / 21, 1 / 21, 6 / 7] i
          else ![1 / 21, 1 / 21, 6 / 7, 1 / 21] i
        else ![19 / 42, 19 / 42, 1 / 21, 1 / 21] i) ∧
    (∀ (i : Fin 4) (u : UnitAddTorus (Fin 2)), 1 / 4 ≤ max ‖u 0‖ ‖u 1‖ →
      weights (1 / 21) 0 i u = 1 / 4) ∧
    (∀ i u, 1 / 21 ≤ weights (1 / 21) 0 i u) ∧
    (∀ u, ∫ v, sink 3 (1 / 2) v ∂(policy (1 / 21) 0 u) ≤ sink 3 (1 / 2) u) ∧
    (¬ ∃ k : ℝ, ∀ᵐ u, sink 3 (1 / 2) u = k) ∧
    ¬ IsUniversalPolicy volume (policy (1 / 21) 0) := by
  refine ⟨shift_zero, fun i x y hx hy => ?_, fun i u hu => ?_,
    fun i u => le_steer (by norm_num) i _, fun u => ?_, ?_,
    not_isUniversalPolicy (by norm_num) (by norm_num) 0⟩
  · rw [weights, sub_zero, steer_coe _ _ hx hy]
    norm_num
  · rw [weights, sub_zero, steer, if_neg (not_lt.2 hu)]
  · have := integral_sink_le (p := 3) (θ := 1 / 2) (a := 1 / 21) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 u
    simpa only [sub_zero] using this
  · have := sink_not_const (p := 3) (θ := 1 / 2) (by norm_num) (by norm_num) 0
    simpa only [sub_zero] using this

end EGF
