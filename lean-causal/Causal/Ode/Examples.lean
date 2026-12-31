import Causal.Ode.Domain

/-!
# Two equations on the line

`ex:ode-hole` and `ex:ode-square` of `lectures/ett/14-ode.tex` (target `T-loc-ode-events`). No label of `ETT.tex` is marked.

> Let $E=\R$, $\Omega=\R^2\setminus\{(0,0)\}$ and $f=0$. The solutions are constant. The events $(-1,\frac1n)$ and $(1,\frac1n)$ are related, and their limits
> $(-1,0)$ and $(1,0)$ are not. (`ex:ode-hole`)

> Let $E=\R$, $\Omega=\R^2$ and $f(t,x)=x^2$. The solution with the value $y$ at the time $0$ is $\frac y{1-ty}$. An event $(t,x)$ is on it for
> $y=\frac x{1+tx}$, if $1+tx>0$. So $D_0=\{(t,x):1+tx>0\}$. (`ex:ode-square`)

* `holeField`: `x' = 0` on `ℝ² ∖ {(0, 0)}`. `hole_not_isClosed_le`: `≤` is not closed, although the spacetime is globally hyperbolic
  (`globallyHyperbolic`); `hole_le`, `hole_not_le`: the events of the text.
* `squareField`: `x' = x²` on `ℝ²`. `square_life`, `square_sol`: the maximal solution; `square_domain`: `D_0 = {(t, x) : 1 + t x > 0}`.

## Hypothesis checklist

| the notes | here |
|---|---|
| the events `(±1, 1/n)` | ✓ `holeLeft`, `holeRight`, at every `x ≠ 0`; the sequence is `1/(n+1)` |
| `D_0` for `x' = x²` | ✓ `Field.domain 0`, as a set of events of `ℝ²` |

## SCOPE (disclosed)

What the notes say of the events which are not in `D_0` (their solutions come from infinity, or go to infinity) is read on `square_life`, and is not a
statement here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric Filter

/-! ### A missing event -/

/-- `x' = 0` on the plane without the event `(0, 0)`. -/
def holeField : Field ℝ where
  dom := ⟨{(0, 0)}ᶜ, isOpen_compl_singleton⟩
  toFun _ := 0
  continuousOn := continuousOn_const
  lipschitz p hp := ⟨_, isOpen_compl_singleton.mem_nhds hp, subset_rfl, 0, fun _ _ _ _ _ => by simp⟩

theorem mem_holeField {t x : ℝ} : (t, x) ∈ holeField.dom ↔ t ≠ 0 ∨ x ≠ 0 := by
  show (t, x) ≠ (0, 0) ↔ _
  rw [Ne, Prod.mk.injEq, not_and_or]

/-- The event `(-1, x)`. -/
def holeLeft (x : ℝ) : holeField.dom := ⟨(-1, x), mem_holeField.2 (.inl (by norm_num))⟩

/-- The event `(1, x)`. -/
def holeRight (x : ℝ) : holeField.dom := ⟨(1, x), mem_holeField.2 (.inl (by norm_num))⟩

/-- `(-1, x)` and `(1, x)` are related if `x ≠ 0`. -/
theorem hole_le {x : ℝ} (hx : x ≠ 0) : (causality holeField).le ⊤ (holeLeft x) (holeRight x) :=
  ⟨show (-1 : ℝ) ≤ 1 by norm_num, fun _ => x, rfl, rfl, fun s _ => ⟨mem_holeField.2 (.inr hx), hasDerivWithinAt_const _ _ _⟩,
    fun s _ => ⟨⟨(s, x), mem_holeField.2 (.inr hx)⟩, trivial, rfl⟩⟩

/-- `(-1, 0)` and `(1, 0)` are not. -/
theorem hole_not_le : ¬ (causality holeField).le ⊤ (holeLeft 0) (holeRight 0) := by
  rintro ⟨-, ξ, h1, -, h3, -⟩
  have h1 : ξ (-1) = 0 := h1
  have h3 : holeField.IsSolution (Icc (-1) 1) ξ := h3
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (fun t ht => (h3 t ht).2)
    (fun t _ => by show ‖(0 : ℝ)‖ ≤ 0; simp) (left_mem_Icc.2 (by norm_num)) (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
  rw [h1, zero_mul, sub_zero, norm_le_zero_iff] at h
  have := (h3 0 (by norm_num)).1
  rw [h] at this
  exact this rfl

/-- `ex:ode-hole`: **`≤` is not closed.** -/
theorem hole_not_isClosed_le : ¬ IsClosed {z : holeField.dom × holeField.dom | (causality holeField).le ⊤ z.1 z.2} := by
  intro h
  have h1 : Tendsto (fun n : ℕ => (holeLeft (1 / ((n : ℝ) + 1)), holeRight (1 / ((n : ℝ) + 1)))) atTop (𝓝 (holeLeft 0, holeRight 0)) := by
    have hc : Continuous fun x : ℝ => (holeLeft x, holeRight x) :=
      (Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _)
    exact (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact hole_not_le (h.mem_of_tendsto h1 (.of_forall fun n => hole_le (by positivity)))

/-! ### A solution which goes to infinity in a finite time -/

/-- `x' = x²` on the plane. -/
def squareField : Field ℝ where
  dom := ⊤
  toFun p := p.2 ^ 2
  continuousOn := by fun_prop
  lipschitz p _ := by
    refine ⟨{q | |q.2| < |p.2| + 1}, (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show |p.2| < |p.2| + 1 from lt_add_one _), fun _ _ => trivial,
      2 * (|p.2| + 1), fun t x y hx hy => ?_⟩
    have hx : |x| < |p.2| + 1 := hx
    have hy : |y| < |p.2| + 1 := hy
    simp only [Real.norm_eq_abs]
    rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le x y]) (abs_nonneg _)

variable {p : squareField.dom}

theorem square_isSolution (p : squareField.dom) :
    squareField.IsSolution {s | 0 < 1 - (s - p.1.1) * p.1.2} (fun s => p.1.2 / (1 - (s - p.1.1) * p.1.2)) := by
  intro s hs
  have hs : 0 < 1 - (s - p.1.1) * p.1.2 := hs
  refine ⟨trivial, HasDerivAt.hasDerivWithinAt ?_⟩
  have h1 : HasDerivAt (fun s => 1 - (s - p.1.1) * p.1.2) (-p.1.2) s := by
    simpa using (((hasDerivAt_id s).sub_const p.1.1).mul_const p.1.2).const_sub 1
  have h2 := (hasDerivAt_const s p.1.2).div h1 hs.ne'
  refine h2.congr_deriv ?_
  show _ = (p.1.2 / _) ^ 2
  field_simp
  ring

theorem square_ordConnected (p : squareField.dom) : {s | 0 < 1 - (s - p.1.1) * p.1.2}.OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  simp only [mem_setOf_eq] at hx hy ⊢
  rcases le_total 0 p.1.2 with h | h
  · nlinarith [hz.2]
  · nlinarith [hz.1]

/-- The maximal solution of `x' = x²` through `(t, x)` is defined at the times `s` with `1 - (s - t) x > 0`. -/
theorem square_life (p : squareField.dom) : squareField.life p = {s | 0 < 1 - (s - p.1.1) * p.1.2} := by
  have hp : p.1.1 ∈ {s | 0 < 1 - (s - p.1.1) * p.1.2} := by simp
  refine Subset.antisymm (fun s hs => ?_) (subset_life (square_ordConnected p) (square_isSolution p) hp (by simp))
  by_contra hneg
  have hneg : 1 - (s - p.1.1) * p.1.2 ≤ 0 := not_lt.1 hneg
  -- a time `r` between `t` and `s` at which `1 - (r - t) x = 0`
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ uIcc p.1.1 s, 1 - (r - p.1.1) * p.1.2 = 0 := by
    have hc : ContinuousOn (fun r => 1 - (r - p.1.1) * p.1.2) (uIcc p.1.1 s) := by fun_prop
    have := isPreconnected_uIcc.intermediate_value right_mem_uIcc left_mem_uIcc hc
    exact this ⟨hneg, by simp⟩
  have hrl : uIcc r p.1.1 ⊆ squareField.life p :=
    (ordConnected_life p).uIcc_subset ((ordConnected_life p).uIcc_subset (mem_life p) hs hr) (mem_life p)
  -- on the way back to `t`, `ξ (1 - (· - t) x) = x`
  have hk : ∀ l ∈ Icc (0 : ℝ) 1, r + l * (p.1.1 - r) ∈ uIcc r p.1.1 := fun l hl => by
    rw [mem_uIcc]
    rcases le_total r p.1.1 with h | h
    · left; constructor <;> nlinarith [hl.1, hl.2]
    · right; constructor <;> nlinarith [hl.1, hl.2]
  have hu : ∀ l : ℝ, 1 - (r + l * (p.1.1 - r) - p.1.1) * p.1.2 = l := fun l => by linear_combination (1 - l) * hr0
  have hg : ContinuousOn (fun l => squareField.sol p (r + l * (p.1.1 - r)) * l) (Icc 0 1) :=
    ((isSolution_sol p).continuousOn.comp (f := fun l => r + l * (p.1.1 - r)) (by fun_prop) fun l hl => hrl (hk l hl)).mul continuousOn_id
  have h0 := (hg 0 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos) |>.mono Ioi_subset_Ici_self
  have h1 : Tendsto (fun l => squareField.sol p (r + l * (p.1.1 - r)) * l) (𝓝[>] 0) (𝓝 p.1.2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with l hl
    rw [eqOn_sol (square_ordConnected p) (square_isSolution p) hp (by simp) (show 0 < 1 - (r + l * (p.1.1 - r) - p.1.1) * p.1.2 by rw [hu]; exact hl.1)]
    beta_reduce
    rw [hu, div_mul_cancel₀ _ hl.1.ne']
  have h2 := tendsto_nhds_unique h0 h1
  simp only [mul_zero] at h2
  rw [← h2] at hr0
  norm_num at hr0

/-- The values of the maximal solution of `x' = x²` through `(t, x)`; at the time `0`, `x / (1 + t x)`. -/
theorem square_sol (p : squareField.dom) {s : ℝ} (hs : s ∈ squareField.life p) :
    squareField.sol p s = p.1.2 / (1 - (s - p.1.1) * p.1.2) :=
  eqOn_sol (square_ordConnected p) (square_isSolution p) (by simp) (by simp) (square_life p ▸ hs)

/-- `ex:ode-square`: **the domain of `{t = 0}` is `{(t, x) : 1 + t x > 0}`.** -/
theorem square_domain : squareField.domain 0 = {p | 0 < 1 + p.1.1 * p.1.2} := by
  ext p
  rw [Field.domain, mem_setOf_eq, square_life, mem_setOf_eq, mem_setOf_eq, show 1 - (0 - p.1.1) * p.1.2 = 1 + p.1.1 * p.1.2 by ring]

/-- It is not everything: the event `(1, -1)`. -/
theorem square_domain_ne_univ : squareField.domain 0 ≠ univ := fun h => by
  have : (⟨(1, -1), trivial⟩ : squareField.dom) ∈ squareField.domain 0 := h ▸ trivial
  rw [square_domain] at this
  norm_num at this

end Causal.Ode
