import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Lipschitz


/-!
# The sweep by parallel segments, in `ℝ × F`

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

The argument of 1711.11380, `:167–221` and Figure 2, without spacetimes. `R` stands for the trace of `ι(M)` in the chart and `P ⊆ R` for that of `ι(I⁺(Σ, M))`; `IsSweep` lists what the proof uses of them.

* `lowerRegion ε B P`: the points `(s, y)` such that `(r, y) ∈ P` for all `-ε < r ≤ s`. `graphFun ε B P`: `f(y) = sup {s | (s, y) ∈ lowerRegion}` (`:160–165`).
* **`IsSweep.sub_mem`**: the sweep, for one short segment. **`IsSweep.mem_lowerRegion_of_sub_mem`**: `lowerRegion` is a past set for the cone of slope `c`, by short steps.
* If `0 ∈ B` and `(0, 0) ∉ R`: `graphFun_le`, `f(y) ≤ |y|/c`, so `f < ε` over a small base; `graph_notMem`: the graph is not in `R`; **`lipschitzOnWith_graphFun`**: `f` is Lipschitz with the constant `1/c`.

## SCOPE (disclosed)

* The print runs the sweep once for a long segment in the proof of `f < ε₀`, and again for the continuity of `f`. Here it is done once, for steps with `u₀ < ε + s₀`, so that the triangle stays in the box.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The forward cone of slope `c` in `ℝ × F`: `u₀ > 0`, `|u'| ≤ c u₀`. -/
def slopeCone (c : ℝ) : Set (ℝ × F) := {u | 0 < u.1 ∧ ‖u.2‖ ≤ c * u.1}

/-- **The hypotheses of the sweep**, on a box `]-ε, ε[ × B`: `R` is the trace of `ι(M)`, `P` that of `ι(I⁺(Σ))`. `transport`: a forward segment of `R` that starts in `P` ends in `P`. `closed_down`: a
segment all of whose points but the lowest are in `P` has its lowest point in `R`; this is where the Cauchy hypersurface is used. `slab`: `P` contains the bottom `{x₀ ≤ s₀}` of the box. -/
structure IsSweep (c ε s₀ : ℝ) (B : Set F) (P R : Set (ℝ × F)) : Prop where
  slope_nonneg : 0 ≤ c
  convex : Convex ℝ B
  subset : P ⊆ R
  isOpen : IsOpen R
  bottom : s₀ ∈ Ioo (-ε) ε
  slab : ∀ s ∈ Ioc (-ε) s₀, ∀ y ∈ B, (s, y) ∈ P
  transport : ∀ x ∈ Ioo (-ε) ε ×ˢ B, ∀ y ∈ Ioo (-ε) ε ×ˢ B, y - x ∈ slopeCone c → x ∈ P → (∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ R) → y ∈ P
  closed_down : ∀ x ∈ Ioo (-ε) ε ×ˢ B, ∀ y ∈ Ioo (-ε) ε ×ˢ B, y - x ∈ slopeCone c → (∀ t ∈ Ioc (0 : ℝ) 1, x + t • (y - x) ∈ P) → x ∈ R

/-- The points of the box whose vertical line is in `P` from the bottom of the box up to the point itself. -/
def lowerRegion (ε : ℝ) (B : Set F) (P : Set (ℝ × F)) : Set (ℝ × F) := {x | x ∈ Ioo (-ε) ε ×ˢ B ∧ ∀ s ∈ Ioc (-ε) x.1, (s, x.2) ∈ P}

namespace IsSweep

variable {c ε s₀ : ℝ} {B : Set F} {P R : Set (ℝ × F)} (h : IsSweep c ε s₀ B P R)
include h

/-- **The sweep by parallel segments** (1711.11380, proof of Proposition 2.2, Figure 2). `a` is a point whose vertical line is in `P` up to `a`, and `b = a - u`, `u` in the cone, `u₀ < ε + s₀`. Then `b ∈ P`.

The triangle between the vertical line below `a` and the segment `[b, a]` is swept by the segments `ρ_τ` that start at `(τ, a')` in the direction `(u₀, -u')` and end on `[b, a]`,
`a₀ - 2u₀ ≤ τ ≤ a₀`: `z(l, τ) = (τ + l u₀, a' - l u')`, `0 ≤ l ≤ 1`, `τ ≤ a₀ - 2 l u₀`. If the triangle is not in `R`, let `q = z(l, τ)` be a point of it outside `R` with `τ` maximal. For `τ' > τ` the segment `ρ_{τ'}` is
in `R` and starts in `P`, so it is in `P`. The segment from `q` to `a` is forward, and its points other than `q` are on such segments: `closed_down` gives `q ∈ R`. -/
theorem sub_mem {a u : ℝ × F} (ha : a ∈ lowerRegion ε B P) (hu : u ∈ slopeCone c) (hB : a.2 - u.2 ∈ B) (hlow : -ε < a.1 - 2 * u.1) : a - u ∈ P := by
  obtain ⟨⟨ha0, haB⟩, hray⟩ := ha
  obtain ⟨hu0, hu1⟩ := hu
  have hc := h.slope_nonneg
  let z : ℝ × ℝ → ℝ × F := fun p ↦ (p.2 + p.1 * u.1, a.2 - p.1 • u.2)
  have hz : Continuous z := by fun_prop
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (a.1 - 2 * u.1) (a.1 - 2 * p.1 * u.1)}
  have hD : IsCompact D := by
    have h1 : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (a.1 - 2 * u.1) a.1) := isCompact_Icc.prod isCompact_Icc
    refine h1.of_isClosed_subset ?_ fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans (by nlinarith [hp.1.1])⟩
    exact ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))) :
      IsClosed ({p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1} ∩ ({p : ℝ × ℝ | a.1 - 2 * u.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ a.1 - 2 * p.1 * u.1})))
  -- the triangle is in the box
  have hbase : ∀ l ∈ Icc (0 : ℝ) 1, a.2 - l • u.2 ∈ B := fun l hl ↦ by
    have := h.convex.add_smul_sub_mem haB hB hl
    rwa [sub_sub_cancel_left, smul_neg, ← sub_eq_add_neg] at this
  have hbox : ∀ p ∈ D, z p ∈ Ioo (-ε) ε ×ˢ B := fun p hp ↦ ⟨⟨by change -ε < p.2 + p.1 * u.1; nlinarith [hp.1.1, hp.2.1], by change p.2 + p.1 * u.1 < ε; nlinarith [hp.1.1, hp.2.2, ha0.2]⟩, hbase _ hp.1⟩
  -- a segment `ρ_τ` of `R` is in `P`
  have hrho : ∀ p ∈ D, (∀ q ∈ D, q.2 = p.2 → z q ∈ R) → z p ∈ P := fun p hp hall ↦ by
    have hp0 : ((0 : ℝ), p.2) ∈ D := ⟨by simp, hp.2.1, hp.2.2.trans (by nlinarith [hp.1.1])⟩
    have e0 : z (0, p.2) = (p.2, a.2) := by simp [z]
    have h0 : z (0, p.2) ∈ P := by rw [e0]; exact hray _ ⟨by linarith [hp.2.1], hp.2.2.trans (by nlinarith [hp.1.1])⟩
    rcases hp.1.1.eq_or_lt with hl | hl
    · rwa [show p = (0, p.2) from Prod.ext hl.symm rfl]
    · refine h.transport _ (hbox _ hp0) _ (hbox _ hp) ?_ h0 fun t ht ↦ ?_
      · rw [e0]
        refine ⟨by change 0 < p.2 + p.1 * u.1 - p.2; nlinarith, ?_⟩
        change ‖a.2 - p.1 • u.2 - a.2‖ ≤ c * (p.2 + p.1 * u.1 - p.2)
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hp.1.1]
        nlinarith
      · have e1 : z (0, p.2) + t • (z p - z (0, p.2)) = z (t * p.1, p.2) := by
          rw [e0]
          refine Prod.ext ?_ ?_
          · change p.2 + t * (p.2 + p.1 * u.1 - p.2) = p.2 + t * p.1 * u.1; ring
          · change a.2 + t • (a.2 - p.1 • u.2 - a.2) = a.2 - (t * p.1) • u.2; module
        rw [e1]
        refine hall _ ⟨⟨mul_nonneg ht.1 hp.1.1, mul_le_one₀ ht.2 hp.1.1 hp.1.2⟩, hp.2.1, hp.2.2.trans ?_⟩ rfl
        have : t * p.1 ≤ p.1 := mul_le_of_le_one_left hp.1.1 ht.2
        change a.1 - 2 * p.1 * u.1 ≤ a.1 - 2 * (t * p.1) * u.1
        nlinarith
  -- the triangle is in `R`
  have key : ∀ p ∈ D, z p ∈ R := by
    by_contra hex
    push Not at hex
    obtain ⟨p₀, hp₀, hp₀R⟩ := hex
    have hBad : IsCompact (D ∩ z ⁻¹' Rᶜ) := hD.inter_right (h.isOpen.isClosed_compl.preimage hz)
    obtain ⟨p, ⟨hp, hpR⟩, hmax⟩ := hBad.exists_isMaxOn ⟨p₀, hp₀, hp₀R⟩ (continuous_snd.continuousOn (s := D ∩ z ⁻¹' Rᶜ))
    have hgood : ∀ q ∈ D, p.2 < q.2 → z q ∈ R := fun q hq hlt ↦ by
      by_contra hqR; exact absurd (hmax ⟨hq, hqR⟩) (not_le.2 hlt)
    have hl : 0 < p.1 := lt_of_le_of_ne hp.1.1 fun hl ↦ hpR (h.subset (by
      have e0 : z p = (p.2, a.2) := by simp [z, ← hl]
      rw [e0]; exact hray _ ⟨by linarith [hp.2.1], hp.2.2.trans (by rw [← hl]; linarith)⟩))
    refine hpR (h.closed_down _ (hbox _ hp) a ⟨ha0, haB⟩ ?_ fun t ht ↦ ?_)
    · refine ⟨by change 0 < a.1 - (p.2 + p.1 * u.1); nlinarith [hp.2.2], ?_⟩
      change ‖a.2 - (a.2 - p.1 • u.2)‖ ≤ c * (a.1 - (p.2 + p.1 * u.1))
      rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hp.1.1]
      have h1 : p.1 * u.1 ≤ a.1 - (p.2 + p.1 * u.1) := by nlinarith [hp.2.2]
      nlinarith [mul_le_mul_of_nonneg_left h1 hc]
    · -- the point at the parameter `t` is on `ρ_{τ'}`, `τ' = (1 - t) τ + t a₀ > τ`
      have hpa : p.2 < a.1 := by nlinarith [hp.2.2]
      have e1 : z p + t • (a - z p) = z ((1 - t) * p.1, (1 - t) * p.2 + t * a.1) := by
        refine Prod.ext ?_ ?_
        · change p.2 + p.1 * u.1 + t * (a.1 - (p.2 + p.1 * u.1)) = (1 - t) * p.2 + t * a.1 + (1 - t) * p.1 * u.1; ring
        · change a.2 - p.1 • u.2 + t • (a.2 - (a.2 - p.1 • u.2)) = a.2 - ((1 - t) * p.1) • u.2; module
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have hmem : ((1 - t) * p.1, (1 - t) * p.2 + t * a.1) ∈ D := by
        refine ⟨⟨mul_nonneg h1t hp.1.1, mul_le_one₀ (by linarith [ht.1]) hp.1.1 hp.1.2⟩, ?_, ?_⟩
        · change a.1 - 2 * u.1 ≤ (1 - t) * p.2 + t * a.1; nlinarith [hp.2.1, ht.1, mul_le_mul_of_nonneg_left hp.2.1 h1t]
        · change (1 - t) * p.2 + t * a.1 ≤ a.1 - 2 * ((1 - t) * p.1) * u.1; nlinarith [mul_le_mul_of_nonneg_left hp.2.2 h1t]
      rw [e1]
      refine hrho _ hmem fun q hq hq2 ↦ hgood q hq ?_
      rw [hq2]; change p.2 < (1 - t) * p.2 + t * a.1; nlinarith [ht.1]
  have h1 : ((1 : ℝ), a.1 - 2 * u.1) ∈ D := ⟨by simp, le_rfl, by simp⟩
  have h2 := hrho _ h1 fun q hq _ ↦ key q hq
  have e : z (1, a.1 - 2 * u.1) = a - u := Prod.ext (by change a.1 - 2 * u.1 + 1 * u.1 = a.1 - u.1; ring) (by change a.2 - (1 : ℝ) • u.2 = a.2 - u.2; rw [one_smul])
  rwa [e] at h2

/-- One step: the whole vertical line below `a - u` is in `P`, for `u₀ < ε + s₀`. -/
theorem sub_mem_lowerRegion {a u : ℝ × F} (ha : a ∈ lowerRegion ε B P) (hu : u ∈ slopeCone c) (hB : a.2 - u.2 ∈ B) (hlow : -ε < a.1 - u.1) (hs : u.1 < ε + s₀) :
    a - u ∈ lowerRegion ε B P := by
  refine ⟨⟨⟨hlow, by change a.1 - u.1 < ε; linarith [ha.1.1.2, hu.1]⟩, hB⟩, fun s hs' ↦ ?_⟩
  have hs'2 : s ≤ a.1 - u.1 := hs'.2
  rcases le_or_gt s s₀ with h1 | h1
  · exact h.slab s ⟨hs'.1, h1⟩ _ hB
  · have h2 := h.sub_mem (a := (s + u.1, a.2)) (u := u) ⟨⟨⟨by change -ε < s + u.1; linarith [hs'.1, hu.1], by change s + u.1 < ε; linarith [ha.1.1.2]⟩, ha.1.2⟩, fun r hr ↦
      ha.2 r ⟨hr.1, hr.2.trans (by change s + u.1 ≤ a.1; linarith)⟩⟩ hu hB (by change -ε < s + u.1 - 2 * u.1; linarith)
    have e : ((s + u.1, a.2) : ℝ × F) - u = (s, a.2 - u.2) := Prod.ext (by change s + u.1 - u.1 = s; ring) rfl
    rwa [e] at h2

/-- **`lowerRegion` is a past set for the cone**: with `a` it contains every point `a - u` of the box, `u` in the cone. -/
theorem mem_lowerRegion_of_sub_mem {a b : ℝ × F} (ha : a ∈ lowerRegion ε B P) (hb : b ∈ Ioo (-ε) ε ×ˢ B) (hab : a - b ∈ slopeCone c) : b ∈ lowerRegion ε B P := by
  have hpos : 0 < ε + s₀ := by linarith [h.bottom.1]
  obtain ⟨N, hN⟩ := exists_nat_gt ((a.1 - b.1) / (ε + s₀))
  have hab0 : 0 < a.1 - b.1 := hab.1
  have hN0 : (0 : ℝ) < N := (div_pos hab0 hpos).trans hN
  -- `N` steps of size `(a - b)/N`
  have key : ∀ i : ℕ, i ≤ N → a - ((i : ℝ) / N) • (a - b) ∈ lowerRegion ε B P := by
    intro i
    induction i with
    | zero => intro _; simpa using ha
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have hi' : ((i : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hi
      have hi0 : 0 ≤ ((i : ℝ) + 1) / N := by positivity
      have e : a - (((i + 1 : ℕ) : ℝ) / N) • (a - b) = a - ((i : ℝ) / N) • (a - b) - ((N : ℝ)⁻¹) • (a - b) := by
        rw [Nat.cast_succ, add_div, add_smul, one_div]; abel
      have hcomb : a - (((i + 1 : ℕ) : ℝ) / N) • (a - b) = a + (((i : ℝ) + 1) / N) • (b - a) := by rw [Nat.cast_succ]; module
      have hbx : a + (((i : ℝ) + 1) / N) • (b - a) ∈ Ioo (-ε) ε ×ˢ B := ((convex_Ioo _ _).prod h.convex).add_smul_sub_mem ha.1 hb ⟨hi0, hi'⟩
      rw [← hcomb, e] at hbx
      rw [e]
      refine h.sub_mem_lowerRegion h1 ⟨by change 0 < (N : ℝ)⁻¹ * (a.1 - b.1); positivity, ?_⟩ hbx.2 hbx.1.1 ?_
      · change ‖(N : ℝ)⁻¹ • (a.2 - b.2)‖ ≤ c * ((N : ℝ)⁻¹ * (a.1 - b.1))
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h3 : ‖a.2 - b.2‖ ≤ c * (a.1 - b.1) := hab.2
        have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hN0.le)
        linarith
      · change (N : ℝ)⁻¹ * (a.1 - b.1) < ε + s₀
        rw [div_lt_iff₀ hpos] at hN
        rw [inv_mul_lt_iff₀ hN0]; exact hN
  have h1 := key N le_rfl
  rwa [div_self hN0.ne', one_smul, sub_sub_cancel] at h1

end IsSweep

/-! ### The graph -/

variable (ε : ℝ) (B : Set F) (P : Set (ℝ × F)) in
/-- `f(y) = sup {s | (r, y) ∈ P for all r ∈ ]-ε, s]}`. -/
def graphFun (y : F) : ℝ := sSup {s | (s, y) ∈ lowerRegion ε B P}

namespace IsSweep

variable {c ε s₀ : ℝ} {B : Set F} {P R : Set (ℝ × F)} (h : IsSweep c ε s₀ B P R) (hc : 0 < c) (h0B : (0 : F) ∈ B) (h0 : ((0 : ℝ), (0 : F)) ∉ R)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem lowerRegion_mono {s t : ℝ} {y : F} (hs : (s, y) ∈ lowerRegion ε B P) (hts : t ≤ s) (ht : -ε < t) : (t, y) ∈ lowerRegion ε B P :=
  ⟨⟨⟨ht, hts.trans_lt hs.1.1.2⟩, hs.1.2⟩, fun r hr ↦ hs.2 r ⟨hr.1, hr.2.trans hts⟩⟩

include h

theorem slab_mem_lowerRegion {y : F} (hy : y ∈ B) : (s₀, y) ∈ lowerRegion ε B P := ⟨⟨h.bottom, hy⟩, fun r hr ↦ h.slab r hr y hy⟩

theorem mem_lowerRegion_of_lt {s : ℝ} {y : F} (hy : y ∈ B) (hs : -ε < s) (hlt : s < graphFun ε B P y) : (s, y) ∈ lowerRegion ε B P := by
  obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup (s := {s | (s, y) ∈ lowerRegion ε B P}) ⟨_, h.slab_mem_lowerRegion hy⟩ hlt
  exact lowerRegion_mono ht hst.le hs

include hc h0B h0

/-- **`f < ε`**, and more: `f(y) ≤ |y|/c`. Otherwise `0` is in the past cone of a point of `lowerRegion`. -/
theorem le_of_mem_lowerRegion {s : ℝ} {y : F} (hs : (s, y) ∈ lowerRegion ε B P) : s ≤ ‖y‖ / c := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < ε := by linarith [h.bottom.1, h.bottom.2]
  have hs0 : 0 < s := (by positivity : 0 ≤ ‖y‖ / c).trans_lt hlt
  have h1 := h.mem_lowerRegion_of_sub_mem hs (b := (0, 0)) ⟨⟨by change -ε < 0; linarith, hε⟩, h0B⟩ ⟨by change 0 < s - 0; linarith, by
    change ‖y - 0‖ ≤ c * (s - 0)
    rw [sub_zero, sub_zero]; rw [div_lt_iff₀ hc] at hlt; linarith⟩
  exact h0 (h.subset (h1.2 0 ⟨by linarith, le_rfl⟩))

theorem bddAbove {y : F} : BddAbove {s | (s, y) ∈ lowerRegion ε B P} := ⟨‖y‖ / c, fun _ hs ↦ h.le_of_mem_lowerRegion hc h0B h0 hs⟩

theorem graphFun_le {y : F} (hy : y ∈ B) : graphFun ε B P y ≤ ‖y‖ / c := csSup_le ⟨_, h.slab_mem_lowerRegion hy⟩ fun _ hs ↦ h.le_of_mem_lowerRegion hc h0B h0 hs

theorem le_graphFun {y : F} (hy : y ∈ B) : s₀ ≤ graphFun ε B P y := le_csSup (h.bddAbove hc h0B h0) (h.slab_mem_lowerRegion hy)

/-- **The graph is not in `R`**. -/
theorem graph_notMem {y : F} (hy : y ∈ B) (hlt : graphFun ε B P y < ε) : (graphFun ε B P y, y) ∉ R := by
  set f := graphFun ε B P y with hf
  intro hR
  have hsf := h.le_graphFun hc h0B h0 hy
  have h1 : (fun s : ℝ ↦ ((s, y) : ℝ × F)) ⁻¹' R ∈ 𝓝 f := (h.isOpen.preimage (by fun_prop)).mem_nhds hR
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hin : ∀ s, |s - f| < η → (s, y) ∈ R := fun s hs ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq])
  -- the segment from `r ≤ f` to `f + η'`
  set r := max s₀ (f - η / 2) with hr
  have hrf : r ≤ f := max_le hsf (by linarith)
  have hr0 : -ε < r := h.bottom.1.trans_le (le_max_left _ _)
  have hrη : f - η / 2 ≤ r := le_max_right _ _
  have hbelow : ∀ s ∈ Ioc (-ε) r, (s, y) ∈ P := fun s hs ↦ by
    rcases le_or_gt s s₀ with h2 | h2
    · exact h.slab s ⟨hs.1, h2⟩ y hy
    · have h3 : s < f := by
        rcases le_max_iff.1 hs.2 with h3 | h3
        · linarith
        · linarith
      exact (h.mem_lowerRegion_of_lt hy hs.1 h3).2 s ⟨hs.1, le_rfl⟩
  set t := f + min (η / 2) ((ε - f) / 2) with ht
  have hm0 : 0 < min (η / 2) ((ε - f) / 2) := lt_min (by linarith) (by linarith)
  have hm1 := min_le_left (η / 2) ((ε - f) / 2)
  have hm2 := min_le_right (η / 2) ((ε - f) / 2)
  have hrε : r < ε := by linarith
  have hmem : (t, y) ∈ lowerRegion ε B P := by
    refine ⟨⟨⟨by change -ε < t; linarith, by change t < ε; linarith⟩, hy⟩, fun s hs ↦ ?_⟩
    have hs2 : s ≤ t := hs.2
    rcases le_or_gt s r with h2 | h2
    · exact hbelow s ⟨hs.1, h2⟩
    · refine h.transport (r, y) ⟨⟨hr0, hrε⟩, hy⟩ (s, y) ⟨⟨hs.1, by change s < ε; linarith⟩, hy⟩ ⟨by change 0 < s - r; linarith, by
        change ‖y - y‖ ≤ c * (s - r)
        rw [sub_self, norm_zero]; exact mul_nonneg hc.le (by linarith)⟩ (hbelow r ⟨hr0, le_rfl⟩) fun l hl ↦ ?_
      have e : ((r, y) : ℝ × F) + l • ((s, y) - (r, y)) = (r + l * (s - r), y) := Prod.ext rfl (by change y + l • (y - y) = y; simp)
      rw [e]
      refine hin _ (abs_lt.2 ⟨?_, ?_⟩)
      · nlinarith [hl.1]
      · nlinarith [hl.2]
  have := le_csSup (h.bddAbove hc h0B h0) hmem
  rw [← graphFun, ← hf] at this
  linarith

/-- **Below the graph is `lowerRegion`.** -/
theorem mem_lowerRegion_iff {s : ℝ} {y : F} (hy : y ∈ B) (hs : -ε < s) (hlt : graphFun ε B P y < ε) : (s, y) ∈ lowerRegion ε B P ↔ s < graphFun ε B P y := by
  refine ⟨fun h1 ↦ lt_of_le_of_ne (le_csSup (h.bddAbove hc h0B h0) h1) fun e ↦ ?_, h.mem_lowerRegion_of_lt hy hs⟩
  have h2 : (s, y) ∉ R := by rw [e]; exact h.graph_notMem hc h0B h0 hy hlt
  exact h2 (h.subset (h1.2 s ⟨hs, le_rfl⟩))

/-- **`f` is Lipschitz**, with the constant `1/c`. -/
theorem graphFun_sub_le {y y' : F} (hy : y ∈ B) (hy' : y' ∈ B) : graphFun ε B P y - graphFun ε B P y' ≤ ‖y - y'‖ / c := by
  by_contra hlt
  push Not at hlt
  have hd : 0 ≤ ‖y - y'‖ / c := by positivity
  -- `s < f(y)` and `t > f(y')` with `s - t > |y - y'|/c`
  set f := graphFun ε B P y
  set f' := graphFun ε B P y' with hf'
  set e := (f - f' - ‖y - y'‖ / c) / 3 with he
  have he0 : 0 < e := by linarith
  have hsf' := h.le_graphFun hc h0B h0 hy'
  have hb := h.bottom.1
  have hs : (f - e, y) ∈ lowerRegion ε B P := h.mem_lowerRegion_of_lt hy (by linarith) (by linarith)
  have ht := h.mem_lowerRegion_of_sub_mem hs (b := (f' + e, y')) ⟨⟨by change -ε < f' + e; linarith, by change f' + e < ε; linarith [hs.1.1.2]⟩, hy'⟩
    ⟨by change 0 < f - e - (f' + e); linarith, by
      change ‖y - y'‖ ≤ c * (f - e - (f' + e))
      rw [show f - e - (f' + e) = ‖y - y'‖ / c + e by rw [he]; ring, mul_add, mul_div_cancel₀ _ hc.ne']
      linarith [mul_pos hc he0]⟩
  have := le_csSup (h.bddAbove hc h0B h0) ht
  rw [← graphFun, ← hf'] at this
  linarith

theorem lipschitzOnWith_graphFun : LipschitzOnWith (Real.toNNReal c⁻¹) (graphFun ε B P) B := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hc.le), inv_mul_eq_div, abs_le]
  have h1 := h.graphFun_sub_le hc h0B h0 hy hy'
  have h2 := h.graphFun_sub_le hc h0B h0 hy' hy
  rw [norm_sub_rev] at h2
  constructor <;> linarith

end IsSweep

end Lorentz
