import Lorentz.C0ConeSandwich
import Causal.CauchyCausal

/-!
# Around a point of a Lorentzian manifold of dimension at least 2

Programme target T-loc-smooth-cauchy-causal (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`, one step of (ii) ⇒ (i).
**No label is marked.**

* **`TimeOrientation.causality_hasChronalDetourAt`**: for a continuous metric in dimension at least 2, every point `s` has a neighbourhood `N` in which `a ≪_N s ≪_N b` gives `a ≤ b` in `N \ {s}`.

In a near-Minkowskian chart `N` the coordinate `x₀` increases along `≤_N`. The open set `I⁺_N(a) ∩ I⁻_N(b)` contains `s`, so it contains some `m ≠ s` with `x₀(m) = x₀(s)`; this is where the dimension is used. A causal
curve of `N` through `m` does not pass through `s`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` locally Lipschitz | ⚠ weakened: continuous |
| dimension at least 2 | ✓ carried, `2 ≤ finrank ℝ E` |
| Hausdorff, second countable | ⚠ weakened: T1 |

## SCOPE (disclosed)

* The conclusion is `≤`, which is what `Causal.Causality.HasChronalDetourAt` asks.
* In dimension 1 the statement is false: there is no chronal detour at `0` on `Causal.timelikeCircle` (`Causal.timelikeCircle_cauchy_not_isCausal`), which is the causality of `(ℝ/ℤ, -dt²)`
  (`circleTime_causality`, `SmoothCauchyCausal.Circle`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

namespace TimeOrientation

/-- In a future-directed near-Minkowskian chart of dimension at least 2 there is a chronal detour around every point of the domain. -/
theorem IsFutureChart.hasChronalDetourAt [T1Space M] {τ : TimeOrientation g} {n : ℕ∞ω} (hn : n ≠ 0) {d : ℕ} {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace (d + 1))}
    (h : g.IsNearMinkowskiChart n (coneDelta (d + 1)) ε φ) (hτ : τ.IsFutureChart φ) {s : M} (hs : s ∈ φ.source) : τ.causality.HasChronalDetourAt ⊤ s := by
  have hle : ∀ {p q : M}, τ.causality.le (chartDomain φ) p q → φ p 0 = φ q 0 → p = q := fun {p q} hpq h0 ↦ by
    rcases eq_or_sub_mem_conePlus_of_le hn h hτ hpq with h1 | h1
    · exact h1
    · have h2 := (mem_conePlus (by norm_num)).1 h1
      have h3 : (φ q - φ p) 0 = 0 := by rw [PiLp.sub_apply, h0, sub_self]
      rw [h3] at h2
      exact absurd h2 (not_lt.2 (by positivity))
  refine ⟨chartDomain φ, hs, le_top, fun a b _ _ ha hb ↦ ?_⟩
  -- a point `m ≠ s` of the diamond at the time of `s`
  let e : CoordSpace (d + 1) := EuclideanSpace.single 1 1
  have he : e 0 = 0 := by simp [e]
  have he0 : e ≠ 0 := fun h0 ↦ by simpa [e] using congrArg (fun x : CoordSpace (d + 1) ↦ x 1) h0
  have hc : Filter.Tendsto (fun r : ℝ ↦ φ.symm (φ s + r • e)) (𝓝 0) (𝓝 s) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ φ s + r • e) (𝓝 0) (𝓝 (φ s)) := by
      have : Continuous fun r : ℝ ↦ φ s + r • e := by fun_prop
      simpa using this.tendsto 0
    have h2 := (φ.continuousAt_symm (φ.map_source hs)).tendsto.comp h1
    rwa [φ.left_inv hs] at h2
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), τ.causality.lt (chartDomain φ) a (φ.symm (φ s + r • e)) ∧ τ.causality.lt (chartDomain φ) (φ.symm (φ s + r • e)) b :=
    (hc.eventually ((τ.causality.isOpen_lt_right _ a).mem_nhds ha)).and (hc.eventually ((τ.causality.isOpen_lt_left _ b).mem_nhds hb))
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), φ s + r • e ∈ φ.target :=
    (φ.open_target.preimage (by fun_prop : Continuous fun r : ℝ ↦ φ s + r • e)).mem_nhds (by simpa using φ.map_source hs)
  obtain ⟨r, ⟨⟨ham, hmb⟩, hrt⟩, hr⟩ := (((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  set m := φ.symm (φ s + r • e)
  have hφm : φ m = φ s + r • e := φ.right_inv hrt
  have hm0 : φ m 0 = φ s 0 := by rw [hφm, PiLp.add_apply, PiLp.smul_apply, he, smul_zero, add_zero]
  have hms : m ≠ s := fun h0 ↦ by
    rw [h0] at hφm
    exact (smul_ne_zero hr he0) (left_eq_add.1 hφm)
  -- a causal curve of the chart through `m` avoids `s`
  let V : Opens M := chartDomain φ ⊓ ⟨{s}ᶜ, isOpen_compl_singleton⟩
  have key : ∀ {p q : M}, τ.causality.lt (chartDomain φ) p q → p = m ∨ q = m → τ.causality.le V p q := fun {p q} hpq hpqm ↦ by
    obtain ⟨c, hc, rfl, rfl⟩ := (τ.le_iff_exists_curveOn _ _ _).1 (τ.causality.le_of_lt hpq)
    refine (τ.le_iff_exists_curveOn _ _ _).2 ⟨c, hc.restrict le_rfl le_rfl inf_le_left fun t ht ↦ ⟨hc.mem t ht, fun hts ↦ hms ?_⟩, rfl, rfl⟩
    have hts : c t = s := hts
    have hc' : τ.causality.CausalCurveOn (chartDomain φ) c 0 1 := hc
    rcases hpqm with h3 | h3
    · have h4 := hc'.le_of_le le_rfl ht.1 ht.2
      rw [h3, hts] at h4
      exact hle h4 hm0
    · have h4 := hc'.le_of_le ht.1 ht.2 le_rfl
      rw [h3, hts] at h4
      exact (hle h4 hm0.symm).symm
  exact ⟨V, le_top, fun hsV ↦ hsV.2 rfl, τ.causality.le_trans (key ham (.inr rfl)) (key hmb (.inl rfl))⟩

/-- **A chronal detour around every point**, for a continuous metric in dimension at least 2: every `s` has an open neighbourhood `N` in which `a ≪_N s ≪_N b` gives `a ≤ b` in an open set that does not contain `s`. -/
theorem causality_hasChronalDetourAt [FiniteDimensional ℝ E] [T1Space M] (τ : TimeOrientation g) (hE : 2 ≤ finrank ℝ E) (s : M) : τ.causality.HasChronalDetourAt ⊤ s := by
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = (d + 1) + 1 := ⟨finrank ℝ E - 2, by omega⟩
  obtain ⟨k, -, h0⟩ := g.exists_nearMinkowskiChart hd one_ne_zero s (τ.timelike s)
  obtain ⟨ε, φ, h, -, hs, -⟩ := h0 _ (coneDelta_pos (d + 1)) univ Filter.univ_mem
  rcases τ.isFutureChart_or_reverse one_ne_zero h with hτ | hτ
  · exact hτ.hasChronalDetourAt one_ne_zero h hs
  · -- the time reversed
    obtain ⟨N, hsN, hN, h1⟩ := hτ.hasChronalDetourAt one_ne_zero h hs
    rw [reverse_causality] at h1
    refine ⟨N, hsN, hN, fun a b ha hb ha' hb' ↦ ?_⟩
    obtain ⟨V, hV, hsV, h2⟩ := h1 b a hb ha hb' ha'
    exact ⟨V, hV, hsV, h2⟩

end TimeOrientation

end Lorentz
