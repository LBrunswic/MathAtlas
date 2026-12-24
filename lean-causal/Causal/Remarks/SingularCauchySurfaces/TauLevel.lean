import Causal.Remarks.SingularRowsCauchyExt

/-!
# The levels `{τ = a}` of `E₀` are Cauchy surfaces

Programme target T-loc-singular-cauchy-surfaces (`programme/roadmap.toml`), its explicit instance with
a BTZ line. **No label is marked.** `E₀` is `ℝ × ℂ` with the coordinates `(τ, z)`, `r = |z|`, and the
metric `-2 dτ dr + dr² + r² dθ²` (DEC-150, DEC-151).

A Cauchy surface of `E₀` was known to exist (`E0.geroch_sing_i_imp_iii`, from admissible measures),
none was explicit. For `x ≤ y` in `E₀`, `|z(y) - z(x)| ≤ 3 (τ(y) - τ(x))` (`E0.Le.norm_sub_le`,
`Causal.Port.E0Strong`): a causal curve is Lipschitz over `τ`. So `τ` is a Cauchy time function, strictly increasing along `≤`, and its
levels are Cauchy surfaces: planes, each meeting the singular line at one point (the metric induces
`dr² + r² dθ²` on them, the flat one; this is not in Lean).

## What is proved (no `sorry` in this file)

* `fst_lt_of_le`; **`isCauchyTimeFunction_tau`**;
  **`isCauchySurface_tau`**: `{τ = a}` is a Cauchy surface of `E₀`.

## SCOPE (disclosed)

* `E₀` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

namespace SingularCauchySurfaces

open E0

/-- `τ` increases strictly along `≤`. -/
theorem fst_lt_of_le {x y : E0} (h : E0.Le x y) (hne : x ≠ y) : x.1 < y.1 := by
  have h1 := h.norm_sub_le
  refine lt_of_le_of_ne h.closed.1 fun he => hne (Prod.ext he ?_)
  rw [he, sub_self, mul_zero] at h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

/-- `τ` is a time function of `E₀` (`defi:fonction_temps`, DEC-10). -/
theorem isTimeFunction_tau : E0.causality.IsTimeFunction (fun x : E0 => x.1) := by
  have key : ∀ (U : Opens ℝ) (V : Opens E0), (V : Set E0) = (fun x : E0 => x.1) ⁻¹' U →
      ∀ ⦃x y : E0⦄, E0.causality.le V x y → Icc x.1 y.1 ⊆ U := by
    intro U V hV x y hxy
    obtain ⟨c, hc, h0, h1⟩ := ((E0.causallyArcConnected V le_top x y).1).1 hxy
    have hcont : ContinuousOn (fun t => (c t).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (hc.continuousOn E0.causality.isRelFamily_le)
    have h2 := intermediate_value_Icc zero_le_one hcont
    simp only [h0, h1] at h2
    refine h2.trans ?_
    rintro _ ⟨t, ht, rfl⟩
    have h3 : c t ∈ (V : Set E0) := hc.mem t ht
    rw [hV] at h3
    exact h3
  refine ⟨continuous_fst, isOpenMap_fst, fun U V hV x y hxy => ?_, fun U V hV x y hxy => ?_⟩
  · exact timelikeLine_le.2 ⟨(E0.le_of_le hxy).closed.1, key U V hV hxy⟩
  · refine timelikeLine_lt.2 ⟨fst_lt_of_le (E0.lt_of_lt hxy).le fun he => ?_,
      key U V hV (E0.causality.le_of_lt hxy)⟩
    have := (E0.lt_of_lt hxy).closed.1
    rw [he] at this
    exact lt_irrefl _ this

/-- Along an inextensible causal curve over `ℝ`, `τ → +∞`. -/
theorem tendsto_tau_atTop {c : ℝ → E0} (hc : E0.causality.Inextensible ⊤ univ c) :
    Tendsto (fun s => (c s).1) atTop atTop := by
  have hle : ∀ {s t}, s ≤ t → E0.Le (c s) (c t) := fun h =>
    E0.le_top_iff.1 (hc.1.le_of_le trivial trivial h)
  have hmono : Monotone fun s => (c s).1 := fun _ _ h => (hle h).closed.1
  by_cases h : ∀ b, ∃ a, b ≤ (c a).1
  · exact tendsto_atTop_atTop_of_monotone hmono h
  exfalso
  push Not at h
  obtain ⟨b, hb⟩ := h
  have hbdd : BddAbove (range fun s => (c s).1) := ⟨b, by rintro _ ⟨a, rfl⟩; exact (hb a).le⟩
  have hf := tendsto_atTop_ciSup hmono hbdd
  have hcauchy : CauchySeq fun s => (c s).2 := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup (f := fun s => (c s).1)
      (show (⨆ s, (c s).1) - ε / 3 < ⨆ s, (c s).1 by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hle hn).norm_sub_le
    have h2 : (c n).1 ≤ ⨆ s, (c s).1 := le_ciSup hbdd n
    rw [dist_eq_norm]
    linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact Causality.Inextensible.not_tendsto_atTop E0.isClosed_Jplus E0.stronglyCausal
    E0.causallyArcConnected E0.isCausal SingularRowsCauchyExt.noCausalEndpoint_e0.2 hc _
    (hf.prodMk_nhds hy)

/-- Along an inextensible causal curve over `ℝ`, `τ → -∞` in the past. -/
theorem tendsto_tau_atBot {c : ℝ → E0} (hc : E0.causality.Inextensible ⊤ univ c) :
    Tendsto (fun s => (c s).1) atBot atBot := by
  have hle : ∀ {s t}, s ≤ t → E0.Le (c s) (c t) := fun h =>
    E0.le_top_iff.1 (hc.1.le_of_le trivial trivial h)
  have hmono : Monotone fun s => (c s).1 := fun _ _ h => (hle h).closed.1
  by_cases h : ∀ b, ∃ a, (c a).1 ≤ b
  · exact tendsto_atBot_atBot_of_monotone hmono h
  exfalso
  push Not at h
  obtain ⟨b, hb⟩ := h
  have hanti : Antitone fun s => (c (-s)).1 := fun _ _ h => hmono (neg_le_neg h)
  have hbdd : BddBelow (range fun s => (c (-s)).1) := ⟨b, by rintro _ ⟨a, rfl⟩; exact (hb _).le⟩
  have hf := tendsto_atTop_ciInf hanti hbdd
  have hcauchy : CauchySeq fun s => (c (-s)).2 := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (f := fun s => (c (-s)).1)
      (show (⨅ s, (c (-s)).1) < (⨅ s, (c (-s)).1) + ε / 3 by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hle (neg_le_neg hn)).norm_sub_le
    have h2 : ⨅ s, (c (-s)).1 ≤ (c (-n)).1 := ciInf_le hbdd n
    rw [dist_comm, dist_eq_norm]
    linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto c atBot (𝓝 ((⨅ s, (c (-s)).1), y)) := by
    have := (hf.prodMk_nhds hy).comp tendsto_neg_atBot_atTop
    refine this.congr fun s => ?_
    simp
  exact Causality.Inextensible.not_tendsto_atBot E0.isClosed_Jminus E0.stronglyCausal
    E0.causallyArcConnected E0.isCausal SingularRowsCauchyExt.noCausalEndpoint_e0.1 hc _ hlim

/-- **`τ` is a Cauchy time function of `E₀`** (`def:cauchy_time_function`). -/
theorem isCauchyTimeFunction_tau : E0.causality.IsCauchyTimeFunction (fun x : E0 => x.1) :=
  ⟨isTimeFunction_tau, fun _ hc => ⟨tendsto_tau_atBot hc, tendsto_tau_atTop hc⟩⟩

/-- **Every level `{τ = a}` is a Cauchy surface of `E₀`.** -/
theorem isCauchySurface_tau (a : ℝ) : E0.causality.IsCauchySurface {x : E0 | x.1 = a} :=
  SingularRowsCauchyExt.isCauchySurface_level isCauchyTimeFunction_tau
    (fun _ _ h hne => fst_lt_of_le (E0.le_top_iff.1 h) hne) a

end SingularCauchySurfaces

end Causal
