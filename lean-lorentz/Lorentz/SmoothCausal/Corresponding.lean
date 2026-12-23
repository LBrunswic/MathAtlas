import Lorentz.SmoothCausal.Facts
import Lorentz.ExtendIsometry.Main
import Causal.CompactMinimal
import Causal.SbierskiProp37

/-!
# Corresponding boundary points for smooth metrics: Sbierski's Prop 3.7, Lemmas 3.9 and 3.11

Certified (source: `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`):

* **`mghdprop:EquivCha`** — Prop 3.7, `Maximal_GHD2.tex:544–554`:
  `Lorentz.TimeOrientation.IsCommonDevelopment.sbierski_prop_3_7`.

> Let $U$ be a CGHD of $M$ and $M'$ with isometric embedding $\psi : U \subseteq M \to M'$. The following statements
> are equivalent: i) The points $p \in \partial U$ and $p' \in \partial \psi(U)$ are corresponding boundary points.
> ii) If $\gamma : (-\varepsilon, 0) \to U$ is a timelike curve with $\lim_{s \nearrow 0} \gamma(s) = p$, then
> $\lim_{s \nearrow 0} (\psi \circ \gamma) (s) =p'$. iii) There is a timelike curve
> $\gamma : (-\varepsilon, 0) \to U$ with $\lim_{s \nearrow 0} \gamma(s) = p$ such that
> $\lim_{s \nearrow 0} \psi \circ \gamma (s) =p'$. In particular it follows from $ii)$ and $iii)$ that
> $p \in \partial U$ has at most one corresponding boundary point.

* **`mghdlem:SpacelikePoint`** — Lemma 3.9, `Maximal_GHD2.tex:615–623`:
  `Lorentz.TimeOrientation.IsCommonDevelopment.sbierski_lemma_3_9`.

> Let $U$ be a CGHD of $M$ and $M'$ with isometric embedding $\psi : U \subseteq M \to M'$. Assume that
> $C \cap J^+\big(\iota(\overline{M})\big)$ is non-empty. Then there exists a point $p \in C$ with the property
> $J^-(p) \cap \partial U \cap J^+\big(\iota(\overline{M})\big) = \{p\}\;.$ (3.10)

* **`mghdlem:FuturePoint`** — Lemma 3.11, `Maximal_GHD2.tex:644–650`:
  `Lorentz.TimeOrientation.sbierski_lemma_3_11`, the printed case being `m = ⊤`, `n = k = ∞`.

> Let $U$ be a GHD of some initial data and $M \supseteq U$ an extension of $U$. Suppose that there exists a
> $p \in \partial U$ that satisfies \eqref{spacelike}. Then for every open neighbourhood $W$ of $p$ in $M$ there
> exists a point $q \in I^+(p) \subseteq M$ such that
> $J^-(q) \cap U^c \cap J^+\big(\iota(\overline{M})\big) \subseteq W\;.$

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`).

* `TimeOrientation.IsCommonDevelopment.sbierski_prop_3_7`: **Prop 3.7**, the equivalence and the uniqueness;
  `prop_3_7_tfae`, `eq_of_corresponds` in finite regularity.
* `IsCommonDevelopment.sbierski_lemma_3_9`, `_past`: **Lemma 3.9**; `exists_spacelike_corresponding` in finite
  regularity.
* `TimeOrientation.sbierski_lemma_3_11`, `_past`: **Lemma 3.11**, for metrics of class C^n (smooth: `m = ⊤`, `n = k = ∞`).
* `IsCommonDevelopment.exists_corrPair`: the data of `Causal.CBG.sbierski_prop_3_7` with **empty singular sets**, so every
  point is regular (DEC-165).
* `Metric.IsTimelikeCurve`: a timelike curve without corner and without time orientation; it is future- or
  past-directed (`IsTimelikeCurve.isPiecewiseTimelike`). `exists_isTimelikeCurve_tendsto`: one of `U` ends at `p`.

## Hypothesis checklist

| paper | here |
|---|---|
| `U` a CGHD of `M`, `M'` with the isometric embedding `ψ` | ✓ `IsCommonDevelopment`, the setting of Lemma 3.8 (`Lorentz.ExtendIsometry.Main`): the field equation and the data on `S` are not asked, nor that `U` is globally hyperbolic |
| Cauchy surfaces | ✓ for the inextendible piecewise smooth **timelike** curves, as in the paper's proofs; ETT's imply it (`of_isCauchySurface`) |
| globally hyperbolic, `J^±`, `I⁺` | ✓ by piecewise C¹ causal curves; the piecewise smooth ones give the same, `causality_le_iff_leOfClass`, `globallyHyperbolic_iff_ofClass` (`SmoothCurves`) |
| connected, Hausdorff, `dim M = dim M'` | ✓ carried; second countable is derived |
| smooth | ✓; ⚠ weakened in the finite regularity forms |
| « timelike curve » in (ii), (iii) | ✓ smooth curves of any time direction; and the piecewise smooth ones |
| `p' ∈ ∂ψ(U)` | ✓ carried in the printed statements, not used in `prop_3_7_tfae` |
| Lemma 3.11: `W` open | ⚠ weakened: any neighbourhood |

## SCOPE (disclosed)

* The proofs are not the paper's for Lemma 3.9 (its null geodesics are replaced by a minimal point of a compact set)
  and Lemma 3.11 (a directed family above `p`): the cores are lean-causal's, `IsCorrPair.exists_corresponds_of_le` and
  `exists_lt_Jminus_compl_subset`.
* The paper gives no definition of a Cauchy surface; its proofs count inextendible timelike curves (l. 473, 502, 699,
  767). They are **piecewise** smooth here, as in Cor 3.2 and Lemma 3.8. If only curves without corners were counted,
  the hypothesis would ask less; that the two notions agree is not proved.
* In Lemma 3.11 the extension is an open inclusion `U ⊆ M`, as printed (« `M ⊇ U` »).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']

/-! ## 1. Timelike curves, without time orientation -/

/-- `γ` is a **timelike curve of class C^n** over the interval `J`: C^n, with a timelike velocity at every
time. No time orientation is named, and there is no corner. -/
def Metric.IsTimelikeCurve (g : Metric E M) (n : ℕ∞ω) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ J ∧ ∀ t ∈ J, g.IsTimelike (Metric.velocityOn (E := E) γ J t)

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g}

/-- **A timelike curve is future-directed or past-directed**: over an open interval, it is a piecewise
timelike curve of `τ` or of the opposite orientation. -/
theorem _root_.Lorentz.Metric.IsTimelikeCurve.isPiecewiseTimelike {n : ℕ∞ω} (hn : n ≠ 0) {a b : ℝ}
    {γ : ℝ → M} (h : g.IsTimelikeCurve n (Ioo a b) γ) (τ : TimeOrientation g) :
    τ.IsPiecewiseTimelike n (Ioo a b) γ ∨ τ.reverse.IsPiecewiseTimelike n (Ioo a b) γ := by
  have hJu : UniqueDiffOn ℝ (Ioo a b) := isOpen_Ioo.uniqueDiffOn
  set f : ℝ → ℝ := fun t ↦ g.val (γ t) (τ.field (γ t)) (Metric.velocityOn (E := E) γ (Ioo a b) t) with hf
  have hc : ContinuousOn f (Ioo a b) := by
    have h1 := (h.1.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).continuousOn_tangentMapWithin
      le_rfl hJu.uniqueMDiffOn
    have h2 : Continuous fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
      have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 0
          fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
        intro t
        rw [Bundle.contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
      exact this.continuous
    exact τ.continuous_val_field.comp_continuousOn (h1.comp h2.continuousOn fun t ht ↦ ht)
  have hne : ∀ t ∈ Ioo a b, f t ≠ 0 := fun t ht ↦ τ.val_field_ne_zero (h.2 t ht).isCausalVector
  -- the segments, once the orientation is known
  have key : ∀ σ : TimeOrientation g, (∀ t ∈ Ioo a b, σ.IsFutureTimelike
      (Metric.velocityOn (E := E) γ (Ioo a b) t)) → σ.IsPiecewiseTimelike n (Ioo a b) γ := by
    intro σ hσ
    have hseg : ∀ r ∈ Ioo a b, ∀ t ∈ Ioo a b, r < t → σ.IsTimelikeSegment n γ r t := by
      intro r hr t ht hrt
      have hsub : Icc r t ⊆ Ioo a b := ordConnected_Ioo.out hr ht
      refine ⟨h.1.mono hsub, fun s hs ↦ ?_⟩
      have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc r t) s =
          mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ioo a b) s :=
        (((h.1 s (hsub hs)).mdifferentiableWithinAt hn).hasMFDerivWithinAt.mono hsub).mfderivWithin
          (uniqueDiffOn_Icc hrt s hs).uniqueMDiffWithinAt
      have h2 : (Metric.velocityOn (E := E) γ (Icc r t) s : E) =
          Metric.velocityOn (E := E) γ (Ioo a b) s := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h1
      exact (iff_of_eq (congrArg (fun q : E ↦ σ.IsFutureTimelike (x := γ s) q) h2)).2 (hσ s (hsub hs))
    exact ⟨ordConnected_Ioo, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩,
      fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩⟩
  by_cases hneg : ∀ t ∈ Ioo a b, f t < 0
  · exact .inl (key τ fun t ht ↦ ⟨h.2 t ht, hneg t ht⟩)
  · right
    push Not at hneg
    obtain ⟨t₀, ht₀, h0⟩ := hneg
    refine key τ.reverse fun t ht ↦ ⟨h.2 t ht, ?_⟩
    have hpos : 0 < f t := by
      by_contra hx
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value ht ht₀ hc ⟨not_lt.1 hx, h0⟩
      exact hne z hz hz0
    simpa [TimeOrientation.reverse] using hpos

/-- **A timelike curve of `U` that ends at `p`**, smooth up to its end: `U` is causally convex and
contains `S`, `p ∈ closure U`, and `J⁺(S)` is a neighbourhood of `p`. -/
theorem exists_isTimelikeCurve_tendsto [FiniteDimensional ℝ E] [T2Space M]
    {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
    [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M} {U : Opens M}
    (hcv : τ.causality.CausallyConvexIn (U : Set M) ⊤) (hSU : S ⊆ U) {p : M}
    (hp : p ∈ closure (U : Set M)) (hpS : τ.causality.Jplus ⊤ S ∈ 𝓝 p) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, g.IsTimelikeCurve m (Ioo (-ε) 0) γ ∧ MapsTo γ (Ioo (-ε) 0) U ∧
      Tendsto γ (𝓝[<] 0) (𝓝 p) := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨I, c, hc, h0, rfl⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ p
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ I, r < 0 := by
    by_contra hcon
    push Not at hcon
    refine hc.not_isPastEnd (c 0) trivial fun O hO ↦ ⟨0, h0, fun s hs hs0 ↦ ?_⟩
    rw [le_antisymm hs0 (hcon s hs)]; exact mem_of_mem_nhds hO
  obtain ⟨a, ha, hseg⟩ := hc.left 0 h0 r hr hr0
  have haI : Icc a 0 ⊆ I := fun t ht ↦ hc.ordConnected.out hr h0 ⟨ha.1.trans ht.1, ht.2⟩
  have hlim : Tendsto c (𝓝[<] 0) (𝓝 (c 0)) := by
    refine ((hc.continuousOn hm0) 0 h0).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
    exact mem_of_superset (Ioo_mem_nhdsLT ha.2) (Ioo_subset_Icc_self.trans haI)
  obtain ⟨b, hb, hbS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ha.2).1 (hlim hpS)
  have hlt : max a b < 0 := max_lt ha.2 hb
  refine ⟨-max a b, by linarith, c, ?_, fun t ht ↦ ?_, hlim⟩ <;> rw [neg_neg] at *
  · have hsub : Ioo (max a b) 0 ⊆ Icc a 0 := fun t ht ↦ ⟨(le_max_left _ _).trans ht.1.le, ht.2.le⟩
    refine ⟨hseg.1.mono hsub, fun s hs ↦ ?_⟩
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Ioo (max a b) 0) s =
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc a 0) s :=
      (((hseg.1 s (hsub hs)).mdifferentiableWithinAt hm0).hasMFDerivWithinAt.mono hsub).mfderivWithin
        (isOpen_Ioo.uniqueDiffOn s hs).uniqueMDiffWithinAt
    have h2 : (Metric.velocityOn (E := E) c (Ioo (max a b) 0) s : E) =
        Metric.velocityOn (E := E) c (Icc a 0) s := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h1
    exact (iff_of_eq (congrArg (fun q : E ↦ g.IsTimelike (x := c s) q) h2)).2 (hseg.2 s (hsub hs)).1
  · obtain ⟨σ, hσ, hσt⟩ := hbS ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
    exact Causal.Causality.mem_of_le_of_lt_of_mem_closure hcv (hSU hσ) hσt
      (hc.lt_of_lt hm0 hc.mapsTo (haI ⟨(le_max_left _ _).trans ht.1.le, ht.2.le⟩) h0 ht.2) hp

/-- A piecewise timelike curve of `U` over `]a, b[` is a timelike curve in lean-causal's sense. -/
theorem timelikeCurveIn_of_isPiecewiseTimelike {n : ℕ∞ω} (hn : n ≠ 0) {U : Opens M} {a b : ℝ}
    {γ : ℝ → M} (h : τ.IsPiecewiseTimelike n (Ioo a b) γ ∨ τ.reverse.IsPiecewiseTimelike n (Ioo a b) γ)
    (hU : MapsTo γ (Ioo a b) U) : τ.causality.TimelikeCurveIn U γ a b :=
  h.imp (fun h _ hs _ hs' ↦ h.chronalCurveOn hn hU hs hs') fun h _ hs _ hs' ↦ by
    rw [← reverse_causality]; exact h.chronalCurveOn hn hU hs hs'

/-! ## 2. Sbierski, Lemma 3.11 -/

section FuturePoint

variable [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M} {U : Opens M} {p : M}
include hm hmn hk hg

/-- **Sbierski 1309.7591, Lemma 3.11** (`Maximal_GHD2.tex:644–650`): `U` is a globally hyperbolic open set of
the globally hyperbolic `M`, with the same Cauchy surface `S`; the point `p ∈ ∂U` satisfies (3.10),
`J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`. Then every neighbourhood `W` of `p` contains `J⁻(q) ∩ Uᶜ ∩ J⁺(S)` for some
`q ∈ I⁺(p)`. -/
theorem sbierski_lemma_3_11 (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S)
    (hp : p ∈ frontier (U : Set M))
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p})
    {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ q ∈ τ.causality.Iplus ⊤ {p},
      τ.causality.Jminus ⊤ {q} ∩ (U : Set M)ᶜ ∩ τ.causality.Jplus ⊤ S ⊆ W := by
  haveI := secondCountableTopology_of_succ_le hm hmn hk hg
  have kM := hS.kSide hm hmn hk hg hG
  obtain ⟨q, h1, h2⟩ := Causal.Causality.exists_lt_Jminus_compl_subset
    (hS.causallyConvexIn hm hmn hk hg hS' hG.1) hSU (τ.causality_chronalNeighbours.mem_Zplus p)
    kM.isClosed_Jplus kM.isClosed_Jminus (kM.dense p) kM.separates kM.isCompact hp h310.subset hW
  exact ⟨q, Causal.Precausality.mem_Iplus_singleton.2 h1, h2⟩

/-- **The past form.** -/
theorem sbierski_lemma_3_11_past (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S)
    (hp : p ∈ frontier (U : Set M))
    (h310 : τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S = {p})
    {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ q ∈ τ.causality.Iminus ⊤ {p},
      τ.causality.Jplus ⊤ {q} ∩ (U : Set M)ᶜ ∩ τ.causality.Jminus ⊤ S ⊆ W := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have h := sbierski_lemma_3_11 (τ := τ.reverse) hm hmn hk hg
    (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG) hSU (hS.reverse hm0)
    (hS'.reverse hm0) hp (by rw [reverse_causality]; exact h310) hW
  rw [reverse_causality] at h
  exact h

end FuturePoint

/-! ## 3. The setting of a common development -/

namespace IsCommonDevelopment

variable {g' : Metric E' M'} {τ' : TimeOrientation g'} {l : ℕ∞ω} {U : Opens M} {ψ : M → M'}
  {S : Set M} [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [T2Space M']
  [PreconnectedSpace M] [PreconnectedSpace M'] (hdim : Module.finrank ℝ E = Module.finrank ℝ E')

section Class

variable {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E') k M'] (hg : g.IsCkMetric n)
  (hg' : g'.IsCkMetric n) (hml : (m : ℕ∞ω) ≤ l)
  (h : τ.IsCommonDevelopment τ' l m U ψ S)
include hdim hm hmn hk hg hg' hml h

/-- **The data of `Causal.CBG.sbierski_prop_3_7`, for a common development of two C² spacetimes, with empty
singular sets**: the pair `ψ : U → V = ψ(U)`, the `K`-calculus on both sides and in both senses of time,
and the causal convexity of `U` and `V`. -/
theorem exists_corrPair [Nonempty M] : ∃ V : Opens M', (V : Set M') = ψ '' U ∧
    Causal.CBG.IsCorrPair τ.causality τ'.causality U V ψ (invFunOn ψ U) ∧
    Causal.CBG.KSide τ.causality S ∅ ∧ Causal.CBG.KSide τ.causality.dual S ∅ ∧
    Causal.CBG.KSide τ'.causality (ψ '' S) ∅ ∧ Causal.CBG.KSide τ'.causality.dual (ψ '' S) ∅ ∧
    τ.causality.CausallyConvexIn (U : Set M) ⊤ ∧ τ'.causality.CausallyConvexIn (V : Set M') ⊤ := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨hU, ⟨V, hVU, hV⟩, -⟩ := h.causallyConvexIn hdim hm hmn hk hg hg' hml
  exact ⟨V, hVU, (h.isMorOn.of_le hml).isCorrPair hdim hm0 h.injOn hVU hU hV,
    h.cauchy.kSide hm hmn hk hg h.globallyHyperbolic,
    h.cauchy.kSide_dual hm hmn hk hg h.globallyHyperbolic,
    h.cauchy'.kSide hm hmn hk hg' h.globallyHyperbolic',
    h.cauchy'.kSide_dual hm hmn hk hg' h.globallyHyperbolic', hU, hV⟩

/-- **Prop 3.7, (i) ⇒ (ii)**, for the piecewise C^m timelike curves; `p` is any point of `M`. -/
theorem tendsto_comp_of_corresponds {p : M} {p' : M'} (hc : Causal.CBG.Corresponds (U : Set M) ψ p p')
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M}
    (hγ : τ.IsPiecewiseTimelike m (Ioo (-ε) 0) γ ∨ τ.reverse.IsPiecewiseTimelike m (Ioo (-ε) 0) γ)
    (hU : MapsTo γ (Ioo (-ε) 0) U) (hlim : Tendsto γ (𝓝[<] 0) (𝓝 p)) :
    Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p') := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  haveI : Nonempty M := ⟨p⟩
  obtain ⟨V, -, hpair, k1, k2, k3, k4, -, hV⟩ := h.exists_corrPair hdim hm hmn hk hg hg' hml
  exact Causal.CBG.sbierski_prop_3_7_i_imp_ii hpair k1 k2 k3 k4
    (stronglyCausal_of_globallyHyperbolic h.globallyHyperbolic') hV hc (neg_lt_zero.2 hε)
    (timelikeCurveIn_of_isPiecewiseTimelike hm0 hγ hU) hlim

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') k M'] [T2Space M'] [PreconnectedSpace M]
  [PreconnectedSpace M'] hdim hg' hml in
/-- **A C^m timelike curve of `U` ends at each point of `∂U`.** This is what (ii) ⇒ (iii) uses. -/
theorem exists_isTimelikeCurve {p : M} (hp : p ∈ frontier (U : Set M)) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, g.IsTimelikeCurve m (Ioo (-ε) 0) γ ∧ MapsTo γ (Ioo (-ε) 0) U ∧
      Tendsto γ (𝓝[<] 0) (𝓝 p) := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hU := h.cauchy.causallyConvexIn hm hmn hk hg h.cauchyOn h.globallyHyperbolic.1
  have hpU : p ∉ U := fun h1 ↦ by rw [U.isOpen.frontier_eq] at hp; exact hp.2 h1
  rcases h.cauchy.mem_or hm hmn hk hg p with h1 | h1 | h1
  · exact absurd (h.subset h1) hpU
  · exact exists_isTimelikeCurve_tendsto hm hmn hk hg hU h.subset (frontier_subset_closure hp)
      (Causal.Causality.Jplus_mem_nhds_of_mem_Iplus h1)
  · refine exists_isTimelikeCurve_tendsto (τ := τ.reverse) hm hmn hk hg (S := S) ?_ h.subset
      (frontier_subset_closure hp) ?_ <;> rw [reverse_causality]
    · exact Causal.Causality.dual_causallyConvexIn.2 hU
    · exact Causal.Causality.Jplus_mem_nhds_of_mem_Iplus (C := τ.causality.dual) h1

/-- **Sbierski 1309.7591, Prop 3.7, in finite regularity**: (i) the points correspond; (ii), (iii) with the
C^m timelike curves; (ii), (iii) with the piecewise C^m ones, future- or past-directed. -/
theorem prop_3_7_tfae {p : M} (hp : p ∈ frontier (U : Set M)) (p' : M') :
    List.TFAE [Causal.CBG.Corresponds (U : Set M) ψ p p',
      ∀ ε > (0 : ℝ), ∀ γ : ℝ → M, g.IsTimelikeCurve m (Ioo (-ε) 0) γ → MapsTo γ (Ioo (-ε) 0) U →
        Tendsto γ (𝓝[<] 0) (𝓝 p) → Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p'),
      ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, g.IsTimelikeCurve m (Ioo (-ε) 0) γ ∧ MapsTo γ (Ioo (-ε) 0) U ∧
        Tendsto γ (𝓝[<] 0) (𝓝 p) ∧ Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p'),
      ∀ ε > (0 : ℝ), ∀ γ : ℝ → M, (τ.IsPiecewiseTimelike m (Ioo (-ε) 0) γ ∨
        τ.reverse.IsPiecewiseTimelike m (Ioo (-ε) 0) γ) → MapsTo γ (Ioo (-ε) 0) U →
        Tendsto γ (𝓝[<] 0) (𝓝 p) → Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p'),
      ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, (τ.IsPiecewiseTimelike m (Ioo (-ε) 0) γ ∨
        τ.reverse.IsPiecewiseTimelike m (Ioo (-ε) 0) γ) ∧ MapsTo γ (Ioo (-ε) 0) U ∧
        Tendsto γ (𝓝[<] 0) (𝓝 p) ∧ Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p')] := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  tfae_have 1 → 4 := fun hc ε hε γ hγ hU hlim ↦
    h.tendsto_comp_of_corresponds hdim hm hmn hk hg hg' hml hc hε hγ hU hlim
  tfae_have 4 → 2 := fun h4 ε hε γ hγ hU hlim ↦
    h4 ε hε γ (hγ.isPiecewiseTimelike hm0 τ) hU hlim
  tfae_have 2 → 3 := by
    intro h2
    obtain ⟨ε, hε, γ, h3, h4, h5⟩ := h.exists_isTimelikeCurve hm hmn hk hg hp
    exact ⟨ε, hε, γ, h3, h4, h5, h2 ε hε γ h3 h4 h5⟩
  tfae_have 3 → 5 := fun ⟨ε, hε, γ, h3, h4⟩ ↦ ⟨ε, hε, γ, h3.isPiecewiseTimelike hm0 τ, h4⟩
  tfae_have 5 → 1 := by
    rintro ⟨ε, hε, γ, -, hU, hlim, hlim'⟩
    refine Causal.CBG.corresponds_of_tendsto (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩) hlim'
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hε)] with s hs using hU hs
  tfae_finish

/-- **« `p ∈ ∂U` has at most one corresponding boundary point »** (Prop 3.7). -/
theorem eq_of_corresponds {p : M} (hp : p ∈ frontier (U : Set M)) {p' p'' : M'}
    (h1 : Causal.CBG.Corresponds (U : Set M) ψ p p') (h2 : Causal.CBG.Corresponds (U : Set M) ψ p p'') :
    p' = p'' := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨ε, hε, γ, h3, h4, h5⟩ := h.exists_isTimelikeCurve hm hmn hk hg hp
  have h6 := h3.isPiecewiseTimelike hm0 τ
  exact tendsto_nhds_unique (h.tendsto_comp_of_corresponds hdim hm hmn hk hg hg' hml h1 hε h6 h4 h5)
    (h.tendsto_comp_of_corresponds hdim hm hmn hk hg hg' hml h2 hε h6 h4 h5)

/-- **Sbierski, Lemma 3.9, in finite regularity.** `C` is the set of the points of `∂U` with a corresponding
point in `∂ψ(U)`. If `C ∩ J⁺(S)` is not empty, some `p ∈ C` satisfies (3.10),
`J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`. No geodesic: a minimal point of a compact set. -/
theorem exists_spacelike_corresponding
    (hne : ({p | p ∈ frontier (U : Set M) ∧ ∃ p' ∈ frontier (ψ '' U),
      Causal.CBG.Corresponds (U : Set M) ψ p p'} ∩ τ.causality.Jplus ⊤ S).Nonempty) :
    ∃ p, (p ∈ frontier (U : Set M) ∧ ∃ p' ∈ frontier (ψ '' U),
        Causal.CBG.Corresponds (U : Set M) ψ p p') ∧
      τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p} := by
  obtain ⟨p₀, ⟨hp₀, p₀', -, hc₀⟩, hp₀S⟩ := hne
  haveI : Nonempty M := ⟨p₀⟩
  haveI := secondCountableTopology_of_succ_le hm hmn hk hg
  haveI := secondCountableTopology_of_succ_le hm hmn hk hg'
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨V, hVU, hpair, k1, -, k3, -, hU, -⟩ := h.exists_corrPair hdim hm hmn hk hg hg' hml
  have hrefl : ∀ x : M, x ∈ τ.causality.Jminus ⊤ {x} := fun x ↦
    Causal.Precausality.mem_Jminus_singleton.2 (τ.causality.le_refl trivial)
  obtain ⟨p, ⟨⟨hpS, hpp₀⟩, hp⟩, hmin⟩ := Causal.Causality.exists_minimal_of_isCompact
    h.globallyHyperbolic.1 k1.isClosed_Jminus ((k1.isCompact p₀).inter_right isClosed_frontier)
    ⟨p₀, ⟨hp₀S, hrefl p₀⟩, hp₀⟩
  have hpp₀ := Causal.Precausality.mem_Jminus_singleton.1 hpp₀
  have hpU : p ∉ (U : Set M) := by
    have h1 := hp; rw [U.isOpen.frontier_eq] at h1; exact h1.2
  obtain ⟨p', -, hc⟩ := hpair.exists_corresponds_of_le hU h.subset hp
    (k1.separates p ⟨hpS, fun h1 ↦ hpU (h.subset h1)⟩) (k1.dense p (hrefl p))
    (τ.causality_Kminus_subset_of_le ((hg.of_le (two_le_of_succ_le hm hmn)).isLocallyLipschitz_of_one_le
      (by norm_num)) h.globallyHyperbolic.1 hpp₀) k3.isClosed_Jplus (k3.isCompact p₀') hc₀
  refine ⟨p, ⟨hp, p', hVU ▸ hpair.mem_frontier_of_corresponds hp hc, hc⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨hxp, hx⟩, hxS⟩
    have hxp := Causal.Precausality.mem_Jminus_singleton.1 hxp
    exact hmin x ⟨⟨hxS, Causal.Precausality.mem_Jminus_singleton.2
      (τ.causality.le_trans hxp hpp₀)⟩, hx⟩ hxp
  · rintro rfl
    exact ⟨⟨hrefl _, hp⟩, hpS⟩

end Class

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [T2Space M'] [PreconnectedSpace M]
  [PreconnectedSpace M'] in
/-- **The setting does not depend on the sense of time.** -/
theorem reverse {m : ℕ∞ω} (hm : m ≠ 0) (h : τ.IsCommonDevelopment τ' l m U ψ S) :
    τ.reverse.IsCommonDevelopment τ'.reverse l m U ψ S where
  isMorOn := ⟨h.isMorOn.1, fun x hx ↦ by simpa [TimeOrientation.reverse] using h.isMorOn.2 x hx⟩
  injOn := h.injOn
  globallyHyperbolic := by
    rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 h.globallyHyperbolic
  globallyHyperbolic' := by
    rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 h.globallyHyperbolic'
  subset := h.subset
  cauchy := h.cauchy.reverse hm
  cauchyOn := h.cauchyOn.reverse hm
  cauchy' := h.cauchy'.reverse hm

/-! ## 4. Smooth metrics: the printed statements -/

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ M'] (hg : g.IsCkMetric ∞)
  (hg' : g'.IsCkMetric ∞) (h : τ.IsCommonDevelopment τ' ∞ ∞ U ψ S)
include hdim hg hg' h

/-- **Sbierski 1309.7591, Prop 3.7** (`Maximal_GHD2.tex:544–554`). `U` is a common globally hyperbolic
development of `M` and `M'`, with the isometric embedding `ψ : U → M'`. For `p ∈ ∂U` and `p' ∈ ∂ψ(U)` the
following are equivalent: (i) `p` and `p'` are corresponding boundary points; (ii) `ψ ∘ γ → p'` for every
timelike curve `γ : (-ε, 0) → U` with `γ → p`; (iii) `ψ ∘ γ → p'` for some timelike curve `γ : (-ε, 0) → U` with
`γ → p`. In particular `p` has at most one corresponding boundary point.

The first (ii) and (iii) are for smooth curves, without time orientation; the last two are the same for
piecewise smooth curves, future- or past-directed. -/
theorem sbierski_prop_3_7 :
    (∀ p ∈ frontier (U : Set M), ∀ p' ∈ frontier (ψ '' U),
      List.TFAE [Causal.CBG.Corresponds (U : Set M) ψ p p',
        ∀ ε > (0 : ℝ), ∀ γ : ℝ → M, g.IsTimelikeCurve ∞ (Ioo (-ε) 0) γ → MapsTo γ (Ioo (-ε) 0) U →
          Tendsto γ (𝓝[<] 0) (𝓝 p) → Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p'),
        ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, g.IsTimelikeCurve ∞ (Ioo (-ε) 0) γ ∧ MapsTo γ (Ioo (-ε) 0) U ∧
          Tendsto γ (𝓝[<] 0) (𝓝 p) ∧ Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p'),
        ∀ ε > (0 : ℝ), ∀ γ : ℝ → M, (τ.IsPiecewiseTimelike ∞ (Ioo (-ε) 0) γ ∨
          τ.reverse.IsPiecewiseTimelike ∞ (Ioo (-ε) 0) γ) → MapsTo γ (Ioo (-ε) 0) U →
          Tendsto γ (𝓝[<] 0) (𝓝 p) → Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p'),
        ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, (τ.IsPiecewiseTimelike ∞ (Ioo (-ε) 0) γ ∨
          τ.reverse.IsPiecewiseTimelike ∞ (Ioo (-ε) 0) γ) ∧ MapsTo γ (Ioo (-ε) 0) U ∧
          Tendsto γ (𝓝[<] 0) (𝓝 p) ∧ Tendsto (ψ ∘ γ) (𝓝[<] 0) (𝓝 p')]) ∧
    ∀ p ∈ frontier (U : Set M), ∀ p' p'' : M', Causal.CBG.Corresponds (U : Set M) ψ p p' →
      Causal.CBG.Corresponds (U : Set M) ψ p p'' → p' = p'' :=
  ⟨fun _ hp p' _ ↦ h.prop_3_7_tfae (m := ⊤) hdim (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hg hg'
      le_rfl hp p',
    fun _ hp _ _ h1 h2 ↦ h.eq_of_corresponds (m := ⊤) hdim (by simp) (n := ∞) (k := ∞) (by simp) (by simp)
      hg hg' le_rfl hp h1 h2⟩

/-- **Sbierski 1309.7591, Lemma 3.9** (`Maximal_GHD2.tex:615–623`). `C` is the set of the points of `∂U` with
a corresponding boundary point in `∂ψ(U)`. If `C ∩ J⁺(S)` is not empty, there is a `p ∈ C` with
`J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}` (3.10). -/
theorem sbierski_lemma_3_9
    (hne : ({p | p ∈ frontier (U : Set M) ∧ ∃ p' ∈ frontier (ψ '' U),
      Causal.CBG.Corresponds (U : Set M) ψ p p'} ∩ τ.causality.Jplus ⊤ S).Nonempty) :
    ∃ p ∈ {p | p ∈ frontier (U : Set M) ∧ ∃ p' ∈ frontier (ψ '' U),
        Causal.CBG.Corresponds (U : Set M) ψ p p'},
      τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p} :=
  h.exists_spacelike_corresponding (m := ⊤) hdim (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hg hg'
    le_rfl hne

/-- **The past form**, « otherwise we reverse the time orientation » (l. 625). -/
theorem sbierski_lemma_3_9_past
    (hne : ({p | p ∈ frontier (U : Set M) ∧ ∃ p' ∈ frontier (ψ '' U),
      Causal.CBG.Corresponds (U : Set M) ψ p p'} ∩ τ.causality.Jminus ⊤ S).Nonempty) :
    ∃ p ∈ {p | p ∈ frontier (U : Set M) ∧ ∃ p' ∈ frontier (ψ '' U),
        Causal.CBG.Corresponds (U : Set M) ψ p p'},
      τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S = {p} := by
  have h1 := (h.reverse (by simp)).sbierski_lemma_3_9 hdim hg hg'
  rw [reverse_causality] at h1
  exact h1 hne

end Smooth

end IsCommonDevelopment

end TimeOrientation

end Lorentz
