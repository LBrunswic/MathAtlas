import Lorentz.C0Curves.Definitions
import Causal.SchwCausalLemmas
import Causal.TimelikeHomotopy

/-!
# Sbierski 1507.00601, § 2.1–2.2 for a continuous metric, with his curves

Target T-loc-c0-timelike-curves (`programme/roadmap.toml`; layer 3, model C0). Certified (Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`), all with `n = ∞`:

* **`schwprop:FutureOpen`** — Proposition 2.6, `:291–294`: `Lorentz.TimeOrientation.isOpen_timelikeFuture_and_timelikePast`.
* **`schwprop:UnionPasts`** — Proposition 2.7, `:310–316`: `Lorentz.TimeOrientation.timelikePast_eq_biUnion`.
* **`schwdef:future_past_extendible`** — Definition 2.10, `:361–363`: `Lorentz.FutureExtendible`, `PastExtendible`,
  `FutureInextendible`, `PastInextendible`, `Inextendible`, over the intervals `IsEndInterval`.
* **`schwdef:timelike_homotopic_fixed_endpoints`** — Definition 2.13, `:380–386`: `Lorentz.TimeOrientation.TimelikeHomotopic`,
  `IsTimelikeHomotopy`, `IsFutureOneConnected`.
* **`schwdef:timelike_separated_set`** — Definition 2.14 and the sentence after it, `:390–393`: `Lorentz.Metric.TimelikeSeparated`,
  `Lorentz.TimeOrientation.timelikeSeparated_iff_of_isClosed`.

Proposition 2.6:

> Let $(M,g)$ be a Lorentzian manifold with a continuous metric $g$. For all $p \in M$ the timelike future
> $I^+(p,M)$ and the timelike past $I^-(p,M)$ of $p$ are open in $M$.

Proposition 2.7:

> Let $(M,g)$ be a Lorentzian manifold with a continuous metric $g$. Let $\gamma : [0,1] \to M$ be a future directed
> timelike curve. Then the following holds: $$I^-\big(\gamma(1),M\big) = \bigcup_{0 \leq s <1}
> I^-\big(\gamma(s),M\big) \;.$$

Definition 2.10:

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a continuous metric, and let $I \subseteq \R$ be one of
> the following intervals $(a,b)$, $(a,b]$, $[a,b)$, or $[a,b]$, where $a <b$. A future directed timelike curve
> $\gamma : I \to M$ is said to be \emph{future (past) extendible} if, and only if, $\gamma$ can be extended to $I
> \cup \{b\}$ ($I \cup \{a\}$) as a continuous curve. Otherwise, $\gamma$ is called \emph{future (past)
> inextendible}. Moreover, we call $\gamma$ inextendible if, and only if, $\gamma$ is future and past inextendible.

Definition 2.13:

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a continuous metric. (1) Two future directed timelike
> curves $\gamma_i : [0,1] \to M$, $i = 0,1$, with $\gamma_0(0) = \gamma_1(0)$ and $\gamma_0(1) = \gamma_1(1)$ are
> called \emph{timelike homotopic with fixed endpoints} if, and only if, there exists a continuous map $\Gamma :
> [0,1] \times [0,1] \to M$ such that $\Gamma(t, \cdot)$ is a future directed timelike curve from $\gamma_0(0)$ to
> $\gamma_0(1)$ for all $t \in [0,1]$ and, moreover, $\Gamma(0, \cdot) = \gamma_0(\cdot)$ and $\Gamma(1,\cdot) =
> \gamma_1(\cdot)$. The map $\Gamma$ is also called a \emph{timelike homotopy with fixed endpoints between
> $\gamma_0$ and $\gamma_1$}. (2) We say that $(M,g)$ is \emph{future one-connected} if, and only if, for all $p, q
> \in M$, any two future directed timelike curves from $p$ to $q$ are timelike homotopic with fixed endpoints.

Definition 2.14 and the sentence after it:

> Given two sets $A,B \subseteq M$, we say that $A$ and $B$ are \emph{timelike separated by a set $K \subseteq M$}
> if, and only if, every timelike curve connecting $A$ and $B$ intersects $K$ - i.e., for any timelike curve $\sigma
> : [0,1] \to M$ with $\sigma(0) \in A$ and $\sigma(1) \in B$ there exists an $s_0 \in [0,1]$ with $\sigma(s_0) \in
> K$. If $K$ is a closed set, then $M \setminus K$ is again a Lorentzian manifold. In this case, we clearly have
> that $A$ and $B$ are timelike seperated by $K$ if, and only if, $I^+(A,M\setminus K) \cap B = \emptyset$ and
> $I^-(A, M \setminus K) \cap B = \emptyset$.

The declarations:

* Prop 2.6: `TimeOrientation.isOpen_timelikeFuture_and_timelikePast`. Prop 2.7: `timelikePast_eq_biUnion`.
* Def 2.10: `IsEndInterval` (the four intervals), `FutureExtendible`, `PastExtendible`, `Inextendible`. The package's
  notions are the same: `futureExtendible_iff`, `pastExtendible_iff` (`IsFutureEnd`, `IsPastEnd`),
  `isInextendibleTimelike_iff` (`IsInextendibleTimelike`), which implies ETT's
  (`inextensible_of_inextendible`).
* Def 2.13: `IsTimelikeHomotopy`, `TimelikeHomotopic`, `IsFutureOneConnected`. A homotopy is one of ETT
  (`Causal.Causality.ChronalHomotopyOn`) by piecewise smooth curves: `isTimelikeHomotopy_iff`.
* Def 2.14: `Metric.TimelikeSeparated`, and the sentence after it, for `K` closed, with the futures and pasts in the
  spacetime `M ∖ K`: `timelikeSeparated_iff_of_isClosed`. ETT's: `timelikeSeparated_iff_chronallySeparated`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| continuous metric | ✓ carried |
| a time orientation, for `I^±` and « future directed » | ✓ carried; Def 2.14 asks none |
| smooth | ⚠ weakened: class C^n, `n ≠ 0`; the paper's is `n = ∞` |
| `K` closed, in the sentence after Def 2.14 | ✓ carried |
| Hausdorff, second countable, dimension `d + 1 ≥ 2`, connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* Props 2.6 and 2.7 name no time orientation; `I^±` is defined by Def 2.2 for a time-oriented `(M, g)`. They are proved
  for every time orientation.
* Whether ETT's future one-connectedness (chronal curves, only continuous) is Sbierski's is not proved
  here. For a C² metric Sbierski's gives ETT's (`Lorentz.ChronalPolygons`); the converse is not proved.
* Def 2.10: the predicates are defined for any map; the curves of the definition are those with `IsFutureDirectedCurve`.
* Def 2.13 (2): the curves from `p` to `q` are over `[0, 1]`, as (1) asks.
* The sentence after Def 2.14: `I^±(A, M ∖ K)`, for a set `A`, is the union of the `I^±(p, M ∖ K)`, `p ∈ A ∖ K`; the time
  orientation, which the paper does not name, is any one.
* Def 2.10: the ends `a < b` are real numbers, as printed. A curve over an unbounded interval, as at :586,
  is read after a bounded change of parameter, or by the package's end points, defined over every interval.
* Def 2.12, Cauchy hypersurfaces, is in `Lorentz.C0Extension.Cauchy`, not marked (OQ-114).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. Definition 2.10: extendible curves -/

section Extendible

variable {X : Type*} [TopologicalSpace X] {I : Set ℝ} {c : ℝ → X} {a b : ℝ}

/-- `I` is one of the intervals `(a, b)`, `(a, b]`, `[a, b)`, `[a, b]`, with `a < b`. -/
def IsEndInterval (a b : ℝ) (I : Set ℝ) : Prop :=
  a < b ∧ (I = Ioo a b ∨ I = Ioc a b ∨ I = Ico a b ∨ I = Icc a b)

theorem IsEndInterval.Ioo_subset (h : IsEndInterval a b I) : Ioo a b ⊆ I := by
  rcases h.2 with rfl | rfl | rfl | rfl
  exacts [subset_rfl, Ioo_subset_Ioc_self, Ioo_subset_Ico_self, Ioo_subset_Icc_self]

theorem IsEndInterval.subset_Icc (h : IsEndInterval a b I) : I ⊆ Icc a b := by
  rcases h.2 with rfl | rfl | rfl | rfl
  exacts [Ioo_subset_Icc_self, Ioc_subset_Icc_self, Ico_subset_Icc_self, subset_rfl]

theorem IsEndInterval.neg (h : IsEndInterval a b I) : IsEndInterval (-b) (-a) (-I) := by
  refine ⟨neg_lt_neg h.1, ?_⟩
  rcases h.2 with rfl | rfl | rfl | rfl <;> simp

/-- **Sbierski 1507.00601, Definition 2.10**: a curve over `I`, one of the four intervals with ends `a < b`, is
**future extendible** if it extends to `I ∪ {b}` as a continuous curve. It is future inextendible otherwise. -/
def FutureExtendible (b : ℝ) (I : Set ℝ) (c : ℝ → X) : Prop :=
  ∃ c' : ℝ → X, ContinuousOn c' (I ∪ {b}) ∧ EqOn c' c I

/-- **Definition 2.10**: the curve is **past extendible** if it extends to `I ∪ {a}` as a continuous curve. -/
def PastExtendible (a : ℝ) (I : Set ℝ) (c : ℝ → X) : Prop :=
  ∃ c' : ℝ → X, ContinuousOn c' (I ∪ {a}) ∧ EqOn c' c I

/-- **Definition 2.10**: a curve that is not future extendible is **future inextendible**. -/
def FutureInextendible (b : ℝ) (I : Set ℝ) (c : ℝ → X) : Prop := ¬ FutureExtendible b I c

/-- **Definition 2.10**: a curve that is not past extendible is **past inextendible**. -/
def PastInextendible (a : ℝ) (I : Set ℝ) (c : ℝ → X) : Prop := ¬ PastExtendible a I c

/-- **Definition 2.10**: `c` is **inextendible**: future and past inextendible. -/
def Inextendible (a b : ℝ) (I : Set ℝ) (c : ℝ → X) : Prop := FutureInextendible b I c ∧ PastInextendible a I c

theorem futureExtendible_neg_iff : FutureExtendible (-a) (-I) (fun t ↦ c (-t)) ↔ PastExtendible a I c := by
  have h0 : ∀ (J : Set ℝ) (d : ℝ), MapsTo (fun t : ℝ ↦ -t) (-J ∪ {-d}) (J ∪ {d}) := by
    rintro J d t (ht | ht)
    exacts [.inl ht, .inr (by rw [mem_singleton_iff] at ht ⊢; simp [ht])]
  constructor
  · rintro ⟨c', h1, h2⟩
    refine ⟨fun t ↦ c' (-t), h1.comp continuous_neg.continuousOn ?_, fun t ht ↦ ?_⟩
    · have := h0 (-I) (-a)
      rwa [neg_neg, neg_neg] at this
    · simpa using h2 (show -t ∈ -I by simpa using ht)
  · rintro ⟨c', h1, h2⟩
    exact ⟨fun t ↦ c' (-t), h1.comp continuous_neg.continuousOn (h0 I a), fun t ht ↦ h2 ht⟩

/-- **A continuous curve is future extendible if and only if it has a future end point**, in the sense of the
package. -/
theorem futureExtendible_iff (hI : IsEndInterval a b I) (hc : ContinuousOn c I) :
    FutureExtendible b I c ↔ ∃ y, IsFutureEnd I c y := by
  constructor
  · rintro ⟨c', h1, h2⟩
    refine ⟨c' b, fun O hO ↦ ?_⟩
    obtain ⟨ε, hε, h3⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (h1 b (.inr rfl) hO)
    have h4 : max ((a + b) / 2) (b - ε / 2) ∈ I := hI.Ioo_subset
      ⟨lt_max_of_lt_left (by linarith [hI.1]), max_lt (by linarith [hI.1]) (by linarith)⟩
    refine ⟨_, h4, fun s hs hts ↦ ?_⟩
    rw [← h2 hs]
    refine h3 ⟨?_, .inl hs⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans hts], by linarith [(hI.subset_Icc hs).2]⟩
  · rintro ⟨y, hy⟩
    by_cases hb : b ∈ I
    · exact ⟨c, by rwa [union_singleton, insert_eq_of_mem hb], fun _ _ ↦ rfl⟩
    · have hne : ∀ t ∈ I, t ≠ b := fun t ht h ↦ hb (h ▸ ht)
      refine ⟨update c b y, ?_, fun t ht ↦ update_of_ne (hne t ht) _ _⟩
      rintro t (ht | rfl)
      · rw [continuousWithinAt_update_of_ne (hne t ht)]
        refine (hc t ht).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (hne t ht))] with s hs hs'
        exact hs.resolve_right hs'
      · intro O hO
        rw [update_self] at hO
        obtain ⟨r, hr, h1⟩ := hy O hO
        have hrt : r < t := lt_of_le_of_ne (hI.subset_Icc hr).2 (hne r hr)
        change ∀ᶠ s in 𝓝[I ∪ {t}] t, update c t y s ∈ O
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)] with s hs hs'
        rcases eq_or_ne s t with rfl | h2
        · rw [update_self]; exact mem_of_mem_nhds hO
        · rw [update_of_ne h2]; exact h1 s (hs.resolve_right h2) (le_of_lt hs')

/-- **A continuous curve is past extendible if and only if it has a past end point.** -/
theorem pastExtendible_iff (hI : IsEndInterval a b I) (hc : ContinuousOn c I) :
    PastExtendible a I c ↔ ∃ y, IsPastEnd I c y := by
  have h : ContinuousOn (fun t ↦ c (-t)) (-I) := hc.comp continuous_neg.continuousOn fun _ h ↦ h
  rw [← futureExtendible_neg_iff, futureExtendible_iff hI.neg h]
  exact exists_congr fun _ ↦ isFutureEnd_neg

end Extendible

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → M} {a b : ℝ}

/-! ## 2. Propositions 2.6 and 2.7 -/

/-- **Sbierski 1507.00601, Proposition 2.6**: for a continuous metric the timelike future `I⁺(p, M)` and the timelike
past `I⁻(p, M)` are open. -/
theorem isOpen_timelikeFuture_and_timelikePast (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (p : M) :
    IsOpen (τ.timelikeFuture n p) ∧ IsOpen (τ.timelikePast n p) := by
  rw [timelikeFuture_eq hn, timelikePast_eq hn]
  exact ⟨Causal.Causality.isOpen_Iplus, Causal.Causality.isOpen_Iminus⟩

/-- **Sbierski 1507.00601, Proposition 2.7**: along a future-directed timelike curve `γ : [0, 1] → M`,
`I⁻(γ(1), M)` is the union of the `I⁻(γ(s), M)`, `0 ≤ s < 1`. -/
theorem timelikePast_eq_biUnion (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {γ : ℝ → M}
    (hγ : τ.IsFutureDirectedCurve n (Icc 0 1) γ) :
    τ.timelikePast n (γ 1) = ⋃ s ∈ Ico (0 : ℝ) 1, τ.timelikePast n (γ s) := by
  simp only [timelikePast_eq hn]
  exact Causal.Causality.schw_prop_2_7 (((isFutureDirectedCurve_iff hn).1 hγ).2.chronalCurveOn hn (W := ⊤)
    (fun _ _ ↦ trivial) (by simp) (by simp))

/-! ## 3. Definition 2.10, for timelike curves -/

/-- **A future-directed timelike curve over one of the four intervals is inextendible, in the sense of Definition 2.10,
if and only if it is for the package** (no end point, `IsInextendibleTimelike`). -/
theorem isInextendibleTimelike_iff (hn : n ≠ 0) (hI : IsEndInterval a b I) (hc : τ.IsFutureDirectedCurve n I c) :
    Inextendible a b I c ↔ τ.IsInextendibleTimelike n ⊤ I c := by
  obtain ⟨hI', hc'⟩ := (isFutureDirectedCurve_iff hn).1 hc
  have h0 := hc'.continuousOn hn
  rw [Inextendible, FutureInextendible, PastInextendible,
    futureExtendible_iff hI h0, pastExtendible_iff hI h0, not_exists, not_exists]
  exact ⟨fun h ↦ ⟨hc', hI'.nonempty, fun _ _ ↦ trivial, fun y _ ↦ h.1 y, fun y _ ↦ h.2 y⟩,
    fun h ↦ ⟨fun y ↦ h.not_isFutureEnd y trivial, fun y ↦ h.not_isPastEnd y trivial⟩⟩

/-- An inextendible timelike curve is an inextensible causal curve of ETT. The converse is not treated. -/
theorem inextensible_of_inextendible (hn : n ≠ 0) (hI : IsEndInterval a b I)
    (hc : τ.IsFutureDirectedCurve n I c) (h : Inextendible a b I c) :
    τ.causality.Inextensible ⊤ I c :=
  ((isInextendibleTimelike_iff hn hI hc).1 h).inextensible hn

/-! ## 4. Definition 2.13: timelike homotopies -/

variable (τ n) in
/-- **Sbierski 1507.00601, Definition 2.13 (1)**: `Γ` is a **timelike homotopy with fixed end points** between the
curves `γ₀` and `γ₁` over `[0, 1]`. -/
structure IsTimelikeHomotopy (Γ : ℝ → ℝ → M) (γ₀ γ₁ : ℝ → M) : Prop where
  continuousOn : ContinuousOn (uncurry Γ) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  futureDirected : ∀ t ∈ Icc (0 : ℝ) 1, τ.IsFutureDirectedCurve n (Icc 0 1) (Γ t)
  source : ∀ t ∈ Icc (0 : ℝ) 1, Γ t 0 = γ₀ 0
  target : ∀ t ∈ Icc (0 : ℝ) 1, Γ t 1 = γ₀ 1
  eqOn_zero : EqOn (Γ 0) γ₀ (Icc 0 1)
  eqOn_one : EqOn (Γ 1) γ₁ (Icc 0 1)

variable (τ n) in
/-- **Definition 2.13 (1)**: the future-directed timelike curves `γ₀`, `γ₁` over `[0, 1]`, with the same ends, are
**timelike homotopic with fixed end points**. -/
def TimelikeHomotopic (γ₀ γ₁ : ℝ → M) : Prop :=
  τ.IsFutureDirectedCurve n (Icc 0 1) γ₀ ∧ τ.IsFutureDirectedCurve n (Icc 0 1) γ₁ ∧ γ₀ 0 = γ₁ 0 ∧ γ₀ 1 = γ₁ 1 ∧
    ∃ Γ : ℝ → ℝ → M, τ.IsTimelikeHomotopy n Γ γ₀ γ₁

variable (τ n) in
/-- **Definition 2.13 (2)**: `(M, g)` is **future one-connected**: any two future-directed timelike curves from `p` to
`q` are timelike homotopic with fixed end points. -/
def IsFutureOneConnected : Prop :=
  ∀ p q : M, ∀ γ₀ γ₁ : ℝ → M, τ.IsFutureDirectedCurve n (Icc 0 1) γ₀ → γ₀ 0 = p → γ₀ 1 = q →
    τ.IsFutureDirectedCurve n (Icc 0 1) γ₁ → γ₁ 0 = p → γ₁ 1 = q → τ.TimelikeHomotopic n γ₀ γ₁

/-- **Sbierski's homotopies are the chronal homotopies of ETT whose curves are piecewise smooth timelike curves.** -/
theorem isTimelikeHomotopy_iff (hn : n ≠ 0) {Γ : ℝ → ℝ → M} {γ₀ γ₁ : ℝ → M} :
    τ.IsTimelikeHomotopy n Γ γ₀ γ₁ ↔ τ.causality.ChronalHomotopyOn ⊤ Γ γ₀ γ₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, τ.IsPiecewiseTimelike n (Icc 0 1) (Γ t) := by
  constructor
  · intro h
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, τ.IsPiecewiseTimelike n (Icc 0 1) (Γ t) := fun t ht ↦
      ((isFutureDirectedCurve_iff hn).1 (h.futureDirected t ht)).2
    exact ⟨⟨h.continuousOn, fun t ht ↦ (h1 t ht).chronalCurveOn hn (W := ⊤) (fun _ _ ↦ trivial) (by simp) (by simp),
      h.source, h.target, h.eqOn_zero, h.eqOn_one⟩, h1⟩
  · rintro ⟨h, h1⟩
    exact ⟨h.continuousOn, fun t ht ↦ (isFutureDirectedCurve_iff hn).2
      ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, h1 t ht⟩, h.fix_zero, h.fix_one, h.eqOn_zero, h.eqOn_one⟩

theorem TimelikeHomotopic.chronallyHomotopicOn (hn : n ≠ 0) {γ₀ γ₁ : ℝ → M} (h : τ.TimelikeHomotopic n γ₀ γ₁) :
    τ.causality.ChronallyHomotopicOn ⊤ γ₀ γ₁ :=
  h.2.2.2.2.imp fun _ h ↦ ((isTimelikeHomotopy_iff hn).1 h).1

/-! ## 5. Definition 2.14: timelike separation -/

variable (n) in
/-- **Sbierski 1507.00601, Definition 2.14**: `A` and `B` are **timelike separated by `K`**: every timelike curve
`σ : [0, 1] → M` with `σ(0) ∈ A` and `σ(1) ∈ B` meets `K`. No time orientation is asked. -/
def _root_.Lorentz.Metric.TimelikeSeparated (g : Metric E M) (K A B : Set M) : Prop :=
  ∀ σ : ℝ → M, g.IsPiecewiseTimelikeCurve n (Icc 0 1) σ → σ 0 ∈ A → σ 1 ∈ B → ∃ s ∈ Icc (0 : ℝ) 1, σ s ∈ K

variable (τ n) in
/-- `I⁺(A, M)`, for a set `A`. -/
def timelikeFutureOf (A : Set M) : Set M := ⋃ p ∈ A, τ.timelikeFuture n p

variable (τ n) in
/-- `I⁻(A, M)`, for a set `A`. -/
def timelikePastOf (A : Set M) : Set M := ⋃ p ∈ A, τ.timelikePast n p

/-- A timelike curve over `[0, 1]` from `x` to `y` in the open `U` exists if and only if `x ≪_U y` or `y ≪_U x`. -/
theorem exists_timelikeCurve_iff (τ : TimeOrientation g) (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {U : Opens M}
    {x y : M} : (∃ σ : ℝ → M, g.IsPiecewiseTimelikeCurve n (Icc 0 1) σ ∧ MapsTo σ (Icc 0 1) U ∧ σ 0 = x ∧
      σ 1 = y) ↔ τ.causality.lt U x y ∨ τ.causality.lt U y x := by
  have h0 : -Icc (-1 : ℝ) 0 = Icc 0 1 := by simp
  constructor
  · rintro ⟨σ, hσ, hU, rfl, rfl⟩
    rcases isFutureDirectedCurve_or_isPastDirectedCurve τ hn hσ with h | h
    · exact .inl ((causality_lt_iff_exists_isFutureDirectedCurve hn zero_lt_one).2 ⟨σ, h, hU, rfl, rfl⟩)
    · right
      refine (causality_lt_iff_exists_isFutureDirectedCurve hn (a := -1) (b := 0) (by norm_num)).2
        ⟨fun t ↦ σ (-t), ?_, fun t ht ↦ hU ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp, by simp⟩
      refine (isPastDirectedCurve_neg_iff hn).1 ?_
      simpa using h
  · rintro (h | h)
    · obtain ⟨σ, h1, h2⟩ := (causality_lt_iff_exists_isFutureDirectedCurve hn zero_lt_one).1 h
      exact ⟨σ, h1.1, h2⟩
    · obtain ⟨σ, h1, h2, h3, h4⟩ :=
        (causality_lt_iff_exists_isFutureDirectedCurve hn (a := -1) (b := 0) (by norm_num)).1 h
      have h5 := (isPastDirectedCurve_neg_iff hn).2 h1
      rw [h0] at h5
      exact ⟨fun t ↦ σ (-t), h5.1, fun t ht ↦ h2 (by rw [← h0] at ht; exact ht), by simp [h4], by simp [h3]⟩

/-- For `K` closed, `A` and `B` are timelike separated by `K` if and only if no point of `A` and point of `B` are in the
relation `≪` of the open set `M ∖ K`, in either order. -/
theorem timelikeSeparated_iff_forall_not_lt (τ : TimeOrientation g) (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M]
    {K A B : Set M} (hK : IsClosed K) : g.TimelikeSeparated n K A B ↔ ∀ x ∈ A, ∀ y ∈ B,
      ¬ (τ.causality.lt ⟨Kᶜ, hK.isOpen_compl⟩ x y ∨ τ.causality.lt ⟨Kᶜ, hK.isOpen_compl⟩ y x) := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨σ, h1, h2, rfl, rfl⟩ := (exists_timelikeCurve_iff τ hn).2 hxy
    obtain ⟨s, hs, h3⟩ := h σ h1 hx hy
    exact h2 hs h3
  · intro h σ hσ h2 h3
    by_contra h4
    push Not at h4
    exact h _ h2 _ h3 ((exists_timelikeCurve_iff τ hn).1 ⟨σ, hσ, h4, rfl, rfl⟩)

/-- **The sentence after Definition 2.14**: for `K` closed, `A` and `B` are timelike separated by `K` if and only if
`I⁺(A, M ∖ K) ∩ B = ∅` and `I⁻(A, M ∖ K) ∩ B = ∅`, the future and the past being those of the Lorentzian manifold
`M ∖ K`, with the metric of `M`. -/
theorem timelikeSeparated_iff_of_isClosed (τ : TimeOrientation g) (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M]
    {K A B : Set M} (hK : IsClosed K) : g.TimelikeSeparated n K A B ↔
      (τ.restrict ⟨Kᶜ, hK.isOpen_compl⟩).timelikeFutureOf n (Subtype.val ⁻¹' A) ∩ Subtype.val ⁻¹' B = ∅ ∧
      (τ.restrict ⟨Kᶜ, hK.isOpen_compl⟩).timelikePastOf n (Subtype.val ⁻¹' A) ∩ Subtype.val ⁻¹' B = ∅ := by
  rw [timelikeSeparated_iff_forall_not_lt τ hn hK]
  simp only [eq_empty_iff_forall_notMem, timelikeFutureOf, timelikePastOf, mem_inter_iff, mem_iUnion,
    exists_prop, mem_preimage, not_and, forall_exists_index, and_imp]
  constructor
  · exact fun h ↦ ⟨fun q p hp hpq hq ↦ h p hp q hq (.inl ((restrict_curveLt_iff hn).1 hpq)),
      fun q p hp hpq hq ↦ h p hp q hq (.inr ((restrict_curveGt_iff hn).1 hpq))⟩
  · rintro ⟨h2, h3⟩ x hx y hy (h4 | h4)
    · exact h2 ⟨y, τ.causality.lt_mem_right h4⟩ ⟨x, τ.causality.lt_mem_left h4⟩ hx
        ((restrict_curveLt_iff hn).2 h4) hy
    · exact h3 ⟨y, τ.causality.lt_mem_left h4⟩ ⟨x, τ.causality.lt_mem_right h4⟩ hx
        ((restrict_curveGt_iff hn).2 h4) hy

/-- ETT's separation, by chronal curves, implies Sbierski's, for every set `K`. -/
theorem timelikeSeparated_of_chronallySeparated (hn : n ≠ 0) {K A B : Set M}
    (h : τ.causality.ChronallySeparated K A B) : g.TimelikeSeparated n K A B := by
  intro σ hσ h0 h1
  refine h σ ?_ h0 h1
  have h2 : ∀ {ρ : TimeOrientation g}, ρ.IsPiecewiseTimelike n (Icc 0 1) σ →
      ρ.causality.ChronalCurveOn ⊤ σ 0 1 := fun h ↦
    h.chronalCurveOn hn (W := ⊤) (fun _ _ ↦ trivial) (by simp) (by simp)
  rcases ((Metric.isPiecewiseTimelikeCurve_iff τ hn).1 hσ).2 with h3 | h3
  · exact .inl (h2 h3)
  · right
    rw [← reverse_causality]
    exact h2 h3

/-- **For `K` closed Sbierski's separation is ETT's.** -/
theorem timelikeSeparated_iff_chronallySeparated (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {K A B : Set M}
    (hK : IsClosed K) : g.TimelikeSeparated n K A B ↔ τ.causality.ChronallySeparated K A B := by
  refine ⟨fun h σ hσ h0 h1 ↦ ?_, timelikeSeparated_of_chronallySeparated hn⟩
  by_contra h2
  push Not at h2
  let U : Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  have h3 : τ.causality.lt U (σ 0) (σ 1) ∨ τ.causality.lt U (σ 1) (σ 0) := by
    rcases hσ with h4 | h4
    · exact .inl (Causal.Causality.ChronalCurveOn.lt_of_lt
        (Causal.CurveOn.restrict h4 le_rfl le_rfl le_top h2) le_rfl zero_lt_one le_rfl)
    · exact .inr (Causal.Causality.ChronalCurveOn.lt_of_lt (C := τ.causality.dual)
        (Causal.CurveOn.restrict h4 le_rfl le_rfl le_top h2) le_rfl zero_lt_one le_rfl)
  obtain ⟨ρ, h4, h5, h6, h7⟩ := (exists_timelikeCurve_iff τ hn).2 h3
  obtain ⟨s, hs, h8⟩ := h ρ h4 (h6 ▸ h0) (h7 ▸ h1)
  exact h5 hs h8

end TimeOrientation

end Lorentz
