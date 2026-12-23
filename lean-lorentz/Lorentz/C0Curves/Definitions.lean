import Lorentz.C0Curves.Smoothing
import Lorentz.StructureGlue.Descent
import Lorentz.OpenFields

/-!
# Sbierski's timelike curves for a continuous metric, and his `≪`

Target T-loc-c0-timelike-curves (`programme/roadmap.toml`; layer 3, model C0). Certified (Sbierski, arXiv 1507.00601,
§ 2.1, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`):

* **`schwdef:timelike_curve`** — Definition 2.1, `:235–237`: `Lorentz.Metric.IsPiecewiseTimelikeCurve`, `n = ∞`.
* **`schwdef:future_past_directed`** — Definition 2.2, `:239–246`: `Lorentz.TimeOrientation.IsFutureDirectedCurve`, `IsPastDirectedCurve`,
  `CurveLt`, `CurveGt`, `timelikeFuture`, `timelikePast`, `n = ∞`.

Definition 2.1:

> Let $(M,g)$ be a Lorentzian manifold with a continuous metric. A piecewise smooth curve $\gamma : I \to M$, where
> $I \subseteq \R$ is connected, is called a \emph{timelike curve} if, and only if, for all $s \in I$, where
> $\gamma$ is differentiable, we have $\dot{\gamma}(s)$ is timelike, and at each point of $I$, where the right-sided
> and left-sided derivative do not coincide, they are still both timelike and lie in the same connectedness
> component of the timelike double cone in the tangent space.

Definition 2.2:

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a continuous metric. (1) A timelike curve $\gamma : I \to
> M$ is called \emph{future (past) directed} if, and only if, its (one-sided) tangent vector is future (past)
> directed at some point of $I$ (and hence at all points of $I$). (2) For two points $p,q \in M$ we define $p \ll q$
> ($p \gg q$) to mean that there exists a future (past) directed timelike curve from $p$ to $q$. (3) For a point $p
> \in M$, we define the \emph{timelike future $I^+(p, M)$ of $p$ in $M$} by $\{ q \in M \; | \; p \ll q \}$. The
> \emph{timelike past $I^-(p, M)$ of $p$} is defined analogously.

The declarations:

* Def 2.1: `Metric.IsPiecewiseTimelikeCurve`, clause by clause, with no time orientation. `IsPiecewiseContMDiff` is
  « piecewise smooth »; over `[a, b]` it is a finite subdivision (`isPiecewiseContMDiff_Icc_iff`).
* Def 2.2 (1): `TimeOrientation.IsFutureDirectedCurve`, `IsPastDirectedCurve`, « at some point ». The parenthesis
  « and hence at all points » is `isFutureDirectedCurve_iff_forall`, `isPastDirectedCurve_iff_forall`; every timelike
  curve is one or the other (`isFutureDirectedCurve_or_isPastDirectedCurve`).
* Def 2.2 (2), (3): `CurveLt` (`p ≪ q`), `CurveGt` (`p ≫ q`), `timelikeFuture`, `timelikePast`.
* The package's notions: `isFutureDirectedCurve_iff` (`IsPiecewiseTimelike`), `curveLt_iff`, `curveGt_iff` (`≪` of
  `τ.causality`), and on every open set `U`, with its own metric, `restrict_curveLt_iff`, `restrict_curveGt_iff`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| continuous metric; for Def 2.2 a time orientation | ✓ carried |
| the manifold and the curves smooth | ⚠ weakened: class C^n, `n ≠ 0`; the paper's is `n = ∞` |
| Hausdorff, second countable, dimension `d + 1 ≥ 2` | ⚠ weakened: not used |

## SCOPE (disclosed)

* « Piecewise smooth »: continuous, and smooth up to the ends on closed pieces, finitely many on each segment of `I`;
  over an open interval they may accumulate at its ends.
  At an end of `I` that belongs to `I` the derivative is the one-sided one.
  This is the usual convention for a curve over any interval: piecewise smooth on each segment.
* `Metric.IsTimelikeCurve` (`Lorentz.SmoothCausal.Corresponding`) is another notion, without corners.
* `I` has more than one point. A curve over one point has no tangent; were it a timelike curve, every `p ≪ p` would
  hold.
* « From `p` to `q` »: over a segment `[a, b]`, `a < b`, with `γ(a) = p` and `γ(b) = q`.
* « In the same connectedness component » is membership in mathlib's `connectedComponentIn`; for a time orientation it
  is that both vectors are future-directed, or both past-directed (`mem_connectedComponentIn_isTimelike_iff`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ## 1. Piecewise smooth curves -/

variable (E) in
/-- `c` is **piecewise of class C^n** over the interval `I` (`n = ∞`: piecewise smooth): on each side of each
`t ∈ I`, `c` is of class C^n on a closed segment that ends at `t`. -/
structure IsPiecewiseContMDiff (n : ℕ∞ω) (I : Set ℝ) (c : ℝ → M) : Prop where
  left : ∀ t ∈ I, ∀ r ∈ I, r < t → ∃ a ∈ Ico r t, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a t)
  right : ∀ t ∈ I, ∀ r ∈ I, t < r → ∃ b ∈ Ioc t r, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc t b)

/-- **Over a segment `[a, b]`, piecewise of class C^n is the usual notion**: a finite subdivision
`a = u 0 < u 1 < … < u N = b` with `c` of class C^n on each closed piece. -/
theorem isPiecewiseContMDiff_Icc_iff {n : ℕ∞ω} {c : ℝ → M} {a b : ℝ} (hab : a < b) :
    IsPiecewiseContMDiff E n (Icc a b) c ↔ ∃ (N : ℕ) (u : ℕ → ℝ), u 0 = a ∧ u N = b ∧
      ∀ i < N, u i < u (i + 1) ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc (u i) (u (i + 1))) := by
  let P : ℝ → ℕ → (ℕ → ℝ) → Prop := fun x N u ↦ u 0 = a ∧ u N = x ∧
      ∀ i < N, u i < u (i + 1) ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc (u i) (u (i + 1)))
  have hadd : ∀ {x y N u}, P x N u → x < y → ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc x y) →
      ∃ N u, P y N u := by
    rintro x y N u ⟨h0, h1, h2⟩ hxy hc
    refine ⟨N + 1, fun i ↦ if i ≤ N then u i else y, by simp [h0], by simp, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
    · simpa [h1] using ⟨hxy, hc⟩
  have hcut : ∀ N : ℕ, ∀ {x y u}, P y N u → a ≤ x → x ≤ y → ∃ N u, P x N u := by
    intro N
    induction N with
    | zero =>
      rintro x y u ⟨h0, h1, -⟩ hx hy
      have : x = a := le_antisymm (by rw [← h0, h1]; exact hy) hx
      exact ⟨0, fun _ ↦ a, rfl, this.symm, by simp⟩
    | succ N ih =>
      rintro x y u ⟨h0, h1, h2⟩ hx hy
      have h3 : P (u N) N u := ⟨h0, rfl, fun i hi ↦ h2 i (hi.trans (Nat.lt_succ_self N))⟩
      rcases le_or_gt x (u N) with h4 | h4
      · exact ih h3 hx h4
      · exact hadd h3 h4 ((h2 N (Nat.lt_succ_self N)).2.mono (Icc_subset_Icc le_rfl (h1.symm ▸ hy)))
  constructor
  · intro h
    set A : Set ℝ := {x ∈ Icc a b | ∃ N u, P x N u} with hA
    have haA : a ∈ A := ⟨left_mem_Icc.2 hab.le, 0, fun _ ↦ a, rfl, rfl, by simp⟩
    have hbdd : BddAbove A := ⟨b, fun x hx ↦ hx.1.2⟩
    set s := sSup A with hs
    have has : a ≤ s := le_csSup hbdd haA
    have hsb : s ≤ b := csSup_le ⟨a, haA⟩ fun x hx ↦ hx.1.2
    have hsA : s ∈ A := by
      rcases has.eq_or_lt with h1 | h1
      · rw [← h1]; exact haA
      obtain ⟨r, hr, hc⟩ := h.left s ⟨has, hsb⟩ a (left_mem_Icc.2 hab.le) h1
      obtain ⟨y, hy, hry⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ (show r < sSup A from hr.2)
      rcases (le_csSup hbdd hy).eq_or_lt with h2 | h2
      · have h3 : y = s := h2
        exact h3 ▸ hy
      · obtain ⟨N, u, hu⟩ := hy.2
        exact ⟨⟨has, hsb⟩, hadd hu h2 (hc.mono (Icc_subset_Icc hry.le le_rfl))⟩
    rcases hsb.eq_or_lt with h1 | h1
    · obtain ⟨N, u, hu⟩ := hsA.2
      exact ⟨N, u, hu.1, hu.2.1.trans h1, hu.2.2⟩
    · obtain ⟨r, hr, hc⟩ := h.right s ⟨has, hsb⟩ b (right_mem_Icc.2 hab.le) h1
      obtain ⟨N, u, hu⟩ := hsA.2
      have h2 : r ∈ A := ⟨⟨has.trans hr.1.le, hr.2⟩, hadd hu hr.1 hc⟩
      exact absurd (le_csSup hbdd h2) (not_le.2 hr.1)
  · rintro ⟨N, u, h0, h1, h2⟩
    have hP : P b N u := ⟨h0, h1, h2⟩
    constructor
    · intro t ht r hr hrt
      obtain ⟨N', u', h3, h4, h5⟩ := hcut N hP ht.1 ht.2
      rcases N' with _ | N'
      · exact absurd (h4.symm.trans h3) (hr.1.trans_lt hrt).ne'
      · have h6 := h5 N' (Nat.lt_succ_self _)
        rw [h4] at h6
        exact ⟨max r (u' N'), ⟨le_max_left _ _, max_lt hrt h6.1⟩,
          h6.2.mono (Icc_subset_Icc (le_max_right _ _) le_rfl)⟩
    · -- the first break after `t`
      intro t ht r hr htr
      have key : ∀ N : ℕ, ∀ y u, P y N u → t < y →
          ∃ b' > t, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc t b') := by
        intro N
        induction N with
        | zero => rintro y u ⟨h3, h4, -⟩ hty; exact absurd (h4.symm.trans h3) (ht.1.trans_lt hty).ne'
        | succ N ih =>
          rintro y u ⟨h3, h4, h5⟩ hty
          rcases lt_or_ge t (u N) with h6 | h6
          · exact ih _ u ⟨h3, rfl, fun i hi ↦ h5 i (hi.trans (Nat.lt_succ_self N))⟩ h6
          · have h7 := (h5 N (Nat.lt_succ_self N)).2
            rw [h4] at h7
            exact ⟨y, hty, h7.mono (Icc_subset_Icc h6 le_rfl)⟩
      obtain ⟨b', hb', hc⟩ := key N b u hP (htr.trans_le hr.2)
      exact ⟨min b' r, ⟨lt_min hb' htr, min_le_right _ _⟩, hc.mono (Icc_subset_Icc le_rfl (min_le_left _ _))⟩

/-- The **left-sided derivative** at `s` of a curve over `I`. -/
def leftVelocity (c : ℝ → M) (I : Set ℝ) (s : ℝ) : TangentSpace 𝓘(ℝ, E) (c s) :=
  Metric.velocityOn (E := E) c (I ∩ Iic s) s

/-- The **right-sided derivative** at `s` of a curve over `I`. -/
def rightVelocity (c : ℝ → M) (I : Set ℝ) (s : ℝ) : TangentSpace 𝓘(ℝ, E) (c s) :=
  Metric.velocityOn (E := E) c (I ∩ Ici s) s

section OneSided

variable {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → M} {a b r : ℝ}

/-- On a piece of class C^n the left-sided derivative is the derivative of the piece. -/
theorem leftVelocity_eq (hn : n ≠ 0) (hI : Icc a b ⊆ I) (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b))
    (hr : r ∈ Ioc a b) : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Iic r) r ∧
      (leftVelocity (E := E) c I r : E) = Metric.velocityOn (E := E) c (Icc a b) r := by
  have h1 : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
  have h2 := (hc r (Ioc_subset_Icc_self hr)).mdifferentiableWithinAt hn
  have hu : UniqueDiffWithinAt ℝ (Icc a r) r := uniqueDiffOn_Icc hr.1 r (right_mem_Icc.2 hr.1.le)
  have h3 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Iic r) r :=
    (h2.mono h1).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr.1)] with x hx hx'
      exact ⟨le_of_lt hx', hx.2⟩)
  exact ⟨h3, (Metric.velocityOn_subset (E := E) (J := I ∩ Iic r) (fun x hx ↦ ⟨hI (h1 hx), hx.2⟩) h3 hu).symm.trans
    (Metric.velocityOn_subset (E := E) h1 h2 hu)⟩

/-- On a piece of class C^n the right-sided derivative is the derivative of the piece. -/
theorem rightVelocity_eq (hn : n ≠ 0) (hI : Icc a b ⊆ I) (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b))
    (hr : r ∈ Ico a b) : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Ici r) r ∧
      (rightVelocity (E := E) c I r : E) = Metric.velocityOn (E := E) c (Icc a b) r := by
  have h1 : Icc r b ⊆ Icc a b := Icc_subset_Icc hr.1 le_rfl
  have h2 := (hc r (Ico_subset_Icc_self hr)).mdifferentiableWithinAt hn
  have hu : UniqueDiffWithinAt ℝ (Icc r b) r := uniqueDiffOn_Icc hr.2 r (left_mem_Icc.2 hr.2.le)
  have h3 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Ici r) r :=
    (h2.mono h1).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2)] with x hx hx'
      exact ⟨hx.2, le_of_lt hx'⟩)
  exact ⟨h3, (Metric.velocityOn_subset (E := E) (J := I ∩ Ici r) (fun x hx ↦ ⟨hI (h1 hx), hx.1⟩) h3 hu).symm.trans
    (Metric.velocityOn_subset (E := E) h1 h2 hu)⟩

end OneSided

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-! ## 2. The timelike double cone -/

/-- **Two timelike vectors are in the same component of the timelike double cone if and only if a time orientation
gives them the same direction.** -/
theorem mem_connectedComponentIn_isTimelike_iff {g : Metric E M} (τ : TimeOrientation g) {x : M}
    {v w : TangentSpace 𝓘(ℝ, E) x} (hv : g.IsTimelike v) :
    w ∈ connectedComponentIn {v : TangentSpace 𝓘(ℝ, E) x | g.IsTimelike v} v ↔
      g.IsTimelike w ∧ (g.val x (τ.field x) v < 0 ↔ g.val x (τ.field x) w < 0) := by
  have hf : Continuous fun v : TangentSpace 𝓘(ℝ, E) x ↦ g.val x (τ.field x) v :=
    (g.val x (τ.field x)).continuous
  constructor
  · intro hw
    have hw' : g.IsTimelike w :=
      connectedComponentIn_subset {v : TangentSpace 𝓘(ℝ, E) x | g.IsTimelike v} v hw
    have hvv := mem_connectedComponentIn (F := {v : TangentSpace 𝓘(ℝ, E) x | g.IsTimelike v}) hv
    have h0 : ∀ z ∈ connectedComponentIn {v : TangentSpace 𝓘(ℝ, E) x | g.IsTimelike v} v,
        g.val x (τ.field x) z ≠ 0 := fun z hz ↦
      τ.val_field_ne_zero (show g.IsTimelike z from
        connectedComponentIn_subset {v : TangentSpace 𝓘(ℝ, E) x | g.IsTimelike v} v hz).isCausalVector
    refine ⟨hw', ?_, ?_⟩
    · intro h1
      by_contra h2
      obtain ⟨z, hz, h3⟩ := isPreconnected_connectedComponentIn.intermediate_value hvv hw hf.continuousOn
        ⟨h1.le, not_lt.1 h2⟩
      exact h0 z hz h3
    · intro h1
      by_contra h2
      obtain ⟨z, hz, h3⟩ := isPreconnected_connectedComponentIn.intermediate_value hw hvv hf.continuousOn
        ⟨h1.le, not_lt.1 h2⟩
      exact h0 z hz h3
  · rintro ⟨hw, h1⟩
    have key : ∀ σ : TimeOrientation g, σ.IsFutureTimelike v → σ.IsFutureTimelike w →
        w ∈ connectedComponentIn {v : TangentSpace 𝓘(ℝ, E) x | g.IsTimelike v} v := fun σ hv hw ↦
      (σ.convex_isFutureTimelike x).isPreconnected.subset_connectedComponentIn hv (fun z hz ↦ hz.1) hw
    by_cases h2 : g.val x (τ.field x) v < 0
    · exact key τ ⟨hv, h2⟩ ⟨hw, h1.1 h2⟩
    · have h3 : ∀ z : TangentSpace 𝓘(ℝ, E) x, g.IsTimelike z → ¬ g.val x (τ.field x) z < 0 →
          τ.reverse.IsFutureTimelike z := fun z hz h4 ↦ ⟨hz, by
        have := lt_of_le_of_ne (not_lt.1 h4) (τ.val_field_ne_zero hz.isCausalVector).symm
        simpa [TimeOrientation.reverse] using this⟩
      exact key τ.reverse (h3 v hv h2) (h3 w hw (fun h ↦ h2 (h1.2 h)))

/-! ## 3. Definition 2.1 -/

/-- **Sbierski 1507.00601, Definition 2.1**, for curves piecewise of class C^n (`n = ∞`: piecewise smooth): `c` is a
**timelike curve** over the interval `I`. No time orientation is asked. -/
structure Metric.IsPiecewiseTimelikeCurve (g : Metric E M) (n : ℕ∞ω) (I : Set ℝ) (c : ℝ → M) : Prop where
  /-- `I ⊆ ℝ` is connected. -/
  ordConnected : I.OrdConnected
  /-- `I` is not a single point, where a curve has no tangent. -/
  nontrivial : I.Nontrivial
  piecewise : IsPiecewiseContMDiff E n I c
  /-- Where `c` is differentiable its derivative is timelike. -/
  timelike : ∀ s ∈ I, MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I s →
    g.IsTimelike (Metric.velocityOn (E := E) c I s)
  /-- Where the one-sided derivatives differ, both are timelike, in the same component of the double cone. -/
  corner : ∀ s ∈ I, (I ∩ Iio s).Nonempty → (I ∩ Ioi s).Nonempty →
    leftVelocity (E := E) c I s ≠ rightVelocity (E := E) c I s →
      g.IsTimelike (leftVelocity (E := E) c I s) ∧ g.IsTimelike (rightVelocity (E := E) c I s) ∧
        rightVelocity (E := E) c I s ∈
          connectedComponentIn {v : TangentSpace 𝓘(ℝ, E) (c s) | g.IsTimelike v} (leftVelocity (E := E) c I s)

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- `v` is a past-directed timelike vector. -/
def IsPastTimelike {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : Prop :=
  g.IsTimelike v ∧ 0 < g.val x (τ.field x) v

variable {τ} in
theorem reverse_isFutureTimelike_iff_isPastTimelike {x : M} {v : TangentSpace 𝓘(ℝ, E) x} :
    τ.reverse.IsFutureTimelike v ↔ τ.IsPastTimelike v := by
  simp [IsFutureTimelike, IsPastTimelike, reverse]

variable {τ} in
theorem _root_.Lorentz.Metric.IsTimelike.future_or_past {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : g.IsTimelike v) : τ.IsFutureTimelike v ∨ τ.IsPastTimelike v :=
  (τ.val_field_ne_zero hv.isCausalVector).lt_or_gt.imp (fun h ↦ ⟨hv, h⟩) fun h ↦ ⟨hv, h⟩

/-- **Definition 2.2 (1)**: the timelike curve `c` is **future-directed**: a (one-sided) tangent vector of it is, at
some point. -/
def IsFutureDirectedCurve (n : ℕ∞ω) (I : Set ℝ) (c : ℝ → M) : Prop :=
  g.IsPiecewiseTimelikeCurve n I c ∧ ∃ s ∈ I,
    ((I ∩ Iio s).Nonempty ∧ τ.IsFutureTimelike (leftVelocity (E := E) c I s)) ∨
      ((I ∩ Ioi s).Nonempty ∧ τ.IsFutureTimelike (rightVelocity (E := E) c I s))

/-- **Definition 2.2 (1)**: the timelike curve `c` is **past-directed**. -/
def IsPastDirectedCurve (n : ℕ∞ω) (I : Set ℝ) (c : ℝ → M) : Prop :=
  g.IsPiecewiseTimelikeCurve n I c ∧ ∃ s ∈ I,
    ((I ∩ Iio s).Nonempty ∧ τ.IsPastTimelike (leftVelocity (E := E) c I s)) ∨
      ((I ∩ Ioi s).Nonempty ∧ τ.IsPastTimelike (rightVelocity (E := E) c I s))

variable {τ} {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → M} {a b : ℝ}

/-- Past-directed is future-directed for the opposite orientation. -/
theorem isPastDirectedCurve_iff_reverse :
    τ.IsPastDirectedCurve n I c ↔ τ.reverse.IsFutureDirectedCurve n I c := by
  simp only [IsPastDirectedCurve, IsFutureDirectedCurve, reverse_isFutureTimelike_iff_isPastTimelike]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A point of an interval with more than one point has a point of the interval on one of its sides. -/
theorem _root_.Lorentz.exists_side (hI : I.Nontrivial) (s : ℝ) :
    (I ∩ Iio s).Nonempty ∨ (I ∩ Ioi s).Nonempty := by
  obtain ⟨x, hx, hne⟩ := hI.exists_ne s
  exact hne.lt_or_gt.imp (fun h ↦ ⟨x, hx, h⟩) fun h ↦ ⟨x, hx, h⟩

/-- All the one-sided tangent vectors of `c` at `s` are future-directed. -/
private def FutAt (τ : TimeOrientation g) (I : Set ℝ) (c : ℝ → M) (s : ℝ) : Prop :=
  ((I ∩ Iio s).Nonempty → τ.IsFutureTimelike (leftVelocity (E := E) c I s)) ∧
    ((I ∩ Ioi s).Nonempty → τ.IsFutureTimelike (rightVelocity (E := E) c I s))

/-- The one-sided tangent vectors of a timelike curve are timelike, and one is future-directed if and only if the
other is. -/
theorem _root_.Lorentz.Metric.IsPiecewiseTimelikeCurve.oneSided (τ : TimeOrientation g) (hn : n ≠ 0)
    (h : g.IsPiecewiseTimelikeCurve n I c) {s : ℝ} (hs : s ∈ I) :
    ((I ∩ Iio s).Nonempty → g.IsTimelike (leftVelocity (E := E) c I s)) ∧
      ((I ∩ Ioi s).Nonempty → g.IsTimelike (rightVelocity (E := E) c I s)) ∧
      ((I ∩ Iio s).Nonempty → (I ∩ Ioi s).Nonempty →
        (τ.IsFutureTimelike (leftVelocity (E := E) c I s) ↔
          τ.IsFutureTimelike (rightVelocity (E := E) c I s))) := by
  have hL : (I ∩ Iio s).Nonempty → MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Iic s) s := by
    rintro ⟨r, hr, hrs⟩
    obtain ⟨a, ha, hc⟩ := h.piecewise.left s hs r hr hrs
    exact (leftVelocity_eq hn (fun x hx ↦ h.ordConnected.out hr hs ⟨ha.1.trans hx.1, hx.2⟩) hc
      (right_mem_Ioc.2 ha.2)).1
  have hR : (I ∩ Ioi s).Nonempty → MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Ici s) s := by
    rintro ⟨r, hr, hrs⟩
    obtain ⟨a, ha, hc⟩ := h.piecewise.right s hs r hr hrs
    exact (rightVelocity_eq hn (fun x hx ↦ h.ordConnected.out hs hr ⟨hx.1, hx.2.trans ha.2⟩) hc
      (left_mem_Ico.2 ha.1)).1
  by_cases h1 : (I ∩ Iio s).Nonempty
  · by_cases h2 : (I ∩ Ioi s).Nonempty
    · by_cases h3 : leftVelocity (E := E) c I s = rightVelocity (E := E) c I s
      · -- `c` is differentiable at `s`
        have h4 := (hL h1).hasMFDerivWithinAt
        have h5 := (hR h2).hasMFDerivWithinAt
        have h6 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Iic s) s =
            mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Ici s) s := by
          have h7 : ∀ A B : ℝ →L[ℝ] E, A 1 = B 1 → A = B := fun A B h ↦ by ext; exact h
          exact h7 _ _ h3
        rw [← h6] at h5
        have h7 := h4.union h5
        rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at h7
        have hu : UniqueDiffWithinAt ℝ (I ∩ Iic s) s := by
          obtain ⟨r, hr, hrs⟩ := h1
          exact (uniqueDiffOn_Icc hrs s (right_mem_Icc.2 (le_of_lt hrs))).mono fun x hx ↦
            ⟨h.ordConnected.out hr hs hx, hx.2⟩
        have h8 : (leftVelocity (E := E) c I s : E) = Metric.velocityOn (E := E) c I s :=
          Metric.velocityOn_subset (E := E) inter_subset_left h7.mdifferentiableWithinAt hu
        have h9 : g.IsTimelike (leftVelocity (E := E) c I s) :=
          (iff_of_eq (congrArg (fun q : E ↦ g.IsTimelike (x := c s) q) h8)).2
            (h.timelike s hs h7.mdifferentiableWithinAt)
        exact ⟨fun _ ↦ h9, fun _ ↦ h3 ▸ h9, fun _ _ ↦ by rw [h3]⟩
      · obtain ⟨h4, h5, h6⟩ := h.corner s hs h1 h2 h3
        have h7 := ((mem_connectedComponentIn_isTimelike_iff τ h4).1 h6).2
        exact ⟨fun _ ↦ h4, fun _ ↦ h5, fun _ _ ↦ and_congr (iff_of_true h4 h5) h7⟩
    · have h3 : I ∩ Iic s = I := inter_eq_left.2 fun x hx ↦ mem_Iic.2 (not_lt.1 fun h ↦ h2 ⟨x, hx, h⟩)
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h h2, fun _ h ↦ absurd h h2⟩
      have h4 := h.timelike s hs (h3 ▸ hL h1)
      unfold leftVelocity
      rwa [h3]
  · refine ⟨fun h ↦ absurd h h1, fun h2 ↦ ?_, fun h ↦ absurd h h1⟩
    have h3 : I ∩ Ici s = I := inter_eq_left.2 fun x hx ↦ mem_Ici.2 (not_lt.1 fun h ↦ h1 ⟨x, hx, h⟩)
    have h4 := h.timelike s hs (h3 ▸ hR h2)
    unfold rightVelocity
    rwa [h3]

/-- On a piece of class C^n the direction is constant. -/
private theorem futAt_iff_of_piece (hn : n ≠ 0) (h : g.IsPiecewiseTimelikeCurve n I c) (hab : a < b)
    (hI : Icc a b ⊆ I) (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : FutAt τ I c x → FutAt τ I c y := by
  set f : ℝ → ℝ := fun t ↦ g.val (c t) (τ.field (c t)) (Metric.velocityOn (E := E) c (Icc a b) t) with hf
  have hfc : ContinuousOn f (Icc a b) := by
    have h1 := (hc.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).continuousOn_tangentMapWithin
      le_rfl (uniqueDiffOn_Icc hab).uniqueMDiffOn
    have h2 : Continuous fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (f := fun t : ℝ ↦ ((t, 1) : ModelProd ℝ ℝ)) (continuous_id.prodMk continuous_const)
    exact τ.continuous_val_field.comp_continuousOn (h1.comp h2.continuousOn fun t ht ↦ ht)
  have hl : ∀ r ∈ Ioc a b, (I ∩ Iio r).Nonempty := fun r hr ↦ ⟨a, hI (left_mem_Icc.2 hab.le), hr.1⟩
  have hr : ∀ r ∈ Ico a b, (I ∩ Ioi r).Nonempty := fun r hr ↦ ⟨b, hI (right_mem_Icc.2 hab.le), hr.2⟩
  -- the direction at one time, read on the piece
  have key : ∀ r ∈ Icc a b, f r ≠ 0 ∧ (FutAt τ I c r ↔ f r < 0) := by
    intro r hrI
    obtain ⟨h1, h2, h3⟩ := h.oneSided τ hn (hI hrI)
    rcases hrI.1.eq_or_lt with h4 | h4
    · have h5 : r ∈ Ico a b := ⟨hrI.1, h4 ▸ hab⟩
      have h6 := h2 (hr r h5)
      have h7 : g.val (c r) (τ.field (c r)) (rightVelocity (E := E) c I r) = f r :=
        congrArg (fun q : E ↦ g.val (c r) (τ.field (c r)) q) (rightVelocity_eq hn hI hc h5).2
      refine ⟨h7 ▸ τ.val_field_ne_zero h6.isCausalVector, fun h8 ↦ h7 ▸ (h8.2 (hr r h5)).2, fun h8 ↦ ?_⟩
      have h9 : τ.IsFutureTimelike (rightVelocity (E := E) c I r) := ⟨h6, h7.symm ▸ h8⟩
      exact ⟨fun h10 ↦ (h3 h10 (hr r h5)).2 h9, fun _ ↦ h9⟩
    · have h5 : r ∈ Ioc a b := ⟨h4, hrI.2⟩
      have h6 := h1 (hl r h5)
      have h7 : g.val (c r) (τ.field (c r)) (leftVelocity (E := E) c I r) = f r :=
        congrArg (fun q : E ↦ g.val (c r) (τ.field (c r)) q) (leftVelocity_eq hn hI hc h5).2
      refine ⟨h7 ▸ τ.val_field_ne_zero h6.isCausalVector, fun h8 ↦ h7 ▸ (h8.1 (hl r h5)).2, fun h8 ↦ ?_⟩
      have h9 : τ.IsFutureTimelike (leftVelocity (E := E) c I r) := ⟨h6, h7.symm ▸ h8⟩
      exact ⟨fun _ ↦ h9, fun h10 ↦ (h3 (hl r h5) h10).1 h9⟩
  intro h1
  rw [(key y hy).2]
  rw [(key x hx).2] at h1
  by_contra h2
  obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value hx hy hfc ⟨h1.le, not_lt.1 h2⟩
  exact (key z hz).1 hz0

/-- Along a timelike curve the direction is constant. -/
private theorem futAt_of_futAt (hn : n ≠ 0) (h : g.IsPiecewiseTimelikeCurve n I c) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (hxF : FutAt τ I c x) : FutAt τ I c y := by
  refine h.ordConnected.isPreconnected.induction₂' (fun x y ↦ FutAt τ I c x → FutAt τ I c y) (fun t ht ↦ ?_)
    (fun _ _ _ _ _ _ h1 h2 h3 ↦ h2 (h1 h3)) hx hy hxF
  have hl : ∀ᶠ y in 𝓝[I] t, y ≤ t → (FutAt τ I c t → FutAt τ I c y) ∧ (FutAt τ I c y → FutAt τ I c t) := by
    by_cases h1 : (I ∩ Iio t).Nonempty
    · obtain ⟨r, hr, hrt⟩ := h1
      obtain ⟨a, ha, hc⟩ := h.piecewise.left t ht r hr hrt
      have hI : Icc a t ⊆ I := fun x hx ↦ h.ordConnected.out hr ht ⟨ha.1.trans hx.1, hx.2⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha.2)] with y hy hyt
      have h2 : y ∈ Icc a t := ⟨le_of_lt hy, hyt⟩
      exact ⟨futAt_iff_of_piece hn h ha.2 hI hc (right_mem_Icc.2 ha.2.le) h2,
        futAt_iff_of_piece hn h ha.2 hI hc h2 (right_mem_Icc.2 ha.2.le)⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy hyt
      obtain rfl : y = t := le_antisymm hyt (not_lt.1 fun h ↦ h1 ⟨y, hy, h⟩)
      exact ⟨id, id⟩
  have hr : ∀ᶠ y in 𝓝[I] t, t ≤ y → (FutAt τ I c t → FutAt τ I c y) ∧ (FutAt τ I c y → FutAt τ I c t) := by
    by_cases h1 : (I ∩ Ioi t).Nonempty
    · obtain ⟨r, hr, hrt⟩ := h1
      obtain ⟨a, ha, hc⟩ := h.piecewise.right t ht r hr hrt
      have hI : Icc t a ⊆ I := fun x hx ↦ h.ordConnected.out ht hr ⟨hx.1, hx.2.trans ha.2⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.1)] with y hy hyt
      have h2 : y ∈ Icc t a := ⟨hyt, le_of_lt hy⟩
      exact ⟨futAt_iff_of_piece hn h ha.1 hI hc (left_mem_Icc.2 ha.1.le) h2,
        futAt_iff_of_piece hn h ha.1 hI hc h2 (left_mem_Icc.2 ha.1.le)⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy hyt
      obtain rfl : y = t := le_antisymm (not_lt.1 fun h ↦ h1 ⟨y, hy, h⟩) hyt
      exact ⟨id, id⟩
  filter_upwards [hl, hr] with y h1 h2
  exact (le_total y t).elim h1 h2

/-- **« And hence at all points of `I` »** (Definition 2.2 (1)): a timelike curve is future-directed if and only if
all its one-sided tangent vectors are. -/
theorem isFutureDirectedCurve_iff_forall (hn : n ≠ 0) : τ.IsFutureDirectedCurve n I c ↔
    g.IsPiecewiseTimelikeCurve n I c ∧ ∀ s ∈ I,
      ((I ∩ Iio s).Nonempty → τ.IsFutureTimelike (leftVelocity (E := E) c I s)) ∧
        ((I ∩ Ioi s).Nonempty → τ.IsFutureTimelike (rightVelocity (E := E) c I s)) := by
  constructor
  · rintro ⟨h, s, hs, h1⟩
    have h2 := (h.oneSided τ hn hs).2.2
    have h3 : FutAt τ I c s := by
      rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩
      exacts [⟨fun _ ↦ h3, fun h4 ↦ (h2 h1 h4).1 h3⟩, ⟨fun h4 ↦ (h2 h4 h1).2 h3, fun _ ↦ h3⟩]
    exact ⟨h, fun t ht ↦ futAt_of_futAt hn h hs ht h3⟩
  · rintro ⟨h, h1⟩
    obtain ⟨s, hs⟩ := h.nontrivial.nonempty
    exact ⟨h, s, hs, (exists_side h.nontrivial s).imp (fun h2 ↦ ⟨h2, (h1 s hs).1 h2⟩)
      fun h2 ↦ ⟨h2, (h1 s hs).2 h2⟩⟩

theorem isPastDirectedCurve_iff_forall (hn : n ≠ 0) : τ.IsPastDirectedCurve n I c ↔
    g.IsPiecewiseTimelikeCurve n I c ∧ ∀ s ∈ I,
      ((I ∩ Iio s).Nonempty → τ.IsPastTimelike (leftVelocity (E := E) c I s)) ∧
        ((I ∩ Ioi s).Nonempty → τ.IsPastTimelike (rightVelocity (E := E) c I s)) := by
  rw [isPastDirectedCurve_iff_reverse, isFutureDirectedCurve_iff_forall hn]
  simp only [reverse_isFutureTimelike_iff_isPastTimelike]

/-- **A timelike curve is future-directed or past-directed**, for every time orientation. -/
theorem isFutureDirectedCurve_or_isPastDirectedCurve (τ : TimeOrientation g) (hn : n ≠ 0)
    (h : g.IsPiecewiseTimelikeCurve n I c) : τ.IsFutureDirectedCurve n I c ∨ τ.IsPastDirectedCurve n I c := by
  obtain ⟨s, hs⟩ := h.nontrivial.nonempty
  obtain ⟨h1, h2, -⟩ := h.oneSided τ hn hs
  rcases exists_side h.nontrivial s with h3 | h3
  · exact (h1 h3).future_or_past.imp (fun h4 ↦ ⟨h, s, hs, .inl ⟨h3, h4⟩⟩) fun h4 ↦ ⟨h, s, hs, .inl ⟨h3, h4⟩⟩
  · exact (h2 h3).future_or_past.imp (fun h4 ↦ ⟨h, s, hs, .inr ⟨h3, h4⟩⟩) fun h4 ↦ ⟨h, s, hs, .inr ⟨h3, h4⟩⟩

/-- No timelike curve is both. -/
theorem IsFutureDirectedCurve.not_isPastDirectedCurve (hn : n ≠ 0) (h : τ.IsFutureDirectedCurve n I c) :
    ¬ τ.IsPastDirectedCurve n I c := by
  rintro ⟨-, s, hs, h1⟩
  have h2 := ((isFutureDirectedCurve_iff_forall hn).1 h).2 s hs
  rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  exacts [lt_asymm (h2.1 h3).2 h4.2, lt_asymm (h2.2 h3).2 h4.2]

/-! ## 4. The timelike curves of the package -/

/-- **The future-directed timelike curves of Definitions 2.1 and 2.2 are those of the package**
(`IsPiecewiseTimelike`), over an interval with more than one point. -/
theorem isFutureDirectedCurve_iff (hn : n ≠ 0) :
    τ.IsFutureDirectedCurve n I c ↔ I.Nontrivial ∧ τ.IsPiecewiseTimelike n I c := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (isFutureDirectedCurve_iff_forall hn).1 h
    -- a piece has future-directed velocities
    have key : ∀ {a b : ℝ}, a < b → Icc a b ⊆ I → ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b) →
        τ.IsTimelikeSegment n c a b := by
      refine fun {a b} hab hI hc ↦ ⟨hc, fun t ht ↦ ?_⟩
      rcases ht.1.eq_or_lt with h3 | h3
      · have h4 : t ∈ Ico a b := ⟨ht.1, h3 ▸ hab⟩
        exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c t) q)
          (rightVelocity_eq hn hI hc h4).2)).1 ((h2 t (hI ht)).2 ⟨b, hI (right_mem_Icc.2 hab.le), h4.2⟩)
      · exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c t) q)
          (leftVelocity_eq hn hI hc ⟨h3, ht.2⟩).2)).1 ((h2 t (hI ht)).1 ⟨a, hI (left_mem_Icc.2 hab.le), h3⟩)
    refine ⟨h1.nontrivial, h1.ordConnected, fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
    · obtain ⟨a, ha, hc⟩ := h1.piecewise.left t ht r hr hrt
      exact ⟨a, ha, key ha.2 (fun x hx ↦ h1.ordConnected.out hr ht ⟨ha.1.trans hx.1, hx.2⟩) hc⟩
    · obtain ⟨a, ha, hc⟩ := h1.piecewise.right t ht r hr hrt
      exact ⟨a, ha, key ha.1 (fun x hx ↦ h1.ordConnected.out ht hr ⟨hx.1, hx.2.trans ha.2⟩) hc⟩
  · rintro ⟨hI, h⟩
    -- the one-sided derivatives are future-directed
    have hL : ∀ s ∈ I, (I ∩ Iio s).Nonempty → τ.IsFutureTimelike (leftVelocity (E := E) c I s) ∧
        UniqueDiffWithinAt ℝ (I ∩ Iic s) s := by
      rintro s hs ⟨r, hr, hrs⟩
      obtain ⟨a, ha, hc⟩ := h.left s hs r hr hrs
      have h1 : Icc a s ⊆ I := fun x hx ↦ h.ordConnected.out hr hs ⟨ha.1.trans hx.1, hx.2⟩
      have h2 : s ∈ Icc a s := right_mem_Icc.2 ha.2.le
      exact ⟨(iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c s) q)
        (leftVelocity_eq hn h1 hc.1 (right_mem_Ioc.2 ha.2)).2)).2 (hc.2 s h2),
        (uniqueDiffOn_Icc ha.2 s h2).mono fun x hx ↦ ⟨h1 hx, hx.2⟩⟩
    have hR : ∀ s ∈ I, (I ∩ Ioi s).Nonempty → τ.IsFutureTimelike (rightVelocity (E := E) c I s) ∧
        UniqueDiffWithinAt ℝ (I ∩ Ici s) s := by
      rintro s hs ⟨r, hr, hrs⟩
      obtain ⟨a, ha, hc⟩ := h.right s hs r hr hrs
      have h1 : Icc s a ⊆ I := fun x hx ↦ h.ordConnected.out hs hr ⟨hx.1, hx.2.trans ha.2⟩
      have h2 : s ∈ Icc s a := left_mem_Icc.2 ha.1.le
      exact ⟨(iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c s) q)
        (rightVelocity_eq hn h1 hc.1 (left_mem_Ico.2 ha.1)).2)).2 (hc.2 s h2),
        (uniqueDiffOn_Icc ha.1 s h2).mono fun x hx ↦ ⟨h1 hx, hx.1⟩⟩
    have hcurve : g.IsPiecewiseTimelikeCurve n I c :=
      { ordConnected := h.ordConnected
        nontrivial := hI
        piecewise := ⟨fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ h ↦ ⟨h.1, h.2.1⟩,
          fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩
        timelike := fun s hs hd ↦ by
          rcases exists_side hI s with h1 | h1
          · obtain ⟨h2, h3⟩ := hL s hs h1
            exact (iff_of_eq (congrArg (fun q : E ↦ g.IsTimelike (x := c s) q)
              (Metric.velocityOn_subset (E := E) inter_subset_left hd h3))).1 h2.1
          · obtain ⟨h2, h3⟩ := hR s hs h1
            exact (iff_of_eq (congrArg (fun q : E ↦ g.IsTimelike (x := c s) q)
              (Metric.velocityOn_subset (E := E) inter_subset_left hd h3))).1 h2.1
        corner := fun s hs h1 h2 _ ↦ by
          have h3 := (hL s hs h1).1
          have h4 := (hR s hs h2).1
          exact ⟨h3.1, h4.1, (mem_connectedComponentIn_isTimelike_iff τ h3.1).2
            ⟨h4.1, iff_of_true h3.2 h4.2⟩⟩ }
    exact (isFutureDirectedCurve_iff_forall hn).2
      ⟨hcurve, fun s hs ↦ ⟨fun h1 ↦ (hL s hs h1).1, fun h1 ↦ (hR s hs h1).1⟩⟩

theorem isPastDirectedCurve_iff (hn : n ≠ 0) :
    τ.IsPastDirectedCurve n I c ↔ I.Nontrivial ∧ τ.reverse.IsPiecewiseTimelike n I c := by
  rw [isPastDirectedCurve_iff_reverse, isFutureDirectedCurve_iff hn]

/-- **The timelike curves of Definition 2.1 are those of the package**, for either direction of time. -/
theorem _root_.Lorentz.Metric.isPiecewiseTimelikeCurve_iff (τ : TimeOrientation g) (hn : n ≠ 0) :
    g.IsPiecewiseTimelikeCurve n I c ↔
      I.Nontrivial ∧ (τ.IsPiecewiseTimelike n I c ∨ τ.reverse.IsPiecewiseTimelike n I c) := by
  rw [and_or_left, ← isFutureDirectedCurve_iff hn, ← isPastDirectedCurve_iff hn]
  exact ⟨isFutureDirectedCurve_or_isPastDirectedCurve τ hn, fun h ↦ h.elim (·.1) (·.1)⟩

/-- A past-directed curve is a future-directed one run backwards. -/
theorem isPastDirectedCurve_neg_iff (hn : n ≠ 0) :
    τ.IsPastDirectedCurve n (-I) (fun t ↦ c (-t)) ↔ τ.IsFutureDirectedCurve n I c := by
  have h0 : (-I).Nontrivial ↔ I.Nontrivial := by
    have h1 : ∀ J : Set ℝ, J.Nontrivial → (-J).Nontrivial := by
      rintro J ⟨x, hx, y, hy, hxy⟩
      exact ⟨-x, by simpa using hx, -y, by simpa using hy, fun h ↦ hxy (neg_injective h)⟩
    exact ⟨fun h ↦ by simpa using h1 _ h, h1 I⟩
  rw [isPastDirectedCurve_iff hn, isFutureDirectedCurve_iff hn, h0]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.reverse hn⟩
  have h1 := h.reverse hn
  rw [reverse_reverse] at h1
  simpa using h1

/-! ## 5. Definition 2.2 (2), (3) -/

variable (τ n) in
/-- **Definition 2.2 (2)**: `p ≪ q`, a future-directed timelike curve goes from `p` to `q`. -/
def CurveLt (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → M), a < b ∧ τ.IsFutureDirectedCurve n (Icc a b) c ∧ c a = p ∧ c b = q

variable (τ n) in
/-- **Definition 2.2 (2)**: `p ≫ q`, a past-directed timelike curve goes from `p` to `q`. -/
def CurveGt (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → M), a < b ∧ τ.IsPastDirectedCurve n (Icc a b) c ∧ c a = p ∧ c b = q

variable (τ n) in
/-- **Definition 2.2 (3)**: the timelike future `I⁺(p, M)`. -/
def timelikeFuture (p : M) : Set M := {q | τ.CurveLt n p q}

variable (τ n) in
/-- **Definition 2.2 (3)**: the timelike past `I⁻(p, M)`. -/
def timelikePast (p : M) : Set M := {q | τ.CurveGt n p q}

/-- `p ≫ q` if and only if `q ≪ p`. -/
theorem curveGt_iff_curveLt (hn : n ≠ 0) {p q : M} : τ.CurveGt n p q ↔ τ.CurveLt n q p := by
  constructor
  · rintro ⟨a, b, c, hab, hc, rfl, rfl⟩
    refine ⟨-b, -a, fun t ↦ c (-t), by linarith, ?_, by simp, by simp⟩
    have h := (isPastDirectedCurve_neg_iff (I := Icc (-b) (-a)) (c := fun t ↦ c (-t)) (τ := τ) hn).1
    simp only [neg_Icc, neg_neg] at h
    exact h hc
  · rintro ⟨a, b, c, hab, hc, rfl, rfl⟩
    refine ⟨-b, -a, fun t ↦ c (-t), by linarith, ?_, by simp, by simp⟩
    have h := (isPastDirectedCurve_neg_iff (τ := τ) hn).2 hc
    rwa [neg_Icc] at h

/-- **`≪_W` of the package is given by Sbierski's curves in `W`**, for a continuous metric, on every open `W`. -/
theorem causality_lt_iff_exists_isFutureDirectedCurve (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {W : Opens M}
    {p q : M} (hab : a < b) : τ.causality.lt W p q ↔
      ∃ c : ℝ → M, τ.IsFutureDirectedCurve n (Icc a b) c ∧ MapsTo c (Icc a b) W ∧ c a = p ∧ c b = q := by
  rw [causality_lt_iff_exists_curveOn_Icc hn hab]
  exact exists_congr fun c ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ (isFutureDirectedCurve_iff hn).2 ⟨⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩, h⟩,
      fun h ↦ ((isFutureDirectedCurve_iff hn).1 h).2⟩

/-- **Sbierski's `p ≪ q` is the package's**, for a continuous metric. -/
theorem curveLt_iff (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {p q : M} :
    τ.CurveLt n p q ↔ τ.causality.lt ⊤ p q := by
  constructor
  · rintro ⟨a, b, c, hab, hc, h⟩
    exact (causality_lt_iff_exists_isFutureDirectedCurve hn hab).2 ⟨c, hc, fun _ _ ↦ trivial, h⟩
  · intro h
    obtain ⟨c, hc, -, h1⟩ := (causality_lt_iff_exists_isFutureDirectedCurve hn zero_lt_one).1 h
    exact ⟨0, 1, c, zero_lt_one, hc, h1⟩

/-- **Sbierski's `p ≫ q` is the package's `q ≪ p`**, for a continuous metric. -/
theorem curveGt_iff (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {p q : M} :
    τ.CurveGt n p q ↔ τ.causality.lt ⊤ q p := by
  rw [curveGt_iff_curveLt hn, curveLt_iff hn]

theorem timelikeFuture_eq (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (p : M) :
    τ.timelikeFuture n p = τ.causality.Iplus ⊤ {p} := by
  ext q
  rw [Causal.Precausality.mem_Iplus_singleton]
  exact curveLt_iff hn

theorem timelikePast_eq (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (p : M) :
    τ.timelikePast n p = τ.causality.Iminus ⊤ {p} := by
  ext q
  rw [Causal.Precausality.mem_Iminus_singleton]
  exact curveGt_iff hn

/-- **`≪` on every open set**: for the metric `g|_U` on the manifold `U`, Sbierski's `x ≪ y` is the package's
`x ≪_U y`. -/
theorem restrict_curveLt_iff (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {U : Opens M} {x y : U} :
    (τ.restrict U).CurveLt n x y ↔ τ.causality.lt U x.1 y.1 := by
  rw [curveLt_iff hn]
  refine (τ.restrict_precausality_lt_iff ⊤ x y).trans ?_
  have h : Causal.imageOpens (⊤ : Opens U) = U := by ext z; simp [Causal.imageOpens]
  rw [h]
  rfl

theorem restrict_curveGt_iff (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {U : Opens M} {x y : U} :
    (τ.restrict U).CurveGt n x y ↔ τ.causality.lt U y.1 x.1 := by
  rw [curveGt_iff_curveLt hn, restrict_curveLt_iff hn]

end TimeOrientation

end Lorentz
