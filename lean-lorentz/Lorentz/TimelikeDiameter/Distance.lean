import Lorentz.TimelikeDiameter.Length

/-!
# The Lorentzian distance and the timelike diameter, for a continuous metric (Sbierski 1507.00601, Definition 2.9)

Target T-loc-minkowski-timelike-diameter (`programme/roadmap.toml`; layer 3). Certified:

* **`schwdef:lorentzian_distance_function`** — Sbierski, arXiv 1507.00601, Definition 2.9,
  `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:349–359`: `Lorentz.TimeOrientation.lorentzDist` and
  `Lorentz.TimeOrientation.timelikeDiam`, at `n = ∞`, with `Lorentz.Metric.lorentzLength` for `L`.

The definition:

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a continuous metric $g$. (1) We define the \emph{Lorentzian
> distance function} $d(\cdot, \cdot) : M \times M \to [0,\infty]$ by $d(p,q) = 0$ if $q \notin I^+(p,M)$, and
> $$d(p,q) = \sup_{\sigma : [0,1] \to M \textnormal{ future directed with } \sigma(0) = p \textnormal{ and } \sigma(1) = q}
> \Big\{ \int_0^1 \sqrt{-g\big(\dot{\sigma}(s), \dot{\sigma}(s)\big)} \, ds \Big\}$$ if $q \in I^+(p,M)$. Here,
> $L(\sigma) := \int_0^1 \sqrt{-g\big(\dot{\sigma}(s), \dot{\sigma}(s)\big)} \, ds$ is also called the \emph{Lorentzian
> length of the timelike curve $\sigma$}. (2) We define the \emph{timelike diameter of $M$} by $\mathrm{diam}_t(M) :=
> \sup\{d(p,q)\;|\; p,q \in M\}$.

(The two cases of the display are written on two lines.)

* `TimeOrientation.lorentzDist τ n p q`, `TimeOrientation.timelikeDiam τ n`, with values in `[0, ∞]`; the paper's are `n = ∞`.
  `L` is `Metric.lorentzLength` over `[0, 1]`.
* `lorentzDist_eq_iSup`: the first case is the supremum over no curve. `lorentzDist_pos_iff`: `d(p, q) > 0` exactly for `p ≪ q`.
* `ofReal_lorentzLength_le`: curves over any `[a, b]` count.
* `lorentzDist_add_le`: `d(p, q) + d(q, r) ≤ d(p, r)` for `p ≪ q ≪ r`. `lorentzDist_mono_right`, `lorentzDist_mono_left`: `d` does not decrease when `r` goes to the future or `p` to the past.
* `restrict_lorentzDist_eq`: the distance of `(U, g|_U)`, `U` open, is the supremum over the curves of `M` that stay in `U`; it is at
  most that of `M` (`restrict_lorentzDist_le`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| a time-oriented Lorentzian manifold with a continuous metric | ✓ carried |
| piecewise smooth curves | ⚠ weakened: piecewise of class C^n, `n ≠ 0` in the theorems; the paper's is `n = ∞` |
| Hausdorff, second countable, dimension `d + 1 ≥ 2` | ⚠ weakened: not used |

## SCOPE (disclosed)

* « Future directed » is Definition 2.2 (`TimeOrientation.IsFutureDirectedCurve`): `σ` is a future-directed timelike curve.
* That `d` is the same number for every class `n` is not proved for a general metric, only that it does not increase with `n`
  (`lorentzDist_anti`). In Minkowski space it is the same number (`Lorentz.minkowski_lorentzDist_eq`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g) (n : ℕ∞ω)

open Classical in
/-- **Sbierski 1507.00601, Definition 2.9 (1)**: the **Lorentzian distance** `d(p, q) ∈ [0, ∞]`: `0` if `q ∉ I⁺(p, M)`, and
otherwise the supremum of the lengths of the future-directed timelike curves `σ : [0, 1] → M` from `p` to `q`. -/
def lorentzDist (p q : M) : ℝ≥0∞ :=
  if q ∈ τ.timelikeFuture n p then
    ⨆ (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = p ∧ σ 1 = q), ENNReal.ofReal (g.lorentzLength σ 0 1)
  else 0

/-- **Definition 2.9 (2)**: the **timelike diameter** `diam_t(M) = sup {d(p, q) | p, q ∈ M}`. -/
def timelikeDiam : ℝ≥0∞ := ⨆ (p : M) (q : M), τ.lorentzDist n p q

variable {τ n} {p q r : M} {a b : ℝ}

theorem lorentzDist_of_not_mem (h : q ∉ τ.timelikeFuture n p) : τ.lorentzDist n p q = 0 := if_neg h

theorem curveLt_of_isFutureDirectedCurve {σ : ℝ → M} (hab : a < b) (h : τ.IsFutureDirectedCurve n (Icc a b) σ) :
    τ.CurveLt n (σ a) (σ b) := ⟨a, b, σ, hab, h, rfl, rfl⟩

/-- The value `0` for `q ∉ I⁺(p, M)` is the supremum over no curve. -/
theorem lorentzDist_eq_iSup (p q : M) : τ.lorentzDist n p q =
    ⨆ (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = p ∧ σ 1 = q),
      ENNReal.ofReal (g.lorentzLength σ 0 1) := by
  by_cases h : q ∈ τ.timelikeFuture n p
  · exact if_pos h
  · rw [lorentzDist_of_not_mem h]
    refine (le_antisymm (iSup₂_le ?_) zero_le).symm
    rintro σ ⟨hσ, rfl, rfl⟩
    exact absurd (curveLt_of_isFutureDirectedCurve zero_lt_one hσ) h

theorem lorentzDist_le {C : ℝ≥0∞} (h : ∀ σ : ℝ → M, τ.IsFutureDirectedCurve n (Icc 0 1) σ → σ 0 = p → σ 1 = q →
    ENNReal.ofReal (g.lorentzLength σ 0 1) ≤ C) : τ.lorentzDist n p q ≤ C := by
  rw [lorentzDist_eq_iSup]
  exact iSup₂_le fun σ hσ ↦ h σ hσ.1 hσ.2.1 hσ.2.2

/-- A curve over `[a, b]`, reparametrised over `[0, 1]`, with the same length. -/
theorem exists_unit_curve (hn : n ≠ 0) (hab : a < b) {σ : ℝ → M} (h : τ.IsFutureDirectedCurve n (Icc a b) σ) :
    ∃ σ' : ℝ → M, τ.IsFutureDirectedCurve n (Icc 0 1) σ' ∧ σ' 0 = σ a ∧ σ' 1 = σ b ∧
      g.lorentzLength σ' 0 1 = g.lorentzLength σ a b := by
  have hk : 0 < b - a := sub_pos.2 hab
  have h1 := ((isFutureDirectedCurve_iff hn).1 h).2
  have h2 := h1.comp_affine hn hk a
  have h3 : (fun s ↦ (b - a) * s + a) ⁻¹' Icc a b = Icc 0 1 := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> nlinarith
  rw [h3] at h2
  have e0 : (b - a) * 0 + a = a := by ring
  have e1 : (b - a) * 1 + a = b := by ring
  refine ⟨_, (isFutureDirectedCurve_iff hn).2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, h2⟩, by simp only [e0],
    by simp only [e1], ?_⟩
  rw [Metric.lorentzLength_comp_affine hn zero_lt_one hk a (by rw [e0, e1]; exact h1.isPiecewiseContMDiff), e0, e1]

/-- **Every future-directed timelike curve from `p` to `q`, over any `[a, b]`, has length at most `d(p, q)`.** -/
theorem ofReal_lorentzLength_le (hn : n ≠ 0) (hab : a < b) {σ : ℝ → M} (h : τ.IsFutureDirectedCurve n (Icc a b) σ) :
    ENNReal.ofReal (g.lorentzLength σ a b) ≤ τ.lorentzDist n (σ a) (σ b) := by
  obtain ⟨σ', h1, h2, h3, h4⟩ := exists_unit_curve hn hab h
  rw [lorentzDist_eq_iSup, ← h4]
  exact le_iSup₂_of_le (f := fun (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = _ ∧ σ 1 = _) ↦
    ENNReal.ofReal (g.lorentzLength σ 0 1)) σ' ⟨h1, h2, h3⟩ le_rfl

/-- `d` for the class C^n is at most `d` for the class C^m, `0 ≠ m ≤ n`: every curve of class C^n is one of class C^m. -/
theorem lorentzDist_anti {m : ℕ∞ω} (hm : m ≠ 0) (hmn : m ≤ n) (p q : M) : τ.lorentzDist n p q ≤ τ.lorentzDist m p q := by
  have hn : n ≠ 0 := fun h ↦ hm (le_zero_iff.1 (h ▸ hmn))
  refine lorentzDist_le fun σ hσ h0 h1 ↦ ?_
  have h2 := (isFutureDirectedCurve_iff hn).1 hσ
  have h3 := ofReal_lorentzLength_le hm zero_lt_one ((isFutureDirectedCurve_iff hm).2 ⟨h2.1, h2.2.of_le hmn⟩)
  rwa [h0, h1] at h3

/-- For every `C < d(p, q)` there is a curve longer than `C`. -/
theorem exists_lt_lorentzLength {C : ℝ≥0∞} (h : C < τ.lorentzDist n p q) : ∃ σ : ℝ → M,
    τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = p ∧ σ 1 = q ∧ C < ENNReal.ofReal (g.lorentzLength σ 0 1) := by
  rw [lorentzDist_eq_iSup] at h
  simp only [lt_iSup_iff] at h
  obtain ⟨σ, hσ, h1⟩ := h
  exact ⟨σ, hσ.1, hσ.2.1, hσ.2.2, h1⟩

/-- **`d(p, q) > 0` if and only if `p ≪ q`.** -/
theorem lorentzDist_pos_iff (hn : n ≠ 0) : 0 < τ.lorentzDist n p q ↔ τ.CurveLt n p q := by
  constructor
  · intro h
    by_contra h1
    exact h.ne' (lorentzDist_of_not_mem h1)
  · rintro ⟨a, b, σ, hab, hσ, rfl, rfl⟩
    exact (ENNReal.ofReal_pos.2 (Metric.lorentzLength_pos hn hab ((isFutureDirectedCurve_iff hn).1 hσ).2)).trans_le
      (ofReal_lorentzLength_le hn hab hσ)

/-- **The reverse triangle inequality**, `p ≪ q ≪ r`. -/
theorem lorentzDist_add_le (hn : n ≠ 0) (hpq : τ.CurveLt n p q) (hqr : τ.CurveLt n q r) :
    τ.lorentzDist n p q + τ.lorentzDist n q r ≤ τ.lorentzDist n p r := by
  have hne : ∀ {x y : M}, τ.CurveLt n x y → ∃ σ : ℝ → M, τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = x ∧ σ 1 = y := by
    rintro x y ⟨a, b, σ, hab, hσ, rfl, rfl⟩
    obtain ⟨σ', h1, h2, h3, -⟩ := exists_unit_curve hn hab hσ
    exact ⟨σ', h1, h2, h3⟩
  rw [lorentzDist_eq_iSup p q, lorentzDist_eq_iSup q r]
  refine ENNReal.biSup_add_biSup_le' (hne hpq) (hne hqr) ?_
  rintro σ ⟨hσ, rfl, rfl⟩ σ' ⟨hσ', h0, rfl⟩
  have h1 := ((isFutureDirectedCurve_iff hn).1 hσ).2
  have h2 := ((isFutureDirectedCurve_iff hn).1 hσ').2
  obtain ⟨d, hd, hd1, hd2, -⟩ := h1.exists_glue hn h2 (isGreatest_Icc zero_le_one) (isLeast_Icc zero_le_one) h0.symm
  have e : (fun s : ℝ ↦ s + (0 - 1)) ⁻¹' Icc 0 1 = Icc 1 2 := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
  rw [e] at hd hd2
  rw [Icc_union_Icc_eq_Icc zero_le_one one_le_two] at hd
  have h3 := Metric.lorentzLength_add (g := g) hn hd.isPiecewiseContMDiff (m := 1) ⟨zero_le_one, one_le_two⟩
  have h4 : g.lorentzLength d 0 1 = g.lorentzLength σ 0 1 := Metric.lorentzLength_congr zero_le_one hd1
  have h5 : g.lorentzLength d 1 2 = g.lorentzLength σ' 0 1 := by
    rw [Metric.lorentzLength_congr one_le_two hd2, Metric.lorentzLength_comp (φ := fun s : ℝ ↦ s + (0 - 1)) hn one_lt_two
      (by fun_prop) (fun x _ y _ hxy ↦ by simpa using hxy) countable_empty (fun s _ _ ↦ by fun_prop)
      (by norm_num; exact h2.isPiecewiseContMDiff)]
    norm_num
  have h6 : d 0 = σ 0 := hd1 (by simp)
  have h7 : d 2 = σ' 1 := by
    rw [hd2 (by simp : (2 : ℝ) ∈ Icc (1 : ℝ) 2)]
    norm_num
  have h8 := ofReal_lorentzLength_le (τ := τ) hn two_pos
    ((isFutureDirectedCurve_iff hn).2 ⟨⟨0, by simp, 2, by simp, two_ne_zero.symm⟩, hd⟩)
  rwa [← h3, h4, h5, ENNReal.ofReal_add (Metric.lorentzLength_nonneg zero_le_one)
    (Metric.lorentzLength_nonneg zero_le_one), h6, h7] at h8

/-- `d(p, q) ≤ d(p, r)` for `q ≪ r`. -/
theorem lorentzDist_mono_right (hn : n ≠ 0) (h : τ.CurveLt n q r) : τ.lorentzDist n p q ≤ τ.lorentzDist n p r := by
  by_cases h1 : τ.CurveLt n p q
  · exact le_self_add.trans (lorentzDist_add_le hn h1 h)
  · rw [lorentzDist_of_not_mem h1]; exact zero_le

/-- `d(q, r) ≤ d(p, r)` for `p ≪ q`. -/
theorem lorentzDist_mono_left (hn : n ≠ 0) (h : τ.CurveLt n p q) : τ.lorentzDist n q r ≤ τ.lorentzDist n p r := by
  by_cases h1 : τ.CurveLt n q r
  · exact le_add_self.trans (lorentzDist_add_le hn h h1)
  · rw [lorentzDist_of_not_mem h1]; exact zero_le

theorem lorentzDist_le_timelikeDiam (p q : M) : τ.lorentzDist n p q ≤ τ.timelikeDiam n :=
  le_iSup₂ (f := fun p q ↦ τ.lorentzDist n p q) p q

theorem timelikeDiam_le_iff {C : ℝ≥0∞} : τ.timelikeDiam n ≤ C ↔ ∀ p q, τ.lorentzDist n p q ≤ C := iSup₂_le_iff

/-! ## Open subsets -/

/-- **The future-directed timelike curves of `(U, g|_U)` are those of `(M, g)` with values in `U`.** -/
theorem restrict_isFutureDirectedCurve_iff (hn : n ≠ 0) {U : Opens M} {I : Set ℝ} {c : ℝ → U} :
    (τ.restrict U).IsFutureDirectedCurve n I c ↔ τ.IsFutureDirectedCurve n I fun t ↦ (c t).1 := by
  have key : ∀ x y, (τ.restrict U).IsTimelikeSegment n c x y ↔ τ.IsTimelikeSegment n (fun t ↦ (c t).1) x y := by
    refine fun x y ↦ and_congr contMDiffOn_curve_opens_iff.symm (forall₂_congr fun t _ ↦ ?_)
    exact iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := (c t).1) q)
      (Metric.velocityOn_opens (c := c) (J := Icc x y) (t := t)).symm)
  rw [isFutureDirectedCurve_iff hn, isFutureDirectedCurve_iff hn]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h.1, ?_, ?_⟩, fun h ↦ ⟨h.1, ?_, ?_⟩⟩
  · exact fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, (key _ _).1 ha.2⟩
  · exact fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, (key _ _).1 ha.2⟩
  · exact fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, (key _ _).2 ha.2⟩
  · exact fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, (key _ _).2 ha.2⟩

/-- A future-directed timelike curve of `M` over `[a, b]` with values in `U`: its length is at most the distance of
`(U, g|_U)`. -/
theorem ofReal_lorentzLength_le_restrict (hn : n ≠ 0) {U : Opens M} (hab : a < b) {σ : ℝ → M}
    (h : τ.IsFutureDirectedCurve n (Icc a b) σ) (hU : MapsTo σ (Icc a b) U) :
    ENNReal.ofReal (g.lorentzLength σ a b) ≤ (τ.restrict U).lorentzDist n
      ⟨σ a, hU (left_mem_Icc.2 hab.le)⟩ ⟨σ b, hU (right_mem_Icc.2 hab.le)⟩ := by
  classical
  let c : ℝ → U := fun t ↦ if h : σ t ∈ U then ⟨σ t, h⟩ else ⟨σ a, hU (left_mem_Icc.2 hab.le)⟩
  have hc : ∀ t (ht : t ∈ Icc a b), c t = ⟨σ t, hU ht⟩ := fun t ht ↦ dif_pos (hU ht)
  have hc' : EqOn (fun t ↦ (c t).1) σ (Icc a b) := fun t ht ↦ by simp only [hc t ht]
  have h1 : (τ.restrict U).IsFutureDirectedCurve n (Icc a b) c :=
    (restrict_isFutureDirectedCurve_iff hn).2 ((isFutureDirectedCurve_iff hn).2
      ⟨((isFutureDirectedCurve_iff hn).1 h).1, ((isFutureDirectedCurve_iff hn).1 h).2.congr hc'⟩)
  have h2 := ofReal_lorentzLength_le hn hab h1
  rwa [Metric.restrict_lorentzLength, Metric.lorentzLength_congr hab.le hc', hc a (left_mem_Icc.2 hab.le),
    hc b (right_mem_Icc.2 hab.le)] at h2

/-- **The Lorentzian distance of the open subset `U`, with the metric `g|_U`**, is the supremum of the lengths of the
future-directed timelike curves of `M` that stay in `U`. -/
theorem restrict_lorentzDist_eq (hn : n ≠ 0) {U : Opens M} (x y : U) : (τ.restrict U).lorentzDist n x y =
    ⨆ (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ MapsTo σ (Icc 0 1) U ∧ σ 0 = x.1 ∧ σ 1 = y.1),
      ENNReal.ofReal (g.lorentzLength σ 0 1) := by
  refine le_antisymm (lorentzDist_le fun c hc h0 h1 ↦ ?_) (iSup₂_le ?_)
  · rw [Metric.restrict_lorentzLength]
    exact le_iSup₂_of_le (f := fun (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ MapsTo σ (Icc 0 1) U ∧
      σ 0 = x.1 ∧ σ 1 = y.1) ↦ ENNReal.ofReal (g.lorentzLength σ 0 1)) (fun t ↦ (c t).1)
      ⟨(restrict_isFutureDirectedCurve_iff hn).1 hc, fun t _ ↦ (c t).2, by simp only [h0], by simp only [h1]⟩ le_rfl
  · rintro σ ⟨h1, h2, h3, h4⟩
    obtain rfl : x = ⟨σ 0, h2 (by simp)⟩ := Subtype.ext h3.symm
    obtain rfl : y = ⟨σ 1, h2 (by simp)⟩ := Subtype.ext h4.symm
    exact ofReal_lorentzLength_le_restrict hn zero_lt_one h1 h2

/-- The distance of an open subset is at most that of `M`. -/
theorem restrict_lorentzDist_le (hn : n ≠ 0) {U : Opens M} (x y : U) :
    (τ.restrict U).lorentzDist n x y ≤ τ.lorentzDist n x.1 y.1 := by
  rw [restrict_lorentzDist_eq hn, lorentzDist_eq_iSup]
  refine iSup₂_le fun σ hσ ↦ ?_
  exact le_iSup₂_of_le (f := fun (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = x.1 ∧ σ 1 = y.1) ↦
    ENNReal.ofReal (g.lorentzLength σ 0 1)) σ ⟨hσ.1, hσ.2.2⟩ le_rfl

end TimeOrientation

end Lorentz
