import Lorentz.ChronalPolygons.Piece
import Lorentz.TimelikeDiameter

/-!
# Chronal curves are homotopic to chains of timelike geodesic arcs; the two notions of future one-connectedness

Programme target T-lor-chronal-polygons (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

* `TimeOrientation.IsGeodesicArc`, `IsGeodesicChain`: a timelike geodesic arc over `[a, b]`; a chain of them over a subdivision of `[0, 1]` with finitely many cut points.
* **`TimeOrientation.exists_isGeodesicChain`**: every chronal curve of an open set `W` (`Causal.Causality.ChronalCurveOn`) is chronally homotopic in `W`, with fixed ends, to a chain of timelike geodesic
  arcs with vertices on it, a piecewise C^m timelike curve.
* `TimeOrientation.futureOneConnectedOn_of_isPiecewiseTimelike`: so `FutureOneConnectedOn W` follows from the homotopies between piecewise C^m timelike curves.
* **`TimeOrientation.IsFutureOneConnected.futureOneConnected`**: Sbierski's future one-connectedness (1507.00601, Definition 2.13 (2), `InexSchwarzschild2.tex:384`) gives ETT's
  `Causal.Causality.FutureOneConnected`, the ladder's node `future_one_connected`. **`IsFutureOneConnected.futureOneConnectedOn`**: the same for an open set.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric | C^n with `m + 1 ≤ n`, `m ≥ 1` the class of the curves: C² for `m = 1` |
| the manifold | Hausdorff, of finite dimension, of class C^k, `n + 1 ≤ k`: C³ for `m = 1` |
| the curves of Sbierski's notion | piecewise C^m, the same `m`, homotopies included; the paper's is `m = ∞`, with `g` and `M` smooth |

## SCOPE (disclosed)

* The converse, ETT's notion gives Sbierski's, is not here. So the two notions are not proved equivalent.
* Metrics that are only continuous or Lipschitz are not treated: the proof uses convex neighbourhoods. Definition 2.13 is for continuous metrics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} {c : ℝ → M}

namespace TimeOrientation

variable (τ) in
/-- `c` is over `[a, b]` a **timelike geodesic arc**: `s ↦ exp_p((s - a)/(b - a) v)`, `v` a future-directed timelike vector at `p`; `p = c(a)` when `g` is C². -/
def IsGeodesicArc (c : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (p : M) (v : TangentSpace 𝓘(ℝ, E) p), τ.IsFutureTimelike v ∧ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
    EqOn c (fun s ↦ g.exp ⟨p, ((s - a) / (b - a)) • v⟩) (Icc a b)

variable (τ) in
/-- `c` is over `[0, 1]` a **chain of timelike geodesic arcs with the vertices `c(t n)`**: `t` is a subdivision of `[0, 1]`, `0 = t 0 ≤ t 1 ≤ ⋯`, with finitely many cut points. -/
structure IsGeodesicChain (t : ℕ → ℝ) (c : ℝ → M) : Prop where
  zero : t 0 = 0
  monotone : Monotone t
  eventually : ∃ N, ∀ n ≥ N, t n = 1
  arc : ∀ n, t n < t (n + 1) → τ.IsGeodesicArc c (t n) (t (n + 1))

variable [FiniteDimensional ℝ E] [T2Space M] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n)
include hm hmn hk hg

/-- A timelike geodesic arc is a timelike curve, of class C^m for a C^n metric, `m + 1 ≤ n`. -/
theorem IsGeodesicArc.isPiecewiseTimelike {a b : ℝ} (hab : a < b) (h : τ.IsGeodesicArc c a b) : τ.IsPiecewiseTimelike m (Icc a b) c := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨p, v, hv, hp, he⟩ := h
  have hcm := Metric.contMDiffOn_exp_smul hm hmn hk hg (J := Icc 0 1) fun t ht ↦ (Metric.isGeodesicOn_exp_smul hg2 hp).1 t ht
  have h1 : IsArc (fun v ↦ τ.IsFutureTimelike v) ⊤ (fun t : ℝ ↦ g.exp ⟨p, t • v⟩) (g.exp ⟨p, (0 : ℝ) • v⟩) (g.exp ⟨p, (1 : ℝ) • v⟩) :=
    ⟨hcm.of_le (ENat.one_le_iff_ne_zero_withTop.2 hm0), fun _ _ ↦ trivial, fun t ht ↦ Metric.isFutureTimelike_exp_smul hg2 hp hv ht, rfl, rfl⟩
  have hba := sub_pos.2 hab
  have h2 := (h1.isPiecewiseTimelike hm0 hcm).comp_affine hm0 (inv_pos.2 hba) (-((b - a)⁻¹ * a))
  have e : (fun s : ℝ ↦ (b - a)⁻¹ * s + -((b - a)⁻¹ * a)) ⁻¹' Icc 0 1 = Icc a b := by
    ext s
    have h3 : (b - a)⁻¹ * s + -((b - a)⁻¹ * a) = (s - a) / (b - a) := by rw [div_eq_inv_mul]; ring
    simp only [mem_preimage, mem_Icc]
    rw [h3, le_div_iff₀ hba, div_le_iff₀ hba, zero_mul, one_mul, sub_nonneg, sub_le_sub_iff_right]
  rw [e] at h2
  refine h2.congr fun s hs ↦ (he hs).trans ?_
  simp only []
  rw [show (s - a) / (b - a) = (b - a)⁻¹ * s + -((b - a)⁻¹ * a) by rw [div_eq_inv_mul]; ring]

/-- **Every chronal curve of `W` is chronally homotopic in `W`, with fixed ends, to a chain of timelike geodesic arcs** with vertices on the curve. -/
theorem exists_isGeodesicChain {W : Opens M} (hc : τ.causality.ChronalCurveOn W c 0 1) :
    ∃ (t : ℕ → ℝ) (c' : ℝ → M), τ.IsGeodesicChain t c' ∧ (∀ n, c' (t n) = c (t n)) ∧ τ.IsPiecewiseTimelike m (Icc 0 1) c' ∧ MapsTo c' (Icc 0 1) W ∧
      τ.causality.ChronallyHomotopicOn W c c' := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hcc := Causal.CurveOn.continuousOn τ.causality.isRelFamily_lt hc
  -- convex sets along the curve
  have h1 : ∀ s : Icc (0 : ℝ) 1, ∃ (V : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (O : Set ℝ), g.IsConvexNormal m V w ∧ V ≤ W ∧ IsOpen O ∧ s.1 ∈ O ∧
      ∀ r ∈ O ∩ Icc 0 1, c r ∈ V := fun s ↦ by
    obtain ⟨V, hVW, hsV, -, w, hw⟩ := Metric.exists_isConvexNormal hm hmn hk hg (x₀ := c s) (W.isOpen.mem_nhds (hc.mem s s.2))
    obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hcc V hw.isOpen
    exact ⟨⟨V, hw.isOpen⟩, w, O, hw, hVW, hO, (hOe.subset ⟨hsV, s.2⟩ : s.1 ∈ O ∩ Icc 0 1).1, fun r hr ↦ (hOe.superset hr).1⟩
  choose V w O hV hVW hO hsO hcV using h1
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, htI, hsub⟩ := Causal.exists_subdivision_Icc zero_le_one hO fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, hsO ⟨s, hs⟩⟩
  -- the pieces are replaced one after the other
  have key : ∀ i : ℕ, ∃ c' : ℝ → M, τ.causality.ChronallyHomotopicOn W c c' ∧ EqOn c' c (Icc (t i) 1) ∧ τ.IsPiecewiseTimelike m (Icc 0 (t i)) c' ∧ (∀ n, c' (t n) = c (t n)) ∧
      ∀ n < i, t n < t (n + 1) → τ.IsGeodesicArc c' (t n) (t (n + 1)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨c, .refl hc, fun _ _ ↦ rfl, ?_, fun _ ↦ rfl, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
      rw [ht0, Icc_self]
      exact ⟨ordConnected_singleton, by rintro s rfl r rfl h; exact absurd h (lt_irrefl _), by rintro s rfl r rfl h; exact absurd h (lt_irrefl _)⟩
    | succ i ih =>
      obtain ⟨c', h1, h2, h3, h4, h5⟩ := ih
      rcases (hmono (Nat.le_succ i)).eq_or_lt with e | hlt
      · have e : t (i + 1) = t i := e.symm
        refine ⟨c', h1, by rw [e]; exact h2, by rw [e]; exact h3, h4, fun n hn hn' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
        · exact h5 n h hn'
        · exact absurd e hn'.ne'
      · have hlt : t i < t (i + 1) := hlt
        obtain ⟨j, hj⟩ := hsub i
        have hpiece : Icc (t i) (t (i + 1)) ⊆ Icc 0 1 := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
        have hc'V : ∀ s ∈ Icc (t i) (t (i + 1)), c' s ∈ V j := fun s hs ↦ by
          rw [h2 ⟨hs.1, hs.2.trans (htI (i + 1)).2⟩]; exact hcV j s ⟨hj hs, hpiece hs⟩
        have h6 := (hV j).chronalHomotopyOn_splitCurve hm0 hg2 hlt (htI i).1 (htI (i + 1)).2 (hVW j) h1.chronalCurveOn_right hc'V
        have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
        have h7 : ∀ s ≤ t i, splitCurve g (w j) c' (t i) (t (i + 1)) 1 s = c' s := fun s hs ↦ (hV j).splitCurve_of_le hg2 hlt hc'V i1 hs
        have h8 : ∀ s ≥ t (i + 1), splitCurve g (w j) c' (t i) (t (i + 1)) 1 s = c' s := fun s hs ↦ (hV j).splitCurve_of_ge hg2 hlt hc'V i1 hs
        have ha : t i ∈ Icc (t i) (t (i + 1)) := left_mem_Icc.2 hlt.le
        have hb : t (i + 1) ∈ Icc (t i) (t (i + 1)) := right_mem_Icc.2 hlt.le
        have h9 : τ.IsGeodesicArc (splitCurve g (w j) c' (t i) (t (i + 1)) 1) (t i) (t (i + 1)) :=
          ⟨c' (t i), w j (c' (t i)) (c' (t (i + 1))), ((hV j).lt_iff hm0 hg2 (hc'V _ ha) (hc'V _ hb)).1
            (Causal.CurveOn.rel_of_lt τ.causality.isRelFamily_lt (h1.chronalCurveOn_right.restrict (htI i).1 (htI (i + 1)).2 (hVW j) hc'V) le_rfl hlt le_rfl), ((hV j).exp_eq _ (hc'V _ ha) _ (hc'V _ hb)).1,
            fun s hs ↦ Metric.IsConvexNormal.splitCurve_one hs⟩
        refine ⟨_, h1.trans ⟨_, h6⟩, fun s hs ↦ (h8 s hs.1).trans (h2 ⟨hlt.le.trans hs.1, hs.2⟩), ?_, fun n ↦ ?_, fun n hn hn' ↦ ?_⟩
        · have h10 := (h3.congr (c' := splitCurve g (w j) c' (t i) (t (i + 1)) 1) fun s hs ↦ h7 s hs.2).union (h9.isPiecewiseTimelike hm hmn hk hg hlt)
            (isGreatest_Icc (htI i).1) (isLeast_Icc hlt.le)
          rwa [Icc_union_Icc_eq_Icc (htI i).1 hlt.le] at h10
        · rcases le_or_gt n i with h | h
          · exact (h7 _ (hmono h)).trans (h4 n)
          · exact (h8 _ (hmono h)).trans (h4 n)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
          · obtain ⟨p, v, k1, k2, k3⟩ := h5 n h hn'
            exact ⟨p, v, k1, k2, fun s hs ↦ (h7 s (hs.2.trans (hmono h))).trans (k3 hs)⟩
          · exact h9
  obtain ⟨c', h1, -, h3, h4, h5⟩ := key N
  rw [hN N le_rfl] at h3
  refine ⟨t, c', ⟨ht0, hmono, ⟨N, hN⟩, fun n hn ↦ h5 n (lt_of_not_ge fun h ↦ hn.ne ?_) hn⟩, h4, h3, h1.chronalCurveOn_right.mem, h1⟩
  rw [hN n h, hN (n + 1) (h.trans (Nat.le_succ n))]

/-- **Future one-connectedness for chronal curves, from the homotopies of the piecewise C^m timelike curves**, in an open set `W`. -/
theorem futureOneConnectedOn_of_isPiecewiseTimelike {W : Opens M}
    (H : ∀ γ₀ γ₁ : ℝ → M, τ.IsPiecewiseTimelike m (Icc 0 1) γ₀ → MapsTo γ₀ (Icc 0 1) W → τ.IsPiecewiseTimelike m (Icc 0 1) γ₁ → MapsTo γ₁ (Icc 0 1) W → γ₀ 0 = γ₁ 0 → γ₀ 1 = γ₁ 1 →
      τ.causality.ChronallyHomotopicOn W γ₀ γ₁) : τ.causality.FutureOneConnectedOn W := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  obtain ⟨-, c₀, -, -, a1, a2, a3⟩ := exists_isGeodesicChain hm hmn hk hg h₀
  obtain ⟨-, c₁, -, -, b1, b2, b3⟩ := exists_isGeodesicChain hm hmn hk hg h₁
  exact a3.trans ((H c₀ c₁ a1 a2 b1 b2 (by rw [a3.right_zero, b3.right_zero, hp₀, hp₁]) (by rw [a3.right_one, b3.right_one, hq₀, hq₁])).trans b3.symm)

/-- **Sbierski's future one-connectedness gives ETT's** (1507.00601, Definition 2.13 (2)): if any two piecewise C^m timelike curves with the same ends are timelike homotopic with fixed ends, then any two
chronal curves with the same ends are chronally homotopic with fixed ends, the ladder's `future_one_connected`. -/
theorem IsFutureOneConnected.futureOneConnected (h : τ.IsFutureOneConnected m) : τ.causality.FutureOneConnected := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hf : ∀ {γ : ℝ → M}, τ.IsPiecewiseTimelike m (Icc 0 1) γ → τ.IsFutureDirectedCurve m (Icc 0 1) γ := fun hγ ↦
    (isFutureDirectedCurve_iff hm0).2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, hγ⟩
  exact futureOneConnectedOn_of_isPiecewiseTimelike hm hmn hk hg fun γ₀ γ₁ h₀ _ h₁ _ e0 e1 ↦ (h _ _ γ₀ γ₁ (hf h₀) rfl rfl (hf h₁) e0.symm e1.symm).chronallyHomotopicOn hm0

/-- **The same for an open set `W`**, from the spacetime `(W, g|_W)`. -/
theorem IsFutureOneConnected.futureOneConnectedOn {W : Opens M} (h : (τ.restrict W).IsFutureOneConnected m) : τ.causality.FutureOneConnectedOn W := by
  classical
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  refine futureOneConnectedOn_of_isPiecewiseTimelike hm hmn hk hg fun γ₀ γ₁ h₀ hW₀ h₁ hW₁ e0 e1 ↦ ?_
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the curves of the manifold `W`
  have lift : ∀ {γ : ℝ → M}, τ.IsPiecewiseTimelike m (Icc 0 1) γ → MapsTo γ (Icc 0 1) W → ∃ δ : ℝ → W, (τ.restrict W).IsFutureDirectedCurve m (Icc 0 1) δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, (δ s).1 = γ s := by
    intro γ hγ hW
    let δ : ℝ → W := fun s ↦ if hs : γ s ∈ W then ⟨γ s, hs⟩ else ⟨γ 0, hW i0⟩
    have hδ : ∀ s ∈ Icc (0 : ℝ) 1, (δ s).1 = γ s := fun s hs ↦ congrArg Subtype.val (dif_pos (hW hs))
    exact ⟨δ, (restrict_isFutureDirectedCurve_iff hm0).2 ((isFutureDirectedCurve_iff hm0).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, hγ.congr hδ⟩), hδ⟩
  obtain ⟨δ₀, k0, l0⟩ := lift h₀ hW₀
  obtain ⟨δ₁, k1, l1⟩ := lift h₁ hW₁
  obtain ⟨-, -, -, -, Γ, hΓ⟩ := h _ _ δ₀ δ₁ k0 rfl rfl k1 (Subtype.ext (by rw [l1 0 i0, l0 0 i0, e0])) (Subtype.ext (by rw [l1 1 i1, l0 1 i1, e1]))
  refine ⟨fun t s ↦ (Γ t s).1, continuous_subtype_val.comp_continuousOn hΓ.continuousOn, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact ((isFutureDirectedCurve_iff hm0).1 ((restrict_isFutureDirectedCurve_iff hm0).1 (hΓ.futureDirected t ht))).2.chronalCurveOn hm0 (fun s _ ↦ (Γ t s).2) i0 i1
  · exact (congrArg Subtype.val (hΓ.source t ht)).trans (l0 0 i0)
  · exact (congrArg Subtype.val (hΓ.target t ht)).trans (l0 1 i1)
  · exact (congrArg Subtype.val (hΓ.eqOn_zero hs)).trans (l0 s hs)
  · exact (congrArg Subtype.val (hΓ.eqOn_one hs)).trans (l1 s hs)

end TimeOrientation

end Lorentz
