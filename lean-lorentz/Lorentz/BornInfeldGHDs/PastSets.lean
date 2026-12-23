import Lorentz.BornInfeldCausal.MinkowskiLevels

/-!
# Open past sets of Minkowski space that contain a Cauchy surface

Programme target T-loc-born-infeld-ghds (`programme/roadmap.toml`; layer 3). **No label is marked.** The general lemma behind the step
« it is easy to convince oneself » in the proof of Eperon–Reall–Sbierski 1802.03020, Theorem 3.45 (`ghd_02_19.tex:679, 685`).

Let `V` be an open past set of Minkowski space `ℝ × F`: `q ≤ p ∈ V` implies `q ∈ V`. Let `S ⊆ V`.

* `minkowskiTime_globallyHyperbolicOn_of_past`: `V` is globally hyperbolic. `S` is not used.
* `minkowskiTime_isCauchySurfaceOn_of_past`: if `S` is a Cauchy surface of the whole space, it is one of `V`; ETT's notion, all the inextensible causal
  curves.
* `minkowskiTime_isTimelikeCauchyOn_of_past`: the same for the notion of the inextendible timelike curves, piecewise C^n, in hypothesis and conclusion.

**The proof for the timelike curves.** Let `c` be an inextendible timelike curve of `V` that misses `S`. It stays in `I⁺(S)` or in `I⁻(S)`. In the
second case its future half is in the compact slab `J⁺(c(t₀)) ∩ J⁻(S)`, so `c` has a future end point in `J⁻(S) ⊆ V`; in the first case it has a past end
point, which is in the past of `c`, so in `V`. Both are excluded. No extension of `c` beyond `V` is used: at an end point of `c` on the frontier of `V` the
velocity may have no limit, so `c` with its end point need not be piecewise C^n.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `V` open, a past set | ✓ carried |
| `S ⊆ V` | ✓ carried |
| `V` connected | ⚠ weakened: not used; it follows when `V` is not empty, by hand |

## SCOPE (disclosed)

* `instance_past`: the lemma applied to `V = {t < 1} ∪ {t < x}` in the plane and `S = {t = 0}`; `V` is neither a half-space nor the plane.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Opens (ℝ × F)} {S : Set (ℝ × F)}

omit [FiniteDimensional ℝ F] in
/-- A past set is causally convex. -/
theorem minkowskiTime_causallyConvexIn_of_past (hV : ∀ p ∈ V, ∀ q, (minkowskiTime F).causality.le ⊤ q p → q ∈ V) :
    (minkowskiTime F).causality.CausallyConvexIn (V : Set (ℝ × F)) ⊤ :=
  ⟨subset_univ _, fun _ _ q hq z hz ↦ hV q hq z (Causal.Causality.mem_diamond.1 hz).2⟩

/-- **An open past set of Minkowski space is globally hyperbolic.** -/
theorem minkowskiTime_globallyHyperbolicOn_of_past (hV : ∀ p ∈ V, ∀ q, (minkowskiTime F).causality.le ⊤ q p → q ∈ V) :
    (minkowskiTime F).causality.GloballyHyperbolicOn V :=
  .of_causallyConvexIn (minkowskiTime F).causality_causallyArcConnected minkowskiTime_globallyHyperbolic
    (minkowskiTime_causallyConvexIn_of_past hV)

/-- **A Cauchy surface of Minkowski space contained in the open past set `V` is one of `V`**, for ETT's notion. -/
theorem minkowskiTime_isCauchySurfaceOn_of_past (hV : ∀ p ∈ V, ∀ q, (minkowskiTime F).causality.le ⊤ q p → q ∈ V)
    (hSV : S ⊆ V) (hS : (minkowskiTime F).causality.IsCauchySurface S) : (minkowskiTime F).causality.IsCauchySurfaceOn V S :=
  Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn (B := ⊤) hS (minkowskiTime_causallyConvexIn_of_past hV) hSV

/-- The past end point of a curve along which `‖Δx‖ ≤ Δt`, `t` bounded below (`Quasilinear.exists_isPastEnd_of_bddBelow`), is in the past of each of its points. -/
theorem exists_isPastEnd_le_of_bddBelow {I : Set ℝ} {c : ℝ → ℝ × F} (hI : I.Nonempty)
    (hc : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1) {B : ℝ} (hB : ∀ t ∈ I, B ≤ (c t).1) :
    ∃ y : ℝ × F, IsPastEnd I c y ∧ ∀ t ∈ I, ‖(c t).2 - y.2‖ ≤ (c t).1 - y.1 := by
  obtain ⟨y, -, hend'⟩ := Quasilinear.exists_isPastEnd_of_bddBelow F hI hc hB
  refine ⟨y, hend', fun t ht ↦ ?_⟩
  have hcl : IsClosed {z : ℝ × F | ‖(c t).2 - z.2‖ ≤ (c t).1 - z.1} := isClosed_le (by fun_prop) (by fun_prop)
  by_contra hn
  obtain ⟨s, hs, h1⟩ := hend' _ (hcl.isOpen_compl.mem_nhds hn)
  have h5 : min s t ∈ I := by rcases min_choice s t with h | h <;> rw [h] <;> assumption
  exact h1 _ h5 (min_le_left _ _) (hc _ h5 t ht (min_le_right _ _))

/-- **A Cauchy surface of Minkowski space contained in the open past set `V` is one of `V`**, for the notion of the inextendible timelike curves,
piecewise C^n, `n ≥ 1`. -/
theorem minkowskiTime_isTimelikeCauchyOn_of_past {n : ℕ∞} (hn : n ≠ 0)
    (hV : ∀ p ∈ V, ∀ q, (minkowskiTime F).causality.le ⊤ q p → q ∈ V) (hSV : S ⊆ V)
    (hS : (minkowskiTime F).IsTimelikeCauchyOn n ⊤ S) : (minkowskiTime F).IsTimelikeCauchyOn n V S := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hle1 : (n : ℕ∞ω) + 1 ≤ ∞ := by
    have : (n + 1 : ℕ∞) ≤ ⊤ := le_top
    exact_mod_cast this
  have hG := minkowskiTime_globallyHyperbolic (F := F)
  have hg := minkowski_isCkMetric F ∞
  intro I c hc
  have hlt : ∀ s ∈ I, ∀ t ∈ I, s < t → (minkowskiTime F).causality.lt ⊤ (c s) (c t) := fun s hs t ht h ↦
    (minkowskiTime F).causality.lt_mono le_top (hc.lt_of_lt hn0 hc.mapsTo hs ht h)
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (minkowskiTime F).causality.le ⊤ (c s) (c t) := fun s hs t ht h ↦ by
    rcases h.eq_or_lt with rfl | h
    exacts [(minkowskiTime F).causality.le_refl trivial, (minkowskiTime F).causality.le_of_lt (hlt s hs t ht h)]
  have hnorm : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := fun s hs t ht h ↦
    minkowskiTime_le_iff.1 (hle s hs t ht h)
  have hslab := hS.compactSlabs hn (n := ∞) (k := ∞) hle1 (by rfl) hg hG
  obtain ⟨t₀, ht₀⟩ := hc.nonempty
  -- the curve meets `S`
  have hmeet : ∃ t ∈ I, c t ∈ S := by
    by_contra hno
    push Not at hno
    have hcon : IsPreconnected (c '' I) := hc.ordConnected.isPreconnected.image c (hc.continuousOn hn0)
    have hsub : c '' I ⊆ (minkowskiTime F).causality.Iplus ⊤ S ∪ (minkowskiTime F).causality.Iminus ⊤ S := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hS.mem_or hn (n := ∞) (k := ∞) hle1 (by rfl) hg (c t)).resolve_left (hno t ht)
    rcases hcon.subset_or_subset Causal.Causality.isOpen_Iplus Causal.Causality.isOpen_Iminus
      (disjoint_left.2 fun x hx ↦ hS.not_mem_Iminus hn (n := ∞) (k := ∞) hle1 (by rfl) hg hG.1
        (Causal.Causality.Iplus_subset_Jplus hx)) hsub with h | h
    · -- the past half is in a compact slab
      obtain ⟨B, hB⟩ := ((hslab (c t₀)).1.image continuous_fst).bddBelow
      have hB' : ∀ t ∈ I, min B (c t₀).1 ≤ (c t).1 := fun t ht ↦ by
        rcases le_total t t₀ with h1 | h1
        · exact (min_le_left _ _).trans (hB ⟨c t, ⟨⟨_, rfl, hle t ht t₀ ht₀ h1⟩,
            Causal.Causality.Iplus_subset_Jplus (h (mem_image_of_mem c ht))⟩, rfl⟩)
        · have := (norm_nonneg _).trans (hnorm t₀ ht₀ t ht h1)
          exact (min_le_right _ _).trans (by linarith)
      obtain ⟨y, hy, hyc⟩ := exists_isPastEnd_le_of_bddBelow hc.nonempty hnorm hB'
      exact hc.not_isPastEnd y (hV _ (hc.mapsTo ht₀) y (minkowskiTime_le_iff.2 (hyc t₀ ht₀))) hy
    · -- the future half is in a compact slab
      have hK := (hslab (c t₀)).2
      obtain ⟨B, hB⟩ := (hK.image continuous_fst).bddAbove
      have hin : ∀ t ∈ I, t₀ ≤ t → c t ∈ (minkowskiTime F).causality.Jplus ⊤ {c t₀} ∩ (minkowskiTime F).causality.Jminus ⊤ S :=
        fun t ht h1 ↦ ⟨⟨_, rfl, hle t₀ ht₀ t ht h1⟩, Causal.Causality.Iminus_subset_Jminus (h (mem_image_of_mem c ht))⟩
      have hB' : ∀ t ∈ I, (c t).1 ≤ max B (c t₀).1 := fun t ht ↦ by
        rcases le_total t₀ t with h1 | h1
        · exact (hB ⟨c t, hin t ht h1, rfl⟩).trans (le_max_left _ _)
        · have := (norm_nonneg _).trans (hnorm t ht t₀ ht₀ h1)
          exact le_trans (by linarith) (le_max_right _ _)
      obtain ⟨y, -, hy⟩ := exists_isFutureEnd_of_bddAbove hc.nonempty hnorm hB'
      have hyK : y ∈ (minkowskiTime F).causality.Jplus ⊤ {c t₀} ∩ (minkowskiTime F).causality.Jminus ⊤ S := by
        by_contra hyK
        obtain ⟨s, hs, h1⟩ := hy _ (hK.isClosed.isOpen_compl.mem_nhds hyK)
        have h5 : max s t₀ ∈ I := by rcases max_choice s t₀ with h | h <;> rw [h] <;> assumption
        exact h1 _ h5 (le_max_left _ _) (hin _ h5 (le_max_right _ _))
      obtain ⟨σ, hσ, hyσ⟩ := hyK.2
      exact hc.not_isFutureEnd y (hV σ (hSV hσ) y hyσ) hy
  obtain ⟨t, ht, htS⟩ := hmeet
  refine ⟨c t, ⟨mem_image_of_mem c ht, htS⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩
  -- no two points of `S` are chronologically related
  have key : ∀ s ∈ I, ∀ t ∈ I, c s ∈ S → c t ∈ S → ¬ s < t := fun s hs t ht h1 h2 h ↦
    hS.not_mem_Iminus hn (n := ∞) (k := ∞) hle1 (by rfl) hg hG.1 ⟨c s, h1, (minkowskiTime F).causality.le_refl trivial⟩
      ⟨c t, h2, hlt s hs t ht h⟩
  rcases lt_trichotomy s t with h | h | h
  exacts [absurd h (key s hs t ht hsS htS), by rw [h], absurd h (key t ht s hs htS hsS)]

/-! ### An instance -/

/-- The past set `{t < 1} ∪ {t < x}` of the Minkowski plane. -/
def stepPast : Opens (ℝ × ℝ) := ⟨{z | z.1 < 1} ∪ {z | z.1 < z.2}, (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_fst continuous_snd)⟩

/-- **The three statements applied** to `V = {t < 1} ∪ {t < x}` and `S = {t = 0}`; `V` is not the plane, and it has points of arbitrarily large time. -/
theorem instance_past : (minkowskiTime ℝ).causality.GloballyHyperbolicOn stepPast ∧
    (minkowskiTime ℝ).causality.IsCauchySurfaceOn stepPast {z | z.1 = 0} ∧ (minkowskiTime ℝ).IsTimelikeCauchyOn ∞ stepPast {z | z.1 = 0} ∧
    ((2, 0) : ℝ × ℝ) ∉ stepPast ∧ ∀ s : ℝ, ((s, s + 1) : ℝ × ℝ) ∈ stepPast := by
  have hV : ∀ p ∈ stepPast, ∀ q, (minkowskiTime ℝ).causality.le ⊤ q p → q ∈ stepPast := fun p hp q hqp ↦ by
    have h := abs_le.1 (minkowskiTime_le_iff.1 hqp)
    rcases hp with hp | hp
    · have hp : p.1 < 1 := hp
      exact .inl (show q.1 < 1 by linarith [h.1, h.2])
    · have hp : p.1 < p.2 := hp
      exact .inr (show q.1 < q.2 by linarith [h.2])
  have hS : {z : ℝ × ℝ | z.1 = 0} ⊆ stepPast := fun z hz ↦ .inl (show z.1 < 1 by rw [show z.1 = 0 from hz]; exact one_pos)
  refine ⟨minkowskiTime_globallyHyperbolicOn_of_past hV, minkowskiTime_isCauchySurfaceOn_of_past hV hS minkowskiTime_isCauchySurface,
    minkowskiTime_isTimelikeCauchyOn_of_past (n := ⊤) (by simp) hV hS
      (TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) minkowskiTime_isCauchySurface), ?_, fun s ↦ .inr (lt_add_one s)⟩
  rintro (h | h)
  · exact absurd (show (2 : ℝ) < 1 from h) (by norm_num)
  · exact absurd (show (2 : ℝ) < 0 from h) (by norm_num)

end Lorentz
