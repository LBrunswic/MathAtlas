import GX.Lorentz.HypTriangleDoubleMetric
import GX.Lorentz.FuchsianSpacetime
import GX.Lorentz.CylindricalEvery

/-!
# BBS § 7.1, the distance of the double of a hyperbolic triangle is a cone metric of record, and `M(D(t))` is in the Cauchy class

Target `T-bbs-hyp-double-cone-metric` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N50 § 1; DEC-213, DEC-214, DEC-288, DEC-289, DEC-290). **No label is
marked here.** This is research toward `bbsrem:easy_construct_singular_hyperbolic`
(`colI_v1.tex` l.2231–2233), the second of the two steps to the cone metric of record of the
double (the first, the distance itself, is `GX.Lorentz.HypTriangleDoubleMetric`).

> It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take
> for example the double of a hyperbolic triangle. (`colI_v1.tex` l.2232–2233)

## Main declarations

* **(1) Off the vertices** `GX.HypTriangle.exists_nhds_doubleDist_devK`: near a point `y₀` which is
  not a vertex, `doubleDist a b = d(devK k a, devK k b)` (`k` the side through `y₀` when it lies on
  the circle `s = 0`). On one sheet this is the definition; across the side `e_k` it is
  `GX.HypTriangle.crossDist_eq_side`, from two general bounds of the cross distance: the unfolding
  lower bound `GX.HypTriangle.exists_hDist_σ_le_crossDist` (some side `e_j` with
  `d(f y, σ_j f y') ≤ crossDist y y'`) and the arc upper bound `GX.HypTriangle.crossDist_le_of_arc`
  (the arc from `f y` to `σ_j f y'` meets the line of `e_j`, by the intermediate value theorem, and
  if it meets it inside `T` the cross distance is at most its length). The other two sides are
  excluded by open conditions holding at `y₀` (`GX.HypTriangle.minkB_n_fold_pos`: off the vertices a
  point of `e_k` is strictly inside the other two half-planes; `GX.HypTriangle.neg_minkB_σ_self`).
* **(2) At a vertex** `GX.HypTriangle.exists_nhds_vertex`: near `v_i`, `doubleDist a b` is the
  distance of `HypPlaneCone (2α_i)` between `Φ_i⁻¹ a` and `Φ_i⁻¹ b`. In polar coordinates
  (`GX.HypTriangle.fold_Φ_up`, `fold_Φ_down`, `fold_Φ_across`, every radius, the apex included;
  `GX.HypTriangle.hDist_W`, the law of cosines; `GX.HypTriangle.dist_cone_lift`, the cone distance
  through two lifts of the directions), on one closed sheet both are `hypLaw r r' (μ − ν)`; across
  the sheets (`GX.HypTriangle.doubleDist_vertex_cross`) the cross distance is the shorter of the
  unfoldings across `e_{i+2}` (angle `d = μ_a − μ_b`) and across `e_{i+1}` (angle `2α_i − d`), which is
  the cone distance since the norm of `d` on the circle of length `2α_i` is `min(d, 2α_i − d) ≤ α_i < π`
  (`GX.HypTriangle.cos_le_cos_of_add_eq`). The crossing point lies on the side, not on its
  extension beyond `v_i`, by `GX.HypTriangle.chord_re_nonneg` (a chord of directions at most `π` apart
  crosses the bisecting ray).
* **`GX.HypTriangle.isConeMetric : t.coneStructure.IsConeMetric`**: (1) with an atlas chart
  (`GX.HypTriangle.compare`: `e = g ∘ devK k`, and `hypSnDist` is `hDist` through `snEmb`), (2) with
  the cone chart `Φ_i⁻¹` (`GX.HypTriangle.isIso_Φ_symm`).
* **(3) `M(D(t))` in the Cauchy class** `GX.HypTriangle.fuchsK_cauchyClass`: through
  `GX.HypConeStructure.spacetime_particle_corresponding_singular`,
  `GX.HypConeStructure.fuchsK_cauchyExtensionTargets_of_proper`,
  `GX.HypConeStructure.globallyHyperbolic_of_record` and
  `GX.HypConeStructure.itemize_spacelike_slice_through_cauchy`: a singular AdS spacetime with three
  massive particles along `ℝ × {v_i}`, globally hyperbolic, in the Cauchy class with the static
  causality, every Causality of record static, causal and globally hyperbolic, every level
  `{s = c}` a compact Cauchy surface of record homeomorphic to `𝕊²`, cylindrical neighbourhoods a
  basis at every point.
* **The assembly** `GX.exists_hypConeStructure_double_cauchy` (every `α_i > 0` with `Σ α_i < π`: a
  proper geodesic metric space `≃ₜ 𝕊²` with a hyperbolic cone structure of record, a cone metric,
  three cone points of angles `2α_i`, `M(S)` in the Cauchy class) and the instance
  `GX.exists_hypConeStructure_double_cauchy_pi_div_four` (`α = (π/4, π/4, π/4)`).

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « the double of a hyperbolic triangle » (l.2233) | ✓ `GX.HypTriangle.HypDouble t` with `GX.HypTriangle.coneStructure t` (T-bbs-hyp-triangle-double) |
| its distance (not printed) | ✓ `GX.HypTriangle.doubleDist` (T-bbs-hyp-double-dist, DEC-213 definitional choice), topology of record kept |
| the cone metric of record (`IsConeMetric`, DEC-84 pattern) | ✓ `GX.HypTriangle.isConeMetric`, no added hypothesis |
| § 7 « complete » (DEC-289: `[CompleteSpace S] [Causal.GeodesicSpace S]`, `[ProperSpace S]`) | ✓ instances of `GX.Lorentz.HypTriangleDoubleMetric` |
| the Cauchy class of `M(D(t))` (the target) | ✓ `GX.HypTriangle.fuchsK_cauchyClass` |
| the instance `α = (π/4, π/4, π/4)` | ✓ `GX.exists_hypConeStructure_double_cauchy_pi_div_four` |

## SCOPE (disclosed)

* **(a) The row is not marked here.** `bbsrem:easy_construct_singular_hyperbolic` has a second sentence
  (l.2233–2253, the interaction of a white hole with a black hole), not treated in this file, and
  « Big Bang or Big Crunch » is read on HS-surfaces in `GX.Lorentz.ThierryRealised` and
  `GX.Lorentz.ThierryCrunch`; the row is partial, see `GX.Lorentz.ThierryWhiteBlack` (DEC-294).
* **(b) The neighbourhoods are not explicit balls.** The target suggests balls of radius a third
  (off the vertices) or a half (at `v_i`) of the distance to the other sides; here the neighbourhoods
  come from finitely many strict inequalities holding at the point (`GX.HypTriangle.exists_nhds_forall_pair`),
  which is what `IsConeMetric` asks.
* **(c) No cap at `π` at a vertex.** The cone angle `2α_i` is `< 2π`, so the angular distance on its
  circle is `≤ α_i < π` (`GX.HypTriangle.dist_cone_lift`): the cone distance at `v_i` is the law of
  cosines without the cap of `HypPlaneCone`, and the case « the vertex itself is the minimiser »
  of the target text does not arise.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.HypTriangleDoubleMetric`, `GX.Lorentz.FuchsianSpacetime`,
`GX.Lorentz.CylindricalEvery` (DEC-33).
-/

noncomputable section

open Set Filter Topology Function Real

namespace GX

namespace HypTriangle

open Causal.Flat

/-! ## 1. Reflections and the hyperbolic distance -/

section Refl

variable (t : HypTriangle)

theorem continuous_σ (k : Fin 3) : Continuous (t.σ k) :=
  LinearMap.continuous_of_finiteDimensional (t.σ k : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2)

theorem minkQ_σ (k : Fin 3) (z : Causal.Minkowski 2) :
    Causal.Flat.minkQ (t.σ k z) = Causal.Flat.minkQ z :=
  minkQ_minkRefl _ z

/-- `σ_k` reverses the pairing with `n_k`. -/
theorem minkB_n_σ (k : Fin 3) (z : Causal.Minkowski 2) :
    minkB (t.n k) (t.σ k z) = -minkB (t.n k) z := by
  rw [σ, minkRefl_apply, minkB_sub_right, minkB_smul_right, ← minkQ_eq_minkB, t.unit]; ring

/-- `σ_k` keeps the upper sheet. -/
theorem σ_fst_pos (k : Fin 3) {z : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (h1 : 0 < z.1) : 0 < (t.σ k z).1 := by
  have hc := isFutureCausal_minkRefl (t.unit k) (v := z) ⟨h1.le, by rw [hz]; norm_num⟩
  refine lt_of_le_of_ne hc.1 fun h0 => ?_
  have := minkQ_nonneg_of_fst_eq_zero h0.symm
  have h2 : Causal.Flat.minkQ (t.σ k z) = -1 := by rw [minkQ_σ, hz]
  linarith

/-- `−⟨z, σ_k z⟩ = 1 + 2⟨n_k, z⟩²` on the hyperboloid. -/
theorem neg_minkB_σ_self (k : Fin 3) {z : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) :
    -minkB z (t.σ k z) = 1 + 2 * minkB (t.n k) z ^ 2 := by
  rw [σ, minkRefl_apply, minkB_sub_right, minkB_smul_right, ← minkQ_eq_minkB, hz, minkB_comm z]
  ring

theorem fold_σ_minkQ (k : Fin 3) (y : t.HypDouble) :
    Causal.Flat.minkQ (t.σ k (t.fold y)) = -1 := by
  rw [minkQ_σ]; exact t.fold_minkQ y

theorem fold_σ_fst_pos (k : Fin 3) (y : t.HypDouble) : 0 < (t.σ k (t.fold y)).1 :=
  t.σ_fst_pos k (t.fold_minkQ y) (t.fold_fst_pos y)

end Refl

/-- `hDist` grows with `−⟨z, w⟩`. -/
theorem hDist_le_hDist {z w z' w' : Causal.Minkowski 2} (h0 : 0 < -minkB z w)
    (h : -minkB z w ≤ -minkB z' w') : hDist z w ≤ hDist z' w' :=
  (arcosh_le_arcosh h0 (h0.trans_le h)).2 h

/-- The pairing is continuous. -/
theorem continuous_minkB_pair :
    Continuous fun q : Causal.Minkowski 2 × Causal.Minkowski 2 => minkB q.1 q.2 := by
  unfold Causal.Flat.minkB; fun_prop

/-- A pair condition holding near `(x, x)` holds on `V × V` for a neighbourhood `V` of `x`. -/
theorem exists_nhds_forall_pair {X : Type*} [TopologicalSpace X] {x : X} {P : X → X → Prop}
    (h : ∀ᶠ q in 𝓝 (x, x), P q.1 q.2) : ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, P a b := by
  rw [nhds_prod_eq] at h
  obtain ⟨V, hV, hVV⟩ := Filter.mem_prod_self_iff.1 h
  exact ⟨V, hV, fun a ha b hb => hVV (mk_mem_prod ha hb)⟩

/-! ## 2. Bounds on the cross distance -/

section Cross

variable (t : HypTriangle)

/-- **On two closed sheets with a vanishing height or opposite heights, the distance is the
cross distance.** -/
theorem doubleDist_of_nonpos {y y' : t.HypDouble} (h : t.height y * t.height y' ≤ 0) :
    t.doubleDist y y' = t.crossDist y y' := by
  rcases h.lt_or_eq with h | h
  · exact t.doubleDist_of_neg h
  · rw [t.doubleDist_of_nonneg h.ge]
    rcases mul_eq_zero.1 h with h | h
    · exact (t.crossDist_of_height_eq_zero_left h).symm
    · exact (t.crossDist_of_height_eq_zero_right h).symm

/-- **The unfolding lower bound**: the cross distance is at least the distance from `f y` to the
reflection of `f y'` in one side. -/
theorem exists_hDist_σ_le_crossDist (y y' : t.HypDouble) :
    ∃ j, hDist (t.fold y) (t.σ j (t.fold y')) ≤ t.crossDist y y' := by
  obtain ⟨e, he, hce⟩ := t.exists_crossDist_eq y y'
  obtain ⟨j, hj⟩ := t.exists_side_of_height_eq_zero (show t.height e = 0 from he)
  refine ⟨j, ?_⟩
  rw [hce, ← hDist_σ t j (t.fold e) (t.fold y'), t.σ_of_minkB_eq_zero j hj]
  exact hDist_triangle (t.fold_minkQ y) (t.fold_fst_pos y) (t.fold_minkQ e) (t.fold_fst_pos e)
    (t.fold_σ_minkQ j y') (t.fold_σ_fst_pos j y')

theorem continuous_hArc {z w : Causal.Minkowski 2} : Continuous fun s => hArc z w s := by
  by_cases h : hDist z w = 0
  · simp only [hArc_of_eq h]; exact continuous_const
  · simp only [hArc_of_ne h]
    fun_prop

/-- **The unfolding upper bound**: if the arc from `f y` to `σ_j (f y')` meets the line of `e_j`
only inside `T`, the cross distance is at most its length. -/
theorem crossDist_le_of_arc (y y' : t.HypDouble) (j : Fin 3)
    (H : ∀ s ∈ Icc (0 : ℝ) 1, minkB (t.n j) (hArc (t.fold y) (t.σ j (t.fold y')) s) = 0 →
      hArc (t.fold y) (t.σ j (t.fold y')) s ∈ t.T) :
    t.crossDist y y' ≤ hDist (t.fold y) (t.σ j (t.fold y')) := by
  have hz := t.fold_mem_T y
  have hw1 := t.fold_σ_minkQ j y'
  have hw2 := t.fold_σ_fst_pos j y'
  set z := t.fold y with hzdef
  set w := t.σ j (t.fold y') with hwdef
  have hf : ContinuousOn (fun s => minkB (t.n j) (hArc z w s)) (Icc 0 1) :=
    ((continuous_minkB_fixLeft _).comp continuous_hArc).continuousOn
  have h0 : minkB (t.n j) (hArc z w 0) = minkB (t.n j) z := by rw [hArc_zero]
  have h1 : minkB (t.n j) (hArc z w 1) = -minkB (t.n j) (t.fold y') := by
    rw [hArc_one hz.1 hz.2.1 hw1 hw2, hwdef, minkB_n_σ]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hf
    (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by rw [h1]; linarith [(t.fold_mem_T y').2.2 j], by rw [h0]; exact hz.2.2 j⟩)
  simp only at hs0
  have hpT := H s hs hs0
  have hh : t.height (t.sheetLift 1 (hArc z w s)) = 0 := by
    rw [t.height_sheetLift (by norm_num) hpT, (t.norm_wK_eq_one_iff hpT).2 ⟨j, hs0⟩]
    norm_num
  have hfold := t.fold_sheetLift (c := 1) (by norm_num) hpT
  have e1 := hDist_hArc hz.1 hz.2.1 hw1 hw2 0 s
  have e2 := hDist_hArc hz.1 hz.2.1 hw1 hw2 s 1
  rw [hArc_zero] at e1
  rw [hArc_one hz.1 hz.2.1 hw1 hw2] at e2
  calc t.crossDist y y'
      ≤ hDist z (t.fold (t.sheetLift 1 (hArc z w s))) +
          hDist (t.fold (t.sheetLift 1 (hArc z w s))) (t.fold y') := t.crossDist_le y y' hh
    _ = hDist z (hArc z w s) + hDist (hArc z w s) w := by
        rw [hfold, hwdef, ← hDist_σ t j (hArc z w s) (t.fold y'), t.σ_of_minkB_eq_zero j hs0]
    _ = hDist z w := by
        rw [e1, e2, zero_sub, abs_neg, abs_of_nonneg hs.1, abs_of_nonpos (by linarith [hs.2])]
        ring

/-- The arc is a nonnegative combination of its ends. -/
theorem exists_hArc_comb {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (hz1 : 0 < z.1) (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ hArc z w s = c₁ • z + c₂ • w := by
  by_cases h : hDist z w = 0
  · exact ⟨1, 0, zero_le_one, le_rfl, by rw [hArc_of_eq h]; simp⟩
  · have hD : 0 < hDist z w := lt_of_le_of_ne (hDist_nonneg hz hz1 hw hw1) (Ne.symm h)
    obtain ⟨h1, h2, -⟩ := hArc_coeff hD hs
    exact ⟨_, _, h1, h2, hArc_of_ne h s⟩

end Cross

/-! ## 3. Off the vertices: the distance is `d(devK k ·, devK k ·)` near each point -/

section OffVertex

variable (t : HypTriangle)

theorem continuous_minkB_fold_σ (j : Fin 3) :
    Continuous fun q : t.HypDouble × t.HypDouble => minkB (t.fold q.1) (t.σ j (t.fold q.2)) := by
  have h1 : Continuous fun q : t.HypDouble × t.HypDouble => t.fold q.1 :=
    t.continuous_fold.comp continuous_fst
  have h2 : Continuous fun q : t.HypDouble × t.HypDouble => t.σ j (t.fold q.2) :=
    (t.continuous_σ j).comp (t.continuous_fold.comp continuous_snd)
  have h := continuous_minkB_pair.comp (h1.prodMk h2)
  exact h

theorem continuous_minkB_n_σ_fold (l j : Fin 3) :
    Continuous fun q : t.HypDouble × t.HypDouble => minkB (t.n l) (t.σ j (t.fold q.2)) := by
  have h2 : Continuous fun q : t.HypDouble × t.HypDouble => t.σ j (t.fold q.2) :=
    (t.continuous_σ j).comp (t.continuous_fold.comp continuous_snd)
  have h := (continuous_minkB_fixLeft (t.n l)).comp h2
  exact h

/-- **A point of the double on two sides is a vertex**: off the vertices, a point on the side
`e_k` is strictly inside the two other half-planes. -/
theorem minkB_n_fold_pos {y : t.HypDouble} (hy : y ∉ range t.vertex) {k : Fin 3}
    (hk : minkB (t.n k) (t.fold y) = 0) {l : Fin 3} (hl : l ≠ k) :
    0 < minkB (t.n l) (t.fold y) := by
  have hT := t.fold_mem_T y
  refine lt_of_le_of_ne (hT.2.2 l) fun h0 => hy ?_
  obtain ⟨m, hm⟩ := t.exists_minkB_pos hT
  have hmk : m ≠ k := fun h => by rw [h, hk] at hm; exact lt_irrefl _ hm
  have hml : m ≠ l := fun h => by rw [h, ← h0] at hm; exact lt_irrefl _ hm
  have key : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ c → d = a ∨ d = b := by decide
  have hz : ∀ j, j ≠ m → t.μ (t.fold y) j = 0 := by
    intro j hj
    rcases key l k m j hl hml hmk hj with rfl | rfl
    · simp [μ, ← h0]
    · simp [μ, hk]
  have hsum := t.eq_sum (t.fold y)
  rw [Finset.sum_eq_single m (fun j _ hj => by rw [hz j hj, zero_smul]) (by simp)] at hsum
  have hq := t.fold_minkQ y
  rw [hsum, minkQ_smul, t.v_unit] at hq
  have hμ0 := t.μ_nonneg hT.2.2 m
  have hμ1 : t.μ (t.fold y) m = 1 := by nlinarith
  rw [hμ1, one_smul] at hsum
  refine ⟨m, t.eq_of_fold_eq (by rw [t.height_vertex, zero_mul]) ?_⟩
  rw [t.fold_vertex, hsum]

/-- **Across the side `e_k`, near a point of it off the vertices, the cross distance is the
distance to the reflection in `e_k`**, under the two open conditions that hold at the point. -/
theorem crossDist_eq_side {a b : t.HypDouble} {k : Fin 3}
    (hO1 : ∀ l, l ≠ k → -minkB (t.fold a) (t.σ k (t.fold b)) < -minkB (t.fold a) (t.σ l (t.fold b)))
    (hO2 : ∀ l, l ≠ k → 0 < minkB (t.n l) (t.σ k (t.fold b))) :
    t.crossDist a b = hDist (t.fold a) (t.σ k (t.fold b)) := by
  have hz := t.fold_mem_T a
  have hw := t.fold_σ_minkQ k b
  have hw1 := t.fold_σ_fst_pos k b
  refine le_antisymm (t.crossDist_le_of_arc a b k fun s hs h0 => ?_) ?_
  · refine ⟨minkQ_hArc hz.1 hz.2.1 hw hw1 s, hArc_fst_pos hz.1 hz.2.1 hw hw1 hs, fun l => ?_⟩
    by_cases hl : l = k
    · subst hl; rw [h0]
    · exact minkB_hArc_nonneg hz.1 hz.2.1 hw hw1 (hz.2.2 l) (hO2 l hl).le hs
  · obtain ⟨j, hj⟩ := t.exists_hDist_σ_le_crossDist a b
    by_cases hjk : j = k
    · subst hjk; exact hj
    · refine le_trans (hDist_le_hDist ?_ (hO1 j hjk).le) hj
      linarith [one_le_neg_minkB hz.1 hz.2.1 hw hw1]

/-- **Off the vertices the distance of the double is, near each point, the hyperbolic distance
read through the local developing map `devK k`** (`k` the side through the point, if it lies on
the circle `s = 0`). -/
theorem exists_nhds_doubleDist_devK {y₀ : t.HypDouble} (hy : y₀ ∉ range t.vertex) {k : Fin 3}
    (hk : t.height y₀ ≠ 0 ∨ minkB (t.n k) (t.fold y₀) = 0) :
    ∃ V ∈ 𝓝 y₀, ∀ a ∈ V, ∀ b ∈ V, t.doubleDist a b = hDist (t.devK k a) (t.devK k b) := by
  rcases lt_trichotomy (t.height y₀) 0 with hneg | hzero | hpos
  · refine ⟨{y | t.height y < 0}, (isOpen_lt t.continuous_height continuous_const).mem_nhds hneg,
      fun a ha b hb => ?_⟩
    have ha' : t.height a < 0 := ha
    have hb' : t.height b < 0 := hb
    rw [t.doubleDist_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha'.le hb'.le),
      t.devK_of_neg k ha', t.devK_of_neg k hb', hDist_σ]
  · have hk' : minkB (t.n k) (t.fold y₀) = 0 := hk.resolve_left (not_not.2 hzero)
    have hev : ∀ᶠ q in 𝓝 (y₀, y₀), ∀ l, l ≠ k →
        (-minkB (t.fold q.1) (t.σ k (t.fold q.2)) < -minkB (t.fold q.1) (t.σ l (t.fold q.2)) ∧
          0 < minkB (t.n l) (t.σ k (t.fold q.2))) := by
      rw [Filter.eventually_all]
      intro l
      by_cases hl : l = k
      · exact Filter.Eventually.of_forall fun _ h => absurd hl h
      have hp := t.minkB_n_fold_pos hy hk' hl
      have hσ : t.σ k (t.fold y₀) = t.fold y₀ := t.σ_of_minkB_eq_zero k hk'
      have c1 := (t.continuous_minkB_fold_σ k).neg
      have c2 := (t.continuous_minkB_fold_σ l).neg
      have e1 : (-minkB (t.fold (y₀, y₀).1) (t.σ k (t.fold (y₀, y₀).2))) <
          -minkB (t.fold (y₀, y₀).1) (t.σ l (t.fold (y₀, y₀).2)) := by
        simp only
        rw [hσ, t.neg_minkB_σ_self l (t.fold_minkQ y₀), ← minkQ_eq_minkB, t.fold_minkQ]
        nlinarith
      have e2 : 0 < minkB (t.n l) (t.σ k (t.fold (y₀, y₀).2)) := by
        simp only; rw [hσ]; exact hp
      filter_upwards [c1.continuousAt.eventually_lt c2.continuousAt e1,
        (t.continuous_minkB_n_σ_fold l k).continuousAt.eventually (lt_mem_nhds e2)] with q h1 h2
      exact fun _ => ⟨h1, h2⟩
    obtain ⟨V, hV, hVV⟩ := exists_nhds_forall_pair (P := fun a b => ∀ l, l ≠ k →
        (-minkB (t.fold a) (t.σ k (t.fold b)) < -minkB (t.fold a) (t.σ l (t.fold b)) ∧
          0 < minkB (t.n l) (t.σ k (t.fold b)))) hev
    refine ⟨V, hV, fun a ha b hb => ?_⟩
    have side : ∀ a ∈ V, ∀ b ∈ V, 0 ≤ t.height a → t.height b < 0 →
        t.doubleDist a b = hDist (t.devK k a) (t.devK k b) := fun a ha b hb h1 h2 => by
      rw [t.doubleDist_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 h2.le), t.devK_of_nonneg k h1,
        t.devK_of_neg k h2]
      exact t.crossDist_eq_side (fun l hl => (hVV a ha b hb l hl).1)
        (fun l hl => (hVV a ha b hb l hl).2)
    rcases le_or_gt 0 (t.height a) with h1 | h1 <;> rcases le_or_gt 0 (t.height b) with h2 | h2
    · rw [t.doubleDist_of_nonneg (mul_nonneg h1 h2), t.devK_of_nonneg k h1, t.devK_of_nonneg k h2]
    · exact side a ha b hb h1 h2
    · rw [t.doubleDist_comm, side b hb a ha h2 h1, hDist_comm]
    · rw [t.doubleDist_of_nonneg (mul_nonneg_of_nonpos_of_nonpos h1.le h2.le),
        t.devK_of_neg k h1, t.devK_of_neg k h2, hDist_σ]
  · refine ⟨{y | 0 < t.height y}, (isOpen_lt continuous_const t.continuous_height).mem_nhds hpos,
      fun a ha b hb => ?_⟩
    have ha' : 0 < t.height a := ha
    have hb' : 0 < t.height b := hb
    rw [t.doubleDist_of_nonneg (mul_nonneg ha'.le hb'.le), t.devK_of_nonneg k ha'.le,
      t.devK_of_nonneg k hb'.le]

end OffVertex

/-! ## 4. Plane trigonometry -/

section Trig

/-- **The crossing of a chord with the bisecting ray**: for `A, B ≥ 0`, two directions
`θ₁ ∈ [0, π)` and `θ₂ ∈ (−π, 0]` at most `π` apart, if `A e^{iθ₁} + B e^{iθ₂}` is real then it is
`≥ 0` (the chord crosses the ray of angle `0`, not the opposite ray). -/
theorem chord_re_nonneg {A B θ₁ θ₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : 0 ≤ θ₁) (h1' : θ₁ < π)
    (h2 : -π < θ₂) (h2' : θ₂ ≤ 0) (h12 : θ₁ - θ₂ ≤ π)
    (h : A * Real.sin θ₁ + B * Real.sin θ₂ = 0) : 0 ≤ A * Real.cos θ₁ + B * Real.cos θ₂ := by
  have hs : 0 ≤ Real.sin (θ₁ - θ₂) := sin_nonneg_of_nonneg_of_le_pi (by linarith) h12
  have e1 : (A * Real.cos θ₁ + B * Real.cos θ₂) * Real.sin θ₁ = B * Real.sin (θ₁ - θ₂) := by
    rw [Real.sin_sub]; linear_combination (Real.cos θ₁) * h
  have e2 : (A * Real.cos θ₁ + B * Real.cos θ₂) * (-Real.sin θ₂) = A * Real.sin (θ₁ - θ₂) := by
    rw [Real.sin_sub]; linear_combination (-Real.cos θ₂) * h
  rcases h1.lt_or_eq with h1p | h10
  · have hsin := Real.sin_pos_of_pos_of_lt_pi h1p h1'
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hsin, mul_nonneg hB hs]
  · rcases h2'.lt_or_eq with h2n | h20
    · have hsin := sin_neg_of_neg_of_neg_pi_lt h2n h2
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg (neg_pos.2 hsin), mul_nonneg hA hs]
    · rw [← h10, h20, Real.cos_zero]; linarith

/-- **`cos w ≤ cos u` when `u + w = 2α`, `0 ≤ u ≤ α < π`.** -/
theorem cos_le_cos_of_add_eq {u w α : ℝ} (hu : 0 ≤ u) (huα : u ≤ α) (hα : α < π)
    (hsum : u + w = 2 * α) : Real.cos w ≤ Real.cos u := by
  have hα0 : 0 ≤ α := hu.trans huα
  have e : Real.cos u - Real.cos w = 2 * Real.sin α * Real.sin (α - u) := by
    rw [Real.cos_sub_cos, show (u + w) / 2 = α by linarith, show (u - w) / 2 = -(α - u) by linarith,
      Real.sin_neg]
    ring
  have h1 : 0 ≤ Real.sin α := sin_nonneg_of_nonneg_of_le_pi hα0 hα.le
  have h2 : 0 ≤ Real.sin (α - u) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [mul_nonneg h1 h2]

end Trig

/-! ## 5. At a vertex: the distance is the distance of the cone `HypPlaneCone (2α_i)` -/

section Vertex

variable (t : HypTriangle)

/-- `ex` of `r e^{iμ}` in coordinates. -/
theorem ex_polar {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) :
    ex ((r : ℂ) * Complex.exp ((μ : ℂ) * Complex.I)) =
      mink3 (cosh r) (sinh r * Real.cos μ) (sinh r * Real.sin μ) := by
  rcases hr.lt_or_eq with hr | hr
  · have hn : ‖(r : ℂ) * Complex.exp ((μ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]
    apply mink3_ext
    · rw [ex_fst, hn]; rfl
    · apply mul_left_cancel₀ hr.ne'
      have := norm_mul_ex_re ((r : ℂ) * Complex.exp ((μ : ℂ) * Complex.I))
      rw [hn, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
      rw [this, mink3_snd_zero]; ring
    · apply mul_left_cancel₀ hr.ne'
      have := norm_mul_ex_im ((r : ℂ) * Complex.exp ((μ : ℂ) * Complex.I))
      rw [hn, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
      rw [this, mink3_snd_one]; ring
  · subst hr
    simp

theorem W_eq (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ : ℝ) :
    t.W i x μ = t.R i (mink3 (cosh (HypPlaneCone.rad x)) (sinh (HypPlaneCone.rad x) * Real.cos μ)
      (sinh (HypPlaneCone.rad x) * Real.sin μ)) := by
  rw [W, ex_polar (HypPlaneCone.rad_nonneg x)]

theorem minkQ_W (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ : ℝ) :
    Causal.Flat.minkQ (t.W i x μ) = -1 := by
  rw [W, lorentz.minkQ_apply (t.R_mem i), minkQ_ex]

theorem W_fst_pos (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ : ℝ) : 0 < (t.W i x μ).1 :=
  (lorentz.isFutureTimelike_apply (t.R_mem i) (ex_isFutureTimelike _)).1

theorem minkB_n_add_two_W (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ : ℝ) :
    minkB (t.n (i + 2)) (t.W i x μ) = sinh (HypPlaneCone.rad x) * Real.sin μ := by
  rw [W_eq, minkB_n_add_two_R, mink3_snd_one]

theorem minkB_n_add_one_W (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ : ℝ) :
    minkB (t.n (i + 1)) (t.W i x μ) = Real.sin (t.α i) * (sinh (HypPlaneCone.rad x) * Real.cos μ) -
      Real.cos (t.α i) * (sinh (HypPlaneCone.rad x) * Real.sin μ) := by
  rw [W_eq, minkB_n_add_one_R, mink3_snd_zero, mink3_snd_one]

/-- **The law of cosines in polar coordinates at `v_i`.** -/
theorem hDist_W (i : Fin 3) (x x' : HypPlaneCone (2 * t.α i)) (μ ν : ℝ) :
    hDist (t.W i x μ) (t.W i x' ν) =
      hypLaw (HypPlaneCone.rad x) (HypPlaneCone.rad x') (μ - ν) := by
  rw [W_eq, W_eq, hDist_lorentz (t.R_mem i), hDist, hypLaw, minkB_coords]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  congr 1
  rw [Real.cos_sub]; ring

theorem W_of_rad_eq_zero (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hr : HypPlaneCone.rad x = 0)
    (μ : ℝ) : t.W i x μ = t.v i := by
  rw [W, hr]; simp [t.R_et]

theorem fold_vertex_eq_W (i : Fin 3) {x : HypPlaneCone (2 * t.α i)}
    (hr : HypPlaneCone.rad x = 0) (μ : ℝ) :
    t.fold (t.Φ i x) = t.W i x μ ∧ t.height (t.Φ i x) = 0 := by
  have hxa : x = HypPlaneCone.apex := HypPlaneCone.rad_eq_zero.1 hr
  have e : t.Φ i x = t.vertex i := by rw [hxa, Φ_apex]
  rw [e, t.fold_vertex, t.W_of_rad_eq_zero i hr]
  exact ⟨rfl, t.height_vertex i⟩

/-- **(P1), every radius**: on `μ ∈ [0, α_i]` the fold of `Φ_i x` is `W μ`, on the closed upper
copy. -/
theorem fold_Φ_up (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source) {μ : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x) (h0 : 0 ≤ μ)
    (h1 : μ ≤ t.α i) : t.fold (t.Φ i x) = t.W i x μ ∧ 0 ≤ t.height (t.Φ i x) := by
  rcases (HypPlaneCone.rad_nonneg x).lt_or_eq with hr | hr
  · obtain ⟨e, h⟩ := t.W_up i hx hr hμ h0 h1
    exact ⟨e.symm, h⟩
  · obtain ⟨e, h⟩ := t.fold_vertex_eq_W i hr.symm μ
    exact ⟨e, h.ge⟩

/-- **(P2), every radius**: on `μ ∈ [−α_i, 0]` the fold of `Φ_i x` is `σ_{i+2} (W μ)`, on the closed
lower copy when `μ > −α_i`. -/
theorem fold_Φ_down (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source) {μ : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x) (h0 : -t.α i < μ)
    (h1 : μ ≤ 0) : t.fold (t.Φ i x) = t.σ (i + 2) (t.W i x μ) ∧ t.height (t.Φ i x) ≤ 0 := by
  rcases (HypPlaneCone.rad_nonneg x).lt_or_eq with hr | hr
  · obtain ⟨e, h⟩ := t.W_down i hx hr hμ h0.le h1
    refine ⟨by rw [e, σ_σ], ?_⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact (h h0 h1).le
    · refine (t.height_Φ_eq_zero i hx ?_).le
      rw [polarHomeo_eq_of_lift hμ, im_exp_lift, h1, mul_zero, zero_div, Real.sin_zero, mul_zero]
  · obtain ⟨e, h⟩ := t.fold_vertex_eq_W i hr.symm μ
    refine ⟨?_, h.le⟩
    rw [e, t.W_of_rad_eq_zero i hr.symm, t.σ_of_minkB_eq_zero _ (t.v_orth₂ i)]

/-- **(P3), every radius**: on `μ ∈ [−α_i, 0]` the fold of `Φ_i x` is `σ_{i+1} (W (μ + 2α_i))`. -/
theorem fold_Φ_across (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source)
    {μ : ℝ} (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x) (h0 : -t.α i ≤ μ)
    (h1 : μ ≤ 0) : t.fold (t.Φ i x) = t.σ (i + 1) (t.W i x (μ + 2 * t.α i)) := by
  rcases (HypPlaneCone.rad_nonneg x).lt_or_eq with hr | hr
  · have hμ' : (((μ + 2 * t.α i : ℝ)) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, hμ]
    obtain ⟨e, -⟩ := t.W_across i hx hr hμ' (by linarith) (by linarith)
    rw [e, σ_σ]
  · obtain ⟨e, -⟩ := t.fold_vertex_eq_W i hr.symm μ
    rw [e, t.W_of_rad_eq_zero i hr.symm, t.W_of_rad_eq_zero i hr.symm,
      t.σ_of_minkB_eq_zero _ (t.v_orth₁ i)]

/-- A lift of the direction in `]−α_i, α_i]`. -/
theorem exists_dirOf_lift (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) :
    ∃ μ ∈ Ioc (-t.α i) (t.α i), ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x := by
  have h := (AddCircle.equivIoc (2 * t.α i) (-t.α i) (HypPlaneCone.dirOf x)).2
  exact ⟨_, ⟨h.1, by linarith [h.2]⟩, AddCircle.coe_equivIoc⟩

/-- **The distance of the cone in polar coordinates**, the apex included. -/
theorem dist_cone_eq {β : ℝ} (x x' : HypPlaneCone β) :
    dist x x' = hypLaw (HypPlaneCone.rad x) (HypPlaneCone.rad x')
      (angDist (HypPlaneCone.dirOf x) (HypPlaneCone.dirOf x')) := by
  by_cases hx : HypPlaneCone.rad x = 0
  · rw [hx, hypLaw_zero_left, abs_of_nonneg (HypPlaneCone.rad_nonneg x'),
      HypPlaneCone.rad_eq_zero.1 hx]
    rfl
  by_cases hx' : HypPlaneCone.rad x' = 0
  · rw [hx', hypLaw_comm, hypLaw_zero_left, abs_of_nonneg (HypPlaneCone.rad_nonneg x),
      HypPlaneCone.rad_eq_zero.1 hx', dist_comm]
    rfl
  have hp := (HypPlaneCone.rad_nonneg x).lt_of_ne (Ne.symm hx)
  have hp' := (HypPlaneCone.rad_nonneg x').lt_of_ne (Ne.symm hx')
  conv_lhs => rw [← HypPlaneCone.mk_rad_dirOf hp, ← HypPlaneCone.mk_rad_dirOf hp']
  rw [HypPlaneCone.dist_mk, HypPlaneConePoint.dist_def]

/-- **The distance of the cone at `v_i` through two lifts**: the law of cosines with the angle the
norm of `μ − ν` on the circle of length `2α_i` (which is `≤ α_i < π`). -/
theorem dist_cone_lift (i : Fin 3) {x x' : HypPlaneCone (2 * t.α i)} {μ ν : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x)
    (hν : ((ν : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x') :
    dist x x' = hypLaw (HypPlaneCone.rad x) (HypPlaneCone.rad x')
      ‖(((μ - ν : ℝ)) : AddCircle (2 * t.α i))‖ := by
  rw [dist_cone_eq, angDist, ← hμ, ← hν, ← AddCircle.coe_sub]
  congr 1
  refine min_eq_left ?_
  have h := AddCircle.norm_le_half_period (p := 2 * t.α i) (x := (((μ - ν : ℝ)) : AddCircle _))
    (by have := t.α_pos i; positivity)
  rw [abs_of_pos (by have := t.α_pos i; positivity)] at h
  linarith [t.α_lt_pi i]

theorem norm_coe_of_abs_le (i : Fin 3) {d : ℝ} (hd : |d| ≤ t.α i) :
    ‖((d : ℝ) : AddCircle (2 * t.α i))‖ = |d| := by
  have hα := t.α_pos i
  have h2 : (0 : ℝ) < 2 * t.α i := by positivity
  refine (AddCircle.norm_coe_eq_abs_iff (2 * t.α i) h2.ne').2 ?_
  rw [abs_of_pos h2]; linarith

theorem norm_coe_of_ge (i : Fin 3) {d : ℝ} (h1 : t.α i ≤ d) (h2 : d ≤ 2 * t.α i) :
    ‖((d : ℝ) : AddCircle (2 * t.α i))‖ = 2 * t.α i - d := by
  have e : ((d : ℝ) : AddCircle (2 * t.α i)) = ((d - 2 * t.α i : ℝ) : AddCircle (2 * t.α i)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  rw [e, t.norm_coe_of_abs_le i (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos
    (by linarith)]
  ring

/-- **The two sheets at `v_i`**: for `a` at angle `μ_a ∈ ]0, α_i]` and `b` at angle
`μ_b ∈ ]−α_i, 0[`, under three open conditions holding at `(v_i, v_i)`, the distance of the double
is the cone distance: the shorter of the two unfoldings across `e_{i+2}` (angle `μ_a − μ_b`) and
across `e_{i+1}` (angle `2α_i − (μ_a − μ_b)`). -/
theorem doubleDist_vertex_cross (i : Fin 3) {a b : t.HypDouble} (ha : a ∈ t.Uv i)
    (hb : b ∈ t.Uv i)
    (hC1 : -minkB (t.fold a) (t.σ (i + 2) (t.fold b)) ≤ -minkB (t.fold a) (t.σ i (t.fold b)))
    (hC2 : 0 < minkB (t.n i) (t.σ (i + 2) (t.fold b)))
    (hC3 : 0 < minkB (t.n i) (t.σ (i + 1) (t.fold b))) {μa μb : ℝ}
    (hμa : ((μa : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf ((t.Φ i).symm a))
    (hμb : ((μb : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf ((t.Φ i).symm b))
    (ha0 : 0 < μa) (ha1 : μa ≤ t.α i) (hb0 : -t.α i < μb) (hb1 : μb < 0) :
    t.doubleDist a b = dist ((t.Φ i).symm a) ((t.Φ i).symm b) := by
  have hα := t.α_pos i
  have hαπ := t.α_lt_pi i
  have hta : a ∈ (t.Φ i).target := by rw [Φ_target]; exact ha
  have htb : b ∈ (t.Φ i).target := by rw [Φ_target]; exact hb
  set x := (t.Φ i).symm a with hxdef
  set x' := (t.Φ i).symm b with hx'def
  have hx : x ∈ (t.Φ i).source := (t.Φ i).map_target hta
  have hx' : x' ∈ (t.Φ i).source := (t.Φ i).map_target htb
  have hΦx : t.Φ i x = a := (t.Φ i).right_inv hta
  have hΦx' : t.Φ i x' = b := (t.Φ i).right_inv htb
  obtain ⟨hfa, hha⟩ := t.fold_Φ_up i hx hμa ha0.le ha1
  obtain ⟨hfb, hhb⟩ := t.fold_Φ_down i hx' hμb hb0 hb1.le
  have hfb' := t.fold_Φ_across i hx' hμb hb0.le hb1.le
  rw [hΦx] at hfa hha
  rw [hΦx'] at hfb hhb hfb'
  rw [t.doubleDist_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hha hhb)]
  have e2 : t.σ (i + 2) (t.fold b) = t.W i x' μb := by rw [hfb, σ_σ]
  have e1 : t.σ (i + 1) (t.fold b) = t.W i x' (μb + 2 * t.α i) := by rw [hfb', σ_σ]
  set r := HypPlaneCone.rad x with hr
  set r' := HypPlaneCone.rad x' with hr'
  have hr0 : 0 ≤ r := HypPlaneCone.rad_nonneg x
  have hr0' : 0 ≤ r' := HypPlaneCone.rad_nonneg x'
  have hss : 0 ≤ sinh r * sinh r' := mul_nonneg (sinh_nonneg_iff.2 hr0) (sinh_nonneg_iff.2 hr0')
  set d := μa - μb with hd
  have hdist := t.dist_cone_lift i hμa hμb
  rw [← hd] at hdist
  have L2 : hDist (t.fold a) (t.σ (i + 2) (t.fold b)) = hypLaw r r' d := by
    rw [e2, hfa, hDist_W]
  have L1 : hDist (t.fold a) (t.σ (i + 1) (t.fold b)) = hypLaw r r' (2 * t.α i - d) := by
    rw [e1, hfa, hDist_W, ← hypLaw_neg]; congr 1; rw [hd]; ring
  -- the angle of the cone, and the comparison of the two unfoldings
  obtain ⟨N, hN, hNd, hNd'⟩ : ∃ N, ‖((d : ℝ) : AddCircle (2 * t.α i))‖ = N ∧
      Real.cos d ≤ Real.cos N ∧ Real.cos (2 * t.α i - d) ≤ Real.cos N := by
    rcases le_or_gt d (t.α i) with hdα | hdα
    · refine ⟨d, ?_, le_rfl, cos_le_cos_of_add_eq (by linarith) hdα hαπ (by ring)⟩
      rw [t.norm_coe_of_abs_le i (by rw [abs_le]; constructor <;> linarith), abs_of_pos
        (by linarith)]
    · refine ⟨2 * t.α i - d, t.norm_coe_of_ge i hdα.le (by linarith),
        cos_le_cos_of_add_eq (by linarith) (by linarith) hαπ (by ring), le_rfl⟩
  rw [hN] at hdist
  have hlaw : ∀ c, Real.cos c ≤ Real.cos N → hypLaw r r' N ≤ hypLaw r r' c := fun c hc => by
    rw [hypLaw_le_hypLaw_iff]; nlinarith
  rw [hdist]
  have hz := t.fold_mem_T a
  refine le_antisymm ?_ ?_
  · -- the upper bound: the arc across the nearer side
    have hW1 := t.minkQ_W i x μa
    have hW2 := t.W_fst_pos i x μa
    rcases le_or_gt d (t.α i) with hdα | hdα
    · have hNe : N = d := by
        rw [← hN, t.norm_coe_of_abs_le i (by rw [abs_le]; constructor <;> linarith),
          abs_of_pos (by linarith)]
      rw [hNe, ← L2]
      refine t.crossDist_le_of_arc a b (i + 2) fun s hs h0 => ?_
      rw [e2, hfa] at h0 ⊢
      have hw1 := t.minkQ_W i x' μb
      have hw2 := t.W_fst_pos i x' μb
      refine ⟨minkQ_hArc hW1 hW2 hw1 hw2 s, hArc_fst_pos hW1 hW2 hw1 hw2 hs, fun l => ?_⟩
      rcases SphTriangle.fin3_cases i l with rfl | rfl | rfl
      · refine minkB_hArc_nonneg hW1 hW2 hw1 hw2 ?_ ?_ hs
        · rw [← hfa]; exact ha.le
        · rw [← e2]; exact hC2.le
      · obtain ⟨c₁, c₂, hc₁, hc₂, hp⟩ := exists_hArc_comb hW1 hW2 hw1 hw2 hs
        rw [hp] at h0 ⊢
        simp only [minkB_add_right, minkB_smul_right, minkB_n_add_two_W, minkB_n_add_one_W] at h0 ⊢
        have hX := chord_re_nonneg (A := c₁ * sinh r) (B := c₂ * sinh r')
          (mul_nonneg hc₁ (sinh_nonneg_iff.2 hr0)) (mul_nonneg hc₂ (sinh_nonneg_iff.2 hr0'))
          ha0.le (by linarith) (by linarith) hb1.le (by linarith) (by linear_combination h0)
        have key : c₁ * (Real.sin (t.α i) * (sinh r * Real.cos μa) -
              Real.cos (t.α i) * (sinh r * Real.sin μa)) +
            c₂ * (Real.sin (t.α i) * (sinh r' * Real.cos μb) -
              Real.cos (t.α i) * (sinh r' * Real.sin μb)) =
            Real.sin (t.α i) * (c₁ * sinh r * Real.cos μa + c₂ * sinh r' * Real.cos μb) -
              Real.cos (t.α i) * (c₁ * (sinh r * Real.sin μa) + c₂ * (sinh r' * Real.sin μb)) := by
          ring
        rw [key, h0, mul_zero, sub_zero]
        exact mul_nonneg (t.sin_pos i).le hX
      · rw [h0]
    · have hNe : N = 2 * t.α i - d := by rw [← hN, t.norm_coe_of_ge i hdα.le (by linarith)]
      rw [hNe, ← L1]
      refine t.crossDist_le_of_arc a b (i + 1) fun s hs h0 => ?_
      rw [e1, hfa] at h0 ⊢
      have hw1 := t.minkQ_W i x' (μb + 2 * t.α i)
      have hw2 := t.W_fst_pos i x' (μb + 2 * t.α i)
      refine ⟨minkQ_hArc hW1 hW2 hw1 hw2 s, hArc_fst_pos hW1 hW2 hw1 hw2 hs, fun l => ?_⟩
      rcases SphTriangle.fin3_cases i l with rfl | rfl | rfl
      · refine minkB_hArc_nonneg hW1 hW2 hw1 hw2 ?_ ?_ hs
        · rw [← hfa]; exact ha.le
        · rw [← e1]; exact hC3.le
      · rw [h0]
      · obtain ⟨c₁, c₂, hc₁, hc₂, hp⟩ := exists_hArc_comb hW1 hW2 hw1 hw2 hs
        rw [hp] at h0 ⊢
        simp only [minkB_add_right, minkB_smul_right, minkB_n_add_two_W, minkB_n_add_one_W] at h0 ⊢
        set ν := μb + 2 * t.α i with hν
        have hX := chord_re_nonneg (A := c₁ * sinh r) (B := c₂ * sinh r')
          (θ₁ := t.α i - μa) (θ₂ := t.α i - ν)
          (mul_nonneg hc₁ (sinh_nonneg_iff.2 hr0)) (mul_nonneg hc₂ (sinh_nonneg_iff.2 hr0'))
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by rw [Real.sin_sub, Real.sin_sub]; linear_combination h0)
        rw [Real.cos_sub, Real.cos_sub] at hX
        have hsc := Real.sin_sq_add_cos_sq (t.α i)
        have key : c₁ * (sinh r * Real.sin μa) + c₂ * (sinh r' * Real.sin ν) =
            Real.sin (t.α i) * (c₁ * sinh r * (Real.cos (t.α i) * Real.cos μa +
                Real.sin (t.α i) * Real.sin μa) +
              c₂ * sinh r' * (Real.cos (t.α i) * Real.cos ν + Real.sin (t.α i) * Real.sin ν)) -
            Real.cos (t.α i) * (c₁ * (Real.sin (t.α i) * (sinh r * Real.cos μa) -
                Real.cos (t.α i) * (sinh r * Real.sin μa)) +
              c₂ * (Real.sin (t.α i) * (sinh r' * Real.cos ν) -
                Real.cos (t.α i) * (sinh r' * Real.sin ν))) := by
          linear_combination (-(c₁ * (sinh r * Real.sin μa) + c₂ * (sinh r' * Real.sin ν))) * hsc
        rw [key, h0, mul_zero, sub_zero]
        exact mul_nonneg (t.sin_pos i).le hX
  · -- the lower bound: the minimum over the three sides
    obtain ⟨j, hj⟩ := t.exists_hDist_σ_le_crossDist a b
    rcases SphTriangle.fin3_cases i j with rfl | rfl | rfl
    · refine le_trans ?_ (le_trans (hDist_le_hDist ?_ hC1) hj)
      · rw [L2]; exact hlaw d hNd
      · linarith [one_le_neg_minkB hz.1 hz.2.1 (t.fold_σ_minkQ (j + 2) b)
          (t.fold_σ_fst_pos (j + 2) b)]
    · rw [L1] at hj; exact (hlaw _ hNd').trans hj
    · rw [L2] at hj; exact (hlaw _ hNd).trans hj

/-- **At the vertex `v_i` the distance of the double is the distance of the cone
`HypPlaneCone (2α_i)` read in the cone chart `Φ_i⁻¹`**, on a neighbourhood of `v_i`. -/
theorem exists_nhds_vertex (i : Fin 3) :
    ∃ V ∈ 𝓝 (t.vertex i), V ⊆ t.Uv i ∧
      ∀ a ∈ V, ∀ b ∈ V, t.doubleDist a b = dist ((t.Φ i).symm a) ((t.Φ i).symm b) := by
  have hα := t.α_pos i
  have hv := t.fold_vertex i
  have h2 : t.σ (i + 2) (t.v i) = t.v i := t.σ_of_minkB_eq_zero _ (t.v_orth₂ i)
  have h1 : t.σ (i + 1) (t.v i) = t.v i := t.σ_of_minkB_eq_zero _ (t.v_orth₁ i)
  have hev : ∀ᶠ q in 𝓝 (t.vertex i, t.vertex i),
      (-minkB (t.fold q.1) (t.σ (i + 2) (t.fold q.2)) < -minkB (t.fold q.1) (t.σ i (t.fold q.2)) ∧
        0 < minkB (t.n i) (t.σ (i + 2) (t.fold q.2))) ∧
        0 < minkB (t.n i) (t.σ (i + 1) (t.fold q.2)) := by
    have e1 : -minkB (t.fold (t.vertex i, t.vertex i).1)
          (t.σ (i + 2) (t.fold (t.vertex i, t.vertex i).2)) <
        -minkB (t.fold (t.vertex i, t.vertex i).1) (t.σ i (t.fold (t.vertex i, t.vertex i).2)) := by
      simp only
      rw [hv, h2, t.neg_minkB_σ_self i (t.v_unit i), ← minkQ_eq_minkB, t.v_unit]
      nlinarith [t.v_inside i]
    have e2 : 0 < minkB (t.n i) (t.σ (i + 2) (t.fold (t.vertex i, t.vertex i).2)) := by
      simp only; rw [hv, h2]; exact t.v_inside i
    have e3 : 0 < minkB (t.n i) (t.σ (i + 1) (t.fold (t.vertex i, t.vertex i).2)) := by
      simp only; rw [hv, h1]; exact t.v_inside i
    filter_upwards [(t.continuous_minkB_fold_σ (i + 2)).neg.continuousAt.eventually_lt
        (t.continuous_minkB_fold_σ i).neg.continuousAt e1,
      (t.continuous_minkB_n_σ_fold i (i + 2)).continuousAt.eventually (lt_mem_nhds e2),
      (t.continuous_minkB_n_σ_fold i (i + 1)).continuousAt.eventually (lt_mem_nhds e3)]
      with q q1 q2 q3
    exact ⟨⟨q1, q2⟩, q3⟩
  obtain ⟨V₀, hV₀, hVV⟩ := exists_nhds_forall_pair (P := fun a b =>
    (-minkB (t.fold a) (t.σ (i + 2) (t.fold b)) < -minkB (t.fold a) (t.σ i (t.fold b)) ∧
      0 < minkB (t.n i) (t.σ (i + 2) (t.fold b))) ∧
      0 < minkB (t.n i) (t.σ (i + 1) (t.fold b))) hev
  refine ⟨V₀ ∩ t.Uv i, inter_mem hV₀ ((t.isOpen_Uv i).mem_nhds ((t.vertex_mem_Uv_iff i i).2 rfl)),
    inter_subset_right, fun a ha b hb => ?_⟩
  have cross : ∀ a ∈ V₀ ∩ t.Uv i, ∀ b ∈ V₀ ∩ t.Uv i, ∀ μa μb : ℝ,
      ((μa : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf ((t.Φ i).symm a) →
      ((μb : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf ((t.Φ i).symm b) →
      0 < μa → μa ≤ t.α i → -t.α i < μb → μb < 0 →
        t.doubleDist a b = dist ((t.Φ i).symm a) ((t.Φ i).symm b) :=
    fun a ha b hb μa μb hμa hμb ha0 ha1 hb0 hb1 =>
      t.doubleDist_vertex_cross i ha.2 hb.2 (hVV a ha.1 b hb.1).1.1.le (hVV a ha.1 b hb.1).1.2
        (hVV a ha.1 b hb.1).2 hμa hμb ha0 ha1 hb0 hb1
  have hta : a ∈ (t.Φ i).target := by rw [Φ_target]; exact ha.2
  have htb : b ∈ (t.Φ i).target := by rw [Φ_target]; exact hb.2
  have hx : (t.Φ i).symm a ∈ (t.Φ i).source := (t.Φ i).map_target hta
  have hx' : (t.Φ i).symm b ∈ (t.Φ i).source := (t.Φ i).map_target htb
  have hΦx : t.Φ i ((t.Φ i).symm a) = a := (t.Φ i).right_inv hta
  have hΦx' : t.Φ i ((t.Φ i).symm b) = b := (t.Φ i).right_inv htb
  obtain ⟨μa, ⟨ha0, ha1⟩, hμa⟩ := t.exists_dirOf_lift i ((t.Φ i).symm a)
  obtain ⟨μb, ⟨hb0, hb1⟩, hμb⟩ := t.exists_dirOf_lift i ((t.Φ i).symm b)
  have same : |μa - μb| ≤ t.α i →
      t.doubleDist a b = hDist (t.W i ((t.Φ i).symm a) μa) (t.W i ((t.Φ i).symm b) μb) →
      t.doubleDist a b = dist ((t.Φ i).symm a) ((t.Φ i).symm b) := fun hab e => by
    rw [e, hDist_W, t.dist_cone_lift i hμa hμb, t.norm_coe_of_abs_le i hab, hypLaw_abs]
  rcases le_or_gt 0 μa with hpa | hna <;> rcases le_or_gt 0 μb with hpb | hnb
  · -- one closed upper sheet
    obtain ⟨fa, ha'⟩ := t.fold_Φ_up i hx hμa hpa ha1
    obtain ⟨fb, hb'⟩ := t.fold_Φ_up i hx' hμb hpb hb1
    rw [hΦx] at fa ha'
    rw [hΦx'] at fb hb'
    refine same (by rw [abs_le]; constructor <;> linarith) ?_
    rw [t.doubleDist_of_nonneg (mul_nonneg ha' hb'), fa, fb]
  · rcases hpa.lt_or_eq with hpa | hpa
    · exact cross a ha b hb μa μb hμa hμb hpa ha1 hb0 hnb
    · -- one closed lower sheet
      obtain ⟨fa, ha'⟩ := t.fold_Φ_down i hx hμa ha0 hpa.ge
      obtain ⟨fb, hb'⟩ := t.fold_Φ_down i hx' hμb hb0 hnb.le
      rw [hΦx] at fa ha'
      rw [hΦx'] at fb hb'
      refine same (by rw [abs_le]; constructor <;> linarith) ?_
      rw [t.doubleDist_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha' hb'), fa, fb, hDist_σ]
  · rcases hpb.lt_or_eq with hpb | hpb
    · rw [t.doubleDist_comm, dist_comm]
      exact cross b hb a ha μb μa hμb hμa hpb hb1 ha0 hna
    · obtain ⟨fa, ha'⟩ := t.fold_Φ_down i hx hμa ha0 hna.le
      obtain ⟨fb, hb'⟩ := t.fold_Φ_down i hx' hμb hb0 hpb.ge
      rw [hΦx] at fa ha'
      rw [hΦx'] at fb hb'
      refine same (by rw [abs_le]; constructor <;> linarith) ?_
      rw [t.doubleDist_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha' hb'), fa, fb, hDist_σ]
  · obtain ⟨fa, ha'⟩ := t.fold_Φ_down i hx hμa ha0 hna.le
    obtain ⟨fb, hb'⟩ := t.fold_Φ_down i hx' hμb hb0 hnb.le
    rw [hΦx] at fa ha'
    rw [hΦx'] at fb hb'
    refine same (by rw [abs_le]; constructor <;> linarith) ?_
    rw [t.doubleDist_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha' hb'), fa, fb, hDist_σ]

end Vertex

/-! ## 6. The cone metric of record -/

section ConeMetric

variable (t : HypTriangle)

/-- **The distance of the double is a cone metric of record** (`IsConeMetric`, the DEC-84 pattern):
off the vertices, near each point, it is the distance `hypSnDist` of `S_n` read in an atlas chart;
at each vertex `v_i`, near it, it is the distance of `HypPlaneCone (2α_i)` read in the cone chart
`Φ_i⁻¹`. -/
theorem isConeMetric : t.coneStructure.IsConeMetric := by
  intro y₀
  by_cases hy : y₀ ∈ range t.vertex
  · obtain ⟨i, rfl⟩ := hy
    obtain ⟨V, hV, hVU, hVd⟩ := t.exists_nhds_vertex i
    refine ⟨V, hV, Or.inr ⟨2 * t.α i, inferInstance, (t.Φ i).symm, ?_, t.isIso_Φ_symm i, hVd⟩⟩
    rw [OpenPartialHomeomorph.symm_source, Φ_target]; exact hVU
  · have hs : y₀ ∈ support t.atlas := by rw [t.support_atlas]; exact hy
    rw [mem_support] at hs
    obtain ⟨e, he, hye⟩ := hs
    obtain ⟨k, hk⟩ := t.exists_dev_index y₀
    obtain ⟨i, φ₀, δ, h1, h2, rfl⟩ := he
    obtain ⟨g, hg, hev⟩ := t.compare i h1 h2 hye k hk
    obtain ⟨V, hV, hVd⟩ := t.exists_nhds_doubleDist_devK hy hk
    refine ⟨V ∩ (t.atlasChart i φ₀ δ h1 h2).source ∩ {y | (t.atlasChart i φ₀ δ h1 h2 y : KAmb 2) =
        snEmb (g (t.devK k y))}, inter_mem (inter_mem hV
          ((t.atlasChart i φ₀ δ h1 h2).open_source.mem_nhds hye)) hev,
      Or.inl ⟨_, ⟨i, φ₀, δ, h1, h2, rfl⟩, fun y hy => hy.1.2, fun a ha b hb => ?_⟩⟩
    have hdev : ∀ y, Causal.Flat.minkQ (g (t.devK k y)) = -1 := fun y => by
      rw [lorentz.minkQ_apply hg]
      unfold devK
      split_ifs
      · exact t.fold_minkQ y
      · exact t.fold_σ_minkQ k y
    have ea : t.atlasChart i φ₀ δ h1 h2 a = hypSnPt (g (t.devK k a)) (hdev a) := Subtype.ext ha.2
    have eb : t.atlasChart i φ₀ δ h1 h2 b = hypSnPt (g (t.devK k b)) (hdev b) := Subtype.ext hb.2
    rw [ea, eb, hypSnDist_hypSnPt, hDist_lorentz hg, dist_eq_doubleDist]
    exact hVd a ha.1.1 b hb.1.1

end ConeMetric

/-! ## 7. `M(D(t))` is in the Cauchy class -/

section Cauchy

variable (t : HypTriangle)

theorem isCompact_level (c : ℝ) : IsCompact {x : ℝ × t.HypDouble | x.1 = c} := by
  have e : {x : ℝ × t.HypDouble | x.1 = c} = {c} ×ˢ (univ : Set t.HypDouble) := by
    ext x; simp
  rw [e]; exact isCompact_singleton.prod isCompact_univ

/-- **`M(D(t))` is a globally hyperbolic member of the Cauchy class with compact Cauchy slices
`≃ 𝕊²`**: the distance of the double is a cone metric of record; `M(D(t))` is a singular AdS
spacetime with three massive particles, globally hyperbolic in the sense of record, in the Cauchy
class with the static causality (globally hyperbolic in lean-causal's sense); every Causality of
record is the static one, causal and globally hyperbolic, every level `{s = c}` is a compact
Cauchy surface of record homeomorphic to `𝕊²`, and every point has a fundamental family of
cylindrical neighbourhoods. -/
theorem fuchsK_cauchyClass :
    t.coneStructure.IsConeMetric ∧
    IsSingularAdSSpacetime (ℝ × t.HypDouble) t.coneStructure.fuchsK ∧
    t.coneStructure.fuchsK.IsMassiveParticleStructure ∧
    t.coneStructure.fuchsK.sing = univ ×ˢ range t.vertex ∧
    t.coneStructure.fuchsK.IsGloballyHyperbolic ∧
    SingularChartStructure.cauchyExtensionTargets (ℝ × t.HypDouble) t.coneStructure.fuchsK
      (Causal.staticCausality t.HypDouble) ∧
    (Causal.staticCausality t.HypDouble).GloballyHyperbolic ∧
    ∀ C : Causal.Causality (ℝ × t.HypDouble),
      C.toPrecausality = t.coneStructure.fuchsK.precausality →
        C = Causal.staticCausality t.HypDouble ∧ C.IsCausal ∧ C.GloballyHyperbolic ∧
        (∀ c : ℝ, t.coneStructure.fuchsK.IsCauchySurfaceFor C {x | x.1 = c} ∧
          IsCompact {x : ℝ × t.HypDouble | x.1 = c} ∧
          Nonempty ({x : ℝ × t.HypDouble | x.1 = c} ≃ₜ Sph2)) ∧
        ∀ p : ℝ × t.HypDouble,
          (𝓝 p).HasBasis (t.coneStructure.fuchsK.IsCylindrical C t.HypDouble p) id := by
  have hM := t.isConeMetric
  obtain ⟨hS, -, -, -, -, hCaus, hGH, -, -⟩ :=
    t.coneStructure.spacetime_particle_corresponding_singular hM
  obtain ⟨hcet, hgh⟩ := t.coneStructure.fuchsK_cauchyExtensionTargets_of_proper hM
  refine ⟨hM, hS, t.fuchsK_isMassiveParticleStructure, t.fuchsK_sing, hGH, hcet, hgh,
    fun C hC => ?_⟩
  obtain ⟨e, hc, hcs⟩ := hCaus C hC
  exact ⟨e, hc, t.coneStructure.globallyHyperbolic_of_record hM hC,
    fun c => ⟨hcs c, t.isCompact_level c, ⟨(levelHomeomorph c).trans t.homeoSph2⟩⟩,
    fun p => (t.coneStructure.itemize_spacelike_slice_through_cauchy hM hC p).2.1⟩

end Cauchy

end HypTriangle

/-! ## 8. The closed cone spheres with three particles in the Cauchy class -/

/-- **A closed hyperbolic cone sphere with three cone points, with a cone metric of record, whose
spacetime is in the Cauchy class** (`bbsrem:easy_construct_singular_hyperbolic`, l.2232, read in
§ 7): for angles `α_i > 0` with `α_0 + α_1 + α_2 < π`, a proper geodesic metric space `S`
homeomorphic to `𝕊²` carries a hyperbolic cone structure of record with a compatible metric
(`IsConeMetric`), singular exactly at three distinct points of angles `2α_i`; `M(S)` is a massive
particle structure, globally hyperbolic, in the Cauchy class with the static causality, its levels
compact Cauchy surfaces. -/
theorem exists_hypConeStructure_double_cauchy (α : Fin 3 → ℝ) (hpos : ∀ i, 0 < α i)
    (hsum : α 0 + α 1 + α 2 < π) :
    ∃ (S : Type) (_ : MetricSpace S) (_ : ProperSpace S) (_ : Causal.GeodesicSpace S)
      (A : HypConeStructure S) (p : Fin 3 → S),
      Nonempty (S ≃ₜ Sph2) ∧ Injective p ∧ A.sing = range p ∧ A.IsConeMetric ∧
      (∀ i, ∃ (_ : Fact (0 < 2 * α i)) (φ : OpenPartialHomeomorph S (HypPlaneCone (2 * α i))),
        p i ∈ φ.source ∧ φ (p i) = HypPlaneCone.apex ∧
          A.toSingularChartStructure.IsIso (hypConeStructure (2 * α i)) φ) ∧
      IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧ A.fuchsK.IsMassiveParticleStructure ∧
      A.fuchsK.IsGloballyHyperbolic ∧
      SingularChartStructure.cauchyExtensionTargets (ℝ × S) A.fuchsK (Causal.staticCausality S) ∧
      (Causal.staticCausality S).GloballyHyperbolic ∧
      ∀ c : ℝ, A.fuchsK.IsCauchySurfaceFor (Causal.staticCausality S) {x | x.1 = c} ∧
        IsCompact {x : ℝ × S | x.1 = c} := by
  obtain ⟨t, rfl⟩ := exists_hypTriangle α hpos hsum
  obtain ⟨hM, hS, hmass, -, hGH, hcet, hgh, hC⟩ := t.fuchsK_cauchyClass
  have hrec := t.coneStructure.toPrecausality_staticCausality hM
  refine ⟨t.HypDouble, inferInstance, inferInstance, inferInstance, t.coneStructure, t.vertex,
    ⟨t.homeoSph2⟩, t.vertex_injective, rfl, hM,
    fun i => ⟨inferInstance, (t.Φ i).symm, t.isConePoint_vertex i⟩, hS, hmass, hGH, hcet, hgh,
    fun c => ⟨((hC _ hrec).2.2.2.1 c).1, t.isCompact_level c⟩⟩

/-- **The instance `α = (π/4, π/4, π/4)`**: three cone points of angle `π/2`, a cone metric of
record, and `M` in the Cauchy class. -/
theorem exists_hypConeStructure_double_cauchy_pi_div_four :
    ∃ t : HypTriangle, t.α = (fun _ => π / 4) ∧ t.coneStructure.IsConeMetric ∧
      SingularChartStructure.cauchyExtensionTargets (ℝ × t.HypDouble) t.coneStructure.fuchsK
        (Causal.staticCausality t.HypDouble) ∧
      t.coneStructure.fuchsK.IsGloballyHyperbolic ∧ t.coneStructure.fuchsK.IsMassiveParticleStructure ∧
      0 < dist (t.vertex 0) (t.vertex 1) := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨hM, -, hmass, -, hGH, hcet, -⟩ := t.fuchsK_cauchyClass
  exact ⟨t, ht, hM, hcet, hGH, hmass,
    dist_pos.2 fun h => absurd (t.vertex_injective h) (by decide)⟩

end GX
