import Causal.Remarks.SingularBTZMaximal.Rays
import Causal.BTZCauchyMaximal.Descent
import Causal.InextensiblePiece
import Causal.CompactJ
import Causal.CauchySliceOrder
import Causal.Remarks.SingularRowsDiamondPast

/-!
# When every extension of an open set of `E₀` is onto

Programme target `T-loc-singular-btz-cauchy-maximal` (layer 3), for the example of `BTZ_HAL_1.tex:1434`. No label is marked.

`X` is a singular flat spacetime mapped in `E₀` by `ι`, which keeps and reflects the causal order (`Dev`): an open, causally convex set of
`E₀`. Let `N` be an extension of `X`, and `z` a point of `N` outside `X`. A causal curve from `X` to `z` leaves `X` at some `z₁`, along a
monotone sequence `xₙ` of `X`.

* `Dev.false_of_descending`: `xₙ` decreasing. In `E₀`, either `xₙ` converges, and its limit is in `X`: then it is `z₁`; or its time tends
  to `-∞`. Then a complete vertical ray, run to the past, is above `z₁` and below one point, so converges in `N`: impossible
  (`no_regular_ray`).
* `Dev.false_of_ascending`: `xₙ` increasing, of bounded radius: the same with the axis (`no_axis_ray`).
* **`Dev.surjective_of_btz`**, **`Dev.surjective_of_cauchy`**: criteria for every BTZ-extension, or Cauchy extension, of `X` to be onto.
  For the second, the vertical line of `xₙ` meets the Cauchy surface in a fixed compact set.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG

namespace SingularBTZExample

universe u v

open SingularRowsSplitting

attribute [local instance] E0GX.singularGX

theorem isMassSpacetime_e0 : IsMassSpacetime (Ici 0) E0.causality :=
  SingularGeneral.isMassSpacetime_e0.1.mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl))

/-! ### Two estimates in `E₀` -/

/-- A point early enough, of radius at most `ρ < r(a)`, is before `a`. -/
theorem exists_le_of_early (ρ : ℝ) {a : E0} (hρ : ρ < E0.rad a) (s : ℝ) :
    ∃ m : ℝ, ∀ x : E0, E0.rad x ≤ ρ → x.1 ≤ m → E0.causality.le ⊤ x (tauFlow (-s) a) := by
  set K := ρ * E0.rad a * (2 * Real.pi) ^ 2 / (E0.rad a - ρ)
  have hd : 0 < E0.rad a - ρ := sub_pos.2 hρ
  refine ⟨a.1 - s - (E0.rad a + |K|) / 2, fun x hx hm ↦ E0.le_top_iff.2 (E0.le_iff_closed.2
    ⟨Complex.arg x.2, Complex.arg a.2, E0.polar_arg x, E0.polar_arg a, ?_⟩)⟩
  have h1 : (tauFlow (-s) a).1 = a.1 - s := (sub_eq_add_neg _ _).symm
  have h2 : E0.rad (tauFlow (-s) a) = E0.rad a := rfl
  rw [h1, h2]
  have hx0 := E0.rad_nonneg x
  have ha0 := E0.rad_nonneg a
  have hK := abs_nonneg K
  refine ⟨by linarith, hx.trans hρ.le, ?_⟩
  have hδ : (Complex.arg a.2 - Complex.arg x.2) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;>
      linarith [Complex.neg_pi_lt_arg a.2, Complex.arg_le_pi a.2, Complex.neg_pi_lt_arg x.2, Complex.arg_le_pi x.2]
  calc E0.rad x * E0.rad a * (Complex.arg a.2 - Complex.arg x.2) ^ 2
      ≤ ρ * E0.rad a * (2 * Real.pi) ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hx ha0) hδ (sq_nonneg _) (mul_nonneg (hx0.trans hx) ha0)
    _ = (E0.rad a - ρ) * K := by rw [mul_div_cancel₀ _ hd.ne']
    _ ≤ (E0.rad a - E0.rad x) * (2 * (a.1 - s - x.1) - (E0.rad a - E0.rad x)) := by
        refine (mul_le_mul_of_nonneg_left (le_abs_self K) hd.le).trans ?_
        exact mul_le_mul (by linarith) (by linarith) hK (by linarith)

/-- A monotone family of `E₀` of bounded time and radius has a limit. -/
theorem exists_limit_e0 {x : ℕ → E0} {m m' ρ : ℝ} (hm : ∀ n, m ≤ (x n).1 ∧ (x n).1 ≤ m' ∧ E0.rad (x n) ≤ ρ)
    (hx : (∀ i j, i ≤ j → E0.causality.le ⊤ (x i) (x j)) ∨ ∀ i j, i ≤ j → E0.causality.le ⊤ (x j) (x i)) :
    ∃ w, Tendsto x atTop (𝓝 w) := by
  have hK : IsCompact (Icc m m' ×ˢ Metric.closedBall (0 : ℂ) ρ) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hxK : ∀ᶠ n in atTop, x n ∈ Icc m m' ×ˢ Metric.closedBall (0 : ℂ) ρ := Eventually.of_forall fun n ↦
    ⟨⟨(hm n).1, (hm n).2.1⟩, by rw [mem_closedBall_zero_iff]; exact (hm n).2.2⟩
  have hle := Causality.CausallyCompact.isClosed_le isMassSpacetime_e0.tarentin E0.globallyHyperbolic.2
  rcases hx with hx | hx
  · obtain ⟨w, hw, -⟩ := exists_tendsto_atTop E0.isCausal hle hK hxK hx; exact ⟨w, hw⟩
  · obtain ⟨w, hw, -⟩ := exists_tendsto_atTop_dual E0.isCausal hle hK hxK hx; exact ⟨w, hw⟩

/-! ### Causally convex open sets of `E₀` -/

/-- `X` is a singular flat spacetime which `ι` identifies with a causally convex open set of `E₀`. -/
structure Dev {X : Type u} [TopologicalSpace X] [SingularGXStructure (Flat.isom 2) (Minkowski 2) X] (C : Causality X) (ι : X → E0) :
    Prop where
  space : IsMassSpacetime (Ici 0) C
  mor : IsAEMorphism (Flat.isom 2) (Minkowski 2) ι
  inj : Injective ι
  reflect : ∀ x y, E0.causality.le ⊤ (ι x) (ι y) → C.le ⊤ x y

variable {X : Type u} [TopologicalSpace X] [SingularGXStructure (Flat.isom 2) (Minkowski 2) X] {C : Causality X} {ι : X → E0}
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N} {φ : X → N}

/-- An injective a.e. morphism of singular flat spacetimes keeps the causal order. -/
theorem map_le (hX : IsMassSpacetime (Ici 0) C) (hN : IsMassSpacetime (Ici 0) D) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ)
    (hφi : Injective φ) {x y : X} (h : C.le ⊤ x y) : D.le ⊤ (φ x) (φ y) :=
  (isEMorphism_of_injective hX.covered hN.covered hX.causality_eq hN.causality_eq hφ hφi).map_le ⊤ ⊤ le_rfl (fun _ _ ↦ trivial) h

/-- It reflects the order of its image. -/
theorem le_of_map_le (hX : IsMassSpacetime (Ici 0) C) (hN : IsMassSpacetime (Ici 0) D) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ)
    (hφi : Injective φ) {V : Opens N} (hV : (V : Set N) = range φ) {x y : X} (h : D.le V (φ x) (φ y)) : C.le ⊤ x y := by
  haveI : Nonempty X := ⟨x⟩
  have hE := isEMorphism_of_injective hX.covered hN.covered hX.causality_eq hN.causality_eq hφ hφi
  obtain ⟨c, hc, h0, h1⟩ := (hN.singularFlatSpacetime.causallyArcConnected V le_top _ _).1.1 h
  have hg : LeftInvOn (invFun φ) φ (⊤ : Opens X) := fun x _ ↦ leftInverse_invFun hφi x
  have h2 := (hE.causalCurveOn_invComp hg le_rfl (by rw [hV, Opens.coe_top, image_univ]) hc).le_of_le le_rfl zero_le_one le_rfl
  simp only [comp_apply, h0, h1] at h2
  rwa [leftInverse_invFun hφi x, leftInverse_invFun hφi y] at h2

namespace Dev

variable (h : Dev C ι)

include h

theorem isOpenEmbedding : IsOpenEmbedding ι := isOpenEmbedding_of_injective h.space.covered massCovered_e0 h.mor h.inj

theorem le {x y : X} (hxy : C.le ⊤ x y) : E0.causality.le ⊤ (ι x) (ι y) := map_le h.space isMassSpacetime_e0 h.mor h.inj hxy

variable [T2Space N] [SecondCountableTopology N] (hD : IsMassSpacetime (Ici 0) D) (hG : D.GloballyHyperbolic) (hN : MassCovered N {0})
  (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hφi : Injective φ)

include hD hG hN hφ hφi

omit [SecondCountableTopology N] in
/-- **A decreasing sequence of `X` with a limit in `N` outside `X`** does not exist, if its limits in `E₀` are in `X`. -/
theorem false_of_descending {x : ℕ → X} (hx : ∀ i j, i ≤ j → C.le ⊤ (x j) (x i)) {z : N} (hz : Tendsto (φ ∘ x) atTop (𝓝 z))
    (hzr : z ∉ range φ) (hdown : ∀ a ∈ range ι, ∀ t : ℝ, 0 ≤ t → tauFlow (-t) a ∈ range ι) (hbig : ∀ r : ℝ, ∃ a ∈ range ι, r < E0.rad a)
    (hlim : ∀ w, Tendsto (ι ∘ x) atTop (𝓝 w) → w ∈ range ι) : False := by
  have hle := Causality.CausallyCompact.isClosed_le hD.tarentin hG.2
  have hφc : Continuous φ := IsAEMorphismOf.continuous hφ
  have hzx : ∀ n, D.le ⊤ z (φ (x n)) := fun n ↦ (hle.preimage (Continuous.prodMk_left (φ (x n)))).mem_of_tendsto hz
    ((eventually_ge_atTop n).mono fun j hj ↦ map_le h.space hD hφ hφi (hx n j hj))
  have hcalc : ∀ n, (ι (x n)).1 ≤ (ι (x 0)).1 ∧ E0.rad (ι (x n)) ≤ E0.rad (ι (x 0)) := fun n ↦ by
    have h1 := E0.calculus_le (h.le (hx 0 n n.zero_le))
    exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  by_cases hb : ∃ m, ∀ n, m ≤ (ι (x n)).1
  · obtain ⟨m, hm⟩ := hb
    obtain ⟨w, hw⟩ := exists_limit_e0 (x := ι ∘ x) (fun n ↦ ⟨hm n, hcalc n⟩) (Or.inr fun i j hij ↦ h.le (hx i j hij))
    obtain ⟨y, rfl⟩ := hlim w hw
    have h1 : Tendsto x atTop (𝓝 y) := h.isOpenEmbedding.isInducing.tendsto_nhds_iff.2 hw
    exact hzr ⟨y, tendsto_nhds_unique ((hφc.tendsto y).comp h1) hz⟩
  · push Not at hb
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbig (E0.rad (ι (x 0)))
    have ha0 : (ι a).2 ≠ 0 := fun h0 ↦ by
      rw [E0.rad_eq_zero.2 h0] at ha
      exact absurd (E0.rad_nonneg (ι (x 0))) (not_le.2 ha)
    -- the ray
    have hray : ∀ s : ℝ, ∃ y : X, 0 ≤ s → ι y = tauFlow (-s) (ι a) := fun s ↦ by
      by_cases hs : 0 ≤ s
      · obtain ⟨y, hy⟩ := hdown _ ⟨a, rfl⟩ s hs
        exact ⟨y, fun _ ↦ hy⟩
      · exact ⟨a, fun h0 ↦ absurd h0 hs⟩
    choose R hR using hray
    have hzR : ∀ s, 0 ≤ s → D.le ⊤ z (φ (R s)) := fun s hs ↦ by
      obtain ⟨m, hm⟩ := exists_le_of_early _ ha s
      obtain ⟨n, hn⟩ := hb m
      refine D.le_trans (hzx n) (map_le h.space hD hφ hφi (h.reflect _ _ ?_))
      rw [hR s hs]
      exact hm _ (hcalc n).2 hn.le
    have hanti : ∀ s t, 0 ≤ s → s ≤ t → C.le ⊤ (R t) (R s) := fun s t hs hst ↦ by
      refine h.reflect _ _ ?_
      rw [hR s hs, hR t (hs.trans hst)]
      exact isCausalFlow_tauFlow.le _ (neg_le_neg hst)
    -- it is in a compact diamond of `N`
    let I := {s : ℝ // 0 ≤ s}
    haveI : Nonempty I := ⟨⟨0, le_rfl⟩⟩
    obtain ⟨y, hy, -⟩ := exists_tendsto_atTop_dual (I := I) hG.1 hle (hG.2 z (φ (R 0))) (x := fun s ↦ φ (R s.1))
      (Eventually.of_forall fun s ↦ Causality.mem_diamond.2 ⟨hzR s.1 s.2, map_le h.space hD hφ hφi (hanti 0 s.1 le_rfl s.2)⟩)
      fun s t hst ↦ map_le h.space hD hφ hφi (hanti s.1 t.1 s.2 hst)
    have hy' : Tendsto (φ ∘ R) atTop (𝓝 y) := by
      have h1 : Tendsto (fun s : ℝ ↦ (⟨max s 0, le_max_right _ _⟩ : I)) atTop atTop :=
        tendsto_atTop.2 fun b ↦ (eventually_ge_atTop b.1).mono fun s hs ↦ show b.1 ≤ max s 0 from hs.trans (le_max_left _ _)
      refine (hy.comp h1).congr' ((eventually_ge_atTop 0).mono fun s hs ↦ ?_)
      show φ (R (max s 0)) = φ (R s)
      rw [max_eq_left hs]
    exact no_regular_ray h.space.covered h.mor h.inj hN hφ hφi ha0 hR hy'

/-- **An increasing sequence of `X`, of bounded radius, with a limit in `N` outside `X`** does not exist, if its limits in `E₀` are in `X`
and if `X` contains the axis when the time of the sequence is not bounded. -/
theorem false_of_ascending {x : ℕ → X} (hx : ∀ i j, i ≤ j → C.le ⊤ (x i) (x j)) {z : N} (hz : Tendsto (φ ∘ x) atTop (𝓝 z))
    (hzr : z ∉ range φ) {ρ : ℝ} (hρ : ∀ n, E0.rad (ι (x n)) ≤ ρ)
    (hax : (∀ m : ℝ, ∃ n, m < (ι (x n)).1) → ∀ s : ℝ, 0 ≤ s → ((s, 0) : E0) ∈ range ι)
    (hlim : ∀ w, Tendsto (ι ∘ x) atTop (𝓝 w) → w ∈ range ι) : False := by
  have hle := Causality.CausallyCompact.isClosed_le hD.tarentin hG.2
  have hφc : Continuous φ := IsAEMorphismOf.continuous hφ
  have hzx : ∀ n, D.le ⊤ (φ (x n)) z := fun n ↦ (hle.preimage (Continuous.prodMk_right (φ (x n)))).mem_of_tendsto hz
    ((eventually_ge_atTop n).mono fun j hj ↦ map_le h.space hD hφ hφi (hx n j hj))
  by_cases hb : ∃ m, ∀ n, (ι (x n)).1 ≤ m
  · obtain ⟨m, hm⟩ := hb
    obtain ⟨w, hw⟩ := exists_limit_e0 (x := ι ∘ x) (fun n ↦ ⟨(E0.calculus_le (h.le (hx 0 n n.zero_le))).2.2.1, hm n, hρ n⟩)
      (Or.inl fun i j hij ↦ h.le (hx i j hij))
    obtain ⟨y, rfl⟩ := hlim w hw
    have h1 : Tendsto x atTop (𝓝 y) := h.isOpenEmbedding.isInducing.tendsto_nhds_iff.2 hw
    exact hzr ⟨y, tendsto_nhds_unique ((hφc.tendsto y).comp h1) hz⟩
  · push Not at hb
    have hax' := hax hb
    have hray : ∀ s : ℝ, ∃ y : X, 0 ≤ s → ι y = ((s, 0) : E0) := fun s ↦ by
      by_cases hs : 0 ≤ s
      · obtain ⟨y, hy⟩ := hax' s hs
        exact ⟨y, fun _ ↦ hy⟩
      · exact ⟨x 0, fun h0 ↦ absurd h0 hs⟩
    choose R hR using hray
    have hzR : ∀ s, 0 ≤ s → D.le ⊤ (φ (R s)) z := fun s hs ↦ by
      obtain ⟨n, hn⟩ := hb (s + ρ / 2)
      refine D.le_trans (map_le h.space hD hφ hφi (h.reflect _ _ ?_)) (hzx n)
      rw [hR s hs, E0.le_top_iff, E0.le_axis_iff rfl]
      show s ≤ (ι (x n)).1 - E0.rad (ι (x n)) / 2
      linarith [hρ n]
    have hmono : ∀ s t, 0 ≤ s → s ≤ t → C.le ⊤ (R s) (R t) := fun s t hs hst ↦ by
      refine h.reflect _ _ ?_
      rw [hR s hs, hR t (hs.trans hst), E0.le_top_iff]
      exact E0.le_axis rfl rfl hst
    let I := {s : ℝ // 0 ≤ s}
    haveI : Nonempty I := ⟨⟨0, le_rfl⟩⟩
    obtain ⟨y, hy, -⟩ := exists_tendsto_atTop (I := I) hG.1 hle (hG.2 (φ (R 0)) z) (x := fun s ↦ φ (R s.1))
      (Eventually.of_forall fun s ↦ Causality.mem_diamond.2 ⟨map_le h.space hD hφ hφi (hmono 0 s.1 le_rfl s.2), hzR s.1 s.2⟩)
      fun s t hst ↦ map_le h.space hD hφ hφi (hmono s.1 t.1 s.2 hst)
    have hy' : Tendsto (φ ∘ R) atTop (𝓝 y) := by
      have h1 : Tendsto (fun s : ℝ ↦ (⟨max s 0, le_max_right _ _⟩ : I)) atTop atTop :=
        tendsto_atTop.2 fun b ↦ (eventually_ge_atTop b.1).mono fun s hs ↦ show b.1 ≤ max s 0 from hs.trans (le_max_left _ _)
      refine (hy.comp h1).congr' ((eventually_ge_atTop 0).mono fun s hs ↦ ?_)
      show φ (R (max s 0)) = φ (R s)
      rw [max_eq_left hs]
    exact no_axis_ray h.space.covered h.mor h.inj hN hφ hφi hD.isoChartsCover hR hy'

end Dev

/-! ### The sequence at an exit -/

/-- **The exit sequence**: a causal curve of `N` from a point of an open `V` to one outside gives a monotone sequence of `V` with a limit
outside `V`. -/
theorem exists_exit_sequence {N : Type v} [TopologicalSpace N] {D : Causality N} (hC : D.CausallyArcConnected) {V : Opens N} {a z : N}
    (ha : a ∈ V) (hz : z ∉ V) (haz : D.le ⊤ a z) : ∃ (y : ℕ → N) (z₁ : N), z₁ ∉ V ∧ (∀ n, y n ∈ V) ∧ Tendsto y atTop (𝓝 z₁) ∧
      (∀ n, D.le V a (y n)) ∧ ∀ i j, i ≤ j → D.le V (y i) (y j) := by
  obtain ⟨d, b, hb, hd, rfl, hdV, hdb, -⟩ := Causality.exists_first_exit hC ha hz haz
  let t : ℕ → ℝ := fun n ↦ b - b / (n + 1)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  have ht : ∀ n, t n ∈ Ico 0 b := fun n ↦
    ⟨sub_nonneg.2 (div_le_self hb.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])), sub_lt_self _ (div_pos hb (hn n))⟩
  have hmono : ∀ i j : ℕ, i ≤ j → t i ≤ t j := fun i j hij ↦
    sub_le_sub_left (div_le_div_of_nonneg_left hb.le (hn i) (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
                                                                linarith)) _
  have hlim : Tendsto t atTop (𝓝[Icc 0 b] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ⟨(ht n).1, (ht n).2.le⟩⟩
    have h1 : Tendsto (fun n : ℕ ↦ b * (1 / ((n : ℝ) + 1))) atTop (𝓝 (b * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b
    rw [mul_zero] at h1
    have h2 := h1.const_sub b
    rw [sub_zero] at h2
    exact h2.congr fun n ↦ by show b - b * (1 / ((n : ℝ) + 1)) = b - b / (n + 1); rw [mul_one_div]
  have hrel : ∀ s s', 0 ≤ s → s ≤ s' → s' < b → D.le V (d s) (d s') := fun s s' h0 h1 h2 ↦
    (show D.CausalCurveOn V d s s' from CurveOn.restrict hd h0 h2.le le_top fun r hr ↦ hdV r ⟨h0.trans hr.1, hr.2.trans_lt h2⟩).le_of_le
      le_rfl h1 le_rfl
  exact ⟨d ∘ t, d b, hdb, fun n ↦ hdV _ (ht n), (CurveOn.continuousOn D.isRelFamily_le hd b ⟨hb.le, le_rfl⟩).tendsto.comp hlim,
    fun n ↦ hrel _ _ le_rfl (ht n).1 (ht n).2, fun i j hij ↦ hrel _ _ (ht i).1 (hmono i j hij) (ht j).2⟩

/-! ### The two criteria -/

namespace Dev

/-- **Every BTZ-extension of `X` that is an `E₀`-manifold is onto**, if `X` contains the past of its vertical lines, has points of every
radius, and contains the limits in `E₀` of its decreasing sequences. -/
theorem surjective_of_btz (h : Dev C ι) (hdown : ∀ a ∈ range ι, ∀ t : ℝ, 0 ≤ t → tauFlow (-t) a ∈ range ι)
    (hbig : ∀ r : ℝ, ∃ a ∈ range ι, r < E0.rad a)
    (hlim : ∀ (x : ℕ → X) (w : E0), (∀ i j, i ≤ j → C.le ⊤ (x j) (x i)) → Tendsto (ι ∘ x) atTop (𝓝 w) → w ∈ range ι)
    (E : BTZExtension.{u, v} C) (hE : MassCovered E.carrier {0}) : Surjective E.emb := by
  have hN := E.isMassSpacetime h.space
  intro z
  by_contra hz
  have hax := SFAManifolds.singularFlatAxioms E.causality.absolutelyMinimal hN.isoChartsCover
  let V : Opens E.carrier := ⟨range E.emb, (E.isOpenEmbedding h.space.covered).isOpen_range⟩
  -- a chronal curve from `z` is in `X` at once
  obtain ⟨c, b, hb, hc, hc0, hcV⟩ := Causality.exists_chronal_curve (A := V) (B := ⊤) (z := z) hax.causallyArcConnected
    (fun x ↦ by obtain ⟨y, hy, -⟩ := hax.mem_Zplus x univ univ_mem; exact ⟨y, hy⟩)
    (fun x _ hx ↦ by
      show E.causality.Iminus ⊤ {x} = ∅
      exact (SingularRowsGeroch.Iminus_eq_empty_iff E.causality.absolutelyMinimal hN.isoChartsCover x).2 (E.isBTZ.5 hx)) trivial
  let t : ℕ → ℝ := fun n ↦ b / (n + 1)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  have ht : ∀ n, t n ∈ Ioc 0 b := fun n ↦
    ⟨div_pos hb (hn n), div_le_self hb.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  choose x hx using fun n ↦ (hcV (t n) (ht n) : c (t n) ∈ range E.emb)
  have hlimt : Tendsto t atTop (𝓝[Icc 0 b] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ⟨(ht n).1.le, (ht n).2⟩⟩
    have h1 : Tendsto (fun n : ℕ ↦ b * (1 / ((n : ℝ) + 1))) atTop (𝓝 (b * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by show b * (1 / ((n : ℝ) + 1)) = b / (n + 1); rw [mul_one_div]
  have hanti : ∀ i j, i ≤ j → C.le ⊤ (x j) (x i) := fun i j hij ↦ by
    refine le_of_map_le h.space hN E.isBTZ.3 E.isBTZ.4 (V := V) rfl ?_
    rw [hx i, hx j]
    have h1 : t j ≤ t i := div_le_div_of_nonneg_left hb.le (hn i) (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
                                                                      linarith)
    exact (show E.causality.CausalCurveOn V c (t j) (t i) from CurveOn.restrict hc.causalCurveOn (ht j).1.le (ht i).2 le_top
      fun r hr ↦ hcV r ⟨(ht j).1.trans_le hr.1, hr.2.trans (ht i).2⟩).le_of_le le_rfl h1 le_rfl
  have hz' : Tendsto (E.emb ∘ x) atTop (𝓝 z) := by
    have h1 := (CurveOn.continuousOn E.causality.isRelFamily_lt hc 0 ⟨le_rfl, hb.le⟩).tendsto.comp hlimt
    rw [hc0] at h1
    exact h1.congr fun n ↦ (hx n).symm
  exact h.false_of_descending hN E.isBTZ.2 hE E.isBTZ.3 E.isBTZ.4 hanti hz' hz hdown hbig fun w hw ↦ hlim x w hanti hw

/-- **The vertical line of a point of `X` meets each Cauchy surface of `X`**, at a point of the same radius. -/
theorem exists_vertical (h : Dev C ι) {S : Set X} (hS : C.IsCauchySurface S) (x : X) :
    ∃ s ∈ S, E0.rad (ι s) = E0.rad (ι x) ∧ (C.le ⊤ x s ∨ C.le ⊤ s x) := by
  let V : Opens E0 := ⟨range ι, h.isOpenEmbedding.isOpen_range⟩
  have hSV : E0.causality.IsCauchySurfaceOn V (ι '' S) := by
    have hE := isEMorphism_of_injective h.space.covered massCovered_e0 h.space.causality_eq isMassSpacetime_e0.causality_eq h.mor h.inj
    exact (IsEMorphismOn.isCauchySurfaceOn_image_iff hE h.inj.injOn le_rfl (U := V) (by rw [Opens.coe_top, image_univ]; rfl)
      (subset_univ S)).1 hS
  have hcurve : ∀ a b : ℝ, a ≤ b → (∀ τ ∈ Icc a b, ((τ, (ι x).2) : E0) ∈ V) →
      E0.causality.CausalCurveOn V (fun τ : ℝ ↦ ((τ, (ι x).2) : E0)) a b := fun a b _ hmem ↦ by
    have h1 := (isCausalFlow_tauFlow.inextensible ((0 : ℝ), (ι x).2)).1.curve a trivial b trivial
    have he : (fun t ↦ tauFlow t ((0 : ℝ), (ι x).2)) = fun τ : ℝ ↦ ((τ, (ι x).2) : E0) := funext fun t ↦ by
      rw [tauFlow_apply, zero_add]
    rw [he] at h1
    exact CurveOn.restrict h1 le_rfl le_rfl le_top hmem
  obtain ⟨τ, -, s, hs, hsτ⟩ := hSV.exists_mem_connectedComponentIn (ℓ := fun τ : ℝ ↦ ((τ, (ι x).2) : E0)) (by fun_prop) (T := Prod.fst)
    continuous_fst (fun _ ↦ rfl) hcurve (t := (ι x).1) ⟨x, rfl⟩
  have h2 : ι s = ((τ, (ι x).2) : E0) := hsτ
  refine ⟨s, hs, by rw [h2]; rfl, ?_⟩
  rcases le_total (ι x).1 τ with h1 | h1
  · refine Or.inl (h.reflect _ _ ?_)
    have h3 := isCausalFlow_tauFlow.le (ι x) (s := 0) (t := τ - (ι x).1) (sub_nonneg.2 h1)
    rw [tauFlow_apply, tauFlow_apply, add_zero, add_sub_cancel] at h3
    rw [h2]; exact h3
  · refine Or.inr (h.reflect _ _ ?_)
    have h3 := isCausalFlow_tauFlow.le (ι x) (s := τ - (ι x).1) (t := 0) (sub_nonpos.2 h1)
    rw [tauFlow_apply, tauFlow_apply, add_zero, add_sub_cancel] at h3
    rw [h2]; exact h3

/-- **Every Cauchy extension of `X` that is an `E₀`-manifold is onto**, if `X` contains the past of its vertical lines, has points of every
radius, contains the axis unless `τ - r/2` is bounded on it, and contains the limits in `E₀` of its monotone sequences whose causal
relations to the Cauchy surface stay in a compact set. -/
theorem surjective_of_cauchy (h : Dev C ι) (hdown : ∀ a ∈ range ι, ∀ t : ℝ, 0 ≤ t → tauFlow (-t) a ∈ range ι)
    (hbig : ∀ r : ℝ, ∃ a ∈ range ι, r < E0.rad a)
    (hax : (∃ c, ∀ a ∈ range ι, E0.fcoord a < c) ∨ ∀ s : ℝ, 0 ≤ s → ((s, 0) : E0) ∈ range ι)
    (hP : ∀ (S Q : Set X) (x : ℕ → X) (w : E0), C.IsCauchySurface S → IsCompact Q → (∀ i j, i ≤ j → C.le ⊤ (x j) (x i)) →
      (∀ n, x n ∈ C.Jminus ⊤ S) → (∀ s ∈ S, ∀ n, C.le ⊤ (x n) s → s ∈ Q) → Tendsto (ι ∘ x) atTop (𝓝 w) → w ∈ range ι)
    (hF : ∀ (S Q : Set X) (x : ℕ → X) (w : E0), C.IsCauchySurface S → IsCompact Q → (∀ i j, i ≤ j → C.le ⊤ (x i) (x j)) →
      (∀ n, x n ∈ C.Jplus ⊤ S) → (∀ s ∈ S, ∀ n, C.le ⊤ s (x n) → s ∈ Q) → Tendsto (ι ∘ x) atTop (𝓝 w) → w ∈ range ι)
    (E : CauchyExtension.{u, v} C) (hE : MassCovered E.carrier {0}) : Surjective E.emb := by
  have hN := E.isMassSpacetime h.space
  haveI := hN.secondCountable
  haveI := h.space.t2; haveI := h.space.secondCountable
  have hGN := E.isCauchy.2
  have hle := Causality.CausallyCompact.isClosed_le hN.tarentin hGN.2
  have hac := hN.singularFlatSpacetime.causallyArcConnected
  have m := E.isCauchy.3
  have i := E.isCauchy.4
  have hemb := (E.isCauchy.isOpenEmbedding h.space.covered E.covered).isEmbedding
  let V : Opens E.carrier := ⟨range E.emb, E.isOpen_range h.space⟩
  obtain ⟨S, hS, hS'⟩ := E.isCauchy.exists_cauchy
  have hSac := hS.isAcausal_of_t1_secondCountable h.space.singularFlatSpacetime.causallyArcConnected
  have hcov := fun x ↦ hS'.cover_of_t1_secondCountable x
  -- the slabs of `N`
  have hK1 := fun p ↦ SingularRowsDiamond.isCompact_Jplus_inter_Jminus E.causality.absolutelyMinimal hN.isoChartsCover hGN hS' p
  have hK2 := fun p ↦ SingularRowsDiamondPast.isCompact_Jminus_inter_Jplus E.causality.absolutelyMinimal hN.isoChartsCover hGN hS' p
  have hJm : IsClosed (E.causality.Jminus ⊤ (E.emb '' S)) := Causality.isClosed_Jminus_of_isCompact_slabs hN.tarentin hK2
  have hJp : IsClosed (E.causality.Jplus ⊤ (E.emb '' S)) :=
    Causality.isClosed_Jminus_of_isCompact_slabs (C := E.causality.dual) (Causality.dual_tarentin.2 hN.tarentin) hK1
  have hSeq := (hS'.isAcausal_of_t1_secondCountable hac).Jplus_inter_Jminus hGN.1
  -- compact subsets of `S`
  have hQ : ∀ T : Set E.carrier, IsCompact (E.emb '' S ∩ T) → IsCompact {s | s ∈ S ∧ E.emb s ∈ T} := fun T hT ↦ by
    refine hemb.isInducing.isCompact_iff.2 ?_
    convert hT using 1
    ext y
    exact ⟨fun ⟨s, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨s, h1, h3⟩, h3 ▸ h2⟩, fun ⟨⟨s, h1, h3⟩, h2⟩ ↦ ⟨s, ⟨h1, by rw [h3]; exact h2⟩, h3⟩⟩
  intro z
  by_contra hz
  rcases hcov z with ⟨_, ⟨σ, hσ, rfl⟩, hσz⟩ | ⟨_, ⟨σ, hσ, rfl⟩, hzσ⟩
  · -- in the future of the surface
    obtain ⟨y, z₁, hz₁, hyV, hy, hσy, hmono⟩ := exists_exit_sequence hac (V := V) ⟨σ, rfl⟩ hz hσz
    choose x hx using fun n ↦ (hyV n : y n ∈ range E.emb)
    have hxm : ∀ i j, i ≤ j → C.le ⊤ (x i) (x j) := fun i' j hij ↦
      le_of_map_le h.space hN m i (V := V) rfl (by rw [hx, hx]; exact hmono i' j hij)
    have hxS : ∀ n, x n ∈ C.Jplus ⊤ S := fun n ↦ ⟨σ, hσ, le_of_map_le h.space hN m i (V := V) rfl (by rw [hx]; exact hσy n)⟩
    have hz' : Tendsto (E.emb ∘ x) atTop (𝓝 z₁) := hy.congr fun n ↦ (hx n).symm
    have hxz : ∀ n, E.causality.le ⊤ (E.emb (x n)) z₁ := fun n ↦
      (hle.preimage (Continuous.prodMk_right (E.emb (x n)))).mem_of_tendsto hz'
        ((eventually_ge_atTop n).mono fun j hj ↦ map_le h.space hN m i (hxm n j hj))
    have hQc : IsCompact {s | s ∈ S ∧ E.emb s ∈ E.causality.Jminus ⊤ {z₁}} := hQ _ (by
      have h1 := (hK1 z₁).inter_right hJm
      rwa [inter_right_comm, hSeq] at h1)
    have hQm : ∀ s ∈ S, ∀ n, C.le ⊤ s (x n) → s ∈ {s | s ∈ S ∧ E.emb s ∈ E.causality.Jminus ⊤ {z₁}} := fun s hs n hsn ↦
      ⟨hs, Precausality.mem_Jminus_singleton.2 (E.causality.le_trans (map_le h.space hN m i hsn) (hxz n))⟩
    -- the radius is bounded
    obtain ⟨ρ, hρ⟩ := (hQc.image (E0.continuous_rad.comp h.isOpenEmbedding.continuous)).bddAbove
    have hr : ∀ n, E0.rad (ι (x n)) ≤ ρ := fun n ↦ by
      obtain ⟨s, hs, hrs, hc⟩ := h.exists_vertical hS (x n)
      have hsx : C.le ⊤ s (x n) := by
        rcases hc with hc | hc
        · obtain ⟨σ', hσ', h1⟩ := hxS n
          exact hSac σ' hσ' s hs (C.le_trans h1 hc) ▸ h1
        · exact hc
      rw [← hrs]
      exact hρ ⟨s, hQm s hs n hsx, rfl⟩
    refine h.false_of_ascending hN hGN hE m i hxm hz' hz₁ hr (fun hunb ↦ ?_) fun w hw ↦ hF S _ x w hS hQc hxm hxS hQm hw
    refine hax.resolve_left ?_
    rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := hunb (c + ρ / 2)
    have h1 : (ι (x n)).1 - E0.rad (ι (x n)) / 2 < c := hc _ ⟨x n, rfl⟩
    linarith [hr n]
  · -- in the past of the surface
    obtain ⟨y, z₁, hz₁, hyV, hy, hσy, hmono⟩ := exists_exit_sequence (D := E.causality.dual) (Causality.dual_causallyArcConnectedOn.2 hac)
      (V := V) ⟨σ, rfl⟩ hz hzσ
    choose x hx using fun n ↦ (hyV n : y n ∈ range E.emb)
    have hxm : ∀ i j, i ≤ j → C.le ⊤ (x j) (x i) := fun i' j hij ↦
      le_of_map_le h.space hN m i (V := V) rfl (by rw [hx, hx]; exact hmono i' j hij)
    have hxS : ∀ n, x n ∈ C.Jminus ⊤ S := fun n ↦ ⟨σ, hσ, le_of_map_le h.space hN m i (V := V) rfl (by rw [hx]; exact hσy n)⟩
    have hz' : Tendsto (E.emb ∘ x) atTop (𝓝 z₁) := hy.congr fun n ↦ (hx n).symm
    have hxz : ∀ n, E.causality.le ⊤ z₁ (E.emb (x n)) := fun n ↦
      (hle.preimage (Continuous.prodMk_left (E.emb (x n)))).mem_of_tendsto hz'
        ((eventually_ge_atTop n).mono fun j hj ↦ map_le h.space hN m i (hxm n j hj))
    have hQc : IsCompact {s | s ∈ S ∧ E.emb s ∈ E.causality.Jplus ⊤ {z₁}} := hQ _ (by
      have h1 := (hK2 z₁).inter_right hJp
      rwa [inter_right_comm, inter_comm (E.causality.Jminus _ _), hSeq] at h1)
    have hQm : ∀ s ∈ S, ∀ n, C.le ⊤ (x n) s → s ∈ {s | s ∈ S ∧ E.emb s ∈ E.causality.Jplus ⊤ {z₁}} := fun s hs n hsn ↦
      ⟨hs, Precausality.mem_Jplus_singleton.2 (E.causality.le_trans (hxz n) (map_le h.space hN m i hsn))⟩
    exact h.false_of_descending hN hGN hE m i hxm hz' hz₁ hdown hbig fun w hw ↦ hP S _ x w hS hQc hxm hxS hQm hw

end Dev

end SingularBTZExample

end Causal
