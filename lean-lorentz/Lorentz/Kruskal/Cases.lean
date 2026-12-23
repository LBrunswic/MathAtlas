import Lorentz.Kruskal.Model
import Lorentz.SphereHomotopy

/-!
# Where a future inextendible timelike curve of `M_max` goes

Programme target T-loc-schwarzschild-model (`programme/roadmap.toml`; layer 3, model `schwarzschild`), its part on the proof of Theorem 4.9. Source: Sbierski, arXiv 1507.00601,
`InexSchwarzschild2.tex:800–806`. **No label is marked.**

> Since `γ` is also future inextendible in `\Mmax`, we obtain that one of the following cases must hold: (i) `γ_u(s) ↗ u_0 ≤ 0` and `γ_v(s) ↗ ∞` […] (ii) `γ_u(s) ↗ ∞` and `γ_v(s) ↗ v_0 ≤ 0` […]
> (iii) `γ_u(s) > 0` and `γ_v(s) > 0` for `s` close enough to `0` and `γ_u(s) γ_v(s) ↗ r₊ e^{(d-2) W(0)/r₊}`.

* `max_futureExtendible`: if `u` and `v` have finite limits `(u₀, v₀) ∈ H` along a future-directed timelike curve over `[a, b)`, the curve is future extendible: its angular part has a limit. The paper leaves this to
  the reader. The angular speed is at most `K (u + v)′`, `K` a bound of `(2r₊/((d-2) F̃′(r)))^{1/2} / r` along the curve.
* **`max_cases`**: the three cases, with the region: in (i) the curve is at the end in region I and `v → ∞`, in (ii) in region IV and `u → ∞`, in (iii) in region II and `r → 0`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `γ` future-directed timelike over `[-1, 0)`, future inextendible (Definition 2.10) | ✓ carried, over any `[a, b)`; ⚠ weakened: class C^n, `n ≠ 0` |

## SCOPE (disclosed)

* Theorem 4.9 is not here. `max_cases` gives limits, without the arrows `↗` of the paper; that `u` and `v` increase is `max_lt_of_lt`. Past-directed curves are not treated: `maxNeg_reverses` sends them to future-directed ones.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-- A function continuous on `[a, b)` with a limit at `b` extends to `[a, b]`. -/
theorem continuousOn_update_of_tendsto {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ico a b)) {l : X} (hl : Tendsto f (𝓝[<] b) (𝓝 l)) :
    ContinuousOn (update f b l) (Icc a b) := by
  have e : Icc a b \ {b} = Ico a b := by ext x; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ico, lt_iff_le_and_ne, and_assoc]
  refine continuousOn_update_iff.2 ⟨by rwa [e], fun _ ↦ ?_⟩
  rwa [e, nhdsWithin_Ico_eq_nhdsLT hab]

namespace Schwarzschild

variable {d : ℕ} {m c : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] (hc : 0 ≤ c) {n : ℕ∞ω} {a b : ℝ} {γ : ℝ → Maximal d m c}

/-- The point `θ` of the sphere, in `ℝ^d`, moves by at most `K` times the increase of `u + v`, `K² ≥ (2r₊/((d-2) F̃′(r))) / r²` along the curve. -/
theorem norm_angle_sub_le (hn : n ≠ 0) {K : ℝ} (hK0 : 0 ≤ K) (hγ : (maxTime hc).IsPiecewiseTimelike n (Ico a b) γ)
    (hK : ∀ s ∈ Ico a b, kruskalCoef d m c (kruskalR d m c (γ s).1.1) ≤ K ^ 2 * kruskalR d m c (γ s).1.1 ^ 2) {s t : ℝ} (hs : s ∈ Ico a b) (ht : t ∈ Ico a b) (hst : s ≤ t) :
    ‖((γ t).2 : EuclideanSpace ℝ (Fin d)) - (γ s).2‖ ≤ K * (((γ t).1.1.1 + (γ t).1.1.2) - ((γ s).1.1.1 + (γ s).1.1.2)) := by
  -- one piece
  have key : ∀ {x y : ℝ}, x < y → Icc x y ⊆ Ico a b → (maxTime hc).IsTimelikeSegment n γ x y →
      ‖((γ y).2 : EuclideanSpace ℝ (Fin d)) - (γ x).2‖ ≤ K * (((γ y).1.1.1 + (γ y).1.1.2) - ((γ x).1.1.1 + (γ x).1.1.2)) := fun {x y} hxy hsub h ↦ by
    obtain ⟨hβ, hW, hv⟩ := (WarpedProduct.isTimelikeSegment_sphere_iff (n := d - 1) (β := fun s ↦ (γ s).1) (σ := fun s ↦ (γ s).2) hn hxy).1 h
    have hud := uniqueDiffOn_Icc hxy
    have hβ' : ContDiffOn ℝ n (fun s ↦ (γ s).1.1) (Icc x y) := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_curve_opens_iff.2 hβ.1)
    set V : ℝ → ℝ × ℝ := fun s ↦ derivWithin (fun s ↦ (γ s).1.1) (Icc x y) s with hV
    have hvel : ∀ s, (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (γ s).1) (Icc x y) s : ℝ × ℝ) = V s := fun s ↦
      (Metric.velocityOn_opens (E := ℝ × ℝ) (c := fun s ↦ (γ s).1) (J := Icc x y) (t := s)).symm.trans (velocityOn_eq_derivWithin _ _ _)
    have hd1 : ∀ s ∈ Icc x y, HasDerivWithinAt (fun s ↦ (γ s).1.1) (V s) (Icc x y) s := fun s hs ↦ (hβ'.differentiableOn hn s hs).hasDerivWithinAt
    have hd2 : ∀ s ∈ Icc x y, HasDerivWithinAt (fun s ↦ K * (((γ s).1.1.1 + (γ s).1.1.2) - ((γ x).1.1.1 + (γ x).1.1.2))) (K * ((V s).1 + (V s).2)) (Icc x y) s := fun s hs ↦
      (((hasFDerivAt_fst.comp_hasDerivWithinAt s (hd1 s hs)).add (hasFDerivAt_snd.comp_hasDerivWithinAt s (hd1 s hs))).sub_const _).const_mul K
    have hbound : ∀ s ∈ Icc x y, ‖derivWithin (fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) (Icc x y) s‖ ≤ K * ((V s).1 + (V s).2) := fun s hs ↦ by
      have h1 : 0 < (V s).1 ∧ 0 < (V s).2 := by
        have h2 := (kruskalTime_isFutureTimelike_iff hc).1 (hβ.2 s hs)
        rwa [hvel] at h2
      have h2 := hv s hs
      rw [kruskalMetric_form, hvel] at h2
      have hr := kruskalR_pos hc (γ s).1.2
      have h3 := hK s (hsub hs)
      have hq := kruskalCoef_pos (d := d) (m := m) hc hr
      set R := kruskalR d m c (γ s).1.1
      set q := kruskalCoef d m c R
      set N := ‖derivWithin (fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) (Icc x y) s‖
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hK0 (add_pos h1.1 h1.2).le) |>.2
      have h4 : R ^ 2 * N ^ 2 ≤ R ^ 2 * (K * ((V s).1 + (V s).2)) ^ 2 := by
        have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((V s).1 + (V s).2))
        have h6 := mul_pos hq (mul_pos h1.1 h1.2)
        have h7 := mul_nonneg hq.le (add_nonneg (sq_nonneg (V s).1) (sq_nonneg (V s).2))
        nlinarith
      exact le_of_mul_le_mul_left h4 (pow_pos hr 2)
    have hW' : ContinuousOn (fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) (Icc x y) := hW.continuousOn
    have hside : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {z : ℝ}, z ∈ Ico x y → HasDerivWithinAt f f' (Icc x y) z → HasDerivWithinAt f f' (Ici z) z :=
      fun {E} _ _ {f f' z} hz h ↦ h.mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.2)] with w hw hw'
        exact ⟨hz.1.trans hw, le_of_lt hw'⟩)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d)) - (γ x).2) (hW'.sub continuousOn_const)
      (fun z hz ↦ hside hz ((hW.differentiableOn hn z (Ico_subset_Icc_self hz)).hasDerivWithinAt.sub_const _)) (by simp) (fun z hz ↦ (hd2 z hz).continuousWithinAt)
      (fun z hz ↦ hside hz (hd2 z (Ico_subset_Icc_self hz))) (fun z hz ↦ hbound z (Ico_subset_Icc_self hz)) (right_mem_Icc.2 hxy.le)
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hsub : Icc s t ⊆ Ico a b := fun z hz ↦ ⟨hs.1.trans hz.1, hz.2.trans_lt ht.2⟩
  refine interval_induction (Q := fun x y ↦ ‖((γ y).2 : EuclideanSpace ℝ (Fin d)) - (γ x).2‖ ≤ K * (((γ y).1.1.1 + (γ y).1.1.2) - ((γ x).1.1.1 + (γ x).1.1.2))) hst
    (fun x y z _ _ _ _ h1 h2 ↦ ?_) (fun w hw ↦ ?_) fun w hw ↦ ?_
  · have := norm_add_le (((γ z).2 : EuclideanSpace ℝ (Fin d)) - (γ y).2) ((γ y).2 - (γ x).2)
    rw [sub_add_sub_cancel] at this
    linarith
  · obtain ⟨x, hx, h1⟩ := hγ.left w (hsub (Ioc_subset_Icc_self hw)) s hs hw.1
    exact ⟨x, hx, fun y hy ↦ key hy.2 ((Icc_subset_Icc (hx.1.trans hy.1) hw.2).trans hsub) (h1.mono hn hy.1 hy.2 le_rfl)⟩
  · obtain ⟨x, hx, h1⟩ := hγ.right w (hsub (Ico_subset_Icc_self hw)) t ht hw.2
    exact ⟨x, hx, fun y hy ↦ key hy.1 ((Icc_subset_Icc hw.1 (hy.2.trans hx.2)).trans hsub) (h1.mono hn le_rfl hy.1 hy.2)⟩

/-- **A future-directed timelike curve of `M_max` along which `(u, v)` has a limit in `H` is future extendible.** -/
theorem max_futureExtendible (hn : n ≠ 0) (hab : a < b) (hγ : (maxTime hc).IsFutureDirectedCurve n (Ico a b) γ) {p₀ : kruskalPlane d m c}
    (hl : Tendsto (fun s ↦ (γ s).1) (𝓝[<] b) (𝓝 p₀)) : FutureExtendible b (Ico a b) γ := by
  have hγ' := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hγ).2
  have hcont := hγ'.continuousOn hn
  -- a bound along the curve
  have h1 := continuousOn_update_of_tendsto hab (continuous_fst.comp_continuousOn hcont) hl
  have hRc := continuous_kruskalR (d := d) (m := m) hc
  have hQ : Continuous fun p : kruskalPlane d m c ↦ kruskalCoef d m c (kruskalR d m c p.1) / kruskalR d m c p.1 ^ 2 := by
    refine Continuous.div ?_ (hRc.pow 2) fun p ↦ (pow_pos (kruskalR_pos hc p.2) 2).ne'
    have h2 : ContinuousOn (dTildeF d m c) (Ioi 0) := (contDiffOn_dTildeF hc).continuousOn
    have h3 := h2.comp_continuous hRc fun p ↦ kruskalR_pos hc p.2
    refine (continuous_const.div (continuous_const.mul h3) fun p ↦ (mul_pos (sub_two_pos (d := d)) (dTildeF_pos (d := d) (m := m) (kruskalR_pos hc p.2))).ne' :
      Continuous fun p : kruskalPlane d m c ↦ 2 * rPlus d m / (((d : ℝ) - 2) * dTildeF d m c (kruskalR d m c p.1))).congr fun p ↦ ?_
    rw [kruskalCoef, deriv_tildeF hc (kruskalR_pos hc p.2).le]
    rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hQ.comp_continuousOn h1)
  have hK : ∀ s ∈ Ico a b, kruskalCoef d m c (kruskalR d m c (γ s).1.1) ≤ √(max C 0) ^ 2 * kruskalR d m c (γ s).1.1 ^ 2 := fun s hs ↦ by
    have h2 := hC s (Ico_subset_Icc_self hs)
    simp only [comp_apply, update_of_ne hs.2.ne] at h2
    have h3 := pow_pos (kruskalR_pos hc (γ s).1.2) 2
    rw [Real.sq_sqrt (le_max_right _ _), ← div_le_iff₀ h3]
    exact ((le_abs_self _).trans h2).trans (le_max_left _ _)
  set K := √(max C 0)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hI : ∀ᶠ s in 𝓝[<] b, s ∈ Ico a b := Ico_mem_nhdsLT hab
  -- the angle has a limit
  have hw : Tendsto (fun s ↦ (γ s).1.1.1 + (γ s).1.1.2) (𝓝[<] b) (𝓝 (p₀.1.1 + p₀.1.2)) := by
    have : Continuous fun p : kruskalPlane d m c ↦ p.1.1 + p.1.2 := by fun_prop
    exact (this.tendsto p₀).comp hl
  have hlim : ∃ q : EuclideanSpace ℝ (Fin d), Tendsto (fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) (𝓝[<] b) (𝓝 q) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    have h2 := (Metric.tendsto_nhds.1 hw (ε / (2 * (K + 1))) (by positivity)).and hI
    refine ⟨_, image_mem_map h2, ?_⟩
    have h3 : ∀ s t, s ≤ t → dist ((γ s).1.1.1 + (γ s).1.1.2) (p₀.1.1 + p₀.1.2) < ε / (2 * (K + 1)) ∧ s ∈ Ico a b →
        dist ((γ t).1.1.1 + (γ t).1.1.2) (p₀.1.1 + p₀.1.2) < ε / (2 * (K + 1)) ∧ t ∈ Ico a b → ‖((γ t).2 : EuclideanSpace ℝ (Fin d)) - (γ s).2‖ < ε := fun s t hst hs ht ↦ by
      have h4 := norm_angle_sub_le hc hn hK0 hγ' hK hs.2 ht.2 hst
      have h5 := abs_lt.1 hs.1
      have h6 := abs_lt.1 ht.1
      have h7 : ((γ t).1.1.1 + (γ t).1.1.2) - ((γ s).1.1.1 + (γ s).1.1.2) ≤ ε / (K + 1) := by
        have : ε / (2 * (K + 1)) + ε / (2 * (K + 1)) = ε / (K + 1) := by field_simp; ring
        linarith [h5.1, h6.2]
      have h8 : K * (ε / (K + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      exact (h4.trans (mul_le_mul_of_nonneg_left h7 hK0)).trans_lt h8
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rcases le_total s t with h | h
    · rw [dist_comm, dist_eq_norm]; exact h3 s t h hs ht
    · rw [dist_eq_norm]; exact h3 t s h ht hs
  obtain ⟨q, hq⟩ := hlim
  have hq1 : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := Metric.isClosed_sphere.mem_of_tendsto hq (Eventually.of_forall fun s ↦ (γ s).2.2)
  have hq' : Tendsto (fun s ↦ (γ s).2) (𝓝[<] b) (𝓝 (⟨q, hq1⟩ : Sph d)) := tendsto_subtype_rng.2 hq
  refine ⟨update γ b (p₀, ⟨q, hq1⟩), ?_, fun s hs ↦ update_of_ne hs.2.ne _ _⟩
  · rw [Ico_union_right hab.le]
    exact continuousOn_update_of_tendsto hab hcont (hl.prodMk_nhds hq')

include hc in
/-- `r → 0` where `uv` tends to its bound. -/
theorem tendsto_kruskalR_zero {ι : Type*} {l : Filter ι} {p : ι → kruskalPlane d m c} (h : Tendsto (fun i ↦ (p i).1.1 * (p i).1.2) l (𝓝 (kruskalBound d m c))) :
    Tendsto (fun i ↦ kruskalR d m c (p i).1) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun i ↦ ha.trans (kruskalR_pos hc (p i).2), fun ε hε ↦ ?_⟩
  have h1 : -tildeF d m c ε < kruskalBound d m c := by
    have := (bijOn_tildeF (d := d) (m := m) hc).mapsTo hε
    rw [mem_Ioi] at this; linarith
  filter_upwards [h.eventually (lt_mem_nhds h1)] with i hi
  rw [← (strictMonoOn_tildeF (d := d) (m := m) hc).lt_iff_lt (kruskalR_pos hc (p i).2).le hε.le, tildeF_kruskalR hc (p i).2]
  linarith

/-- **The three cases of the proof of Theorem 4.9** (`:802–806`): let `γ` be a future-directed timelike curve of `M_max` over `[a, b)`, future inextendible (Definition 2.10). Then, for `s → b`, one of the following
holds:
(i) `u → u₀ ≤ 0`, `v → ∞`, and `γ` is at the end in region I;
(ii) `u → ∞`, `v → v₀ ≤ 0`, and `γ` is at the end in region IV;
(iii) `uv → r₊ e^{(d-2) W(0)/r₊}`, `r → 0`, and `γ` is at the end in region II. -/
theorem max_cases (hn : n ≠ 0) (hab : a < b) (hγ : (maxTime hc).IsFutureDirectedCurve n (Ico a b) γ) (hi : FutureInextendible b (Ico a b) γ) :
    ((∀ᶠ s in 𝓝[<] b, (γ s).1 ∈ regionI d m c) ∧ (∃ u₀ ≤ 0, Tendsto (fun s ↦ (γ s).1.1.1) (𝓝[<] b) (𝓝 u₀)) ∧ Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] b) atTop) ∨
    ((∀ᶠ s in 𝓝[<] b, (γ s).1 ∈ regionIV d m c) ∧ Tendsto (fun s ↦ (γ s).1.1.1) (𝓝[<] b) atTop ∧ ∃ v₀ ≤ 0, Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] b) (𝓝 v₀)) ∨
    ((∀ᶠ s in 𝓝[<] b, (γ s).1 ∈ regionII d m c) ∧ Tendsto (fun s ↦ (γ s).1.1.1 * (γ s).1.1.2) (𝓝[<] b) (𝓝 (kruskalBound d m c)) ∧
      Tendsto (fun s ↦ kruskalR d m c (γ s).1.1) (𝓝[<] b) (𝓝 0)) := by
  have hγ' := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hγ).2
  have hlt : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, s < t → (γ s).1.1.1 < (γ t).1.1.1 ∧ (γ s).1.1.2 < (γ t).1.1.2 := fun s hs t ht hst ↦
    max_lt_of_lt hc (hγ'.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs ht hst)
  have hI : ∀ᶠ s in 𝓝[<] b, s ∈ Ico a b := Ico_mem_nhdsLT hab
  have hlater : ∀ s ∈ Ico a b, ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b ∧ s < t := fun s hs ↦ hI.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2))
  -- a strictly increasing function on `[a, b)` tends to infinity or to a real number above its values
  have hmono : ∀ f : ℝ → ℝ, (∀ s ∈ Ico a b, ∀ t ∈ Ico a b, s < t → f s < f t) → Tendsto f (𝓝[<] b) atTop ∨ ∃ l, Tendsto f (𝓝[<] b) (𝓝 l) ∧ ∀ s ∈ Ico a b, f s < l := fun f hf ↦ by
    by_cases hB : BddAbove (f '' Ico a b)
    · right
      have hle : ∀ s ∈ Ico a b, f s ≤ sSup (f '' Ico a b) := fun s hs ↦ le_csSup hB (mem_image_of_mem f hs)
      refine ⟨sSup (f '' Ico a b), tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ hI.mono fun s hs ↦ (hle s hs).trans_lt hx⟩, fun s hs ↦ ?_⟩
      · obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := exists_lt_of_lt_csSup ⟨_, mem_image_of_mem f (left_mem_Ico.2 hab)⟩ hx
        exact (hlater s hs).mono fun t ht ↦ hxs.trans (hf s hs t ht.1 ht.2)
      · obtain ⟨t, ht, hst⟩ := (hlater s hs).exists
        exact (hf s hs t ht hst).trans_le (hle t ht)
    · left
      refine tendsto_atTop.2 fun x ↦ ?_
      obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := not_bddAbove_iff.1 hB x
      exact (hlater s hs).mono fun t ht ↦ (hxs.trans (hf s hs t ht.1 ht.2)).le
  have hmem : ∀ s, (γ s).1.1.1 * (γ s).1.1.2 < kruskalBound d m c := fun s ↦ (γ s).1.2
  -- if one coordinate tends to infinity, the other is negative
  have hneg : ∀ f g : ℝ → ℝ, (∀ s ∈ Ico a b, ∀ t ∈ Ico a b, s < t → f s < f t) → (∀ s, f s * g s < kruskalBound d m c) → Tendsto g (𝓝[<] b) atTop → ∀ s ∈ Ico a b, f s < 0 := fun f g hf hfg hg s hs ↦ by
    by_contra h
    obtain ⟨t, ht, hst⟩ := (hlater s hs).exists
    have h1 := (not_lt.1 h).trans_lt (hf s hs t ht hst)
    obtain ⟨w, ⟨hw, htw⟩, hw'⟩ := ((hlater t ht).and (hg.eventually_ge_atTop (max 0 (kruskalBound d m c / f t)))).exists
    have h2 := hf t ht w hw htw
    have h3 := (le_max_right _ _).trans hw'
    rw [div_le_iff₀ h1] at h3
    have h4 := (le_max_left _ _).trans hw'
    nlinarith [hfg w]
  have hu := hmono (fun s ↦ (γ s).1.1.1) fun s hs t ht hst ↦ (hlt s hs t ht hst).1
  have hv := hmono (fun s ↦ (γ s).1.1.2) fun s hs t ht hst ↦ (hlt s hs t ht hst).2
  rcases hv with hv | ⟨v₀, hv, hv0⟩
  · -- (i)
    left
    have h1 := hneg (fun s ↦ (γ s).1.1.1) (fun s ↦ (γ s).1.1.2) (fun s hs t ht hst ↦ (hlt s hs t ht hst).1) hmem hv
    refine ⟨(hI.and (hv.eventually_gt_atTop 0)).mono fun s hs ↦ ⟨h1 s hs.1, hs.2⟩, ?_, hv⟩
    rcases hu with hu | ⟨u₀, hu, -⟩
    · obtain ⟨s, hs, hs'⟩ := (hI.and (hu.eventually_gt_atTop 0)).exists
      exact absurd (h1 s hs) (not_lt.2 hs'.le)
    · exact ⟨u₀, le_of_tendsto hu (hI.mono fun s hs ↦ (h1 s hs).le), hu⟩
  · rcases hu with hu | ⟨u₀, hu, hu0⟩
    · -- (ii)
      right; left
      have h1 := hneg (fun s ↦ (γ s).1.1.2) (fun s ↦ (γ s).1.1.1) (fun s hs t ht hst ↦ (hlt s hs t ht hst).2) (fun s ↦ by rw [mul_comm]; exact hmem s) hu
      exact ⟨(hI.and (hu.eventually_gt_atTop 0)).mono fun s hs ↦ ⟨hs.2, h1 s hs.1⟩, hu, v₀, le_of_tendsto hv (hI.mono fun s hs ↦ (h1 s hs).le), hv⟩
    · -- (iii)
      right; right
      have h1 : Tendsto (fun s ↦ (γ s).1.1.1 * (γ s).1.1.2) (𝓝[<] b) (𝓝 (u₀ * v₀)) := hu.mul hv
      have h2 : u₀ * v₀ ≤ kruskalBound d m c := le_of_tendsto h1 (Eventually.of_forall fun s ↦ (hmem s).le)
      have h3 : u₀ * v₀ = kruskalBound d m c := by
        by_contra h
        refine hi (max_futureExtendible hc hn hab hγ (p₀ := ⟨(u₀, v₀), lt_of_le_of_ne h2 h⟩) ?_)
        exact tendsto_subtype_rng.2 (hu.prodMk_nhds hv)
      rw [h3] at h1
      have hκ := kruskalBound_pos (d := d) (m := m) (c := c)
      have h4 : 0 < u₀ ∧ 0 < v₀ := by
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos (h3 ▸ hκ) with h | h
        · exact h
        · have ha := left_mem_Ico.2 hab
          have := hmem a
          nlinarith [hu0 a ha, hv0 a ha, h.1, h.2]
      exact ⟨((hu.eventually (lt_mem_nhds h4.1)).and (hv.eventually (lt_mem_nhds h4.2))).mono fun s hs ↦ hs, h1, tendsto_kruskalR_zero hc h1⟩

end Schwarzschild

end Lorentz
