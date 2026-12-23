import Lorentz.MaximalInextendible.Extensions
import Lorentz.Kruskal
import Lorentz.ExteriorInextendible
import Lorentz.InteriorInextendible

/-!
# The maximal Schwarzschild spacetime is C⁰-inextendible

Programme target T-loc-schw-c0-inextendible (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 2. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`. Certified:

* **`schwthm:MainThm`** — Theorem 4.9, `:778–781`, proof `:797–813`: `Lorentz.Schwarzschild.sbierski_theorem_4_9`.
* **`schwthm:dimensional_maximal_analytic_schwarzschild`** — the same theorem in the introduction, `:96–98`: `Lorentz.Schwarzschild.sbierski_theorem_4_9`.

Theorem 4.9:

> The maximal analytic extension $(\Mmax, \gmax)$ of the Schwarzschild spacetime is $C^0$-inextendible.

The theorem of the introduction:

> The $(d+1)$-dimensional maximal analytic Schwarzschild spacetime is $C^0$-inextendible for all $d \geq 3$.

* **`InteriorNotExtends d m g`**: the statement of Theorem 4.11 (`:790–792`), for the extensions whose larger manifold is `(M, g)`.
* `max_not_isCkExtension_of_interiorNotExtends`: for one `(M, g)`, Theorem 4.11 for `(M, g)` gives that `(M, g)` is not a C⁰-extension of `M_max`.
* **`max_isCkInextendible_zero_of_interior`**: Theorem 4.11 gives that `M_max` is C⁰-inextendible (Definition 2.15). `max_not_isCkExtension_of_interior`: no C^k-extension, in any universe. Theorem 4.11 is only asked
  for manifolds and model spaces in `Type`.
* `sbierski_theorem_4_9_of_interior`: the same with the setting of Definition 2.15 stated beside it.
* **`sbierski_theorem_4_9`**: Theorem 4.9, for every `d ≥ 3` and `m > 0`, by `sbierski_theorem_4_11`.

## The proof

As printed. Lemma 2.17 gives a timelike curve `γ` of `M_max`, future inextendible, whose image extends in `M̃`. If it is past-directed, replace `γ` by its image under `(u, v) ↦ (-u, -v)`, an isometry that reverses
the time, and `ι` by its composite with that map: this is « otherwise reverse the time orientation ». By `max_cases` the end of `γ` is in region I with `v → ∞`, or in region IV with `u → ∞`, or in region II with
`r → 0`. In the first two cases `M̃` is a C⁰-extension of `M_ext`, by I or by IV with `u` and `v` exchanged, and `v^* → ∞`, against Theorem 4.10; in the third it is one of `M_int`, against Theorem 4.11. The curves of these
theorems are over `[-1, 0)`: the end of `γ` is taken, with the time multiplied by a constant (`exists_lift_end`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |
| Theorem 4.11 | ✓ proved, `sbierski_theorem_4_11`; a hypothesis `h11`, as printed, of the lemmas |
| Theorem 4.10 | ✓ proved, `sbierski_theorem_4_10` |
| `(M_max, g_max)` (`:670–752`) | ✓ `H × S^{d-1}` with the printed `r(u, v)`, metric and time orientation (`maxMetric_form`, `maxTime`) |
| `r^*` normalised by `c > r₊`, or by (RStar) for `d = 3` | ⚠ weakened: any `c ≥ 0` |
| « maximal analytic » | the name of this spacetime in the paper; see SCOPE |

## SCOPE (disclosed)

* `M_max` is that of `Kruskal`, given by the printed formulas. The paper also says that it is analytic; here its metric is shown to be of class C^∞, which is what Definition 2.15 asks, and its
  analyticity is not proved. Nor is it proved that it is maximal in any other sense than that of the theorem. For `d = 3` and `IsPrintedNormalisation m c` it is the printed one (`kruskalBound_three`, `kruskalCoef_three`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

noncomputable section

namespace Lorentz

namespace Schwarzschild

universe u v

variable {d : ℕ} {m c : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

variable (d m) in
/-- **The statement of Theorem 4.11** (`:790–792`) for the extensions whose larger manifold is `(M, g)`: there are no C⁰-extension `ι : M_int → M` and timelike curve `γ : [-1, 0) → M_int` with
`r(γ(s)) → 0` as `s → 0` such that `ι ∘ γ` extends to `[-1, 0]` as a timelike curve. -/
def InteriorNotExtends (g : Metric E M) : Prop := ¬ ∃ (ι : Interior d m → M) (γ : ℝ → Interior d m), (intTime d m).IsCkExtension g 0 ι ∧
  (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0) ∧
    ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)

/-- **Cases (i) and (ii)** (`:809`): `ψ` is `M_ext → M_max` onto region I or IV, and `w` the coordinate, `v` or `u`, that gives `v^*` there. If the end of `γ` is in the image of `ψ` and `w → ∞`, the image of `γ`
does not extend, by Theorem 4.10. -/
private theorem exterior_case (hc : 0 ≤ c) {ι : Maximal d m c → M} (h : (maxTime hc).IsCkExtension g 0 ι) {γ : ℝ → Maximal d m c}
    (hγ : (maxMetric hc).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ) {γ' : ℝ → M} (hγ' : g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ') (he : EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0))
    {ψ : Exterior d m → Maximal d m c} (hψ : (extTime d m).IsCkExtension (maxMetric hc) ⊤ ψ) (hr : ∀ᶠ s in 𝓝[<] (0 : ℝ), γ s ∈ range ψ) {w : Maximal d m c → ℝ}
    (hw : ∀ x, vStar d m c x.1.1 = 2 * rPlus d m / ((d : ℝ) - 2) * Real.log (w (ψ x))) (hlim : Tendsto (fun s ↦ w (γ s)) (𝓝[<] 0) atTop) : False := by
  have hI : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Ico (-1 : ℝ) 0 := Ico_mem_nhdsLT (by norm_num)
  have hs : 0 < 2 * rPlus d m / ((d : ℝ) - 2) := div_pos (mul_pos two_pos rPlus_pos) sub_two_pos
  obtain ⟨q, -, δ, h3, h4, h5, h6⟩ := hψ.exists_lift_end hγ hγ' he hr
  refine exterior_not_extends (h.trans hψ) hc h3 (((Real.tendsto_log_atTop.comp (hlim.comp h5)).const_mul_atTop hs).congr' (hI.mono fun s hs ↦ ?_)) h6
  simp only [comp_apply]
  rw [hw, h4 s hs]

/-- **The three cases** (`:806–812`), for a future-directed curve; `h11` is Theorem 4.11 for `(M, g)`. -/
theorem max_not_extends_future (hc : 0 ≤ c) (h11 : InteriorNotExtends d m g) {ι : Maximal d m c → M} (h : (maxTime hc).IsCkExtension g 0 ι) {γ : ℝ → Maximal d m c}
    (hγ : (maxTime hc).IsFutureDirectedCurve ∞ (Ico (-1) 0) γ) (hi : FutureInextendible 0 (Ico (-1) 0) γ) {γ' : ℝ → M} (hγ' : g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ')
    (he : EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)) : False := by
  rcases max_cases hc (by simp) (by norm_num) hγ hi with ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, -, h2⟩
  · -- region I, `v^* = (2r₊/(d-2)) log v`
    exact exterior_case hc h hγ.1 hγ' he (maxExt_isCkExtension hc) (h1.mono fun s hs ↦ by rw [range_maxExt]; exact hs) (w := fun x ↦ x.1.1.2) (fun x ↦ (vStar_maxExt hc x).1) h2
  · -- region IV, `u` and `v` exchanged
    exact exterior_case hc h hγ.1 hγ' he (swapExt_isCkExtension hc) (h1.mono fun s hs ↦ by rw [range_swapExt]; exact hs) (w := fun x ↦ x.1.1.1) (fun x ↦ (vStar_maxExt hc x).1) h2
  · -- region II
    obtain ⟨q, -, δ, h3, h4, h5, h6⟩ := (maxInt_isCkExtension hc).exists_lift_end hγ.1 hγ' he (h1.mono fun s hs ↦ by rw [range_maxInt]; exact hs)
    have hI : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Ico (-1 : ℝ) 0 := Ico_mem_nhdsLT (by norm_num)
    refine h11 ⟨_, δ, h.trans (maxInt_isCkExtension hc), h3, (h2.comp h5).congr' (hI.mono fun s hs ↦ ?_), h6⟩
    change kruskalR d m c (γ (q * s)).1.1 = _
    rw [← h4 s hs]
    exact kruskalR_kruskalUV hc (δ s).1.2.1 (δ s).1.2.2.ne

/-- **Theorem 4.9 from Theorem 4.11, for a given target** (`:797–813`): `(M, g)`, in any universe and with no time orientation, is not a C⁰-extension of `M_max`. -/
theorem max_not_isCkExtension_of_interiorNotExtends (hc : 0 ≤ c) (h11 : InteriorNotExtends d m g) (ι : Maximal d m c → M) : ¬ (maxTime hc).IsCkExtension g 0 ι := fun h ↦ by
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨γ', γ, h1, h2, h3, -, h5⟩ := h.exists_leaving_lift
  rcases TimeOrientation.isFutureDirectedCurve_or_isPastDirectedCurve (maxTime hc) hinf h2 with h6 | h6
  · exact max_not_extends_future hc h11 h h6 h5 h1 h3
  · -- « otherwise reverse the time orientation »: `(ι ∘ R, R ∘ γ)`, `R (u, v, θ) = (-u, -v, θ)`
    have hR : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) ∞ (maxNeg d m c) :=
      WarpedProduct.contMDiff_prodMk ((contMDiff_kruskalNeg ∞).comp WarpedProduct.contMDiff_fst) WarpedProduct.contMDiff_snd
    have hRR : ∀ x : Maximal d m c, maxNeg d m c (maxNeg d m c x) = x := (maxNeg d m c).left_inv
    have hRτ := (maxNeg_reverses (d := d) (m := m) hc).reverse_left
    have h7 : (maxTime hc).IsFutureDirectedCurve ∞ (Ico (-1) 0) fun t ↦ maxNeg d m c (γ t) :=
      TimeOrientation.IsFutureDirectedCurve.map_of_cones hinf hR (fun x v hv ↦ ((maxNeg_isIsometricMap hc).isFutureTimelike_iff hRτ).2 hv)
        (TimeOrientation.isPastDirectedCurve_iff_reverse.1 h6)
    refine max_not_extends_future hc h11 (h.comp_isometry (maxTime hc) h.setting_source h.isCkMetric_source rfl (maxNeg d m c) hR (maxNeg_isIsometricMap hc)) h7 ?_ h1 fun t ht ↦ ?_
    · rintro ⟨δ, h12, h13⟩
      exact h5 ⟨fun t ↦ maxNeg d m c (δ t), hR.continuous.comp_continuousOn h12, fun t ht ↦ (congrArg _ (h13 ht)).trans (hRR _)⟩
    · rw [h3 ht]; exact congrArg ι (hRR (γ t)).symm

/-- **Theorem 4.9 from Theorem 4.11**: `M_max` is C⁰-inextendible (Definition 2.15 (2)). -/
theorem max_isCkInextendible_zero_of_interior (hc : 0 ≤ c)
    (h11 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M), InteriorNotExtends d m g) :
    (maxTime (d := d) (m := m) hc).IsCkInextendible 0 := fun ⟨X⟩ ↦ max_not_isCkExtension_of_interiorNotExtends hc (h11 _ _ X.metric) X.emb X.isCkExtension

/-- The same for the extensions of any class C^k and any universe; Theorem 4.11 is asked for `Type` only. -/
theorem max_not_isCkExtension_of_interior (hc : 0 ≤ c)
    (h11 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M), InteriorNotExtends d m g)
    {k : ℕ∞} (ι : Maximal d m c → M) : ¬ (maxTime hc).IsCkExtension g k ι := ((max_isCkInextendible_zero_of_interior hc h11).of_le zero_le).not_isCkExtension

variable (d m) in
/-- **Sbierski 1507.00601, Theorem 4.9, from Theorem 4.11** (`h11`), and its twin of the introduction, `:96–98`: for every `d ≥ 3` and `m > 0`, the maximal Schwarzschild spacetime `(M_max, g_max)`, a connected
manifold of dimension `d + 1` as in Definition 2.15 with a smooth metric, is C⁰-inextendible. -/
theorem sbierski_theorem_4_9_of_interior (hc : 0 ≤ c)
    (h11 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M), InteriorNotExtends d m g) :
    IsSettingManifold (Model d) (Maximal d m c) ∧ ConnectedSpace (Maximal d m c) ∧ finrank ℝ (Model d) = d + 1 ∧ (maxMetric (d := d) (m := m) hc).IsCkMetric ∞ ∧
      (maxTime (d := d) (m := m) hc).IsCkInextendible 0 :=
  ⟨maximal_setting, inferInstance, finrank_model d, maxMetric_isCkMetric hc, max_isCkInextendible_zero_of_interior hc h11⟩

variable (d m) in
/-- **Sbierski 1507.00601, Theorem 4.9**, and its twin of the introduction, `:96–98`: for every `d ≥ 3` and `m > 0`, the maximal Schwarzschild spacetime `(M_max, g_max)`, a connected manifold of dimension
`d + 1` with a smooth metric, is C⁰-inextendible (Definition 2.15). The paper calls it analytic; that is not proved here. -/
theorem sbierski_theorem_4_9 (hc : 0 ≤ c) :
    IsSettingManifold (Model d) (Maximal d m c) ∧ ConnectedSpace (Maximal d m c) ∧ finrank ℝ (Model d) = d + 1 ∧ (maxMetric (d := d) (m := m) hc).IsCkMetric ∞ ∧
      (maxTime (d := d) (m := m) hc).IsCkInextendible 0 :=
  sbierski_theorem_4_9_of_interior d m hc fun _ _ _ _ _ _ _ g ↦ sbierski_theorem_4_11 d m g

end Schwarzschild

end Lorentz
