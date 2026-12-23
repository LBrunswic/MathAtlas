import Lorentz.Schwarzschild.Curves
import Lorentz.Schwarzschild.Isometries

/-!
# Joining points of the Schwarzschild regions, and moving little near `r = 0`

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601 (`InexSchwarzschild2.tex`). **No label is marked**: these are
steps of proofs, in the form that the later targets use.

* `ext_exists_lt_sphere`: (Sphere), `:1057–1061`: at a radius `r > r₊`, some `T > 0` is enough to go from any angle to any other.
* `ext_exists_lt_radial`: (RadialGeod), `:1063–1066`: some `Δ > 0` is enough, in the coordinate `v^*`, to go from the radius `r₀` to any radius below `R`, at a fixed angle.
* `ext_rest_lorentzLength`: the observer at rest at the radius `r` has length `√D(r) (b - a)`; it is `L(σ₂)`, `:1069–1072`.
* `int_exists_abs_t_lt`: Lemma 6.2, `:1457–1472`, the half about `t`, for `≤`: below some radius a causal curve moves by less than `ε` in `t`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| the start `γ(0)` of (Sphere) | ⚠ weakened: any point of the radius `r`, the same `T` |
| the curves of (Sphere), (RadialGeod), parametrised by `v^*` | the relation `≪`; a curve over `[0, 1]`, not parametrised by `v^*` |
| the curves of Lemma 6.2, parametrised by `-r` | ⚠ weakened: any two points `x ≤ y` |

## SCOPE (disclosed)

* (Sphere) is proved by the openness of `≪` and the connectedness and compactness of the sphere, not by great circles; `T` is not computed.
* The half of Lemma 6.2 about the sphere is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-- **(Sphere)** (`:1057–1061`): for `r > r₊` there is `T > 0` with `(t, r, θ) ≪ (t + T, r, θ′)` for all `t`, `θ`, `θ′`. -/
theorem ext_exists_lt_sphere {r : ℝ} (hr : rPlus d m < r) :
    ∃ T > 0, ∀ (t : ℝ) (θ θ' : Sph d), (extTime d m).causality.lt ⊤ (⟨(t, r), hr⟩, θ) (⟨(t + T, r), hr⟩, θ') := by
  let P : ℝ → Sph d → Exterior d m := fun t θ ↦ (⟨(t, r), hr⟩, θ)
  have hP : ∀ t, Continuous (P t) := fun t ↦ by fun_prop
  -- translations of `t`
  have htr : ∀ (a t s : ℝ) (θ θ' : Sph d), (extTime d m).causality.lt ⊤ (P t θ) (P s θ') → (extTime d m).causality.lt ⊤ (P (t + a) θ) (P (s + a) θ') := fun a t s θ θ' h ↦ by
    have h1 := (extIso_lt_iff a (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))).2 h
    have h2 : ∀ (t : ℝ) (θ : Sph d), extIso m 1 a (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) (P t θ) = P (t + a) θ := fun t θ ↦
      Prod.ext (Subtype.ext (Prod.ext (by change (((1 : ℤˣ) : ℤ) : ℝ) * t + a = t + a; simp) rfl)) (Subtype.ext rfl)
    rwa [h2, h2] at h1
  have hrest : ∀ {t s : ℝ} (θ : Sph d), t < s → (extTime d m).causality.lt ⊤ (P t θ) (P s θ) := fun θ h ↦ (ext_lt_rest_iff θ hr).2 h
  have hopen : ∀ (x : Exterior d m) (t : ℝ), IsOpen {θ' | (extTime d m).causality.lt ⊤ x (P t θ')} := fun x t ↦
    ((extTime d m).causality.isOpen_lt_right ⊤ x).preimage (hP t)
  have hopen' : ∀ (x : Exterior d m) (t : ℝ), IsOpen {θ' | (extTime d m).causality.lt ⊤ (P t θ') x} := fun x t ↦
    ((extTime d m).causality.isOpen_lt_left ⊤ x).preimage (hP t)
  obtain ⟨θ₀⟩ : Nonempty (Sph d) := inferInstance
  -- the angles that are reached from `θ₀`
  let V : ℕ → Set (Sph d) := fun k ↦ {θ | (extTime d m).causality.lt ⊤ (P 0 θ₀) (P (k + 1) θ)}
  have hV : ∀ k, IsOpen (V k) := fun k ↦ hopen _ _
  have hmono : Monotone V := fun k l hkl θ h ↦ by
    rcases hkl.eq_or_lt with rfl | h1
    · exact h
    · have h2 : (k : ℝ) < l := by exact_mod_cast h1
      exact (extTime d m).causality.lt_trans h (hrest θ (by linarith))
  have hstep : ∀ {θ θ'} {k}, θ ∈ V k → (extTime d m).causality.lt ⊤ (P 0 θ) (P 1 θ') → θ' ∈ V (k + 1) := fun {θ θ' k} h h1 ↦ by
    have h2 := htr (k + 1) _ _ _ _ h1
    rw [zero_add, add_comm (1 : ℝ)] at h2
    change (extTime d m).causality.lt ⊤ _ (P ((k + 1 : ℕ) + 1) θ')
    push_cast
    exact (extTime d m).causality.lt_trans h h2
  have hU : (⋃ k, V k) = univ := by
    refine IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun θ hθ ↦ ?_⟩, isOpen_iUnion hV⟩ ⟨θ₀, mem_iUnion.2 ⟨0, hrest θ₀ (by norm_num)⟩⟩
    filter_upwards [(hopen' (P 1 θ) 0).mem_nhds (hrest θ zero_lt_one)] with θ' h1 h2
    obtain ⟨k, hk⟩ := mem_iUnion.1 h2
    exact hθ (mem_iUnion.2 ⟨k + 1, hstep hk h1⟩)
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover V hV hU.ge hmono.directed_le
  refine ⟨k + 1, by positivity, fun t θ θ' ↦ ?_⟩
  obtain ⟨A, -, hA, -⟩ := exists_rotation_sph θ₀ θ
  have h1 : (sphEquiv A).symm θ' ∈ V k := hk (mem_univ _)
  have h2 := (extIso_lt_iff t A).2 h1
  have h3 : ∀ (s : ℝ) (θ : Sph d), extIso m 1 t A (P s θ) = P (s + t) (sphEquiv A θ) := fun s θ ↦
    Prod.ext (Subtype.ext (Prod.ext (by change (((1 : ℤˣ) : ℤ) : ℝ) * s + t = s + t; simp) rfl)) rfl
  rw [h3, h3, hA, Homeomorph.apply_symm_apply, zero_add, add_comm _ t] at h2
  exact h2

/-- **(RadialGeod)** (`:1063–1066`): for `r₀, R > r₊` there is `Δ > 0` such that, at every angle `θ`, a point of radius `r₀` is `≪` every point of radius `< R` whose `v^*` is larger by
`Δ`. -/
theorem ext_exists_lt_radial {c : ℝ} (hc : 0 ≤ c) {r₀ R : ℝ} (hR : rPlus d m < R) :
    ∃ Δ > 0, ∀ (θ : Sph d) (p q : extPlane d m), p.1.2 = r₀ → q.1.2 < R → vStar d m c q.1 = vStar d m c p.1 + Δ → (extTime d m).causality.lt ⊤ (p, θ) (q, θ) := by
  refine ⟨2 * |rStar d m c R - rStar d m c r₀| + 1, by positivity, fun θ p q hp hq h ↦ (ext_lt_slice_iff_null θ hc).2 ⟨by rw [h]; linarith [abs_nonneg (rStar d m c R - rStar d m c r₀)], ?_⟩⟩
  have h1 := strictMonoOn_rStar (d := d) (m := m) hc q.2 hR hq
  have h2 := le_abs_self (rStar d m c R - rStar d m c r₀)
  unfold vStar at h
  unfold uStar
  rw [hp] at h ⊢
  linarith

/-- **The length of the observer at rest** at the radius `r` over `[a, b]`: `√D(r) (b - a)`. In the coordinates `(v^*, r, θ)` this is the curve `σ₂` of `:1069`, and its length is the one that
(MetricEd) gives. -/
theorem ext_rest_lorentzLength {r a b : ℝ} (hr : rPlus d m < r) (θ : Sph d) (hab : a ≤ b) :
    (extMetric d m).lorentzLength (fun t ↦ ((⟨(t, r), hr⟩, θ) : Exterior d m)) a b = √(D d m r) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [Metric.lorentzLength]
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model d) 1 (fun t ↦ ((⟨(t, r), hr⟩, θ) : Exterior d m)) (Icc a b) :=
    contMDiffOn_curve_iff.2 ⟨contDiffOn_id, contDiffOn_const, contMDiffOn_const⟩
  have h : ∀ t ∈ uIcc a b, (extMetric d m).speedOn (fun t ↦ ((⟨(t, r), hr⟩, θ) : Exterior d m)) (Icc a b) t = √(D d m r) := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht
    have hu := uniqueDiffOn_Icc hab t ht
    have h1 := velocityOn_curve ((hc t ht).mdifferentiableWithinAt one_ne_zero) hu
    have h2 : (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun _ : ℝ ↦ θ) (Icc a b) t : EuclideanSpace ℝ (Fin (d - 1))) = 0 := by
      unfold Metric.velocityOn
      rw [mfderivWithin_const]; rfl
    have h3 : derivWithin (fun t : ℝ ↦ t) (Icc a b) t = 1 := derivWithin_id' _ _ hu
    rw [Metric.speedOn_of_velocityOn h1]
    refine congrArg (fun x : ℝ ↦ √(-x)) ((extMetric_form _ _ _).trans ?_) |>.trans (by rw [neg_neg])
    simp only [h2, h3, derivWithin_fun_const]
    simp [D]
    exact Or.inr (map_zero (sphForm d θ 0))
  rw [Metric.lorentzLength, intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **Lemma 6.2, the half about `t`** (`:1457–1472`): for `ε > 0` and `0 < r₀ < r₊` there is `0 < r̃ < r₀` such that `x ≤ y` in `M_int` and `r(x) ≤ r̃` give `|t(y) - t(x)| < ε`. -/
theorem int_exists_abs_t_lt {ε r₀ : ℝ} (hε : 0 < ε) (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) :
    ∃ r' ∈ Ioo 0 r₀, ∀ {U : Opens (Interior d m)} {x y : Interior d m}, (intTime d m).causality.le U x y → x.1.1.2 ≤ r' → |y.1.1.1 - x.1.1.1| < ε := by
  have h1 : Tendsto (rStarInt d m) (𝓝[>] 0) (𝓝 0) := by
    have h2 := continuousOn_rStarInt (d := d) (m := m) 0 ⟨le_rfl, rPlus_pos⟩
    rw [ContinuousWithinAt, rStarInt_zero] at h2
    exact h2.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT rPlus_pos) Ioo_subset_Ico_self))
  obtain ⟨r', h2, h3⟩ := ((h1.eventually (lt_mem_nhds (neg_lt_zero.2 hε))).and (Ioo_mem_nhdsGT h₀)).exists
  refine ⟨r', h3, fun {U x y} hxy hx ↦ (int_abs_le_of_le hxy).trans_lt ?_⟩
  have h4 := rStarInt_neg y.1.2.1 y.1.2.2
  have h5 := (strictAntiOn_rStarInt (d := d) (m := m)).antitoneOn ⟨x.1.2.1.le, x.1.2.2⟩ ⟨h3.1.le, h3.2.trans h₀'⟩ hx
  linarith

end Schwarzschild
end Lorentz
