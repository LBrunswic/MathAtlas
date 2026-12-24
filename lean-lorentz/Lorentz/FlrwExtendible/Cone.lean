import Lorentz.FlrwExtendible.Scale

/-!
# Milne-like spacetimes are past `C⁰`-extendible

Programme target T-loc-flrw-milne-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 3. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (`:203–215`) Galloway and Ling [4] showed for d ≥ 2 that if (M, g) is an FLRW spacetime with K = −1 and without particle horizons, where the scale factor satisfies in addition (1.7) lim ȧ(t) = 1 and
> lim a(t) exp(∫_t^1 dt′/a(t′)) ∈ (0, ∞), then (M, g) is past C⁰-extendible.

* **`flrwHyp_not_isPastCkInextendible`**: `d ≥ 1`, `a > 0` of class C^l (`l = 0` included), no particle horizons, `a(t) e^{∫_t^1 dt'/a} → c ∈ ]0, ∞[`: not past `C⁰`-inextendible, for the type and the time orientation of
  Theorem 1.6 (`flrwHyp`).
* `flrwHyp_not_isPastCkInextendible_aux`: the extension. With `X = ρ_b(t) (√(1 + |x|²), x)`, `b` the smooth scale factor, `m` the metric of Minkowski space, the metric is `(a/ρ)² m + ((a² - b²)/ρ⁴) m(X, ·)²` (`coneForm`)
  on the light cone; outside it is `c'² m`, `c'` the limit of `a/ρ`, which is not `c` in general. The extension is an open set of `ℝ × ℝ^d`: the points of the cone with too large a norm are left out. The origin is a past boundary point.
* `exists_profile`: a continuous function of `t` with a limit at `0` is a continuous function of the radius, constant below `0`.

## Hypothesis checklist

| paper | here |
|---|---|
| `lim a(t) e^{∫_t^1 dt'/a} ∈ ]0, ∞[` | ✓ |
| `lim ȧ(t) = 1` | ⚠ weakened: not asked (`wavyScale_milneLike`) |
| `a` of class C² | ⚠ weakened: continuous |
| no particle horizons | ✓; it follows from `a → 0` (`hasNoHorizon_of_growth_nhds`) |
| `d ≥ 2` | ⚠ weakened: `d ≥ 1` |

## SCOPE (disclosed)

* The metric of the extension is continuous; no more is claimed.
* That the light cone, and not only its vertex, is in the past boundary is not stated.
* Galloway and Ling's paper is not in the repository: their result is quoted from Sbierski.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The form `β m + κ m(X, ·)²` -/

/-- The form `β m + κ m(X, ·) ⊗ m(X, ·)`, `m` the form of Minkowski space. -/
def coneForm (β κ : ℝ) (X : ℝ × V) : (ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ := β • minkowskiForm V + κ • (minkowskiForm V X).smulRight (minkowskiForm V X)

theorem coneForm_apply (β κ : ℝ) (X v w : ℝ × V) : coneForm β κ X v w = β * minkowskiForm V v w + κ * (minkowskiForm V X v * minkowskiForm V X w) := rfl

/-- It is Lorentzian when `β > 0` and `κ = 0`, or `X` is timelike and `β + κ m(X, X) > 0`. -/
theorem isLorentzForm_coneForm {β κ : ℝ} {X : ℝ × V} (hβ : 0 < β) (h : κ = 0 ∨ minkowskiForm V X X < 0 ∧ 0 < β + κ * minkowskiForm V X X) : IsLorentzForm (coneForm β κ X) := by
  have hm : IsLorentzForm (minkowskiForm V) := (minkowski V).isLorentzForm_form 0
  refine ⟨fun v w ↦ by rw [coneForm_apply, coneForm_apply, hm.symm v w]; ring, ?_⟩
  rcases h with rfl | ⟨h1, h2⟩
  · obtain ⟨t, ht, hp⟩ := hm.signature
    refine ⟨t, by rw [coneForm_apply]; nlinarith, fun v hv hv0 ↦ ?_⟩
    rw [coneForm_apply, zero_mul, add_zero] at hv ⊢
    exact mul_pos hβ (hp v ((mul_eq_zero.1 hv).resolve_left hβ.ne') hv0)
  · refine ⟨X, ?_, fun v hv hv0 ↦ ?_⟩
    · rw [coneForm_apply]; nlinarith
    · rw [coneForm_apply] at hv ⊢
      have h3 : minkowskiForm V X v * (β + κ * minkowskiForm V X X) = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_right h2.ne'
      have h5 : 0 < minkowskiForm V v v := Metric.IsTimelike.pos_of_orthogonal (g := minkowski V) (x := X) (u := X) h1 h4 hv0
      rw [h4]; simpa using mul_pos hβ h5

/-! ### The norm of the future cone -/

/-- The Lorentzian norm on the future cone, `0` elsewhere. -/
def futNorm {V : Type w} [NormedAddCommGroup V] (X : ℝ × V) : ℝ := √(max X.1 0 ^ 2 - ‖X.2‖ ^ 2)

omit [InnerProductSpace ℝ V] in
theorem continuous_futNorm : Continuous (futNorm (V := V)) := by unfold futNorm; fun_prop

omit [InnerProductSpace ℝ V] in
theorem futNorm_eq {X : ℝ × V} (hX : ‖X.2‖ < X.1) : futNorm X = coneNorm X := by
  rw [futNorm, coneNorm, max_eq_left ((norm_nonneg _).trans hX.le)]

omit [InnerProductSpace ℝ V] in
theorem mem_cone_of_futNorm_pos {X : ℝ × V} (h : 0 < futNorm X) : ‖X.2‖ < X.1 := by
  have h1 := Real.sqrt_pos.1 h
  rcases le_total X.1 0 with h2 | h2
  · rw [max_eq_right h2] at h1; nlinarith [sq_nonneg ‖X.2‖]
  · rw [max_eq_left h2] at h1; exact lt_of_pow_lt_pow_left₀ 2 h2 (by linarith)

theorem minkowskiForm_self_eq {X : ℝ × V} (h : 0 < futNorm X) : minkowskiForm V X X = -futNorm X ^ 2 := by
  have h1 := mem_cone_of_futNorm_pos h
  rw [futNorm_eq h1, coneNorm_sq h1, minkowskiForm_apply, real_inner_self_eq_norm_sq]; ring

theorem futNorm_coneMap {J : Opens ℝ} (b : ℝ → ℝ) (t₀ : ℝ) (z : J × V) : futNorm (coneMap b t₀ z) = flrwRadius b t₀ z.1 := by
  rw [futNorm_eq (coneMap_mem_cone z), coneNorm_coneMap]

/-! ### Functions of `t` as functions of the radius -/

section Profile

variable {b : ℝ → ℝ} (hb : ContinuousOn b posLine) (hb0 : ∀ t ∈ posLine, 0 < b t) (hH : HasNoHorizon posLine b)

/-- The values of the radius that are allowed: those of `ρ_b`, and those below `1`. -/
def radiusSet : Opens ℝ := ⟨Iio 1, isOpen_Iio⟩ ⊔ radiusInterval ordConnected_posLine hb hb0 one_mem_posLine

variable {hb hb0}
include hH

theorem pos_mem_radiusInterval {r : ℝ} (hr : r ∈ radiusSet hb hb0) (h0 : 0 < r) : ∃ t > 0, flrwRadius b 1 t = r := by
  rcases hr with h | h
  · exact Ioc_subset_radiusInterval (hJ := ordConnected_posLine) (ha := hb) (ha0 := hb0) (h₀ := one_mem_posLine) hH one_mem_radiusInterval ⟨h0, le_of_lt h⟩
  · exact h

/-- A continuous function of `t` with a limit at `0` is a continuous function of the radius, constant for `r ≤ 0`. -/
theorem exists_profile {F : ℝ → ℝ} (hF : ContinuousOn F posLine) {L : ℝ} (hL : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (radiusSet hb hb0) ∧ (∀ t > 0, f (flrwRadius b 1 t) = F t) ∧ ∀ r ≤ 0, f r = L := by
  classical
  let h := flrwRadiusHomeo ordConnected_posLine hb hb0 one_mem_posLine
  have hl : ∀ t > 0, h.symm (flrwRadius b 1 t) = t := fun t ht ↦ h.left_inv (show t ∈ h.source from ht)
  let f : ℝ → ℝ := fun r ↦ if 0 < r then F (h.symm r) else L
  have hft : ∀ t > 0, f (flrwRadius b 1 t) = F t := fun t ht ↦ by simp only [f, if_pos (flrwRadius_pos t), hl t ht]
  have hf0 : ∀ r ≤ 0, f r = L := fun r hr ↦ if_neg (not_lt.2 hr)
  refine ⟨f, fun r hr ↦ ?_, hft, hf0⟩
  rcases lt_or_ge 0 r with h0 | h0
  · obtain ⟨t, ht, rfl⟩ := pos_mem_radiusInterval hH hr h0
    have hm : flrwRadius b 1 t ∈ h.target := ⟨t, ht, rfl⟩
    have h1 : ContinuousAt (fun r ↦ F (h.symm r)) (flrwRadius b 1 t) :=
      ContinuousAt.comp (g := F) (by rw [hl t ht]; exact hF.continuousAt (posLine.isOpen.mem_nhds ht)) (h.symm.continuousAt hm)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h0] with s hs using (if_pos hs).symm
  · refine Metric.continuousWithinAt_iff'.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 hL ε hε)
    have hδ : 0 < δ := hδ
    rw [hf0 r h0]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (h0.trans_lt (flrwRadius_pos (a := b) (t₀ := 1) δ))), self_mem_nhdsWithin] with s hs hsS
    rcases lt_or_ge 0 s with hs0 | hs0
    · obtain ⟨t, ht, rfl⟩ := pos_mem_radiusInterval hH hsS hs0
      rw [hft t ht]
      exact h1 ⟨ht, ((flrwRadius_strictMonoOn ordConnected_posLine hb hb0 one_mem_posLine).lt_iff_lt ht hδ).1 hs⟩
    · rw [hf0 s hs0, dist_self]; exact hε

end Profile

/-! ### The extension -/

variable [FiniteDimensional ℝ V]

/-- **The extension with a smooth auxiliary scale factor `b`.** `a > 0` of class C^l; `b > 0` smooth, without particle horizons, `ρ` its radius; `a/ρ → c > 0` and `(a² - b²)/ρ⁴ → 0`. In the coordinates `X = ρ(t) (√(1 + |x|²), x)` the metric
`-dt² + a² h` is `(a/ρ)² m + ((a² - b²)/ρ⁴) m(X, ·)²`, and it extends by `c² m`. -/
theorem flrwHyp_not_isPastCkInextendible_aux (hd : 1 ≤ finrank ℝ V) {a b : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) {l : ℕ∞} (hal : ContDiffOn ℝ l a posLine)
    (hbs : ContDiffOn ℝ ∞ b posLine) (hb0 : ∀ t ∈ posLine, 0 < b t) (hH : HasNoHorizon posLine b) {c : ℝ} (hc : 0 < c) (h1 : Tendsto (fun t ↦ a t / flrwRadius b 1 t) (𝓝[>] 0) (𝓝 c))
    (h2 : Tendsto (fun t ↦ (a t ^ 2 - b t ^ 2) / flrwRadius b 1 t ^ 4) (𝓝[>] 0) (𝓝 0)) : ¬ TimeOrientation.IsPastCkInextendible.{_, w, _, w} (flrwHyp V ha ha0) l 0 := by
  classical
  have hb := hbs.continuousOn
  have hρc : ContinuousOn (flrwRadius b 1) posLine := fun t ht ↦ (hasDerivAt_flrwRadius ordConnected_posLine hb hb0 one_mem_posLine ht).continuousAt.continuousWithinAt
  have hρ0 := fun t ↦ flrwRadius_pos (a := b) (t₀ := 1) t
  obtain ⟨β, hβc, hβ, hβ0⟩ := exists_profile (hb := hb) (hb0 := hb0) hH (F := fun t ↦ (a t / flrwRadius b 1 t) ^ 2) ((ha.div hρc fun t _ ↦ (hρ0 t).ne').pow 2) (h1.pow 2)
  obtain ⟨κ, hκc, hκ, hκ0⟩ := exists_profile (hb := hb) (hb0 := hb0) hH (F := fun t ↦ (a t ^ 2 - b t ^ 2) / flrwRadius b 1 t ^ 4) (((ha.pow 2).sub (hb.pow 2)).div (hρc.pow 4) fun t _ ↦ (pow_pos (hρ0 t) 4).ne') h2
  let U : Opens (ℝ × V) := ⟨futNorm ⁻¹' (radiusSet hb hb0), (radiusSet hb hb0).isOpen.preimage continuous_futNorm⟩
  -- positivity
  have hpos : ∀ X ∈ U, 0 < β (futNorm X) ∧ (κ (futNorm X) = 0 ∧ futNorm X = 0 ∨ minkowskiForm V X X < 0 ∧ 0 < β (futNorm X) + κ (futNorm X) * minkowskiForm V X X) := fun X hX ↦ by
    have h0 : 0 ≤ futNorm X := Real.sqrt_nonneg _
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0, hβ0 0 le_rfl, hκ0 0 le_rfl]; exact ⟨by positivity, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨t, ht, hr⟩ := pos_mem_radiusInterval hH hX h0
      have h3 := ha0 t ht
      have h4 := hb0 t ht
      have h5 := hρ0 t
      rw [minkowskiForm_self_eq h0, ← hr, hβ t ht, hκ t ht]
      refine ⟨by positivity, .inr ⟨by nlinarith [pow_pos h5 2], ?_⟩⟩
      have e : (a t / flrwRadius b 1 t) ^ 2 + (a t ^ 2 - b t ^ 2) / flrwRadius b 1 t ^ 4 * -flrwRadius b 1 t ^ 2 = (b t / flrwRadius b 1 t) ^ 2 := by field_simp; ring
      rw [e]; positivity
  have hL : ∀ X ∈ U, IsLorentzForm (coneForm (β (futNorm X)) (κ (futNorm X)) X) := fun X hX ↦ isLorentzForm_coneForm (hpos X hX).1 ((hpos X hX).2.imp And.left id)
  have hGc : ContinuousOn (fun X : ℝ × V ↦ coneForm (β (futNorm X)) (κ (futNorm X)) X) U := by
    have k1 : ContinuousOn (fun X : ℝ × V ↦ β (futNorm X)) U := hβc.comp continuous_futNorm.continuousOn fun _ h ↦ h
    have k2 : ContinuousOn (fun X : ℝ × V ↦ κ (futNorm X)) U := hκc.comp continuous_futNorm.continuousOn fun _ h ↦ h
    have k3 : Continuous fun X : ℝ × V ↦ (minkowskiForm V X).smulRight (minkowskiForm V X) := by
      have := (minkowskiForm V).contDiff (n := 0)
      exact (this.smulRight this).continuous
    exact (k1.smul continuousOn_const).add (k2.smul k3.continuousOn)
  let gM : Metric (ℝ × V) U := Metric.ofFormOn U _ hL hGc
  -- the embedding
  let e := coneDiffeo V ordConnected_posLine hb hb0 one_mem_posLine hbs
  have hmem : ∀ z : posLine × V, coneMap b 1 z ∈ U := fun z ↦ by
    change futNorm _ ∈ radiusSet hb hb0
    rw [futNorm_coneMap]; exact .inr (flrwRadius_mem z.1)
  let ι : posLine × V → U := fun z ↦ ⟨coneMap b 1 z, hmem z⟩
  have hsm : ContMDiff 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ∞ (coneMap (V := V) (J := posLine) b 1) := fun z ↦ (contMDiffAt_opens_val_comp_iff.2 (e.contMDiff z)).of_le le_self_add
  have hι : ContMDiff 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ∞ ι := fun z ↦ contMDiffAt_opens_val_comp_iff.1 (hsm z)
  have hinj : Injective ι := fun z z' h ↦ by
    have h' : coneMap b 1 z = coneMap b 1 z' := congrArg Subtype.val h
    exact e.injective (Subtype.ext h')
  have hf : 2 ≤ finrank ℝ (ℝ × V) := by rw [finrank_prod, finrank_self]; omega
  -- the curve
  let c' : ℝ → ℝ × V := fun s ↦ (-s, 0)
  have hcn : ∀ s, s ≤ 0 → futNorm (c' s) = -s := fun s hs ↦ by
    change √(max (-s) 0 ^ 2 - ‖(0 : V)‖ ^ 2) = -s
    rw [norm_zero, max_eq_left (by linarith), zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by linarith)]
  have hcU : ∀ s ∈ Icc (-1 : ℝ) 0, c' s ∈ U := fun s hs ↦ by
    change futNorm _ ∈ radiusSet hb hb0
    rw [hcn s hs.2]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, neg_neg]; exact .inr one_mem_radiusInterval
    · exact .inl (show -s < 1 by linarith)
  let γ : ℝ → U := fun s ↦ if h : s ∈ Icc (-1 : ℝ) 0 then ⟨c' s, hcU s h⟩ else ⟨c' 0, hcU 0 (by norm_num)⟩
  have hγ : ∀ s ∈ Icc (-1 : ℝ) 0, (γ s : ℝ × V) = c' s := fun s hs ↦ by simp only [γ, dif_pos hs]
  have hrange : ∀ s ∈ Ico (-1 : ℝ) 0, ∃ z, ι z = γ s ∧ flrwRadius b 1 z.1 = -s := fun s hs ↦ by
    have hs' : s ∈ Icc (-1 : ℝ) 0 := Ico_subset_Icc_self hs
    obtain ⟨t, ht, hr⟩ := Ioc_subset_radiusInterval hH (one_mem_radiusInterval (hJ := ordConnected_posLine) (ha := hb) (ha0 := hb0) (h₀ := one_mem_posLine)) (show -s ∈ Ioc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    refine ⟨(⟨t, ht⟩, 0), Subtype.ext ?_, hr⟩
    rw [hγ s hs']
    change flrwRadius b 1 t • hypPoint (0 : V) = (-s, 0)
    rw [hr, hypPoint, hypW_zero]
    exact Prod.ext (mul_one _) (smul_zero _)
  refine not_isPastCkInextendible_of_curve (gM := gM) (ι := ι) (c := γ) ⟨inferInstance, inferInstance, inferInstance, hf⟩ (flrwMetric_isCkMetric _ _ (isCkForm_hypMetric _) hal) ⟨inferInstance, inferInstance, inferInstance, hf⟩
    (Metric.isCkMetric_zero gM) hι hinj (fun z v w ↦ ?_) rfl ?_ (fun s hs ↦ ?_) ?_ (fun s hs ↦ ?_) fun x y hx hy hxy ↦ ?_
  · -- isometric
    have k1 : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ι z := hι.mdifferentiable (by simp) z
    have k2 : ∀ v : ℝ × V, (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ι z v : ℝ × V) = (flrwRadius b 1 z.1 * (b z.1)⁻¹ * v.1) • hypPoint z.2 + flrwRadius b 1 z.1 • hypTan z.2 v.2 := fun v ↦
      (mfderiv_opens_val_comp k1 v).symm.trans (mfderiv_coneMap ordConnected_posLine hb hb0 one_mem_posLine z v)
    change coneForm (β (futNorm (coneMap b 1 z))) (κ (futNorm (coneMap b 1 z))) (coneMap b 1 z) (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ι z v : ℝ × V) (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ι z w : ℝ × V) =
      -(v.1 * w.1) + a z.1 ^ 2 * hypForm z.2 v.2 w.2
    have ht : (0 : ℝ) < z.1 := z.1.2
    have o1 : ∀ x b : V, minkowskiForm V (hypTan x b) (hypPoint x) = 0 := fun x b ↦ by
      have := (hypW_pos x).ne'
      rw [minkowskiForm_apply]; simp only [hypTan_apply, hypPoint, real_inner_comm x b]; field_simp; ring
    have o2 : ∀ x b : V, minkowskiForm V (hypPoint x) (hypTan x b) = 0 := fun x b ↦ ((minkowski V).symm (0 : ℝ × V) _ _).trans (o1 x b)
    have o3 : ∀ x : V, minkowskiForm V (hypPoint x) (hypPoint x) = -1 := fun x ↦ by
      have := hypCosh_eq x x; rw [hypCosh_self] at this; linarith
    have hb' := (hb0 _ z.1.2).ne'
    have hr' := (hρ0 z.1).ne'
    rw [k2, k2, futNorm_coneMap, hβ _ ht, hκ _ ht, coneForm_apply, hypForm_eq_minkowskiForm, coneMap]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, o1, o2, o3]
    field_simp
    ring
  · refine contMDiffOn_curve_opens_iff.1 ((contMDiffOn_iff_contDiffOn.2 (?_ : ContDiffOn ℝ ∞ c' (Icc (-1) 0))).congr hγ)
    exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ ((-s, 0) : ℝ × V)).contDiffOn
  · -- timelike
    have k1 : (Metric.velocityOn (E := ℝ × V) γ (Icc (-1) 0) s : ℝ × V) = (-1, 0) := by
      refine (Metric.velocityOn_opens (E := ℝ × V) (c := γ) (J := Icc (-1) 0) (t := s)).symm.trans ((velocityOn_eq_derivWithin _ _ _).trans ?_)
      have k2 : HasDerivWithinAt (fun u ↦ (γ u : ℝ × V)) ((-1, 0) : ℝ × V) (Icc (-1) 0) s :=
        (((hasDerivAt_id s).neg).prodMk (hasDerivAt_const s (0 : V))).hasDerivWithinAt.congr hγ (hγ s hs)
      exact k2.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)
    have k2 : gM.form (γ s) (-1, 0) (-1, 0) < 0 := by
      have k3 := hpos (γ s) (γ s).2
      change coneForm (β (futNorm (γ s : ℝ × V))) (κ (futNorm (γ s : ℝ × V))) (γ s : ℝ × V) (-1, 0) (-1, 0) < 0
      rw [hγ s hs] at k3 ⊢
      rw [coneForm_apply]
      simp only [minkowskiForm_apply, inner_zero_right, c'] at k3 ⊢
      rcases k3 with ⟨k4, ⟨k5, -⟩ | ⟨-, k5⟩⟩
      · rw [k5]; linarith
      · linarith
    exact (iff_of_eq (congrArg (fun v : ℝ × V ↦ gM.form (γ s) v v < 0) k1)).2 k2
  · rintro ⟨z, hz⟩
    have h3 : coneMap b 1 z = c' 0 := (congrArg Subtype.val hz).trans (hγ 0 (by norm_num))
    have h4 := coneMap_mem_cone (a := b) (t₀ := 1) z
    rw [h3] at h4
    simp [c'] at h4
  · obtain ⟨z, hz, -⟩ := hrange s hs
    exact ⟨z, hz⟩
  · obtain ⟨x', hx', rx⟩ := hrange (-1) (by norm_num)
    obtain ⟨y', hy', ry⟩ := hrange (-1 / 2) (by norm_num)
    obtain rfl := hinj (hx.trans hx'.symm)
    obtain rfl := hinj (hy.trans hy'.symm)
    have h3 := flrwRadius_strictMonoOn ordConnected_posLine hb hb0 one_mem_posLine x.1.2 y.1.2 (flrwTime_lt_of_lt hxy)
    rw [rx, ry] at h3
    norm_num at h3

/-- **The Milne-like spacetimes are past `C⁰`-extendible** (Galloway and Ling; `:203–215`). `V` of dimension `d ≥ 1`; `a > 0` on `]0, ∞[`, of class C^l, `l = 0` included; no particle horizons; `a(t) e^{∫_t^1 dt'/a} → c ∈ ]0, ∞[`. The spacetime
`]0, ∞[ × ℍ^d`, `-dt² + a(t)² g_ℍ`, time-oriented by `∂_t`, is not past `C⁰`-inextendible. -/
theorem flrwHyp_not_isPastCkInextendible (hd : 1 ≤ finrank ℝ V) {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) {l : ℕ∞} (hal : ContDiffOn ℝ l a posLine) (hH : NoParticleHorizons a) {c : ℝ} (hc : 0 < c)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) (𝓝 c)) : ¬ TimeOrientation.IsPastCkInextendible.{_, w, _, w} (flrwHyp V ha ha0) l 0 := by
  obtain ⟨b, hbs, hb0, hbH, ⟨c', hc', h1⟩, h2⟩ := exists_smooth_scale ha ha0 ((hasNoHorizon_iff ha ha0).2 hH) hc hgrow
  exact flrwHyp_not_isPastCkInextendible_aux hd ha ha0 hal hbs hb0 hbH hc' h1 h2

end WarpedProduct

end Lorentz
