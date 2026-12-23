import Lorentz.BornInfeldGHDs.Development

/-!
# The regions `V_a` and `V_b` of ERS 1802.03020, Theorem 3.45

Programme target T-loc-born-infeld-ghds (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `ghd_02_19.tex:567–724`, Steps 1 to 4 of the proof of Theorem 3.45.

The steps are done for a profile `φ = Φ₁ = Φ₂` with the properties that they use, `IsBump φ r`: `φ'² ∈ L¹(ℝ)`, `φ'(ρ)² φ'(σ)²` is `> 1` inside the circle of
radius `r` and `< 1` outside, `φ'² > 0` on `(-r, r)` and nonincreasing on `[0, r]`. `isBump_gaussProfile`: `φ' = a e^{-x²}`, `a > 1`, `r = √(2 log a)`.

* Step 1. `eta φ` is `η` on the plane `(ρ, σ)`. `IsContact φ r c`: `c = (ρ_c, σ_c)` is the point of the circle where `η` has its strict minimum.
  `IsBump.exists_isContact`: it exists, `0 < ρ_c < r`, `-r < σ_c < 0`, and `η` along the lower half of the circle decreases up to `ρ_c` and increases after it.
* Step 2. `IsBump.regionA_left`, `regionB_right`: a level set of `η` through a point of `V_a` with `ρ ≤ ρ₀` is outside the circle to the left of the
  point; one through a point of `V_b`, to its right. So `ρ ↦ F(ρ; η)` is strictly increasing there and `Ψ` is injective.
* Step 3. `regionA`, `regionB`: `V_a` and `V_b` as printed, `:659–661`, `:682–684`. `IsBump.isGHDRegion_regionA`, `isGHDRegion_regionB`: for all `T` large they are past
  sets that contain `x⁰ ∘ Ψ = -T`, with `Ψ` injective.
* Step 4. `IsBump.exists_crossing`: `p ∈ V_a`, `q ∈ V_b`, `p ≠ q`, `Ψ(p) = Ψ(q)`. `IsBump.exists_crossing_lt`: the same at a level as near to `η_min` as one likes.

**The constant `ρ₀`** of `:645`: any `ρ₀ ≥ r + ∫ φ'²` is large enough, since `ρ - ∫ φ'² ≤ F(ρ; η) ≤ ρ`. No bound of `F'` is used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {φ : ℝ → ℝ} {r T : ℝ}

/-- **The profiles for which the proof of Theorem 3.45 works**, `Φ₁ = Φ₂ = φ`: `φ'(ρ)² φ'(σ)²` is larger than 1 inside the circle of radius `r`, smaller than 1
outside. -/
structure IsBump (φ : ℝ → ℝ) (r : ℝ) : Prop where
  profile : IsProfile φ φ
  integrable : Integrable fun x ↦ deriv φ x ^ 2
  pos : 0 < r
  deriv_pos : ∀ x, |x| < r → 0 < deriv φ x ^ 2
  anti : AntitoneOn (fun x ↦ deriv φ x ^ 2) (Icc 0 r)
  outside : ∀ x y, r ^ 2 < x ^ 2 + y ^ 2 → deriv φ x ^ 2 * deriv φ y ^ 2 < 1
  inside : ∀ x y, x ^ 2 + y ^ 2 < r ^ 2 → 1 < deriv φ x ^ 2 * deriv φ y ^ 2

/-- `∫_ρ^∞ φ'²`. -/
def rightTail (φ : ℝ → ℝ) (ρ : ℝ) : ℝ := ∫ x in Ioi ρ, deriv φ x ^ 2

/-- **`η` as a function of `(ρ, σ)`** (`ghd_02_19.tex:574–576`): `η = σ + ∫_ρ^∞ φ'²`. -/
def eta (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.2 + rightTail φ p.1

/-- **`F(ρ; η)`**, the value of `ξ` on the level set of `η` (`ghd_02_19.tex:623–626`). -/
def xiAlong (φ : ℝ → ℝ) (η x : ℝ) : ℝ := x - ∫ s in Iic (η - rightTail φ x), deriv φ s ^ 2

theorem hodograph_snd_eq (p : ℝ × ℝ) : (hodograph φ φ p).2 = eta φ p := rfl

theorem hodograph_fst_eq (p : ℝ × ℝ) : (hodograph φ φ p).1 = xiAlong φ (eta φ p) p.1 := by
  simp [xiAlong, eta, hodograph]

theorem rightTail_nonneg (x : ℝ) : 0 ≤ rightTail φ x := integral_nonneg fun _ ↦ sq_nonneg _

/-- **The lower half of the circle**: `η(x, -√(r² - x²))`. -/
def etaArc (φ : ℝ → ℝ) (r x : ℝ) : ℝ := -√(r ^ 2 - x ^ 2) + rightTail φ x

/-- **`c` is the point of contact of the circle of radius `r` with a level set of `η`, at the minimum of `η` on the circle** (`ghd_02_19.tex:579, 658`). -/
def IsContact (φ : ℝ → ℝ) (r : ℝ) (c : ℝ × ℝ) : Prop :=
  c.1 ^ 2 + c.2 ^ 2 = r ^ 2 ∧ ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = r ^ 2 → p ≠ c → eta φ c < eta φ p

theorem IsContact.unique {c c' : ℝ × ℝ} (h : IsContact φ r c) (h' : IsContact φ r c') : c = c' := by
  by_contra hne
  exact lt_asymm (h.2 c' h'.1 (Ne.symm hne)) (h'.2 c h.1 hne)

namespace IsBump

variable (h : IsBump φ r)
include h

theorem rightTail_anti : Antitone (rightTail φ) := fun a _ hab ↦
  setIntegral_mono_set (h.profile.conv₁ a) (Eventually.of_forall fun _ ↦ sq_nonneg _) (Ioi_subset_Ioi hab).eventuallyLE

theorem hasDerivAt_rightTail (x : ℝ) : HasDerivAt (rightTail φ) (-deriv φ x ^ 2) x := h.profile.hasDerivAt_integral₁ x

theorem continuous_rightTail : Continuous (rightTail φ) := continuous_iff_continuousAt.2 fun x ↦ (h.hasDerivAt_rightTail x).continuousAt

theorem continuous_eta : Continuous (eta φ) := continuous_snd.add (h.continuous_rightTail.comp continuous_fst)

theorem rightTail_le (x : ℝ) : rightTail φ x ≤ ∫ s, deriv φ s ^ 2 :=
  setIntegral_le_integral h.integrable (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- `ρ - ∫ φ'² ≤ F(ρ; η) ≤ ρ`. -/
theorem xiAlong_mem (η x : ℝ) : x - (∫ s, deriv φ s ^ 2) ≤ xiAlong φ η x ∧ xiAlong φ η x ≤ x :=
  ⟨sub_le_sub_left (setIntegral_le_integral h.integrable (Eventually.of_forall fun _ ↦ sq_nonneg _)) _,
    sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)⟩

theorem hasDerivAt_xiAlong (η x : ℝ) :
    HasDerivAt (xiAlong φ η) (1 - deriv φ x ^ 2 * deriv φ (η - rightTail φ x) ^ 2) x := h.profile.hasDerivAt_reduced η x

theorem continuous_xiAlong (η : ℝ) : Continuous (xiAlong φ η) := continuous_iff_continuousAt.2 fun x ↦ (h.hasDerivAt_xiAlong η x).continuousAt

/-- `F(·; η)` is strictly increasing over an interval on which the level set of `η` is outside the circle. -/
theorem strictMonoOn_xiAlong {η : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hout : ∀ x ∈ interior D, r ^ 2 < x ^ 2 + (η - rightTail φ x) ^ 2) : StrictMonoOn (xiAlong φ η) D :=
  strictMonoOn_of_deriv_pos hD (h.continuous_xiAlong η).continuousOn fun x hx ↦ by
    rw [(h.hasDerivAt_xiAlong η x).deriv]; linarith [h.outside _ _ (hout x hx)]

/-- `F(·; η)` is strictly decreasing over an interval on which the level set of `η` is inside the circle. -/
theorem strictAntiOn_xiAlong {η : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hin : ∀ x ∈ interior D, x ^ 2 + (η - rightTail φ x) ^ 2 < r ^ 2) : StrictAntiOn (xiAlong φ η) D :=
  strictAntiOn_of_deriv_neg hD (h.continuous_xiAlong η).continuousOn fun x hx ↦ by
    rw [(h.hasDerivAt_xiAlong η x).deriv]; linarith [h.inside _ _ (hin x hx)]

/-! ### Step 1: `η` along the circle -/

theorem continuous_etaArc : Continuous (etaArc φ r) := by
  have := h.continuous_rightTail
  unfold etaArc; fun_prop

theorem hasDerivAt_etaArc {x : ℝ} (hx : 0 < r ^ 2 - x ^ 2) : HasDerivAt (etaArc φ r) (x / √(r ^ 2 - x ^ 2) - deriv φ x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ r ^ 2 - y ^ 2) (-(2 * x)) x := by simpa using (hasDerivAt_pow 2 x).const_sub (r ^ 2)
  refine ((h1.sqrt hx.ne').neg.add (h.hasDerivAt_rightTail x)).congr_deriv ?_
  have := (Real.sqrt_pos.2 hx).ne'
  field_simp
  ring

/-- **Step 1** (`ghd_02_19.tex:579–603`), the lower half of the circle: `η` decreases strictly up to some `ρ_c ∈ (0, r)` and increases strictly after it. -/
theorem exists_etaArc : ∃ ρc ∈ Ioo 0 r, StrictAntiOn (etaArc φ r) (Icc (-r) ρc) ∧ StrictMonoOn (etaArc φ r) (Icc ρc r) := by
  have hr := h.pos
  let k : ℝ → ℝ := fun x ↦ x - deriv φ x ^ 2 * √(r ^ 2 - x ^ 2)
  have hk : Continuous k := by
    have := h.profile.contDiff_deriv₁.continuous
    fun_prop
  have hk0 : k 0 < 0 := by
    have h1 := h.deriv_pos 0 (by simpa using hr)
    have h2 : 0 < √(r ^ 2 - 0 ^ 2) := Real.sqrt_pos.2 (by rw [zero_pow two_ne_zero, sub_zero]; exact pow_pos hr 2)
    simp only [k]; nlinarith [mul_pos h1 h2]
  have hkr : 0 < k r := by simpa [k] using hr
  have hmono : StrictMonoOn k (Icc 0 r) := fun x hx y hy hxy ↦ by
    have h1 : deriv φ y ^ 2 ≤ deriv φ x ^ 2 := h.anti hx hy hxy.le
    have h2 : √(r ^ 2 - y ^ 2) ≤ √(r ^ 2 - x ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hx.1])
    have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (sq_nonneg _)
    simp only [k]; linarith
  obtain ⟨ρc, hρ, h0⟩ := intermediate_value_Ioo hr.le hk.continuousOn (show (0 : ℝ) ∈ Ioo (k 0) (k r) from ⟨hk0, hkr⟩)
  have hpos : ∀ x ∈ Ioo (-r) r, 0 < r ^ 2 - x ^ 2 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  have hd : ∀ x ∈ Ioo (-r) r, deriv (etaArc φ r) x = k x / √(r ^ 2 - x ^ 2) := fun x hx ↦ by
    rw [(h.hasDerivAt_etaArc (hpos x hx)).deriv]
    have := (Real.sqrt_pos.2 (hpos x hx)).ne'
    simp only [k]; field_simp
  refine ⟨ρc, hρ, strictAntiOn_of_deriv_neg (convex_Icc _ _) h.continuous_etaArc.continuousOn fun x hx ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous_etaArc.continuousOn fun x hx ↦ ?_⟩
  · rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-r) r := ⟨hx.1, hx.2.trans hρ.2⟩
    rw [hd x hx']
    refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.2 (hpos x hx'))
    rcases lt_or_ge x 0 with h1 | h1
    · have := mul_nonneg (sq_nonneg (deriv φ x)) (Real.sqrt_nonneg (r ^ 2 - x ^ 2))
      simp only [k]; linarith
    · rw [← h0]; exact hmono ⟨h1, hx'.2.le⟩ ⟨hρ.1.le, hρ.2.le⟩ hx.2
  · rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-r) r := ⟨by linarith [hρ.1, hx.1], hx.2⟩
    rw [hd x hx']
    refine div_pos ?_ (Real.sqrt_pos.2 (hpos x hx'))
    rw [← h0]; exact hmono ⟨hρ.1.le, hρ.2.le⟩ ⟨(hρ.1.trans hx.1).le, hx'.2.le⟩ hx.1

/-- **The point of contact `(ρ_c, σ_c)`** (`ghd_02_19.tex:601, 658`): `0 < ρ_c < r`, `σ_c = -√(r² - ρ_c²) < 0`. -/
theorem exists_isContact : ∃ c : ℝ × ℝ, IsContact φ r c ∧ c.1 ∈ Ioo 0 r ∧ c.2 ∈ Ioo (-r) 0 ∧ c.2 = -√(r ^ 2 - c.1 ^ 2) ∧
    StrictAntiOn (etaArc φ r) (Icc (-r) c.1) ∧ StrictMonoOn (etaArc φ r) (Icc c.1 r) := by
  have hr := h.pos
  obtain ⟨ρc, hρ, ha, hm⟩ := h.exists_etaArc
  have hp : 0 < r ^ 2 - ρc ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hs := Real.sq_sqrt hp.le
  have hs0 := Real.sqrt_pos.2 hp
  refine ⟨(ρc, -√(r ^ 2 - ρc ^ 2)), ⟨by simp only [neg_sq, hs]; ring, fun p hpr hne ↦ ?_⟩, hρ, ⟨by nlinarith [hρ.1], by linarith⟩, rfl, ha, hm⟩
  have h1 : -√(r ^ 2 - p.1 ^ 2) ≤ p.2 := by
    rw [show r ^ 2 - p.1 ^ 2 = p.2 ^ 2 by linarith, Real.sqrt_sq_eq_abs]; exact neg_abs_le _
  have hx : p.1 ∈ Icc (-r) r := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le)
  have h2 : etaArc φ r p.1 ≤ eta φ p := by simp only [etaArc, eta]; linarith
  change etaArc φ r ρc < eta φ p
  rcases lt_trichotomy p.1 ρc with h3 | h3 | h3
  · exact (ha ⟨hx.1, h3.le⟩ ⟨by linarith [hρ.1], le_rfl⟩ h3).trans_le h2
  · refine lt_of_le_of_ne (h3 ▸ h2) fun h4 ↦ hne (Prod.ext h3 ?_)
    simp only [etaArc, eta, h3] at h4
    simp only; linarith
  · exact (hm ⟨le_rfl, hρ.2.le⟩ ⟨h3.le, hx.2⟩ h3).trans_le h2

variable {c : ℝ × ℝ} (hc : IsContact φ r c)
include hc

theorem contact_facts : c.1 ∈ Ioo 0 r ∧ c.2 ∈ Ioo (-r) 0 ∧ c.2 = -√(r ^ 2 - c.1 ^ 2) ∧
    StrictAntiOn (etaArc φ r) (Icc (-r) c.1) ∧ StrictMonoOn (etaArc φ r) (Icc c.1 r) := by
  obtain ⟨c', h1, h2⟩ := h.exists_isContact
  rwa [hc.unique h1]

theorem etaArc_contact : etaArc φ r c.1 = eta φ c := by rw [etaArc, eta, ← (h.contact_facts hc).2.2.1]

/-- The disc is in `{η ≥ η_min}`. -/
theorem outside_of_eta_lt {p : ℝ × ℝ} (hp : eta φ p < eta φ c) : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra! hn
  obtain ⟨h1, -, -, ha, hm⟩ := h.contact_facts hc
  have h2 : √(r ^ 2 - p.1 ^ 2) ≥ -p.2 := (neg_le_abs _).trans (Real.abs_le_sqrt (by linarith))
  have hx : p.1 ∈ Icc (-r) r := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) h.pos.le)
  have h3 : etaArc φ r p.1 ≤ eta φ p := by simp only [etaArc, eta]; linarith
  rw [← h.etaArc_contact hc] at hp
  rcases le_total p.1 c.1 with h4 | h4
  · exact absurd (ha.antitoneOn ⟨hx.1, h4⟩ ⟨by linarith [h1.1, h.pos], le_rfl⟩ h4) (not_le.2 (h3.trans_lt hp))
  · exact absurd (hm.monotoneOn ⟨le_rfl, h1.2.le⟩ ⟨h4, hx.2⟩ h4) (not_le.2 (h3.trans_lt hp))

omit h hc in
/-- A point outside the circle with `|ρ| < r`, `σ < 0` is below the lower half of the circle. -/
theorem eta_lt_etaArc {p : ℝ × ℝ} (hp : r ^ 2 < p.1 ^ 2 + p.2 ^ 2) (h2 : p.2 < 0) : eta φ p < etaArc φ r p.1 := by
  have h3 : √(r ^ 2 - p.1 ^ 2) < -p.2 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  simp only [etaArc, eta]; linarith

omit h hc in
theorem etaArc_le_eta {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2) : etaArc φ r p.1 ≤ eta φ p := by
  have h2 : √(r ^ 2 - p.1 ^ 2) ≥ -p.2 := (neg_le_abs _).trans (Real.abs_le_sqrt (by linarith))
  simp only [etaArc, eta]; linarith

end IsBump

/-! ### Step 3: the regions -/

/-- **`V_a`** (`ghd_02_19.tex:659–661`): `{η < η_min} ∪ {σ < -r₀} ∪ ({0 < ρ < ρ_c} ∩ {r > r₀} ∩ {σ < σ_c}) ∪ {ρ > ρ₀}`. -/
def regionA (φ : ℝ → ℝ) (r : ℝ) (c : ℝ × ℝ) (ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | eta φ p < eta φ c} ∪ {p | p.2 < -r} ∪ ({p | 0 < p.1 ∧ p.1 < c.1} ∩ {p | r ^ 2 < p.1 ^ 2 + p.2 ^ 2} ∩ {p | p.2 < c.2}) ∪ {p | ρ₀ < p.1}

/-- **`V_b`** (`ghd_02_19.tex:682–684`): `{η < η_min} ∪ {ρ > r₀} ∪ ({0 > σ > σ_c} ∩ {r > r₀} ∩ {ρ > ρ_c})`. -/
def regionB (φ : ℝ → ℝ) (r : ℝ) (c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | eta φ p < eta φ c} ∪ {p | r < p.1} ∪ ({p | c.2 < p.2 ∧ p.2 < 0} ∩ {p | r ^ 2 < p.1 ^ 2 + p.2 ^ 2} ∩ {p | c.1 < p.1})

namespace IsBump

variable (h : IsBump φ r) {c : ℝ × ℝ} (hc : IsContact φ r c) {ρ₀ : ℝ}
include h

theorem isOpen_regionA : IsOpen (regionA φ r c ρ₀) := by
  have := h.continuous_eta
  refine (((isOpen_lt this continuous_const).union (isOpen_lt continuous_snd continuous_const)).union
    (((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt continuous_const (by fun_prop)) |>.inter (isOpen_lt continuous_snd continuous_const))).union (isOpen_lt continuous_const continuous_fst)

theorem isOpen_regionB : IsOpen (regionB φ r c) := by
  have := h.continuous_eta
  exact ((isOpen_lt this continuous_const).union (isOpen_lt continuous_const continuous_fst)).union
    (((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt continuous_const (by fun_prop)) |>.inter (isOpen_lt continuous_const continuous_fst))

/-- `η` decreases to the past, strictly if `σ` does. -/
theorem eta_mono {p q : ℝ × ℝ} (h1 : p.1 ≤ q.1) (h2 : q.2 ≤ p.2) : eta φ q ≤ eta φ p := add_le_add h2 (h.rightTail_anti h1)

theorem eta_strictMono {p q : ℝ × ℝ} (h1 : p.1 ≤ q.1) (h2 : q.2 < p.2) : eta φ q < eta φ p := add_lt_add_of_lt_of_le h2 (h.rightTail_anti h1)

include hc

/-- **`V_a` is a past set.** A point of its small piece that moves to the past stays in the piece until `ρ = ρ_c`, and is then in `{η < η_min}`. -/
theorem isPastRegion_regionA : IsPastRegion ⟨regionA φ r c ρ₀, h.isOpen_regionA⟩ := by
  obtain ⟨-, hc2, -⟩ := h.contact_facts hc
  rintro p (((hp | hp) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | hp) q hq1 hq2
  · exact .inl (.inl (.inl ((h.eta_mono hq1 hq2).trans_lt hp)))
  · exact .inl (.inl (.inr (hq2.trans_lt hp)))
  · have h4 : p.2 < c.2 := h4
    have h3 : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := h3
    rcases lt_or_ge q.1 c.1 with h5 | h5
    · refine .inl (.inr ⟨⟨⟨h1.trans_le hq1, h5⟩, ?_⟩, hq2.trans_lt h4⟩)
      change r ^ 2 < q.1 ^ 2 + q.2 ^ 2
      nlinarith [hc2.2]
    · exact .inl (.inl (.inl (h.eta_strictMono h5 (hq2.trans_lt h4))))
  · exact .inr (lt_of_lt_of_le hp hq1)

/-- **`V_b` is a past set.** -/
theorem isPastRegion_regionB : IsPastRegion ⟨regionB φ r c, h.isOpen_regionB⟩ := by
  obtain ⟨hc1, -⟩ := h.contact_facts hc
  rintro p ((hp | hp) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) q hq1 hq2
  · exact .inl (.inl ((h.eta_mono hq1 hq2).trans_lt hp))
  · exact .inl (.inr (lt_of_lt_of_le hp hq1))
  · have h4 : c.1 < p.1 := h4
    have h3 : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := h3
    rcases lt_or_ge c.2 q.2 with h5 | h5
    · refine .inr ⟨⟨⟨h5, hq2.trans_lt h2⟩, ?_⟩, h4.trans_le hq1⟩
      change r ^ 2 < q.1 ^ 2 + q.2 ^ 2
      nlinarith [hc1.1]
    · exact .inl (.inl (by
        have h6 : rightTail φ q.1 ≤ rightTail φ c.1 := h.rightTail_anti (h4.le.trans hq1)
        change q.2 + _ < c.2 + _
        refine lt_of_le_of_ne (add_le_add h5 h6) fun h7 ↦ ?_
        have h8 : q.2 = c.2 := by linarith
        have h9 : rightTail φ q.1 = rightTail φ c.1 := by linarith
        -- the tail decreases strictly on `[ρ_c, r]`
        have h10 : StrictAntiOn (rightTail φ) (Icc c.1 r) := strictAntiOn_of_deriv_neg (convex_Icc _ _) h.continuous_rightTail.continuousOn
          fun x hx ↦ by
            rw [interior_Icc] at hx
            rw [(h.hasDerivAt_rightTail x).deriv]
            linarith [h.deriv_pos x (abs_lt.2 ⟨by linarith [hc1.1, hx.1, h.pos], hx.2⟩)]
        have h11 := h10 (left_mem_Icc.2 hc1.2.le) (show min q.1 r ∈ Icc c.1 r from ⟨le_min (h4.le.trans hq1) hc1.2.le, min_le_right _ _⟩)
          (lt_min (h4.trans_le hq1) hc1.2)
        linarith [h.rightTail_anti (min_le_left q.1 r)]))

/-! ### Step 2: `Ψ` is injective on the regions -/

/-- The level set of `η` through a point of `V_a` with `ρ ≤ ρ₀` is outside the circle to the left of the point. -/
theorem regionA_left {p : ℝ × ℝ} (hp : p ∈ regionA φ r c ρ₀) (hp0 : p.1 ≤ ρ₀) {x : ℝ} (hx : x ≤ p.1) :
    r ^ 2 < x ^ 2 + (eta φ p - rightTail φ x) ^ 2 := by
  obtain ⟨hc1, hc2, -, ha, -⟩ := h.contact_facts hc
  set y := eta φ p - rightTail φ x with hy
  have hey : eta φ (x, y) = eta φ p := by simp [eta, hy]
  have hyp : y ≤ p.2 := by
    have := h.rightTail_anti hx
    simp only [hy, eta]; linarith
  rcases hp with ((hp | hp) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | hp
  · exact h.outside_of_eta_lt hc (p := (x, y)) (by rw [hey]; exact hp)
  · have hp : p.2 < -r := hp
    nlinarith [sq_nonneg x, h.pos]
  · have h4 : p.2 < c.2 := h4
    have h3 : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := h3
    by_contra! hn
    have h5 : x ^ 2 < p.1 ^ 2 := by nlinarith [hc2.2]
    have h6 : -p.1 < x := (abs_lt.1 (abs_lt_of_sq_lt_sq h5 h1.le)).1
    have h7 : x < p.1 := (abs_lt.1 (abs_lt_of_sq_lt_sq h5 h1.le)).2
    have h8 := etaArc_le_eta (φ := φ) (p := (x, y)) hn
    have h9 := eta_lt_etaArc (φ := φ) h3 (h4.trans hc2.2)
    have h10 := ha ⟨by linarith [hc1.2], h7.le.trans h2.le⟩ ⟨by linarith [h.pos], h2.le⟩ h7
    rw [hey] at h8
    exact lt_asymm h10 (h8.trans_lt h9)
  · exact absurd hp0 (not_le.2 hp)

/-- The level set of `η` through a point of `V_b` is outside the circle to the right of the point. -/
theorem regionB_right {p : ℝ × ℝ} (hp : p ∈ regionB φ r c) {x : ℝ} (hx : p.1 ≤ x) :
    r ^ 2 < x ^ 2 + (eta φ p - rightTail φ x) ^ 2 := by
  obtain ⟨hc1, hc2, -, -, hm⟩ := h.contact_facts hc
  set y := eta φ p - rightTail φ x with hy
  have hey : eta φ (x, y) = eta φ p := by simp [eta, hy]
  rcases hp with (hp | hp) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact h.outside_of_eta_lt hc (p := (x, y)) (by rw [hey]; exact hp)
  · have hp : r < p.1 := hp
    nlinarith [sq_nonneg y, h.pos]
  · have h4 : c.1 < p.1 := h4
    have h3 : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := h3
    by_contra! hn
    have hxr : x ≤ r := (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) h.pos.le)).2
    have h8 := etaArc_le_eta (φ := φ) (p := (x, y)) hn
    have h9 := eta_lt_etaArc (φ := φ) h3 h2
    have h10 := hm.monotoneOn ⟨h4.le, hx.trans hxr⟩ ⟨h4.le.trans hx, hxr⟩ hx
    rw [hey] at h8
    exact absurd h10 (not_le.2 (h8.trans_lt h9))

/-- On `V_a` a point with `η ≥ η_min` and `ρ ≤ ρ₀` has `ρ < ρ_c`. -/
theorem regionA_fst_lt {p : ℝ × ℝ} (hp : p ∈ regionA φ r c ρ₀) (hp0 : p.1 ≤ ρ₀) (hη : eta φ c ≤ eta φ p) : p.1 < c.1 := by
  obtain ⟨-, hc2, -⟩ := h.contact_facts hc
  rcases hp with ((hp | hp) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | hp
  · exact absurd hη (not_le.2 hp)
  · by_contra! hn
    exact absurd hη (not_le.2 (h.eta_strictMono hn (lt_trans hp hc2.1)))
  · exact h2
  · exact absurd hp0 (not_le.2 hp)

/-- **`Ψ` is injective on `V_a`** (`ghd_02_19.tex:663`), for every `ρ₀ ≥ r + ∫ φ'²`. -/
theorem injOn_regionA (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) : InjOn (hodograph φ φ) (regionA φ r c ρ₀) := by
  obtain ⟨hc1, -⟩ := h.contact_facts hc
  have hr0 : r ≤ ρ₀ := by have : 0 ≤ ∫ s, deriv φ s ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _; linarith
  intro p hp q hq hpq
  wlog hle : p.1 ≤ q.1 generalizing p q
  · exact (this hq hp hpq.symm (le_of_not_ge hle)).symm
  have he : eta φ p = eta φ q := congrArg Prod.snd hpq
  have hF : xiAlong φ (eta φ q) p.1 = xiAlong φ (eta φ q) q.1 := by
    have h1 := congrArg Prod.fst hpq
    rwa [hodograph_fst_eq, hodograph_fst_eq, he] at h1
  have key : p.1 = q.1 → p = q := fun h1 ↦ Prod.ext h1 (by simp only [eta, h1] at he; linarith)
  apply key
  rcases lt_or_ge (eta φ q) (eta φ c) with hη | hη
  · -- the whole level set is outside the circle
    refine (h.strictMonoOn_xiAlong (η := eta φ q) convex_univ fun x _ ↦ ?_).injOn (mem_univ _) (mem_univ _) hF
    exact h.outside_of_eta_lt hc (p := (x, eta φ q - rightTail φ x)) (by simpa [eta] using hη)
  · rcases le_or_gt q.1 ρ₀ with h1 | h1
    · refine (h.strictMonoOn_xiAlong (η := eta φ q) (convex_Iic q.1) fun x hx ↦ ?_).injOn hle self_mem_Iic hF
      exact h.regionA_left hc hq h1 (mem_Iic.1 (interior_subset hx))
    · rcases le_or_gt p.1 ρ₀ with h2 | h2
      · -- a point of the left piece and a point of `{ρ > ρ₀}`
        exfalso
        have h3 := h.regionA_fst_lt hc hp h2 (he ▸ hη)
        have h4 := (h.xiAlong_mem (eta φ q) p.1).2
        have h5 := (h.xiAlong_mem (eta φ q) q.1).1
        linarith [hc1.2]
      · refine (h.strictMonoOn_xiAlong (η := eta φ q) (convex_Ici ρ₀) fun x hx ↦ ?_).injOn h2.le h1.le hF
        rw [interior_Ici] at hx
        have hx : ρ₀ < x := hx
        nlinarith [sq_nonneg (eta φ q - rightTail φ x), h.pos]

/-- **`Ψ` is injective on `V_b`** (`ghd_02_19.tex:685`). -/
theorem injOn_regionB : InjOn (hodograph φ φ) (regionB φ r c) := by
  intro p hp q hq hpq
  wlog hle : p.1 ≤ q.1 generalizing p q
  · exact (this hq hp hpq.symm (le_of_not_ge hle)).symm
  have he : eta φ p = eta φ q := congrArg Prod.snd hpq
  have hF : xiAlong φ (eta φ p) p.1 = xiAlong φ (eta φ p) q.1 := by
    have h1 := congrArg Prod.fst hpq
    rwa [hodograph_fst_eq, hodograph_fst_eq, ← he] at h1
  have h1 : p.1 = q.1 := (h.strictMonoOn_xiAlong (η := eta φ p) (convex_Ici p.1) fun x hx ↦
    h.regionB_right hc hp (interior_subset hx)).injOn self_mem_Ici hle hF
  exact Prod.ext h1 (by simp only [eta, h1] at he; linarith)

/-! ### Step 3: the two developments -/

theorem isGHDRegion_regionA (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) (hT : ρ₀ < T) :
    IsGHDRegion φ φ (-T) ⟨regionA φ r c ρ₀, h.isOpen_regionA⟩ := by
  have hr0 : r ≤ ρ₀ := by have : 0 ≤ ∫ s, deriv φ s ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _; linarith
  refine ⟨h.isPastRegion_regionA hc, h.injOn_regionA hc hρ₀, fun p hp ↦ (h.outside _ _ ?_).ne, fun p hp ↦ ?_⟩
  · rcases le_or_gt p.1 ρ₀ with h1 | h1
    · simpa [eta] using h.regionA_left hc hp h1 le_rfl
    · nlinarith [sq_nonneg p.2, h.pos]
  · have h1 : p.2 - p.1 ≤ -(2 * T) := by
      have h2 := rightTail_nonneg (φ := φ) p.1
      have h3 : 0 ≤ ∫ x in Iic p.2, deriv φ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have h4 : (p.2 + rightTail φ p.1 - (p.1 - ∫ x in Iic p.2, deriv φ x ^ 2)) / 2 = -T := by
        rw [hodographPt, nullCoord_symm_apply] at hp; exact hp
      linarith
    rcases lt_or_ge ρ₀ p.1 with h2 | h2
    · exact .inr h2
    · exact .inl (.inl (.inr (show p.2 < -r by linarith)))

theorem isGHDRegion_regionB (hT : r < T) (hT' : (∫ s, deriv φ s ^ 2) - eta φ c < T) :
    IsGHDRegion φ φ (-T) ⟨regionB φ r c, h.isOpen_regionB⟩ := by
  refine ⟨h.isPastRegion_regionB hc, h.injOn_regionB hc, fun p hp ↦ (h.outside _ _ ?_).ne, fun p hp ↦ ?_⟩
  · simpa [eta] using h.regionB_right hc hp le_rfl
  · have h1 : p.2 - p.1 ≤ -(2 * T) := by
      have h2 := rightTail_nonneg (φ := φ) p.1
      have h3 : 0 ≤ ∫ x in Iic p.2, deriv φ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have h4 : (p.2 + rightTail φ p.1 - (p.1 - ∫ x in Iic p.2, deriv φ x ^ 2)) / 2 = -T := by
        rw [hodographPt, nullCoord_symm_apply] at hp; exact hp
      linarith
    rcases lt_or_ge r p.1 with h2 | h2
    · exact .inl (.inr h2)
    · have h3 := h.rightTail_le p.1
      exact .inl (.inl (show p.2 + rightTail φ p.1 < eta φ c by linarith))

/-! ### Step 4: a point with two preimages -/

/-- **Step 4 of the paper's proof, at a level `η < η_min + ε`** (`ghd_02_19.tex:702–723`): a point of `V_a` with `σ < σ_c` and a point of `V_b`, distinct, with the same image. They are on a level set of
`η`, on the two sides of the circle. -/
theorem exists_crossing_lt (ρ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ p ∈ regionA φ r c ρ₀, ∃ q ∈ regionB φ r c, p.2 < c.2 ∧ eta φ q < eta φ c + ε ∧ p ≠ q ∧
    hodograph φ φ p = hodograph φ φ q := by
  obtain ⟨hc1, hc2, hc3, ha, hm⟩ := h.contact_facts hc
  have hr := h.pos
  -- the level `η`
  have e1 : etaArc φ r c.1 < etaArc φ r 0 := ha ⟨by linarith, hc1.1.le⟩ ⟨by linarith [hc1.1], le_rfl⟩ hc1.1
  have e2 : etaArc φ r c.1 < etaArc φ r r := hm ⟨le_rfl, hc1.2.le⟩ ⟨hc1.2.le, le_rfl⟩ hc1.2
  have e3 : etaArc φ r c.1 < eta φ c + ε := by rw [h.etaArc_contact hc]; linarith
  obtain ⟨η, hη, hη''⟩ := exists_between (lt_min (lt_min e1 e2) e3)
  obtain ⟨hη', hηε⟩ := lt_min_iff.1 hη''
  obtain ⟨hη0, hηr⟩ := lt_min_iff.1 hη'
  -- where it enters and leaves the disc
  obtain ⟨ρe, hρe, hee⟩ := intermediate_value_Ioo' hc1.1.le h.continuous_etaArc.continuousOn (show η ∈ Ioo _ _ from ⟨hη, hη0⟩)
  obtain ⟨ρl, hρl, hel⟩ := intermediate_value_Ioo hc1.2.le h.continuous_etaArc.continuousOn (show η ∈ Ioo _ _ from ⟨hη, hηr⟩)
  set y : ℝ → ℝ := fun x ↦ η - rightTail φ x with hy
  have hyη : ∀ x, eta φ (x, y x) = η := fun x ↦ by simp [eta, hy]
  have ymono : Monotone y := fun a b hab ↦ sub_le_sub_left (h.rightTail_anti hab) η
  have yr : y r < 0 := by
    have : etaArc φ r r = rightTail φ r := by simp [etaArc]
    simp only [hy]; linarith
  have harc : ∀ x, y x - -√(r ^ 2 - x ^ 2) = η - etaArc φ r x := fun x ↦ by simp only [hy, etaArc]; ring
  have hsq : ∀ x ∈ Ioo 0 r, √(r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := fun x hx ↦ Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  -- outside, below the lower half of the circle
  have hbelow : ∀ x ∈ Ioo 0 r, η < etaArc φ r x → r ^ 2 < x ^ 2 + y x ^ 2 := fun x hx h1 ↦ by
    have h2 := harc x
    nlinarith [hsq x hx, Real.sqrt_nonneg (r ^ 2 - x ^ 2)]
  -- `F` decreases between the two
  have hdec : xiAlong φ η ρl < xiAlong φ η ρe := by
    refine h.strictAntiOn_xiAlong (convex_Icc ρe ρl) (fun x hx ↦ ?_) (left_mem_Icc.2 (hρe.2.trans hρl.1).le) (right_mem_Icc.2 (hρe.2.trans hρl.1).le)
      (hρe.2.trans hρl.1)
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo 0 r := ⟨hρe.1.trans hx.1, hx.2.trans hρl.2⟩
    have h1 : etaArc φ r x < η := by
      rcases le_total x c.1 with h2 | h2
      · rw [← hee]; exact ha ⟨by linarith [hρe.1], hρe.2.le⟩ ⟨by linarith [hx'.1], h2⟩ hx.1
      · rw [← hel]; exact hm ⟨h2, hx'.2.le⟩ ⟨hρl.1.le, hρl.2.le⟩ hx.2
    have h2 := harc x
    have h3 : y x < 0 := (ymono hx'.2.le).trans_lt yr
    change x ^ 2 + y x ^ 2 < r ^ 2
    nlinarith [hsq x hx', Real.sqrt_nonneg (r ^ 2 - x ^ 2)]
  -- a point just before the entry
  obtain ⟨x₁, hx₁, hF₁⟩ : ∃ x₁ ∈ Ioo 0 ρe, xiAlong φ η ρl < xiAlong φ η x₁ := by
    have h1 : ∀ᶠ x in 𝓝[<] ρe, xiAlong φ η ρl < xiAlong φ η x :=
      ((h.continuous_xiAlong η).continuousAt.eventually_const_lt hdec).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsLT hρe.1)).exists
    exact ⟨x, hx', hx⟩
  -- the same value after the exit
  obtain ⟨x₂, hx₂, hF₂⟩ : ∃ x₂ ∈ Ioi ρl, xiAlong φ η x₂ = xiAlong φ η x₁ := by
    set B := max ρl (xiAlong φ η x₁ + ∫ s, deriv φ s ^ 2)
    have h1 : xiAlong φ η x₁ ≤ xiAlong φ η B := by
      have := (h.xiAlong_mem η B).1
      linarith [le_max_right ρl (xiAlong φ η x₁ + ∫ s, deriv φ s ^ 2)]
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (le_max_left _ _ : ρl ≤ B) (h.continuous_xiAlong η).continuousOn ⟨hF₁.le, h1⟩
    refine ⟨x, lt_of_le_of_ne hx.1 fun h2 ↦ ?_, hx'⟩
    rw [← h2] at hx'; exact hF₁.ne hx'
  have hx₂ : ρl < x₂ := hx₂
  have hyc : y x₁ < c.2 := by
    have h1 := harc ρe
    have h2 : √(r ^ 2 - c.1 ^ 2) < √(r ^ 2 - ρe ^ 2) := Real.sqrt_lt_sqrt (by nlinarith [hc1.1, hc1.2]) (by nlinarith [hρe.1, hρe.2])
    linarith [ymono hx₁.2.le]
  refine ⟨(x₁, y x₁), .inl (.inr ⟨⟨⟨hx₁.1, hx₁.2.trans hρe.2⟩, ?_⟩, hyc⟩), (x₂, y x₂), ?_, hyc, by rwa [hyη], ?_, ?_⟩
  · refine hbelow x₁ ⟨hx₁.1, by linarith [hx₁.2, hρe.2, hc1.2]⟩ ?_
    rw [← hee]
    exact ha ⟨by linarith [hx₁.1], by linarith [hx₁.2, hρe.2]⟩ ⟨by linarith [hρe.1], hρe.2.le⟩ hx₁.2
  · rcases lt_or_ge r x₂ with h1 | h1
    · exact .inl (.inr h1)
    · have h3 : c.1 < x₂ := hρl.1.trans hx₂
      refine .inr ⟨⟨⟨?_, (ymono h1).trans_lt yr⟩, ?_⟩, h3⟩
      · change c.2 < y x₂
        have h4 := harc ρl
        have h5 : √(r ^ 2 - ρl ^ 2) < √(r ^ 2 - c.1 ^ 2) := Real.sqrt_lt_sqrt (by nlinarith [hρl.1, hρl.2, hc1.1]) (by nlinarith [hρl.1, hc1.1])
        linarith [ymono hx₂.le]
      · have h6 : η < etaArc φ r x₂ := by rw [← hel]; exact hm ⟨hρl.1.le, hρl.2.le⟩ ⟨h3.le, h1⟩ hx₂
        change r ^ 2 < x₂ ^ 2 + y x₂ ^ 2
        rcases h1.eq_or_lt with h7 | h7
        · rw [h7]; nlinarith
        · exact hbelow x₂ ⟨hc1.1.trans h3, h7⟩ h6
  · intro h1
    have h2 : x₁ = x₂ := congrArg Prod.fst h1
    linarith [hx₁.2, hρe.2, hρl.1]
  · refine Prod.ext ?_ ?_
    · rw [hodograph_fst_eq, hodograph_fst_eq, hyη, hyη]; exact hF₂.symm
    · rw [hodograph_snd_eq, hodograph_snd_eq, hyη, hyη]

/-- **Step 4** (`ghd_02_19.tex:702–723`): a point of `V_a` and a point of `V_b`, distinct, with the same image by `Ψ`. They are on a level set `η = η_min + ε`, on
the two sides of the circle. -/
theorem exists_crossing (ρ₀ : ℝ) : ∃ p ∈ regionA φ r c ρ₀, ∃ q ∈ regionB φ r c, p ≠ q ∧ hodograph φ φ p = hodograph φ φ q := by
  obtain ⟨p, hp, q, hq, -, -, he⟩ := h.exists_crossing_lt hc ρ₀ one_pos
  exact ⟨p, hp, q, hq, he⟩

end IsBump

/-! ### The profile of the paper -/

/-- **The profile of the paper** (`ghd_02_19.tex:445–449`): `φ(x) = ∫_{-∞}^x a e^{-t²} dt`. -/
def gaussProfile (a x : ℝ) : ℝ := ∫ s in Iic x, a * Real.exp (-s ^ 2)

theorem integrable_gauss (a : ℝ) : Integrable fun s : ℝ ↦ a * Real.exp (-s ^ 2) := by
  simpa using (integrable_exp_neg_mul_sq one_pos).const_mul a

theorem hasDerivAt_gaussProfile (a x : ℝ) : HasDerivAt (gaussProfile a) (a * Real.exp (-x ^ 2)) x := by
  have hc : Continuous fun s : ℝ ↦ a * Real.exp (-s ^ 2) := by fun_prop
  have e : gaussProfile a = fun s ↦ (∫ x in Iic (0 : ℝ), a * Real.exp (-x ^ 2)) + ∫ x in (0 : ℝ)..s, a * Real.exp (-x ^ 2) := by
    funext s
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrable_gauss a).integrableOn (integrable_gauss a).integrableOn, gaussProfile]
    ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

/-- `φ'(x) = a e^{-x²}`. -/
theorem deriv_gaussProfile (a : ℝ) : deriv (gaussProfile a) = fun x ↦ a * Real.exp (-x ^ 2) := funext fun x ↦ (hasDerivAt_gaussProfile a x).deriv

theorem contDiff_gaussProfile (a : ℝ) : ContDiff ℝ ∞ (gaussProfile a) := contDiff_infty_iff_deriv.2
  ⟨fun x ↦ (hasDerivAt_gaussProfile a x).differentiableAt, by rw [deriv_gaussProfile]; fun_prop⟩

theorem strictMono_gaussProfile {a : ℝ} (ha : 0 < a) : StrictMono (gaussProfile a) := strictMono_of_deriv_pos fun x ↦ by
  rw [deriv_gaussProfile]; positivity

theorem deriv_gaussProfile_sq (a x : ℝ) : deriv (gaussProfile a) x ^ 2 = a ^ 2 * Real.exp (-(2 * x ^ 2)) := by
  rw [deriv_gaussProfile, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- `(Φ₁'(ρ) Φ₂'(σ))² = (a² e^{-r²})²`: the printed `Φ₁'(ρ)² Φ₂'(σ)² = a² e^{-r²}` (`ghd_02_19.tex:450`) is `Φ₁'(ρ) Φ₂'(σ) = a² e^{-r²}`. -/
theorem deriv_gaussProfile_mul (a x y : ℝ) :
    deriv (gaussProfile a) x * deriv (gaussProfile a) y = a ^ 2 * Real.exp (-(x ^ 2 + y ^ 2)) ∧
    deriv (gaussProfile a) x ^ 2 * deriv (gaussProfile a) y ^ 2 = (a ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) ^ 2 := by
  have h1 : deriv (gaussProfile a) x * deriv (gaussProfile a) y = a ^ 2 * Real.exp (-(x ^ 2 + y ^ 2)) := by
    rw [deriv_gaussProfile, neg_add, Real.exp_add]; ring
  exact ⟨h1, by rw [← h1, mul_pow]⟩

/-- `r₀ = √(2 log a)` (`ghd_02_19.tex:450`). -/
def bumpRadius (a : ℝ) : ℝ := √(2 * Real.log a)

/-- **The profile of the paper has the properties used**, for every `a > 1` (`ghd_02_19.tex:450–457`). -/
theorem isBump_gaussProfile {a : ℝ} (ha : 1 < a) : IsBump (gaussProfile a) (bumpRadius a) := by
  have ha0 : 0 < a := one_pos.trans ha
  have hlog := Real.log_pos ha
  have hr : bumpRadius a ^ 2 = 2 * Real.log a := Real.sq_sqrt (by positivity)
  have hi : Integrable fun x ↦ deriv (gaussProfile a) x ^ 2 := by
    simp only [deriv_gaussProfile_sq]
    simpa using (integrable_exp_neg_mul_sq two_pos).const_mul (a ^ 2)
  have ha2 : a ^ 2 = Real.exp (2 * Real.log a) := by rw [two_mul, Real.exp_add, Real.exp_log ha0]; ring
  have e : ∀ x y : ℝ, a ^ 2 * Real.exp (-(x ^ 2 + y ^ 2)) = Real.exp (bumpRadius a ^ 2 - (x ^ 2 + y ^ 2)) := fun x y ↦ by
    rw [hr, ha2, ← Real.exp_add]; rfl
  refine ⟨.of_integrable (contDiff_gaussProfile a) (contDiff_gaussProfile a) hi hi, hi, Real.sqrt_pos.2 (by positivity), fun x _ ↦ ?_,
    fun x hx y _ hxy ↦ ?_, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [deriv_gaussProfile_sq]; positivity
  · simp only [deriv_gaussProfile_sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg a)
    nlinarith [hx.1]
  · rw [(deriv_gaussProfile_mul a x y).2, e]
    exact pow_lt_one₀ (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)) two_ne_zero
  · rw [(deriv_gaussProfile_mul a x y).2, e]
    exact one_lt_pow₀ (Real.one_lt_exp_iff.2 (by linarith)) two_ne_zero

end BornInfeld

end Quasilinear

end Lorentz
