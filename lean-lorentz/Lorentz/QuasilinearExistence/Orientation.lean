import Lorentz.QuasilinearExistence.Patching
import Lorentz.QuasilinearUniqueness.Examples
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Time orientations of `g(u, du)`, for `g` Lorentz metric valued

Programme target T-loc-quasilinear-existence (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:812`: « `g` is a smooth Lorentz metric valued function ».

* `exists_continuous_timelike`: a continuous family of Lorentz forms on a vector space has a continuous family of timelike vectors.
* `nonempty_timeOrientation_of_isLorentzForm`: so `g(u, du)` is time-orientable for every `u` of class C¹, on every open set, `(u, du)` having its values in the vector space
  `ℝ × V*`.
* `turnG k`: `g(u, du)(v, w) = Re (ζ̄ᵏ v w)` on `ℂ`, `ζ` the gradient of `u`; it is Lorentzian where `ζ ≠ 0`. `u = |z|²/2` solves `g^{μν}(du) ∂_μ ∂_ν u = 0` on `ℂ ∖ {0}`
  (`turnU_isSolution`), and there `ζ = z`: the cones turn `k` half-turns around `0`.
* `turnG_one_not_timeOrientable`: for `k = 1` this solution, smooth, with Lorentzian metric, on a connected domain, has no time orientation. So « Lorentz metric valued » cannot be
  weakened to « Lorentzian along the solution » in `nonempty_timeOrientation_of_isLorentzForm`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` Lorentz metric valued (`:812`) | ✓ for all arguments, in the first two; only where `ζ ≠ 0` in the example |
| `g` continuous | ✓ |

## SCOPE (disclosed)

* The example is about the time orientation only. It is no counterexample to Theorem 4.75: a spacelike hypersurface of the plane has two sides near itself, and a side gives a time
  orientation near it. By hand, `Theorems` describes one in `ℝ³`, with a Möbius band.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v

section Orientation

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **A continuous family of Lorentz forms on a vector space `P` has a continuous family of timelike vectors.** The cone at `q` is the one reached from the cone at `0`
along the segment. -/
theorem exists_continuous_timelike {G : P → V →L[ℝ] V →L[ℝ] ℝ} (hG : Continuous G) (hL : ∀ q, IsLorentzForm (G q)) :
    ∃ T : P → V, Continuous T ∧ ∀ q, G q (T q) (T q) < 0 := by
  obtain ⟨N, hN, -⟩ := (hL 0).signature
  -- `c` is a continuous family of timelike vectors along `[0, s] q`
  let Good : P → ℝ → (ℝ → V) → Prop := fun q s c ↦ Continuous c ∧ (∀ t ∈ Icc 0 s, G (t • q) (c t) (c t) < 0) ∧ G 0 N (c 0) < 0
  have hne : ∀ q {v : V}, G q v v < 0 → v ≠ 0 := fun q v h h0 ↦ by simp [h0] at h
  have hray : ∀ (q : P) {a b : ℝ → V}, Continuous a → Continuous b → Continuous fun t : ℝ ↦ G (t • q) (a t) (b t) := fun q a b ha hb ↦
    ((hG.comp (continuous_id.smul continuous_const)).clm_apply ha).clm_apply hb
  -- two families stay in one cone
  have same : ∀ q {s : ℝ}, 0 ≤ s → ∀ {c c' : ℝ → V}, Good q s c → Good q s c' → G (s • q) (c s) (c' s) < 0 := by
    intro q s hs c c' ⟨hc, h1, h2⟩ ⟨hc', h1', h2'⟩
    have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
    have a := h1 0 h0
    have a' := h1' 0 h0
    rw [zero_smul] at a a'
    have hstart : G ((0 : ℝ) • q) (c 0) (c' 0) < 0 := by
      rw [zero_smul]
      exact (hL 0).neg_of_neg hN a h2 (hne 0 a') a'.le h2'
    by_contra hn
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc hs (hray q hc hc').continuousOn ⟨hstart.le, not_lt.1 hn⟩
    exact absurd ((hL _).pos_of_orthogonal (h1 t ht) h (hne _ (h1' t ht))) (not_lt.2 (h1' t ht).le)
  -- a family exists along the whole segment
  have hex : ∀ q, ∃ c, Good q 1 c := by
    intro q
    let A : Set ℝ := {s | ∃ c, Good q s c}
    have hA0 : (0 : ℝ) ∈ A := ⟨fun _ ↦ N, continuous_const, fun t ht ↦ by
      rw [show t = 0 from le_antisymm ht.2 ht.1, zero_smul]; exact hN, hN⟩
    have hdown : ∀ {s s'}, s ≤ s' → s' ∈ A → s ∈ A := fun h ⟨c, h1, h2, h3⟩ ↦ ⟨c, h1, fun t ht ↦ h2 t ⟨ht.1, ht.2.trans h⟩, h3⟩
    -- near each `x`, a family on `[0, s]` extends
    have hstep : ∀ x : ℝ, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 x, 0 ≤ y → y ≤ z → y ∈ A → z ∈ A := by
      intro x
      obtain ⟨m, hm, -⟩ := (hL (x • q)).signature
      have ho : IsOpen {t : ℝ | G (t • q) m m < 0} := isOpen_lt (hray q continuous_const continuous_const) continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x hm
      have hmt : ∀ t ∈ Metric.ball x ε, G (t • q) m m < 0 := fun t ht ↦ hball ht
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      filter_upwards [Metric.ball_mem_nhds x hε] with z hz hy0 hyz
      rintro ⟨c, hc, h1, h2⟩
      -- the sign of `m`
      obtain ⟨n, hn, hyn⟩ : ∃ n : V, (∀ t ∈ Metric.ball x ε, G (t • q) n n < 0) ∧ G (y • q) (c y) n < 0 := by
        have hcy := h1 y ⟨hy0, le_rfl⟩
        rcases lt_trichotomy (G (y • q) (c y) m) 0 with h | h | h
        · exact ⟨m, hmt, h⟩
        · exact absurd ((hL _).pos_of_orthogonal hcy h (hne _ (hmt y hy))) (not_lt.2 (hmt y hy).le)
        · exact ⟨-m, fun t ht ↦ by simpa using hmt t ht, by simpa using h⟩
      have hcy := h1 y ⟨hy0, le_rfl⟩
      -- `c y` stays timelike, in the cone of `n`, on `[y, y + δ]`
      have hev : ∀ᶠ t in 𝓝 y, G (t • q) (c y) (c y) < 0 ∧ G (t • q) (c y) n < 0 :=
        ((hray q continuous_const continuous_const).continuousAt.eventually_lt continuousAt_const hcy).and
          ((hray q continuous_const continuous_const).continuousAt.eventually_lt continuousAt_const hyn)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
      let l : ℝ → ℝ := fun t ↦ min 1 ((t - y) / (δ / 2))
      have hl : Continuous l := by fun_prop
      refine ⟨fun t ↦ if t ≤ y then c t else c y + l t • (n - c y), ?_, fun t ht ↦ ?_, ?_⟩
      · refine Continuous.if_le hc (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
        have ht : t = y := ht
        simp [l, ht]
      · by_cases hty : t ≤ y
        · simpa only [if_pos hty] using h1 t ⟨ht.1, hty⟩
        have hyt : y < t := not_le.1 hty
        simp only [if_neg hty]
        have htb : t ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy hz ⊢
          constructor <;> linarith [ht.2]
        rcases le_total 1 ((t - y) / (δ / 2)) with h | h
        · have : l t = 1 := min_eq_left h
          rw [this, one_smul, add_sub_cancel]
          exact hn t htb
        · have hlt : l t = (t - y) / (δ / 2) := min_eq_right h
          have hl0 : 0 ≤ l t := by rw [hlt]; exact div_nonneg (by linarith) (by linarith)
          have hl1 : l t ≤ 1 := min_le_left _ _
          have htd : t - y ≤ δ / 2 := by rwa [div_le_one (by linarith)] at h
          obtain ⟨e1, e2⟩ := hδ' (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          have e3 := hn t htb
          have e : G (t • q) (c y + l t • (n - c y)) (c y + l t • (n - c y)) =
              (1 - l t) ^ 2 * G (t • q) (c y) (c y) + 2 * ((1 - l t) * l t) * G (t • q) (c y) n + l t ^ 2 * G (t • q) n n := by
            simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, (hL (t • q)).symm n (c y)]
            ring
          rw [e]
          rcases hl0.eq_or_lt with h0 | h0
          · rw [← h0]; simpa using e1
          · nlinarith [mul_neg_of_pos_of_neg (pow_pos h0 2) e3, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - l t)) e1.le,
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 hl1) hl0) e2.le]
      · simpa only [if_pos hy0] using h2
    -- the supremum of the interval `A ∩ [0, 1]`
    by_contra h1
    have hbdd : BddAbove A := ⟨1, fun s hs ↦ le_of_not_gt fun h ↦ h1 (hdown h.le hs)⟩
    have hx0 : 0 ≤ sSup A := le_csSup hbdd hA0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hstep (sSup A))
    obtain ⟨y, hyA, hy⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (show sSup A - ε < sSup A by linarith)
    have hy' : max y 0 ∈ A := by rcases max_choice y 0 with h | h <;> rw [h] <;> assumption
    have hle : max y 0 ≤ sSup A := le_csSup hbdd hy'
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (hball (y := max y 0) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left y 0]))
    have := hη' (y := sSup A + η / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (le_max_right _ _) (by linarith) hy'
    linarith [le_csSup hbdd this]
  choose c hc using hex
  suffices H : (∀ q, Convex ℝ {n : V | G q n n < 0 ∧ G q (c q 1) n < 0}) ∧
      ∀ q, ∀ᶠ q' in 𝓝 q, c q 1 ∈ {n : V | G q' n n < 0 ∧ G q' (c q' 1) n < 0} by
    obtain ⟨T, hT⟩ := exists_continuous_forall_mem_convex_of_local_const H.1 fun q ↦ ⟨c q 1, H.2 q⟩
    exact ⟨T, T.continuous, fun q ↦ (hT q).1⟩
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · have hcq := (hc q).2.1 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at hcq
    rintro a ⟨a1, a2⟩ b ⟨b1, b2⟩ s t hs ht hst
    have hab : G q a b < 0 := (hL q).neg_of_neg hcq a1 a2 (hne q b1) b1.le b2
    constructor
    · have e : G q (s • a + t • b) (s • a + t • b) = s ^ 2 * G q a a + 2 * (s * t) * G q a b + t ^ 2 * G q b b := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, (hL q).symm b a]
        ring
      change G q (s • a + t • b) (s • a + t • b) < 0
      rw [e]
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        simpa using b1
      · nlinarith [mul_neg_of_pos_of_neg (pow_pos hs 2) a1, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) b1.le,
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.le ht) hab.le]
    · simp only [map_add, map_smul, smul_eq_mul]
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        simpa using b2
      · nlinarith [mul_neg_of_pos_of_neg hs a2, mul_nonpos_of_nonneg_of_nonpos ht b2.le]
  · -- the family of `q` serves for `q'` near `q`
    obtain ⟨h1, h2, h3⟩ := hc q
    have hcont : Continuous fun z : ℝ × P ↦ G (z.1 • z.2) (c q z.1) (c q z.1) :=
      ((hG.comp (continuous_fst.smul continuous_snd)).clm_apply (h1.comp continuous_fst)).clm_apply (h1.comp continuous_fst)
    have hev : ∀ᶠ q' in 𝓝 q, ∀ t ∈ Icc (0 : ℝ) 1, G (t • q') (c q t) (c q t) < 0 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
      have := (hcont.comp continuous_swap).continuousAt (x := (q, t)) |>.eventually_lt continuousAt_const (h2 t ht)
      exact this
    filter_upwards [hev] with q' hq'
    have g : Good q' 1 (c q) := ⟨h1, hq', h3⟩
    have a := hq' 1 ⟨zero_le_one, le_rfl⟩
    have b := same q' zero_le_one (hc q') g
    rw [one_smul] at a b
    exact ⟨a, b⟩

/-- **For `g` Lorentz metric valued, as in the paper (`ghd_02_19.tex:812`), `g(u, du)` is time-orientable**, on every open set, for every `u` of class C¹. -/
theorem nonempty_timeOrientation_of_isLorentzForm {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ}
    (hg : Continuous (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hL : ∀ a p, IsLorentzForm (g a p)) {U : Opens V} {u : V → ℝ}
    (h : IsHyperbolicOn g u U) (hu : ContDiffOn ℝ 1 u U) : Nonempty (TimeOrientation (metric h)) := by
  obtain ⟨T, hT, hT'⟩ := exists_continuous_timelike hg fun q ↦ hL q.1 q.2
  exact ⟨.ofFieldOn (fun x ↦ T (u x, fderiv ℝ u x))
    (hT.comp_continuousOn (hu.continuousOn.prodMk (hu.continuousOn_fderiv_of_isOpen U.isOpen le_rfl))) fun x ↦ hT' (u x, fderiv ℝ u x)⟩

end Orientation

/-! ### Cones that turn -/

/-- The gradient of `u` as a complex number, `∂₁u + i ∂₂u`. -/
def gradC : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight (1 : ℂ) + (ContinuousLinearMap.apply ℝ ℝ Complex.I).smulRight Complex.I

@[simp] theorem gradC_apply (p : ℂ →L[ℝ] ℝ) : gradC p = p 1 + p Complex.I * Complex.I := by simp [gradC]

/-- `g(u, du)(v, w) = Re (ζ̄ᵏ v w)`, `ζ` the gradient of `u`. -/
def turnG (k : ℕ) (_ : ℝ) (p : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM) ∘L
    ((ContinuousLinearMap.mul ℝ ℂ) ∘L (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (gradC p) ^ k)))

@[simp] theorem turnG_apply (k : ℕ) (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    turnG k a p v w = (starRingEnd ℂ (gradC p) ^ k * v * w).re := by simp only [turnG]; rfl

theorem contDiff_turnG (k : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ turnG k p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ starRingEnd ℂ (gradC p.2) ^ k :=
    (Complex.conjCLE.contDiff.comp (gradC.contDiff.comp contDiff_snd)).pow k
  exact (contDiff_const (c := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM)).clm_comp
    ((contDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp h))

/-- `Re (c v w)` is a Lorentz form of the plane, `c ≠ 0`. -/
theorem isLorentzForm_re_mul {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {c : ℂ} (hc : c ≠ 0) (hB : ∀ v w, B v w = (c * v * w).re) : IsLorentzForm B := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hs0 : s ≠ 0 := fun h ↦ hc (by rw [← hs, h]; norm_num)
  have e : ∀ v w, B v w = ((s * v) * (s * w)).re := fun v w ↦ by rw [hB, ← hs]; congr 1; ring
  refine ⟨fun v w ↦ by rw [e, e, mul_comm], Complex.I / s, ?_, fun v hv hv0 ↦ ?_⟩
  · rw [e, mul_div_cancel₀ _ hs0]; simp
  · rw [e, mul_div_cancel₀ _ hs0] at hv
    have h1 : (s * v).im = 0 := by
      have h2 : (Complex.I * (s * v)).re = -(s * v).im := by simp
      rw [h2] at hv; exact neg_eq_zero.1 hv
    have h2 : (s * v).re ≠ 0 := fun h ↦ mul_ne_zero hs0 hv0 (Complex.ext h h1)
    rw [e, Complex.mul_re, h1]
    have := mul_self_pos.2 h2
    linarith

theorem turnG_isLorentzForm {k : ℕ} {a : ℝ} {p : ℂ →L[ℝ] ℝ} (hp : gradC p ≠ 0) : IsLorentzForm (turnG k a p) :=
  isLorentzForm_re_mul (pow_ne_zero k ((map_ne_zero _).2 hp)) (turnG_apply k a p)

/-- `u = |z|²/2`. -/
def turnU (z : ℂ) : ℝ := Complex.normSq z / 2

theorem turnU_hasFDerivAt (z : ℂ) : HasFDerivAt turnU (Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z)) z := by
  have h : turnU = fun z : ℂ ↦ (z.re * z.re + z.im * z.im) / 2 := by ext z; simp [turnU, Complex.normSq_apply]
  have h1 := Complex.reCLM.hasFDerivAt (x := z)
  have h2 := Complex.imCLM.hasFDerivAt (x := z)
  rw [h]
  have h3 := ((h1.mul h1).add (h2.mul h2)).const_mul (1 / 2 : ℝ)
  refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v; simp; ring
  · simp; ring

theorem contDiff_turnU : ContDiff ℝ ∞ turnU := by
  have h : turnU = fun z : ℂ ↦ (Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z) / 2 := by
    ext z; simp [turnU, Complex.normSq_apply]
  rw [h]; fun_prop

theorem turnU_fderiv : fderiv ℝ turnU = fun z ↦ Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z) :=
  funext fun z ↦ (turnU_hasFDerivAt z).fderiv

theorem gradC_turnU (z : ℂ) : gradC (fderiv ℝ turnU z) = z := by
  rw [turnU_fderiv]; apply Complex.ext <;> simp

/-- The metric along `u = |z|²/2` at `z` is `Re (z̄ᵏ v w)`. -/
theorem field_turnU (k : ℕ) (z v w : ℂ) : field (turnG k) turnU z v w = (starRingEnd ℂ z ^ k * v * w).re := by
  change turnG k _ _ v w = _
  rw [turnG_apply, gradC_turnU]

/-- The punctured plane. -/
def punctured : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- **`u = |z|²/2` solves `g^{μν}(du) ∂_μ ∂_ν u = 0` on `ℂ ∖ {0}`**, `g = turnG k`. -/
theorem turnU_isSolution (k : ℕ) : IsSolution (turnG k) (fun _ _ ↦ 0) punctured turnU := by
  have hL : ∀ z ∈ punctured, IsLorentzForm (field (turnG k) turnU z) := fun z hz ↦
    turnG_isLorentzForm (by rw [gradC_turnU]; exact hz)
  refine ⟨contDiff_turnU.contDiffOn, hL, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := hz
  have hc : starRingEnd ℂ z ^ k ≠ 0 := pow_ne_zero k ((map_ne_zero _).2 hz0)
  have hd : ∀ v w, fderiv ℝ (fderiv ℝ turnU) z v w = (starRingEnd ℂ v * w).re := fun v w ↦ by
    have e : fderiv ℝ turnU = ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM) ∘L (ContinuousLinearMap.mul ℝ ℂ)) ∘L
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by rw [turnU_fderiv]; ext y w; all_goals simp
    rw [e, ContinuousLinearMap.fderiv]; simp
  have hr : ∀ v, raise (field (turnG k) turnU z) (fderiv ℝ (fderiv ℝ turnU) z) v = starRingEnd ℂ v / starRingEnd ℂ z ^ k := fun v ↦ by
    refine (eq_raise (hL z hz).isInvertible fun w ↦ ?_).symm
    rw [field_turnU, hd]
    congr 1; field_simp
  rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace, Fin.sum_univ_two]
  simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, ContinuousLinearMap.coe_coe, hr]
  simp [Complex.div_re, Complex.div_im]
  ring

/-- **A solution whose metric has no time orientation**: `u = |z|²/2` on `ℂ ∖ {0}`, `g = turnG 1`. Around `0` the cones make a half-turn. -/
theorem turnG_one_not_timeOrientable (h : IsHyperbolicOn (turnG 1) turnU punctured) : IsEmpty (TimeOrientation (metric h)) := by
  refine ⟨fun σ ↦ ?_⟩
  -- the timelike line at `e^{2is}` is spanned by `i e^{is}`
  have hne : ∀ s : ℝ, Complex.exp (2 * s * Complex.I) ∈ punctured := fun s ↦ Complex.exp_ne_zero _
  let T : ℝ → ℂ := fun s ↦ (σ.field ⟨_, hne s⟩ : ℂ)
  have hT : Continuous T := σ.continuous_field_opens_model.comp (f := fun s : ℝ ↦ (⟨_, hne s⟩ : punctured)) (by fun_prop)
  let φ : ℝ → ℝ := fun s ↦ (Complex.exp (-(s * Complex.I)) * T s).im
  have hφ : Continuous φ := Complex.continuous_im.comp (by fun_prop)
  have h0 : ∀ s, φ s ≠ 0 := fun s hs ↦ by
    have h1 : field (turnG 1) turnU (Complex.exp (2 * s * Complex.I)) (T s) (T s) < 0 := σ.timelike ⟨_, hne s⟩
    rw [field_turnU, pow_one, ← Complex.exp_conj] at h1
    have e : Complex.exp (starRingEnd ℂ (2 * s * Complex.I)) * T s * T s =
        (Complex.exp (-(s * Complex.I)) * T s) * (Complex.exp (-(s * Complex.I)) * T s) := by
      have : Complex.exp (starRingEnd ℂ (2 * s * Complex.I)) = Complex.exp (-(s * Complex.I)) * Complex.exp (-(s * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; simp [map_ofNat]; ring
      rw [this]; ring
    have hs' : (Complex.exp (-(s * Complex.I)) * T s).im = 0 := hs
    rw [e, Complex.mul_re, hs'] at h1
    nlinarith [mul_self_nonneg (Complex.exp (-(s * Complex.I)) * T s).re]
  have hpi : φ Real.pi = -φ 0 := by
    have e : T Real.pi = T 0 := by
      have : (⟨_, hne Real.pi⟩ : punctured) = ⟨_, hne 0⟩ := Subtype.ext (by
        change Complex.exp (2 * Real.pi * Complex.I) = Complex.exp (2 * ((0 : ℝ) : ℂ) * Complex.I)
        rw [Complex.exp_two_pi_mul_I]; simp)
      simp only [T]; rw [this]
    simp only [φ, e]
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; simp
  have h1 := h0 0
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc Real.pi_pos.le hφ.continuousOn (show (0 : ℝ) ∈ Icc (φ 0) (φ Real.pi) from ⟨h2.le, by linarith⟩)
    exact h0 s hs
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' Real.pi_pos.le hφ.continuousOn (show (0 : ℝ) ∈ Icc (φ Real.pi) (φ 0) from ⟨by linarith, h2.le⟩)
    exact h0 s hs

end Lorentz.Quasilinear
