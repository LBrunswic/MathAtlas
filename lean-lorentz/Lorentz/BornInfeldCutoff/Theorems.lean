import Lorentz.BornInfeldCutoff.Symbol
import Lorentz.UniqueMaximalGhd

/-!
# ERS 1802.03020, Remark 3.58: two developments of the same data for a subluminal quasilinear wave equation

Programme target T-loc-born-infeld-cutoff (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`. Certified:

* **`ersrem:RemCutOff`** — Remark 3.58, `:738–751`: `Lorentz.Quasilinear.BornInfeld.ers_remark_3_58`; its sentences on (3.40), before the change, are `biSymbol_eq`, `biForm_not_isLorentzForm`,
  `det_biSymbol`, `det_biSymbol_null` and `det_biSymbol_solution`.

The two sentences on the solutions and on the change:

> It follows from \eqref{NullDerivativesRhoSigma} and \eqref{phi_def} that for the two hyperbolic solutions constructed above we have
> $\det \tilde{g}^{-1}  = -1 - 4 \frac{\phi'(\rho) \phi'(\sigma)}{(1-\phi'(\rho)\phi'(\sigma))^2} <-1$.

> We can thus modify the principal symbol of \eqref{Eqc1} in the region $\{ (\partial_{x^0}\Phi, \partial_{x^1}\Phi)  \in \R^2\; |  \det \tilde{g}^{-1} \geq -\frac{1}{2} \} =
> \{(\partial_{x^0}\Phi)^2 \geq (\partial_{x^1} \Phi)^2 + \frac{1}{2} \}$ to make it Lorentz-metric valued for all $d\Phi$ (and keeping it subluminal), thus creating a subluminal quasilinear
> wave equation (i.e. a quasilinear equation for which every solution is hyperbolic) which is still solved by our two GHDs of the same initial data constructed above which take different values
> at a point that lies in both of their domains.

* `det_biSymbol_solution`: the displayed formula, on the whole domain of a solution of Theorem 3.22; so the determinant is below `-1` for increasing profiles.
* `WaveData.conformal`, `WaveData.IsGHD.conformal`: data and developments pass to an equation whose metric is, along the solution, a positive multiple of the first, `F = 0`.
* `ers_remark_3_58_construction`: **the remark for the two developments of the paper's construction**, every `a > 1`, `ρ₀` and `T` large, data on `{x⁰ = -T}`: the same two functions on
  the same two domains are GHDs of the same data for (3.40) and for the changed equation `cutG`, and they differ at a point of the overlap.
* `ers_remark_3_58`: **the remark in one statement**, data on `{x⁰ = 0}`: `cutG` is smooth, Lorentz metric valued, subluminal, its symbol is `g̃⁻¹` outside the region of the change, and there are
  the two developments, with `det g̃⁻¹ < -1` on their domains.
* `cutG_consequences`: for these data `U_a` and `U_b` are connected and `U_a ∩ U_b` is not; neither development is a UGHD; there is no unique maximal GHD; there is an MUGHD (Theorem 4.79),
  whose domain contains neither `U_a` nor `U_b`. No hypothesis.

## Hypothesis checklist

| paper | here |
|---|---|
| the equation (3.40), `c = 1`; its symbol `g̃⁻¹` | ✓ `biForm 1`, `biSymbol` |
| the change, only where `det g̃⁻¹ ≥ -1/2` | ✓ `cutSymbol`, an explicit one |
| Lorentz metric valued for all `dΦ`; subluminal; every solution hyperbolic | ✓ `cutG_isLorentzForm`, `cutG_isSubluminal`, `isSolution_cutG_iff` |
| « our two GHDs constructed above » | ✓ the functions `Φ_a`, `Φ_b` on `U_a = Ψ(V_a)`, `U_b = Ψ(V_b)` of Theorem 3.45, on their whole domains |
| a GHD | ✓ `WaveData.IsGHD`, for the metric of the changed equation |
| the same initial data | ✓ one `D`, with the value and the differential of the data of (3.40) |

## SCOPE (disclosed)

* The metric of (3.40) is taken in two normalisations: `biForm 1` is (3.9); the metric with the inverse `g̃⁻¹` is (3.9) divided by `1 + (∂₁Φ)² - (∂₀Φ)²`. `cutG` changes the second, as the
  remark does. The two equations have the same hyperbolic solutions, and conformal metrics.
* The right side of the changed equation is `F = 0`, so `F(0, 0) = 0`, as `:812` asks.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v w

/-! ### Conformal change of the metric function along a solution -/

section Conformal

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {g g' : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ}

/-- The trace for `r b` is the trace for `b` divided by `r`. -/
theorem formTrace_pos_smul {b : V →L[ℝ] V →L[ℝ] ℝ} (hb : b.IsInvertible) {r : ℝ} (hr : r ≠ 0) (hb' : (r • b).IsInvertible) (T : V →L[ℝ] V →L[ℝ] ℝ) :
    formTrace (r • b) T = r⁻¹ * formTrace b T := by
  have h : raise (r • b) T = r⁻¹ • raise b T := ContinuousLinearMap.ext fun v ↦ (eq_raise hb' fun w ↦ by
    change r * b (r⁻¹ • raise b T v) w = T v w
    rw [map_smul, smul_apply, raise_spec hb, smul_eq_mul, mul_inv_cancel_left₀ hr]).symm
  rw [formTrace, h, formTrace]
  exact map_smul (LinearMap.trace ℝ V) r⁻¹ (raise b T : V →ₗ[ℝ] V)

/-- `u` solves `g^{μν} ∂_μ ∂_ν u = 0`, and along `u` the metric `g'` is a positive multiple of `g`: then `u` solves the equation for `g'`. -/
theorem IsSolution.conformal [FiniteDimensional ℝ V] {U : Opens V} {u : V → ℝ} (h : IsSolution g (fun _ _ ↦ 0) U u)
    (hr : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ field g' u x = r • field g u x) : IsSolution g' (fun _ _ ↦ 0) U u := by
  have hL : ∀ x ∈ U, IsLorentzForm (field g' u x) := fun x hx ↦ by
    obtain ⟨r, h1, h2⟩ := hr x hx
    rw [h2]; exact (h.lorentz x hx).pos_smul h1
  refine ⟨h.contDiffOn, hL, fun x hx ↦ ?_⟩
  obtain ⟨r, h1, h2⟩ := hr x hx
  have h3 := (hL x hx).isInvertible
  rw [h2] at h3 ⊢
  rw [formTrace_pos_smul (h.lorentz x hx).isInvertible h1.ne' h3, h.equation x hx, mul_zero]

namespace WaveData

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]

/-- **The same data for another metric function**: the same `S`, `f₀` and `α₀`; at the data, `g'` is a positive multiple of `g`. -/
def conformal (D : WaveData g K Sig) (hr : ∀ p, ∃ r : ℝ, 0 < r ∧ g' (D.val p) (D.form p) = r • g (D.val p) (D.form p)) : WaveData g' K Sig where
  emb := D.emb
  val := D.val
  form := D.form
  isEmbedding := D.isEmbedding
  contMDiff_emb := D.contMDiff_emb
  contMDiff_val := D.contMDiff_val
  contMDiff_form := D.contMDiff_form
  finrank_add_one := D.finrank_add_one
  compatible := D.compatible
  lorentz p := by
    obtain ⟨r, h1, h2⟩ := hr p
    rw [h2]; exact (D.lorentz p).pos_smul h1
  spacelike p X hX := by
    obtain ⟨r, h1, h2⟩ := hr p
    rw [h2]; exact mul_pos h1 (D.spacelike p X hX)

/-- **A development of `D` is one of the same data for `g'`**, when `g'` is a positive multiple of `g` along the solution, `F = 0`. -/
theorem IsGHD.conformal [FiniteDimensional ℝ V] {D : WaveData g K Sig} (hr₀ : ∀ p, ∃ r : ℝ, 0 < r ∧ g' (D.val p) (D.form p) = r • g (D.val p) (D.form p))
    {U : Opens V} {u : V → ℝ} (h : D.IsGHD (fun _ _ ↦ 0) U u) (hg' : Continuous (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g' p.1 p.2))
    (hr : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ field g' u x = r • field g u x) : (D.conformal hr₀).IsGHD (fun _ _ ↦ 0) U u := by
  obtain ⟨⟨hs, hd⟩, hS, k, σ, hG, hC⟩ := h
  have hs' := hs.conformal hr
  have k' : IsHyperbolicOn g' u U := hs'.isHyperbolicOn hg'
  have hc : (metric k).IsConformalTo (metric k') := fun x ↦ by
    obtain ⟨r, h1, h2⟩ := hr x x.2
    exact ⟨r, h1, fun v w ↦ congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ ↦ B v w) h2⟩
  -- the time orientation by the same field
  let σ' : TimeOrientation (metric k') := .ofField (fun x : U ↦ (σ.field x : V)) σ.continuous_field_opens_model fun x ↦ hc.isTimelike_iff.2 (σ.timelike x)
  have ho : ∀ x, (metric k').val x (σ'.field x) (σ.field x) < 0 := fun x ↦ hc.isTimelike_iff.2 (σ.timelike x)
  exact ⟨⟨hs', hd⟩, hS, k', σ', by rw [hc.causality_eq ho]; exact hG, (hc.isTimelikeCauchyOn_iff ho).2 hC⟩

end WaveData

end Conformal

namespace BornInfeld

variable {Φ₁ Φ₂ : ℝ → ℝ} {V U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} {t : ℝ}

/-! ### The determinant along the solutions -/

/-- **The formula of `ghd_02_19.tex:746–749`**: along a solution of Theorem 3.22, at `Ψ(ρ, σ)`,
`det g̃⁻¹ = -1 - 4 Φ₁'(ρ) Φ₂'(σ) / (1 - Φ₁'(ρ) Φ₂'(σ))²`. -/
theorem det_biSymbol_solution (h : IsProfile Φ₁ Φ₂) (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) {p : ℝ × ℝ} (hp : p ∈ V) :
    (biSymbol (fderiv ℝ Φ (hodographPt Φ₁ Φ₂ p))).det =
      -1 - 4 * (deriv Φ₁ p.1 * deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) ^ 2) := by
  have h0 := (h.one_sub_ne_zero hd hp).1
  rw [det_biSymbol, h.fderiv_solution hd hΦ hp, nullCovec_apply, nullCovec_apply]
  simp only
  field_simp
  ring

/-- So the determinant is below `-1`, for profiles with positive derivatives. -/
theorem det_biSymbol_solution_lt (h : IsProfile Φ₁ Φ₂) (m₁ : ∀ x, 0 < deriv Φ₁ x) (m₂ : ∀ x, 0 < deriv Φ₂ x) (hV : IsGHDRegion Φ₁ Φ₂ t V) {x : ℝ × ℝ}
    (hx : x ∈ hodographPt Φ₁ Φ₂ '' V) : (biSymbol (fderiv ℝ (hodographSolution Φ₁ Φ₂ V) x)).det < -1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨U, hd, -⟩ := hV.exists_isDiffeoOn h
  rw [det_biSymbol_solution h hd hd.isHodographSolution hp]
  have h0 := (h.one_sub_ne_zero hd hp).1
  have h1 := mul_pos (m₁ p.1) (m₂ p.2)
  have : 0 < deriv Φ₁ p.1 * deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) ^ 2 := by positivity
  linarith

/-- Where `det g̃⁻¹ < -1/2`, `cutG` is a positive multiple of (3.9). -/
theorem exists_cutG_eq (a : ℝ) {p : (ℝ × ℝ) →L[ℝ] ℝ} (h : (biSymbol p).det < -(1 / 2)) : ∃ r : ℝ, 0 < r ∧ cutG a p = r • biForm 1 a p := by
  have h1 : gradSq p < 1 / 2 := by rw [det_biSymbol] at h; unfold gradSq; linarith
  exact ⟨_, inv_pos.2 (by linarith), cutG_eq h1.le⟩

/-! ### Two developments for the changed equation -/

/-- **Developments of (3.40) with `det g̃⁻¹ < -1/2` on their domains are developments of the same data for the changed equation.** -/
theorem exists_cut_data {D : WaveData (biForm 1) ℝ ℝ} {Ua Ub : Opens (ℝ × ℝ)} {Φa Φb : ℝ × ℝ → ℝ} (ha : D.IsGHD (fun _ _ ↦ 0) Ua Φa)
    (hb : D.IsGHD (fun _ _ ↦ 0) Ub Φb) (da : ∀ x ∈ Ua, (biSymbol (fderiv ℝ Φa x)).det < -(1 / 2)) (db : ∀ x ∈ Ub, (biSymbol (fderiv ℝ Φb x)).det < -(1 / 2)) :
    ∃ D' : WaveData cutG ℝ ℝ, D'.emb = D.emb ∧ D'.val = D.val ∧ D'.form = D.form ∧ D'.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D'.IsGHD (fun _ _ ↦ 0) Ub Φb := by
  have hr : ∀ p, ∃ r : ℝ, 0 < r ∧ cutG (D.val p) (D.form p) = r • biForm 1 (D.val p) (D.form p) := fun p ↦ by
    have hp := ha.2.1 ⟨p, rfl⟩
    have h1 := da _ hp
    rw [(ha.1.2 p hp).2] at h1
    exact exists_cutG_eq _ h1
  exact ⟨D.conformal hr, rfl, rfl, rfl, ha.conformal hr contDiff_cutG.continuous fun x hx ↦ exists_cutG_eq _ (da x hx),
    hb.conformal hr contDiff_cutG.continuous fun x hx ↦ exists_cutG_eq _ (db x hx)⟩

/-- Two regions with a crossing: two developments of the same data for (3.40) and for the changed equation. -/
theorem IsGHDRegion.exists_two_cut_developments (h : IsProfile Φ₁ Φ₂) (m₁ : ∀ x, 0 < deriv Φ₁ x) (m₂ : ∀ x, 0 < deriv Φ₂ x) {Va Vb : Opens (ℝ × ℝ)}
    (ha : IsGHDRegion Φ₁ Φ₂ t Va) (hb : IsGHDRegion Φ₁ Φ₂ t Vb) (hx : ∃ p ∈ Va, ∃ q ∈ Vb, p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    ∃ (D₀ : WaveData (biForm 1) ℝ ℝ) (D : WaveData cutG ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = t} ∧
      (D.emb = D₀.emb ∧ D.val = D₀.val ∧ D.form = D₀.form) ∧
      ((Ua : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Va ∧ (Ub : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Vb) ∧
      (IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ))) ∧
      (D₀.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D₀.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb)) ∧
      ((∀ x ∈ Ua, (biSymbol (fderiv ℝ (hodographSolution Φ₁ Φ₂ Va) x)).det < -1) ∧ ∀ x ∈ Ub, (biSymbol (fderiv ℝ (hodographSolution Φ₁ Φ₂ Vb) x)).det < -1) ∧
      D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb) ∧
      ∃ x ∈ Ua ⊓ Ub, hodographSolution Φ₁ Φ₂ Va x ≠ hodographSolution Φ₁ Φ₂ Vb x := by
  obtain ⟨D₀, Ua, Ub, h1, h2, h3, ca, cb, h4, h5, h6⟩ := IsGHDRegion.exists_two_developments_ne h (strictMono_of_deriv_pos m₁) (strictMono_of_deriv_pos m₂) ha hb
    one_pos hx
  have da : ∀ x ∈ Ua, (biSymbol (fderiv ℝ (hodographSolution Φ₁ Φ₂ Va) x)).det < -1 := fun x hx ↦
    det_biSymbol_solution_lt h m₁ m₂ ha (h2 ▸ hx : x ∈ hodographPt Φ₁ Φ₂ '' Va)
  have db : ∀ x ∈ Ub, (biSymbol (fderiv ℝ (hodographSolution Φ₁ Φ₂ Vb) x)).det < -1 := fun x hx ↦
    det_biSymbol_solution_lt h m₁ m₂ hb (h3 ▸ hx : x ∈ hodographPt Φ₁ Φ₂ '' Vb)
  obtain ⟨D, e1, e2, e3, k1, k2⟩ := exists_cut_data h4 h5 (fun x hx ↦ (da x hx).trans (by norm_num)) fun x hx ↦ (db x hx).trans (by norm_num)
  exact ⟨D₀, D, Ua, Ub, by rw [← h1, WaveData.surface, WaveData.surface, e1], ⟨e1, e2, e3⟩, ⟨h2, h3⟩, ⟨ca, cb⟩, ⟨h4, h5⟩, ⟨da, db⟩, k1, k2, h6⟩

theorem deriv_gaussProfile_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < deriv (gaussProfile a) x := by
  rw [deriv_gaussProfile]; positivity

/-- **Remark 3.58 for the two developments of the paper's construction** (`ghd_02_19.tex:564–724, 738–751`), `φ' = a e^{-x²}`, `a > 1`, `V_a` and `V_b` as printed, data on `{x⁰ = -T}`, `T` large.
The functions `Φ_a` on `U_a = Ψ(V_a)` and `Φ_b` on `U_b = Ψ(V_b)` are GHDs of the data `D₀` for (3.40); on their whole domains `det g̃⁻¹ < -1`; with the same surface, value and
differential, they are GHDs of the data `D` for the changed equation; and they differ at a point of `U_a ∩ U_b`. -/
theorem ers_remark_3_58_construction {a : ℝ} (ha : 1 < a) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D₀ : WaveData (biForm 1) ℝ ℝ) (D : WaveData cutG ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = -T} ∧
        (D.emb = D₀.emb ∧ D.val = D₀.val ∧ D.form = D₀.form) ∧
        ((Ua : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionA (gaussProfile a) (bumpRadius a) p ρ₀ ∧
          (Ub : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionB (gaussProfile a) (bumpRadius a) p) ∧
        (IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ))) ∧
        (D₀.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) ∧
          D₀.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p))) ∧
        ((∀ x ∈ Ua, (biSymbol (fderiv ℝ (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) x)).det < -1) ∧
          ∀ x ∈ Ub, (biSymbol (fderiv ℝ (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) x)).det < -1) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) ∧
        ∃ x ∈ Ua ⊓ Ub, hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀) x ≠
          hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p) x := by
  have h := isBump_gaussProfile ha
  have hm := deriv_gaussProfile_pos (one_pos.trans ha)
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  exact IsGHDRegion.exists_two_cut_developments h.profile hm hm (h.isGHDRegion_regionA hp hρ₀ h1) (h.isGHDRegion_regionB hp h3 h4) (h.exists_crossing hp ρ₀)

/-- The two developments on `{x⁰ = 0}`, for (3.40) and for the changed equation: the construction translated in `x⁰`. -/
theorem exists_two_cut_developments_zero : ∃ (D₀ : WaveData (biForm 1) ℝ ℝ) (D : WaveData cutG ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ),
    D.surface = {x | x.1 = 0} ∧ (D.emb = D₀.emb ∧ D.val = D₀.val ∧ D.form = D₀.form) ∧ (IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ))) ∧
    (D₀.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D₀.IsGHD (fun _ _ ↦ 0) Ub Φb) ∧
    ((∀ x ∈ Ua, (biSymbol (fderiv ℝ Φa x)).det < -1) ∧ ∀ x ∈ Ub, (biSymbol (fderiv ℝ Φb x)).det < -1) ∧
    D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ ∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x := by
  have h := isBump_gaussProfile one_lt_two
  have hm := deriv_gaussProfile_pos two_pos
  obtain ⟨p, hp, -⟩ := h.exists_isContact
  set ρ₀ := bumpRadius 2 + (∫ s, deriv (gaussProfile 2) s ^ 2)
  obtain ⟨T, hT⟩ := exists_gt (max ρ₀ (max (bumpRadius 2) ((∫ s, deriv (gaussProfile 2) s ^ 2) - eta (gaussProfile 2) p)))
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  obtain ⟨D₀, D, Ua, Ub, k1, k2, -, k3⟩ := IsGHDRegion.exists_two_cut_developments (h.profile.shift T) (fun x ↦ by rw [deriv_comp_add_const]; exact hm _)
    (fun x ↦ by rw [deriv_comp_add_const]; exact hm _) (h.isGHDRegion_regionA hp le_rfl h1).shift (h.isGHDRegion_regionB hp h3 h4).shift
    (exists_crossing_shift T (Va := h.openA p ρ₀) (Vb := h.openB p) (h.exists_crossing hp ρ₀))
  exact ⟨D₀, D, Ua, Ub, _, _, k1, k2, k3⟩

/-- **ERS Remark 3.58** (`ghd_02_19.tex:738–751`). The metric function `cutG` is smooth, a Lorentz form for every `dΦ`, and subluminal; its inverse matrix is `cutSymbol`, which is the
principal symbol `g̃⁻¹` of (3.40) outside `{det g̃⁻¹ ≥ -1/2} = {(∂₀Φ)² ≥ (∂₁Φ)² + 1/2}`. There are two functions `Φ_a` on `U_a`, `Φ_b` on `U_b`, GHDs of the same initial data on
`{x⁰ = 0}` for (3.40), with `det g̃⁻¹ < -1` on their domains, which are GHDs of the same initial data for the changed equation, and take different values at a point of `U_a ∩ U_b`. -/
theorem ers_remark_3_58 : ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ cutG q.1 q.2) ∧ (∀ a p, IsLorentzForm (cutG a p)) ∧ IsSubluminal cutG ∧
    (∀ a p, (Matrix.of fun i j ↦ cutG a p (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j))⁻¹ = cutSymbol p) ∧
    (∀ p, ¬ -(1 / 2) ≤ (biSymbol p).det → cutSymbol p = biSymbol p) ∧
    (∀ p, -(1 / 2) ≤ (biSymbol p).det ↔ p (0, 1) ^ 2 + 1 / 2 ≤ p (1, 0) ^ 2) ∧
    ∃ (D₀ : WaveData (biForm 1) ℝ ℝ) (D : WaveData cutG ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ),
      D.surface = {x | x.1 = 0} ∧ (D.emb = D₀.emb ∧ D.val = D₀.val ∧ D.form = D₀.form) ∧ (IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ))) ∧
      (D₀.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D₀.IsGHD (fun _ _ ↦ 0) Ub Φb) ∧
      ((∀ x ∈ Ua, (biSymbol (fderiv ℝ Φa x)).det < -1) ∧ ∀ x ∈ Ub, (biSymbol (fderiv ℝ Φb x)).det < -1) ∧
      D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ ∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x :=
  ⟨contDiff_cutG, cutG_isLorentzForm, cutG_isSubluminal, cutG_inv, fun _ h ↦ cutSymbol_eq (not_le.1 h), det_biSymbol_ge_iff, exists_two_cut_developments_zero⟩

/-- **What follows for the changed equation**, a subluminal equation with `g` Lorentz metric valued and data on `{x⁰ = 0}`: the two domains are connected and their overlap is not (Corollary 4.68);
neither development is a UGHD; the data have no unique maximal GHD; they have an MUGHD (Theorem 4.79), whose domain contains neither `U_a` nor `U_b`. -/
theorem cutG_consequences : ∃ (D : WaveData cutG ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), D.surface = {x | x.1 = 0} ∧
    (IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ))) ∧ D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ ¬ IsConnected ((Ua ⊓ Ub : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ∧
    ¬ D.IsUGHD (fun _ _ ↦ 0) Ua Φa ∧ ¬ D.IsUGHD (fun _ _ ↦ 0) Ub Φb ∧ (¬ ∃ U Φ, D.IsUMGHD (fun _ _ ↦ 0) U Φ) ∧
    ∃ U Φ, D.IsMUGHD (fun _ _ ↦ 0) U Φ ∧ ¬ Ua ≤ U ∧ ¬ Ub ≤ U := by
  obtain ⟨-, D, Ua, Ub, Φa, Φb, hS, -, hconn, -, -, ha, hb, hx⟩ := exists_two_cut_developments_zero
  have hac : (minkowskiTime ℝ).causality.IsAcausal D.surface := by
    rw [hS]
    intro x hx y hy h
    have h1 := minkowskiTime_le_iff.1 h
    rw [show x.1 = 0 from hx, show y.1 = 0 from hy, sub_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact Prod.ext ((show x.1 = 0 from hx).trans (show y.1 = 0 from hy).symm) h1.symm
  obtain ⟨x, hxU, hne⟩ := id hx
  obtain ⟨W, w, hW⟩ := (WaveData.ers_theorem_4_79_of_exists cutG_isSubluminal contDiff_cutG hac contDiff_const ⟨_, _, ha⟩).1
  refine ⟨D, Ua, Ub, Φa, Φb, hS, hconn, ha, hb, WaveData.ers_corollary_4_68 contDiff_cutG contDiff_const ha hb hx, fun h ↦ hne (h.2 _ _ hb hxU),
    fun h ↦ hne (h.2 _ _ ha ⟨hxU.2, hxU.1⟩).symm, fun ⟨U, Φ, h⟩ ↦ hne ?_,
    W, w, hW, fun h ↦ hne ?_, fun h ↦ hne ?_⟩
  · exact ((h.2 _ _ ha).2 hxU.1).symm.trans ((h.2 _ _ hb).2 hxU.2)
  · exact (hW.1.2 _ _ ha ⟨h hxU.1, hxU.1⟩).symm.trans (hW.1.2 _ _ hb ⟨h hxU.1, hxU.2⟩)
  · exact (hW.1.2 _ _ ha ⟨h hxU.2, hxU.1⟩).symm.trans (hW.1.2 _ _ hb ⟨h hxU.2, hxU.2⟩)

end BornInfeld

end Lorentz.Quasilinear
