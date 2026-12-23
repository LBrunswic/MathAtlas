import Lorentz.UniqueMaximalGhd.Theorems
import Lorentz.QuasilinearExistence.WaveLine
import Lorentz.NoUGHD.Conformal

/-!
# Instances of Theorem 4.77, and data for which agreement on the overlaps gives no unique maximal development

Programme target T-loc-quasilinear-umghd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1031–1049`.

1. `exData_isUMGHD_top`: `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `F = 0`, the data of `u = t` on `{t = 0}`: the unique maximal GHD is `u = t` on the whole space.
   `exData_exists_isUMGHD`: Theorem 4.77 applied to these data, with `T = (1 + t²) ∂₀`.
2. `waveLine_ers_theorem_4_77`: Theorem 4.77 with no hypothesis added, for the wave equation in the plane and any connected `S` met at most once by the vertical lines.
3. **`turnData_no_isUMGHD`**: data with GHDs such that any two agree on the whole of `U₁ ∩ U₂`, and with no unique maximal GHD; `g` is Lorentzian along the solutions only. The
   example with `g` Lorentz metric valued is in `LorentzValued`.

## The data of 3

The equation is `g^{μν}(du) ∂_μ ∂_ν u = 0` on `ℂ`, `g(du)(v, w) = Re (ζ̄² v w)`, `ζ` the gradient of `u` (`turnG 2`). `u = |z|²/2` is a solution on `ℂ ∖ {0}`, where the metric is
`r² (dr² - r² dθ²)`: time is the angle. `S` is the half-line `{x > 0}`. The sectors `{a < θ < b}`, `a < 0 < b`, `b - a ≤ 2π`, are GHDs. Every GHD is a restriction of `|z|²/2`, so any two agree. The
sectors `(-π, π)` and `(-π/2, 3π/2)` intersect in two pieces; their union contains the circles around `0`, which are closed timelike curves.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| Theorem 4.77 | ✓ all proved in 1 and in 2 |
| 3: `g`, `F` smooth, `S` connected, spacelike, embedded | ✓ |
| 3: `g` Lorentz metric valued (`:812`) | ⚠ no: `g(du)` is `0` at `du = 0`. It is Lorentzian along every solution considered, as in the footnote of `:812` and at `:100` |

## SCOPE (disclosed)

* 3 is for the data at hand. For other data on the same `S` the GHDs may disagree; nothing is said of them.
* With `g` Lorentz metric valued: `coreData_no_isUMGHD`, in `LorentzValued`. By hand, not in Lean, the wave equation in `ℝ^{2+1}` gives one too, with the paper's own `S` of `:930`:
  `x⁰ = h θ/2π`, `1 < r < 2`, more than one turn, `h` small, and the data of `u = 0`. Every GHD is `0`. One GHD contains a cap of height `0.6 h` above a disc of a sheet, another one a cap of the
  same height below the disc of the next sheet; the caps meet away from `S`, so the overlap is not connected. The paper speaks there of generic data.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v w

/-! ### Theorem 4.77 -/

section Band

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **The unique maximal GHD of the data of `u = t` on `{t = 0}` is `u = t` on the whole space**, `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`. -/
theorem exData_isUMGHD_top : (exData X).IsUMGHD (fun _ _ ↦ 0) ⊤ (exU X) := by
  have h := (exData_isMGHD_top X).1
  exact ⟨h, fun U' u' h' ↦ ⟨le_top, WaveData.ers_corollary_4_69 (contDiff_exG X ∞) contDiff_const h h'⟩⟩

/-- Theorem 4.77 applied, `hex` by the band `{-1 < t < 1}`. -/
theorem exData_exists_isUMGHD : ∃ U u, (exData X).IsUMGHD (fun _ _ ↦ 0) U u :=
  (WaveData.ers_theorem_4_77_of_exists (contDiff_exG X ∞) contDiff_const (contDiff_exT X) (exG_isTimelikeField X)
    (fun I γ hγ ↦ by rw [exData_surface]; exact exT_subsingleton X hγ) ⟨_, _, exData_isGHD X (a := -1) (b := 1) (by norm_num) one_pos⟩).1

end Band

/-- The wave equation is superluminal. -/
theorem waveG_isSuperluminal (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : IsSuperluminal (waveG X) := fun _ _ _ _ _ h ↦ h

/-- **Theorem 4.77 with the printed hypotheses only**, for the wave equation in the plane. -/
theorem waveLine_ers_theorem_4_77 {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] (D : WaveData (waveG ℝ) K Sig) (honce : InjOn Prod.snd D.surface) :
    ∃ U u, D.IsUMGHD (fun _ _ ↦ 0) U u :=
  WaveData.ers_theorem_4_77_superluminal (contDiff_waveG ℝ ∞) contDiff_const (waveG_isSuperluminal ℝ) honce waveLine_localExistence

/-! ### The sectors -/

/-- `(θ, s) ↦ s + iθ`. -/
def sectorLog (p : ℝ × ℝ) : ℂ := ⟨p.2, p.1⟩

/-- `(θ, s) ↦ e^{s + iθ}`. -/
def sectorMap (p : ℝ × ℝ) : ℂ := Complex.exp (sectorLog p)

/-- `sectorLog` as a linear equivalence. -/
def sectorLogL : (ℝ × ℝ) ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun := sectorLog
    map_add' := fun p q ↦ rfl
    map_smul' := fun c p ↦ by apply Complex.ext <;> simp [sectorLog]
    invFun := fun z ↦ (z.im, z.re)
    left_inv := fun p ↦ rfl
    right_inv := fun z ↦ rfl }

theorem hasFDerivAt_sectorMap (p : ℝ × ℝ) :
    HasFDerivAt sectorMap ((ContinuousLinearMap.mul ℝ ℂ (sectorMap p)) ∘L (sectorLogL : (ℝ × ℝ) →L[ℝ] ℂ)) p := by
  have h1 : HasFDerivAt (fun p ↦ Complex.exp (sectorLog p)) (Complex.exp (sectorLog p) • (sectorLogL : (ℝ × ℝ) →L[ℝ] ℂ)) p :=
    HasFDerivAt.cexp (sectorLogL.hasFDerivAt (x := p))
  exact h1.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

theorem contDiff_sectorMap : ContDiff ℝ ∞ sectorMap := (sectorLogL.contDiff (n := ∞)).cexp

theorem injOn_sectorMap {a b : ℝ} (h : b ≤ a + 2 * Real.pi) : InjOn sectorMap (band ℝ a b) := by
  intro p hp q hq hpq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpq
  have hpi := Real.pi_pos
  have h1 : p.2 = q.2 := by simpa [sectorLog] using congrArg Complex.re hn
  have h2 : p.1 = q.1 + n * (2 * Real.pi) := by simpa [sectorLog] using congrArg Complex.im hn
  have hp : a < p.1 ∧ p.1 < b := hp
  have hq : a < q.1 ∧ q.1 < b := hq
  have h4 : (n : ℝ) < 1 := by
    by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity : 0 ≤ 2 * Real.pi), hp.2, hq.1]
  have h5 : (-1 : ℝ) < n := by
    by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity : 0 ≤ 2 * Real.pi), hp.1, hq.2]
  have h6 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h4
    have a2 : -1 < n := by exact_mod_cast h5
    omega
  rw [h6] at h2
  exact Prod.ext (by simpa using h2) h1

theorem map_nhds_sectorMap (p : ℝ × ℝ) : map sectorMap (𝓝 p) = 𝓝 (sectorMap p) := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := sectorLogL.trans (LinearEquiv.toContinuousLinearEquiv
    ((LinearEquiv.smulOfNeZero ℂ ℂ (sectorMap p) (Complex.exp_ne_zero _)).restrictScalars ℝ))
  have h : HasStrictFDerivAt sectorMap (e : (ℝ × ℝ) →L[ℝ] ℂ) p :=
    (contDiff_sectorMap.contDiffAt.hasStrictFDerivAt' (hasFDerivAt_sectorMap p) (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact h.map_nhds_eq_of_equiv

/-- The sector `{a < θ < b}`. -/
def sector (a b : ℝ) : Opens ℂ := ⟨sectorMap '' band ℝ a b, isOpen_iff_mem_nhds.2 (by
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_sectorMap]
  exact image_mem_map ((band ℝ a b).isOpen.mem_nhds hp))⟩

theorem sector_le_punctured (a b : ℝ) : sector a b ≤ punctured := by
  rintro _ ⟨p, -, rfl⟩; exact Complex.exp_ne_zero _

/-- The conformal factor `|z|⁴`. -/
theorem sectorFactor_pos (p : ℝ × ℝ) : 0 < Complex.normSq (sectorMap p) ^ 2 := pow_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _)) 2

theorem continuous_sectorFactor : Continuous fun p ↦ Complex.normSq (sectorMap p) ^ 2 :=
  (Complex.continuous_normSq.comp contDiff_sectorMap.continuous).pow 2

/-- The metric in the coordinates `(θ, s)` is `|z|⁴ (-dθ² + ds²)`. -/
theorem field_sector (p v w : ℝ × ℝ) : field (turnG 2) turnU (sectorMap p) (sectorMap p * sectorLog v) (sectorMap p * sectorLog w) =
    Complex.normSq (sectorMap p) ^ 2 * minkowskiForm ℝ v w := by
  rw [field_turnU, show starRingEnd ℂ (sectorMap p) ^ 2 * (sectorMap p * sectorLog v) * (sectorMap p * sectorLog w) =
    (starRingEnd ℂ (sectorMap p) * sectorMap p) ^ 2 * (sectorLog v * sectorLog w) by ring, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  congr 1
  simp [sectorLog]; ring

section Sector

variable (a b : ℝ)

theorem turnU_isHyperbolicOn : IsHyperbolicOn (turnG 2) turnU (sector a b) :=
  ((turnU_isSolution 2).mono (sector_le_punctured a b)).isHyperbolicOn (contDiff_turnG 2).continuous

/-- The time orientation of the sector by `∂_θ`. -/
def sectorTime : TimeOrientation (metric (turnU_isHyperbolicOn a b)) :=
  TimeOrientation.ofFieldOn (fun z ↦ z * sectorLog (1, 0)) (by fun_prop) fun ⟨z, hz⟩ ↦ by
    obtain ⟨p, hp, rfl⟩ := hz
    change field (turnG 2) turnU (sectorMap p) _ _ < 0
    rw [field_sector]
    exact mul_neg_of_pos_of_neg (sectorFactor_pos p) (by simp)

/-- The map of the band onto the sector. -/
def sectorIso (p : depSlab (⊤ : Opens ℝ) a b) : sector a b := ⟨sectorMap p, p, p.2.1, rfl⟩

theorem contMDiff_sectorIso : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (sectorIso a b) := fun q ↦ contMDiffAt_opens_val_comp_iff.1
  (contMDiffAt_subtype_iff.2 (contDiff_sectorMap.contMDiff.contMDiffAt (x := q.1)))

theorem mfderiv_sectorIso (p : depSlab (⊤ : Opens ℝ) a b) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (sectorIso a b) p v : ℂ) = sectorMap p * sectorLog v := by
  refine (mfderiv_opens_val_comp ((contMDiff_sectorIso a b).mdifferentiable (by simp) p) v).symm.trans ?_
  refine (mfderiv_comp_opens_val (W := depSlab (⊤ : Opens ℝ) a b) (f := sectorMap)
    (contDiff_sectorMap.contMDiff.mdifferentiable (by simp) p.1) v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_sectorMap p.1).fderiv]
  rfl

theorem sectorIso_isMorOn : (confTime sectorFactor_pos continuous_sectorFactor (depSlab (⊤ : Opens ℝ) a b)).IsMorOn (sectorTime a b) ∞ ⊤ (sectorIso a b) := by
  refine ⟨⟨(contMDiff_sectorIso a b).contMDiffOn, fun p _ v w ↦ ?_⟩, fun p _ ↦ ?_⟩
  · change field (turnG 2) turnU (sectorMap p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (sectorIso a b) p v : ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (sectorIso a b) p w : ℂ) = Complex.normSq (sectorMap p) ^ 2 * minkowskiForm ℝ v w
    rw [mfderiv_sectorIso, mfderiv_sectorIso]
    exact field_sector p v w
  · change field (turnG 2) turnU (sectorMap p) (sectorMap p * sectorLog (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (sectorIso a b) p ((1, 0) : ℝ × ℝ) : ℂ) < 0
    rw [mfderiv_sectorIso, field_sector]
    exact mul_neg_of_pos_of_neg (sectorFactor_pos p) (by simp)

variable {a b}

/-- **A sector of angle at most `2π` is globally hyperbolic, and the half-line is a Cauchy surface of it.** -/
theorem sectorTime_facts (h : b ≤ a + 2 * Real.pi) (ha : a < 0) (hb : 0 < b) : (sectorTime a b).causality.GloballyHyperbolic ∧
    (sectorTime a b).causality.IsCauchySurface (Subtype.val ⁻¹' range fun x : ℝ ↦ sectorMap (0, x)) := by
  have hE := (sectorIso_isMorOn a b).isEMorphismOn (by simp [finrank_prod, Complex.finrank_real_complex]) (by simp)
  have hm : ∀ p : depSlab (⊤ : Opens ℝ) a b, p.1 ∈ band ℝ a b := fun p ↦ p.2.1
  have hinj : InjOn (sectorIso a b) (⊤ : Opens (depSlab (⊤ : Opens ℝ) a b)) := fun p _ q _ hpq ↦
    Subtype.ext (injOn_sectorMap h (hm p) (hm q) (congrArg Subtype.val hpq))
  have hU : ((⊤ : Opens (sector a b)) : Set (sector a b)) = sectorIso a b '' (⊤ : Opens (depSlab (⊤ : Opens ℝ) a b)) := by
    refine Eq.symm (eq_univ_of_forall ?_)
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, by rwa [depSlab_top]⟩, trivial, rfl⟩
  obtain ⟨f1, f2⟩ := confTime_depSlab (O := (⊤ : Opens ℝ)) sectorFactor_pos continuous_sectorFactor ha hb
  refine ⟨Causal.Causality.globallyHyperbolicOn_top.1 (hE.globallyHyperbolicOn_image hinj hU
    ((sectorTime a b).causality_absolutelyMinimalOn ⊤) (Causal.Causality.globallyHyperbolicOn_top.2 f1)), ?_⟩
  have hS : Subtype.val ⁻¹' (range fun x : ℝ ↦ sectorMap (0, x)) =
      sectorIso a b '' (Subtype.val ⁻¹' {z : ℝ × ℝ | z.1 = 0 ∧ z.2 ∈ (⊤ : Opens ℝ)}) := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨(0, x), zero_mem_depSlab ha hb trivial⟩, ⟨rfl, trivial⟩, Subtype.ext hx⟩
    · rintro ⟨⟨⟨t, x⟩, hp⟩, ⟨ht, -⟩, rfl⟩
      have ht : t = 0 := ht
      subst ht
      exact ⟨x, rfl⟩
  rw [hS]
  exact (hE.isCauchySurfaceOn_image_iff hinj le_rfl hU (subset_univ _)).1 f2

end Sector

/-! ### The data -/

theorem sectorMap_zero (x : ℝ) : sectorMap (0, x) = (Real.exp x : ℂ) := by
  rw [sectorMap, show sectorLog (0, x) = (x : ℂ) from rfl, ← Complex.ofReal_exp]

theorem halfLine_isEmbedding : IsEmbedding fun x : ℝ ↦ sectorMap (0, x) := by
  have e : (fun x : ℝ ↦ sectorMap (0, x)) = Complex.ofReal ∘ Real.exp := funext sectorMap_zero
  rw [e]
  exact Complex.isometry_ofReal.isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding

/-- **The data of `u = |z|²/2` on the half-line `{x > 0}`**, for `g = turnG 2`. -/
def turnData : WaveData (turnG 2) ℝ ℝ :=
  WaveData.ofSolution (turnU_isSolution 2) (ι := fun x : ℝ ↦ sectorMap (0, x)) halfLine_isEmbedding
    (contDiff_sectorMap.comp (by fun_prop)).contMDiff (by simp [Complex.finrank_real_complex]) (fun _ ↦ Complex.exp_ne_zero _) fun x v hv ↦ by
      have hd : HasFDerivAt (fun x : ℝ ↦ sectorMap (0, x)) (((ContinuousLinearMap.mul ℝ ℂ (sectorMap (0, x))) ∘L
          (sectorLogL : (ℝ × ℝ) →L[ℝ] ℂ)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) x :=
        (hasFDerivAt_sectorMap (0, x)).comp x (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
      have e : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ ↦ sectorMap (0, x)) x v : ℂ) = sectorMap (0, x) * sectorLog (0, v) := by
        rw [mfderiv_eq_fderiv, hd.fderiv]; rfl
      have hv0 : ∀ w : ℝ, w ≠ 0 → 0 < minkowskiForm ℝ (0, w) (0, w) := fun w hw ↦ by simp; positivity
      rw [e, field_sector]
      exact mul_pos (sectorFactor_pos _) (hv0 v hv)

theorem turnData_surface : turnData.surface = range fun x : ℝ ↦ sectorMap (0, x) := rfl

/-- `|z|²/2` takes the data on every open subset of `ℂ ∖ {0}`. -/
theorem turnData_solves {U : Opens ℂ} (hU : U ≤ punctured) : turnData.Solves (fun _ _ ↦ 0) U turnU :=
  turnData.solves_solutionRestricts hU ⟨turnU_isSolution 2, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **The sectors of angle at most `2π` are GHDs.** -/
theorem turnData_isGHD {a b : ℝ} (h : b ≤ a + 2 * Real.pi) (ha : a < 0) (hb : 0 < b) :
    turnData.IsGHD (fun _ _ ↦ 0) (sector a b) turnU := by
  have hS : turnData.surface ⊆ sector a b := by rintro _ ⟨x, rfl⟩; exact ⟨(0, x), ⟨ha, hb⟩, rfl⟩
  have hs := turnData_solves (sector_le_punctured a b)
  obtain ⟨hG, hC⟩ := sectorTime_facts h ha hb
  exact ⟨hs, hS, turnU_isHyperbolicOn a b, sectorTime a b, hG, (turnData.isTimelikeCauchyOn_iff (contDiff_turnG 2) hs hS (sectorTime a b) hG).2
    ((sectorTime a b).ambientCausality_isCauchySurfaceOn_iff.2 hC)⟩

/-- **Every GHD of these data is a restriction of `|z|²/2`.** Its domain does not contain `0`, a point of the closure of `S`, `S` being closed in it. -/
theorem turnData_eqOn {U : Opens ℂ} {u : ℂ → ℝ} (h : turnData.IsGHD (fun _ _ ↦ 0) U u) : EqOn u turnU U := by
  obtain ⟨-, -, k, σ, -, -⟩ := id h
  obtain ⟨a, b⟩ := h.ambient (contDiff_turnG 2) σ le_rfl
  have hU : U ≤ punctured := by
    rintro x hx rfl
    have h0 : (0 : ℂ) ∈ closure turnData.surface := by
      refine mem_closure_of_tendsto (f := fun x : ℝ ↦ sectorMap (0, x)) (b := atBot) ?_ (.of_forall fun x ↦ ⟨x, rfl⟩)
      have h1 : Tendsto (fun x : ℝ ↦ (Real.exp x : ℂ)) atBot (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
      simpa only [sectorMap_zero, Complex.ofReal_zero] using h1
    obtain ⟨y, hy⟩ := b.closure_inter_subset a (σ.ambientCausality_causallyArcConnectedOn U) σ.ambientCausality_chronalNeighboursOn ⟨h0, hx⟩
    exact Complex.exp_ne_zero _ hy
  have e : turnData.surface ∩ U = turnData.surface := inter_eq_left.2 h.2.1
  exact WaveData.eqOn_of_solves (smoothUniqueNear ℂ (turnG 2) _ (contDiff_turnG 2) contDiff_const) (contDiff_turnG 2) σ h.1 (turnData_solves hU) a
    (by rw [e]; exact b) (h.isPreconnected_domain (contDiff_turnG 2))

/-- **Agreement on the overlaps does not give a unique maximal GHD.** The data `turnData`, on a connected `S`, have a GHD; any two GHDs agree on the whole of `U₁ ∩ U₂`; and there is no
unique maximal GHD: the overlaps of the domains need not be connected (`WaveData.exists_isUMGHD_iff`). Here `g(du)` is `0` at `du = 0`. -/
theorem turnData_no_isUMGHD : (∃ U u, turnData.IsGHD (fun _ _ ↦ 0) U u) ∧
    (∀ U₁ u₁ U₂ u₂, turnData.IsGHD (fun _ _ ↦ 0) U₁ u₁ → turnData.IsGHD (fun _ _ ↦ 0) U₂ u₂ → EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens ℂ)) ∧
    ¬ ∃ U u, turnData.IsUMGHD (fun _ _ ↦ 0) U u := by
  have hpi := Real.pi_pos
  have h₁ := turnData_isGHD (a := -Real.pi) (b := Real.pi) (by linarith) (by linarith) hpi
  have h₂ := turnData_isGHD (a := -(Real.pi / 2)) (b := 3 * Real.pi / 2) (by linarith) (by linarith) (by linarith)
  refine ⟨⟨_, _, h₁⟩, fun U₁ u₁ U₂ u₂ h h' x hx ↦ (turnData_eqOn h hx.1).trans (turnData_eqOn h' hx.2).symm, fun H ↦ ?_⟩
  have hc := ((WaveData.exists_isUMGHD_iff (contDiff_turnG 2) contDiff_const).1 H).2 _ _ _ _ h₁ h₂
  -- the third quadrant is one piece of the intersection
  have hre : ∀ p, (sectorMap p).re = Real.exp p.2 * Real.cos p.1 := fun p ↦ Complex.exp_re _
  have him : ∀ p, (sectorMap p).im = Real.exp p.2 * Real.sin p.1 := fun p ↦ Complex.exp_im _
  let A : Set ℂ := {z | z.re < 0} ∩ {z | z.im < 0}
  let B : Set ℂ := {z | 0 < z.re} ∪ {z | 0 < z.im}
  have hA : IsOpen A := (isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hB : IsOpen B := (isOpen_lt continuous_const Complex.continuous_re).union (isOpen_lt continuous_const Complex.continuous_im)
  have hcover : ((sector (-Real.pi) Real.pi ⊓ sector (-(Real.pi / 2)) (3 * Real.pi / 2) : Opens ℂ) : Set ℂ) ⊆ A ∪ B := by
    rintro _ ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, q, ⟨hq1, hq2⟩, hqp⟩
    by_contra hn
    simp only [A, B, mem_union, mem_inter_iff, mem_setOf_eq, not_or, not_and, not_lt] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have ep := Real.exp_pos p.2
    have eq := Real.exp_pos q.2
    -- the point is on the negative real axis, or on the negative imaginary axis
    rcases n2.eq_or_lt with h0 | h0
    · -- `re = 0`, `im ≤ 0`: excluded by the second sector
      rw [← hqp, hre] at h0
      rw [← hqp, him] at n3
      have c0 : Real.cos q.1 = 0 := (mul_eq_zero.1 h0).resolve_left eq.ne'
      have s0 : Real.sin q.1 ≤ 0 := by by_contra h; exact absurd (mul_pos eq (not_le.1 h)) (not_lt.2 n3)
      rcases lt_or_ge q.1 (Real.pi / 2) with h1 | h1
      · exact (Real.cos_pos_of_mem_Ioo ⟨hq1, h1⟩).ne' c0
      · rcases h1.eq_or_lt with h1 | h1
        · rw [← h1, Real.sin_pi_div_two] at s0; linarith
        · exact (Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)).ne c0
    · -- `re < 0`, so `im = 0`: excluded by the first sector
      have h3 := le_antisymm n3 (n1 h0)
      rw [him] at h3
      rw [hre] at h0
      have s0 : Real.sin p.1 = 0 := (mul_eq_zero.1 h3).resolve_left ep.ne'
      have p0 : p.1 = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hp1 hp2).1 s0
      rw [p0, Real.cos_zero, mul_one] at h0
      linarith
  have hneA : (((sector (-Real.pi) Real.pi ⊓ sector (-(Real.pi / 2)) (3 * Real.pi / 2) : Opens ℂ) : Set ℂ) ∩ A).Nonempty := by
    refine ⟨sectorMap (-(3 * Real.pi / 4), 0), ⟨⟨_, ⟨by linarith, by linarith⟩, rfl⟩, (5 * Real.pi / 4, 0),
      ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_⟩
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      apply Complex.ext
      · simp [sectorLog]
      · simp [sectorLog]; ring
    · change (sectorMap _).re < 0
      rw [hre, Real.cos_neg]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
    · change (sectorMap _).im < 0
      rw [him]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  have hneB : (((sector (-Real.pi) Real.pi ⊓ sector (-(Real.pi / 2)) (3 * Real.pi / 2) : Opens ℂ) : Set ℂ) ∩ B).Nonempty := by
    refine ⟨sectorMap (0, 0), ⟨h₁.2.1 ⟨0, rfl⟩, h₂.2.1 ⟨0, rfl⟩⟩, .inl ?_⟩
    change 0 < (sectorMap _).re
    rw [hre]; simp
  obtain ⟨z, -, ⟨z1, z2⟩, z3⟩ := hc A B hA hB hcover hneA hneB
  rcases z3 with z3 | z3
  exacts [lt_asymm (show z.re < 0 from z1) z3, lt_asymm (show z.im < 0 from z2) z3]

end Lorentz.Quasilinear
