import Lorentz.QuasilinearUniqueness
import Lorentz.AchronalOverlap

/-!
# ERS, Corollary 4.73 and Remark 4.74: uniqueness for subluminal equations

Programme target T-loc-quasilinear-achronal-overlap (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`.

* **`erscor:CorUniqueSub`** — Corollary 4.73, `:988–991`: `Lorentz.Quasilinear.WaveData.ers_corollary_4_73`.
* `ersrem:us_remark_better_bounds` — Remark 4.74, `:993–995`: `Lorentz.Quasilinear.WaveData.ers_remark_4_74_improvement`, not marked: the
  paper does not settle the reading, stated under « What Remark 4.74 claims ».

> Let $u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$ be two GHDs of a subluminal quasilinear wave equation \eqref{QuasilinearEq} arising from
> the same initial data given on a connected hypersurface $S$ that is achronal with respect to the Minkowski metric $m$. Assume,
> moreover, that $u_1 : U_1 \to \R$ is a $m$-GHD. Then $u_1 = u_2$ on $U_1 \cap U_2$.
> (Corollary 4.73)

> Let us remark that better bounds on the light cones of $g^{\mu \nu}(u, du)$ translate into an improvement of the uniqueness results.
> Above, we have only made use of the trivial Minkowski bound on the light cones for subluminal equations. If, for example, for a
> specific subluminal equation one can improve the a priori bound on the light cones of $g^{\mu \nu}(u, du)$ for certain initial data,
> then one can also improve the uniqueness result for these initial data.
> (Remark 4.74)

## What Remark 4.74 claims, and what is proved

The remark is prose: it defines neither « a priori bound » nor « improve ». The reading here is of its last sentence.

* « A better a priori bound on the light cones for certain initial data »: a metric `m'` on an open `W`, with cones inside those of `m` (equality allowed), such that for
  **every** GHD `u₂` of the data `D` the causal cones of `g(u₂, du₂)` are inside those of `m'`.
* « The uniqueness result » is Corollary 4.73, which says that an m-GHD is equal to every GHD on the overlap (a UGHD, `:1053`).
* « Improve »: the same holds with `m'` in place of `m`, and it then covers at least the same GHDs, since what Corollary 4.73 asks of `S` and `U₁` for `m`
  holds for `m'`. The first half is the first clause of `ers_remark_4_74_improvement`, the second its two other clauses. The theorem does not say that more
  GHDs are covered: that is not true of every better bound (`m' = m` is allowed).

That the improvement can be strict is shown on an example, `instance_ers_remark_4_74_isUGHD`. No bound is derived for any equation: the remark derives none.

## Contents

1. `WaveData.ers_corollary_4_73`; `WaveData.IsMGHD.isUGHD_of_isAchronal`: so an m-GHD is a UGHD.
2. `WaveData.ers_remark_4_74_eqOn`: for one `u₂`, with a bound on its cones only. `WaveData.ers_remark_4_74_isUGHD`: with the bound for every GHD.
   `WaveData.ers_remark_4_74_improvement`: the remark.
3. `rampData_eqOn_of_isGHD`: Corollary 4.73 for an `S` achronal and not acausal, and a metric that depends on `u` and `du`.
   `instance_ers_remark_4_74_isUGHD`: a uniqueness result for an `S` that is not achronal for `m`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued (`:812`) | ✓ smooth in all its arguments; ⚠ weakened: Lorentzian along the solutions only; covariant components |
| `F` smooth, `F(0, 0) = 0` (`:812`) | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| subluminal (`:102`, `:973`) | ✓ `IsSubluminal g` in 4.73; in 4.74 ⚠ not asked, the bound by `m'` replaces it |
| two GHDs of the same data on `S` (`:814`) | ✓ `D.IsGHD F Uᵢ uᵢ`; `S` met in exactly one point by every inextendible timelike curve, piecewise smooth (O'Neill's notion; the paper gives no definition) |
| `u₁` an m-GHD (`:974`) | ✓ `D.IsMGHD F U₁ u₁` |
| `S` a connected hypersurface | ✓ embedded, without boundary, `[ConnectedSpace Sig]` |
| `S` achronal for `m` (4.73) | ✓ no two points of `S` are joined by an m-timelike curve of `ℝ^{d+1}` |
| 4.74: a better a priori bound for the data | ✓ `hbound`, for every GHD of `D`; `m'` a continuous metric on an open `W` that contains the domains of the GHDs |
| 4.74: better than Minkowski's | ✓ `hbetter`: the future cones of `m'` are in those of `m`, for a time orientation of `m'`; equality allowed; used in the second and third clauses, not in the first |
| 4.74: `S`, `U₁` for `m'` | ✓ `S` achronal in `(W, m')`, and met in exactly one point by every inextendible timelike curve of `(U₁, m')`; global hyperbolicity of `(U₁, m')` ⚠ not asked |

## SCOPE (disclosed)

* No cited hypothesis: Theorem 4.64 is `WaveData.ers_theorem_4_64`, the connectedness is Lemma 4.72, `WaveData.ers_lemma_4_72_printed`.
* Remark 4.74 is not marked: « a priori bound » and « improve » are read, not defined by the paper. Another reading of « improve » is strict: some GHD is
  covered with `m'` and not with `m`; here that is proved for one equation and one set of data only.
* Remark 4.74 is about « the uniqueness results » above it. Theorems 4.79 and 4.80, which come after, are not treated with `m'`.
* `ℝ^{d+1}` is `ℝ × X`, `X` a real inner product space of finite dimension; in `ers_remark_4_74_eqOn` any normed space of finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

namespace WaveData

/-! ## 1. A better bound for one solution -/

section Bound

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] {D : WaveData g K Sig}
  {u₁ u₂ : V → ℝ} {W U₁ U₂ : Opens V} {m' : Metric V W} {τ : TimeOrientation m'}

/-- **Remark 4.74 for two GHDs**: `u₁`, `u₂` are GHDs of the same data; the causal cones of `g(u₂, du₂)` are inside those of `m'`; `S` is
achronal for `m'`, and a Cauchy hypersurface of `U₁` for `m'`. Then `u₁ = u₂` on `U₁ ∩ U₂`. -/
theorem ers_remark_4_74_eqOn (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) (hW₁ : U₁ ≤ W) (hW₂ : U₂ ≤ W)
    (hcone : ∀ (x : U₂) (v : V), v ≠ 0 → field g u₂ x v v ≤ 0 → m'.form ⟨x, hW₂ x.2⟩ v v ≤ 0)
    (hA : τ.causality.IsAchronal (Subtype.val ⁻¹' D.surface))
    (hC₁ : τ.IsTimelikeCauchyOn ∞ (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁)
      (Subtype.val ⁻¹' D.surface))
    (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) : EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) :=
  ers_theorem_4_64 hg hF h₁ h₂ (D.ers_remark_4_74 hW₁ hW₂ hcone hA h₁.2.1 hC₁ h₂).isPreconnected

end Bound

/-! ## 2. Corollary 4.73, and Remark 4.74 -/

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] {D : WaveData g K Sig}
  {u₁ u₂ : ℝ × X → ℝ} {W U₁ U₂ : Opens (ℝ × X)} {m' : Metric (ℝ × X) W} {τ : TimeOrientation m'}
  (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

/-- **ERS Corollary 4.73** (`ghd_02_19.tex:988`): `u₁` and `u₂` are GHDs of the same data for a subluminal equation, on a connected
hypersurface `S` that is achronal for Minkowski's metric; `u₁` is an m-GHD. Then `u₁ = u₂` on `U₁ ∩ U₂`. -/
theorem ers_corollary_4_73 (hsub : IsSubluminal g) (hA : (minkowskiTime X).causality.IsAchronal D.surface)
    (h₁ : D.IsMGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) : EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × X)) :=
  ers_theorem_4_64 hg hF h₁.1 h₂ (D.ers_lemma_4_72_printed hsub hA h₁ h₂).isPreconnected

/-- **An m-GHD is a UGHD** (`ghd_02_19.tex:1053`), `S` achronal for Minkowski's metric. -/
theorem IsMGHD.isUGHD_of_isAchronal (hsub : IsSubluminal g) (hA : (minkowskiTime X).causality.IsAchronal D.surface)
    (h₁ : D.IsMGHD F U₁ u₁) : D.IsUGHD F U₁ u₁ :=
  ⟨h₁.1, fun _ _ h₂ ↦ ers_corollary_4_73 hg hF hsub hA h₁ h₂⟩

/-- **Remark 4.74, the uniqueness result**: `m'` on `W` bounds the light cones of every GHD of the data `D`; `S` is achronal for `m'`; `u₁` is a GHD, and
`S` a Cauchy hypersurface of `U₁` for `m'`. Then `u₁` is equal to every GHD on the overlap of the domains. -/
theorem ers_remark_4_74_isUGHD
    (hbound : ∀ (U : Opens (ℝ × X)) (u : ℝ × X → ℝ), D.IsGHD F U u → ∃ hU : U ≤ W, ∀ (x : U) (v : ℝ × X), v ≠ 0 →
      field g u x v v ≤ 0 → m'.form ⟨x, hU x.2⟩ v v ≤ 0)
    (hA : τ.causality.IsAchronal (Subtype.val ⁻¹' D.surface)) (h₁ : D.IsGHD F U₁ u₁)
    (hC₁ : τ.IsTimelikeCauchyOn ∞ (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁)
      (Subtype.val ⁻¹' D.surface)) : D.IsUGHD F U₁ u₁ := by
  refine ⟨h₁, fun U₂ u₂ h₂ ↦ ?_⟩
  obtain ⟨hW₁, -⟩ := hbound U₁ u₁ h₁
  obtain ⟨hW₂, hcone⟩ := hbound U₂ u₂ h₂
  exact ers_remark_4_74_eqOn hg hF hW₁ hW₂ hcone hA hC₁ h₁ h₂

/-- **ERS Remark 4.74** (`ghd_02_19.tex:993`), its last sentence. `m'` on `W` is a better a priori bound than Minkowski's metric `m` on the light cones, for the
data `D`: its future cones are in those of `m` (`hbetter`), and for every GHD of `D` the causal cones of `g(u, du)` are in those of `m'` (`hbound`). Then
the uniqueness result, Corollary 4.73, is improved for `D`:
* it holds with `m'` in place of `m`: if `S` is achronal for `m'`, a GHD of which `S` is a Cauchy hypersurface for `m'` is a UGHD;
* it asks no more than with `m`: if `S` is achronal for `m` it is for `m'`, and of every m-GHD `S` is a Cauchy hypersurface for `m'`. -/
theorem ers_remark_4_74_improvement
    (hbetter : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, ℝ × X) x), τ.IsFutureCausal v → (minkowskiTime X).IsFutureCausal (x := x.1) v)
    (hbound : ∀ (U : Opens (ℝ × X)) (u : ℝ × X → ℝ), D.IsGHD F U u → ∃ hU : U ≤ W, ∀ (x : U) (v : ℝ × X), v ≠ 0 →
      field g u x v v ≤ 0 → m'.form ⟨x, hU x.2⟩ v v ≤ 0) :
    (τ.causality.IsAchronal (Subtype.val ⁻¹' D.surface) → ∀ (U : Opens (ℝ × X)) (u : ℝ × X → ℝ), D.IsGHD F U u →
      τ.IsTimelikeCauchyOn ∞ (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) (Subtype.val ⁻¹' D.surface) →
      D.IsUGHD F U u) ∧
    ((minkowskiTime X).causality.IsAchronal D.surface → τ.causality.IsAchronal (Subtype.val ⁻¹' D.surface)) ∧
    ∀ (U : Opens (ℝ × X)) (u : ℝ × X → ℝ), D.IsMGHD F U u →
      τ.IsTimelikeCauchyOn ∞ (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) (Subtype.val ⁻¹' D.surface) :=
  ⟨fun hA _ _ h hC ↦ ers_remark_4_74_isUGHD hg hF hbound hA h hC, TimeOrientation.isAchronal_of_cones hbetter,
    fun U u h ↦ h.2.2.of_cones (by simp) hbetter (hbound U u h.1).1⟩

end WaveData

/-! ## 3. Instances -/

/-- **Corollary 4.73 applied**, `S = {t = ramp x}` achronal and not acausal for Minkowski's metric, `g(u, du) = -dt² + (1 + u² + (∂₀u)²) dx²`, `F = 0`:
every GHD of the data of `u = t` on `S` is `t` on every band that contains `S`. -/
theorem rampData_eqOn_of_isGHD {a b : ℝ} (ha : a < -rampBound) (hb : rampBound < b) {U₂ : Opens (ℝ × ℝ)} {u₂ : ℝ × ℝ → ℝ}
    (h₂ : rampData.IsGHD (fun _ _ ↦ 0) U₂ u₂) : EqOn (exU ℝ) u₂ (band ℝ a b ⊓ U₂ : Opens (ℝ × ℝ)) :=
  WaveData.ers_corollary_4_73 (contDiff_exG ℝ ∞) contDiff_const (exG_isSubluminal ℝ) rampData_isAchronal (rampData_isMGHD ha hb) h₂

/-- `g(u, du) = -dt² + (2 + u²) dx²`: its cones are inside those of `-dt² + (25/16) dx²`, for all values of `u`. -/
def slowG (a : ℝ) (_ : (ℝ × ℝ) →L[ℝ] ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := stretchForm ℝ (a ^ 2 + 1)

theorem contDiff_slowG : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ slowG p.1 p.2) :=
  contDiff_const.add (((contDiff_fst.pow 2).add contDiff_const).smul contDiff_const)

theorem slowG_cone {a : ℝ} {p : (ℝ × ℝ) →L[ℝ] ℝ} {v : ℝ × ℝ} (h : slowG a p v v ≤ 0) : slowForm v v ≤ 0 := by
  simp only [slowG, stretchForm_apply] at h
  rw [stretchForm_apply]
  nlinarith [mul_nonneg (sq_nonneg a) (real_inner_self_nonneg (x := v.2)), real_inner_self_nonneg (x := v.2)]

theorem field_slowG_exU : field slowG (exU ℝ) = field (exG ℝ) (exU ℝ) := by
  funext x; rw [field_exU]; rfl

theorem exU_isSolution_slowG (U : Opens (ℝ × ℝ)) : IsSolution slowG (fun _ _ ↦ 0) U (exU ℝ) :=
  ⟨contDiff_fst.contDiffOn, fun _ _ ↦ isLorentzForm_stretchForm ℝ (by positivity), fun x _ ↦ by
    rw [fderiv_fderiv_exU, formTrace_zero]⟩

/-- `steep x = (6/5) ramp x`, of slope `6/5` on `[-1, 1]`: its graph is spacelike for `-dt² + (25/16) dx²`, not for Minkowski's metric. -/
def steep (x : ℝ) : ℝ := 6 / 5 * ramp x

/-- **The data of `u = t` on `S = {t = steep x}`**, for `slowG`. -/
def steepData : WaveData slowG ℝ ℝ :=
  WaveData.ofSolution (exU_isSolution_slowG ⊤) (ι := fun x ↦ (steep x, x))
    (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd
      ((continuous_const.mul contDiff_ramp.continuous).prodMk continuous_id))
    ((contDiff_const.mul contDiff_ramp).prodMk contDiff_id).contMDiff (by simp [finrank_prod]) (fun _ ↦ trivial) fun p v hv ↦ by
      have h1 : HasFDerivAt (fun x ↦ (steep x, x))
          (ContinuousLinearMap.toSpanSingleton ℝ ((6 / 5 * rampBump p, 1) : ℝ × ℝ)) p :=
        (((hasDerivAt_ramp p).const_mul (6 / 5 : ℝ)).prodMk (hasDerivAt_id p)).hasFDerivAt
      have e : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x ↦ (steep x, x)) p v : ℝ × ℝ) =
          ((show ℝ from v) * (6 / 5 * rampBump p), (show ℝ from v)) := by
        rw [mfderiv_eq_fderiv, h1.fderiv]
        refine (ContinuousLinearMap.toSpanSingleton_apply ℝ ((6 / 5 * rampBump p, 1) : ℝ × ℝ) (show ℝ from v)).trans ?_
        simp
      have key : ∀ z : ℝ × ℝ, z = ((show ℝ from v) * (6 / 5 * rampBump p), (show ℝ from v)) →
          0 < field slowG (exU ℝ) (steep p, p) z z := by
        rintro _ rfl
        have h0 : (show ℝ from v) ≠ 0 := hv
        have h2 := rampBump.nonneg (x := p)
        have h3 := rampBump.le_one (x := p)
        have h4 : 0 < (show ℝ from v) ^ 2 := by positivity
        rw [field_slowG_exU, field_exU, stretchForm_apply]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_nonneg h4.le (sub_nonneg.2 (mul_le_one₀ h3 h2 h3)), mul_nonneg h4.le (sq_nonneg (steep p))]
      exact key _ e

theorem steepData_surface : steepData.surface = {z : ℝ × ℝ | z.1 = steep z.2} := by
  ext z
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ rfl, fun hz ↦ ⟨z.2, Prod.ext (show steep z.2 = z.1 from hz.symm) rfl⟩⟩

/-- `S` is **not achronal for Minkowski's metric**: `(0, 0) ≪ (6/5, 1)`. So Corollary 4.73 does not apply to these data. -/
theorem steepData_not_isAchronal : ¬ (minkowskiTime ℝ).causality.IsAchronal steepData.surface := fun h ↦ by
  rw [steepData_surface] at h
  exact h (0, 0) (by simp [steep, ramp_zero]) (6 / 5, 1) (by simp [steep, ramp_one]) (minkowskiTime_lt_iff.2 (by norm_num))

/-- The linear isometry `(t, x) ↦ (t, 5x/4)` from `-dt² + (25/16) dx²` to Minkowski's metric. -/
def scale : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((5 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Its inverse. -/
def scaleInv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((4 / 5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem scale_apply (v : ℝ × ℝ) : scale v = (v.1, 5 / 4 * v.2) := rfl

theorem scaleInv_apply (v : ℝ × ℝ) : scaleInv v = (v.1, 4 / 5 * v.2) := rfl

theorem scale_isMorOn (n : ℕ∞ω) : slowTime.IsMorOn (minkowskiTime ℝ) n ⊤ scale := by
  refine ⟨⟨scale.contDiff.contMDiff.contMDiffOn, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩ <;>
    rw [mfderiv_eq_fderiv, scale.fderiv]
  · change minkowskiForm ℝ (scale v) (scale w) = slowForm v w
    simp only [scale_apply, minkowskiForm_apply, stretchForm_apply, RCLike.inner_apply, conj_trivial]
    ring
  · change minkowskiForm ℝ (1, 0) (scale (1, 0)) < 0
    rw [scale_apply, minkowskiForm_apply]; norm_num

theorem scaleInv_isMorOn (n : ℕ∞ω) : (minkowskiTime ℝ).IsMorOn slowTime n ⊤ scaleInv := by
  refine ⟨⟨scaleInv.contDiff.contMDiff.contMDiffOn, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩ <;>
    rw [mfderiv_eq_fderiv, scaleInv.fderiv]
  · change slowForm (scaleInv v) (scaleInv w) = minkowskiForm ℝ v w
    simp only [scaleInv_apply, minkowskiForm_apply, stretchForm_apply, RCLike.inner_apply, conj_trivial]
    ring
  · change slowForm (1, 0) (scaleInv (1, 0)) < 0
    rw [scaleInv_apply, stretchForm_apply]; norm_num

/-- `S` in the coordinates of `scale`: the graph of a 1-Lipschitz function. -/
theorem lipschitzWith_steep_scale : LipschitzWith 1 fun y ↦ steep (4 / 5 * y) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := lipschitzWith_ramp.dist_le_mul (4 / 5 * x) (4 / 5 * y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  simp only [steep]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  linarith [abs_nonneg (x - y)]

theorem steepData_isAchronal_slow : slowTime.causality.IsAchronal steepData.surface := by
  rw [steepData_surface]
  intro x hx y hy hxy
  have h1 := ((scale_isMorOn 1).isEMorphismOn rfl one_ne_zero).map_lt ⊤ ⊤ le_rfl (fun _ _ ↦ trivial) hxy
  have key : ∀ z : ℝ × ℝ, z.1 = steep z.2 → scale z ∈ {z : ℝ × ℝ | z.1 = steep (4 / 5 * z.2)} := fun z hz ↦ by
    change z.1 = steep (4 / 5 * (5 / 4 * z.2))
    rw [hz]; congr 1; ring
  exact graph_isAchronal ℝ lipschitzWith_steep_scale _ (key x hx) _ (key y hy) h1

theorem abs_steep_le (x : ℝ) : |steep x| ≤ 6 / 5 * rampBound := by
  rw [steep, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  linarith [abs_ramp_le x]

theorem steepData_isTimelikeCauchyOn_slow {a b : ℝ} (ha : a < -(6 / 5 * rampBound)) (hb : 6 / 5 * rampBound < b) :
    slowTime.IsTimelikeCauchyOn ∞ (band ℝ a b) steepData.surface := by
  have hl : ∀ v, scaleInv (scale v) = v := fun v ↦ by
    rw [scale_apply, scaleInv_apply]; exact Prod.ext rfl (by simp only; ring)
  have hr : ∀ v, scale (scaleInv v) = v := fun v ↦ by
    rw [scaleInv_apply, scale_apply]; exact Prod.ext rfl (by simp only; ring)
  have h0 : (minkowskiTime ℝ).IsTimelikeCauchyOn ∞ (band ℝ a b) {z : ℝ × ℝ | z.1 = steep (4 / 5 * z.2)} :=
    graph_isTimelikeCauchyOn ℝ (by simp) lipschitzWith_steep_scale ha hb (fun x ↦ (abs_le.1 (abs_steep_le _)).1)
      fun x ↦ (abs_le.1 (abs_steep_le _)).2
  have hsub : {z : ℝ × ℝ | z.1 = steep (4 / 5 * z.2)} ⊆ (band ℝ a b : Set (ℝ × ℝ)) := fun z hz ↦ by
    have h1 := abs_le.1 (abs_steep_le (4 / 5 * z.2))
    rw [← show z.1 = steep (4 / 5 * z.2) from hz] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h1 := h0.image rfl (by simp) ((scaleInv_isMorOn ∞).mono le_top) (fun v _ w _ h ↦ by rw [← hr v, h, hr w])
    (V := band ℝ a b) (by ext v; exact ⟨fun hv ↦ ⟨scale v, hv, hl v⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩) hsub
  have e : scaleInv '' {z : ℝ × ℝ | z.1 = steep (4 / 5 * z.2)} = steepData.surface := by
    rw [steepData_surface]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      refine ⟨scale v, ?_, hl v⟩
      change v.1 = steep (4 / 5 * (5 / 4 * v.2))
      rw [show v.1 = steep v.2 from hv]; congr 1; ring
  rwa [e] at h1

/-- `u = t` on a band is a GHD of these data. -/
theorem steepData_isGHD {a b : ℝ} (ha : a < -(6 / 5 * rampBound)) (hb : 6 / 5 * rampBound < b) :
    steepData.IsGHD (fun _ _ ↦ 0) (band ℝ a b) (exU ℝ) := by
  have hS : steepData.surface ⊆ band ℝ a b := by
    rw [steepData_surface]
    intro z hz
    have h1 := abs_le.1 (abs_steep_le z.2)
    rw [← show z.1 = steep z.2 from hz] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h : IsHyperbolicOn slowG (exU ℝ) (band ℝ a b) := (exU_isSolution_slowG _).isHyperbolicOn contDiff_slowG.continuous
  have hσ : ∀ (x : band ℝ a b) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      (bandTime ℝ a b).IsFutureCausal v → slowTime.IsFutureCausal (x := x.1) v := fun x v hv ↦ by
    refine ⟨⟨hv.1.1, exG_cone_slow x.1 v hv.1.2⟩, ?_⟩
    have h1 : field (exG ℝ) (exU ℝ) x.1 (1, 0) (show ℝ × ℝ from v) < 0 := hv.2
    rw [field_exU, stretchForm_apply] at h1
    change slowForm (1, 0) (show ℝ × ℝ from v) < 0
    rw [stretchForm_apply]
    simpa using h1
  have hC := (steepData_isTimelikeCauchyOn_slow ha hb).of_cones (by simp) hσ le_rfl
  have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ band ℝ a b))) (band ℝ a b) = ⊤ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
  rw [e] at hC
  have key : ∀ k : Metric (ℝ × ℝ) (band ℝ a b), k = metric (exU_isHyperbolicOn ℝ (band ℝ a b)) →
      ∃ σ : TimeOrientation k, σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' steepData.surface) := by
    rintro _ rfl
    exact ⟨bandTime ℝ a b, bandTime_globallyHyperbolic ℝ a b, hC⟩
  exact ⟨⟨exU_isSolution_slowG _, fun _ _ ↦ ⟨rfl, rfl⟩⟩, hS, h, key _ (Metric.ext_form fun x ↦ congrFun field_slowG_exU x.1)⟩

/-- **Remark 4.74 applied where Corollary 4.73 does not apply**: the equation of `g(u, du) = -dt² + (2 + u²) dx²`, `F = 0`; the bound
`m' = -dt² + (25/16) dx²`, better than Minkowski's; the data of `u = t` on `S = {t = steep x}`, which is not achronal for Minkowski's metric. `u = t` on
every band that contains `S` is equal to every GHD of these data on the overlap. No hypothesis is left. -/
theorem instance_ers_remark_4_74_isUGHD {a b : ℝ} (ha : a < -(6 / 5 * rampBound)) (hb : 6 / 5 * rampBound < b) :
    ¬ (minkowskiTime ℝ).causality.IsAchronal steepData.surface ∧ steepData.IsUGHD (fun _ _ ↦ 0) (band ℝ a b) (exU ℝ) := by
  have key : ∀ (x : (⊤ : Opens (ℝ × ℝ))) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      (slowTime.restrict ⊤).IsFutureCausal v → slowTime.IsFutureCausal (x := x.1) v := fun _ _ hv ↦ hv
  exact ⟨steepData_not_isAchronal, WaveData.ers_remark_4_74_isUGHD (m' := slow.restrict ⊤) (τ := slowTime.restrict ⊤) contDiff_slowG
    contDiff_const (fun _ _ _ ↦ ⟨le_top, fun _ _ _ hv ↦ slowG_cone hv⟩) (TimeOrientation.isAchronal_of_cones key steepData_isAchronal_slow)
    (steepData_isGHD ha hb) ((steepData_isTimelikeCauchyOn_slow ha hb).of_cones (by simp) key le_top)⟩

/-- `m' = -dt² + (25/16) dx²` is a better bound than Minkowski's metric: the hypothesis `hbetter` of `WaveData.ers_remark_4_74_improvement`. -/
theorem slowTime_isFutureCausal_minkowski (x : (⊤ : Opens (ℝ × ℝ))) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
    (hv : (slowTime.restrict ⊤).IsFutureCausal v) : (minkowskiTime ℝ).IsFutureCausal (x := x.1) v := by
  have h1 : slowForm (show ℝ × ℝ from v) (show ℝ × ℝ from v) ≤ 0 := hv.1.2
  have h2 : slowForm (1, 0) (show ℝ × ℝ from v) < 0 := hv.2
  refine ⟨⟨hv.1.1, ?_⟩, ?_⟩
  · change minkowskiForm ℝ (show ℝ × ℝ from v) (show ℝ × ℝ from v) ≤ 0
    rw [stretchForm_apply] at h1
    rw [minkowskiForm_apply]
    nlinarith [real_inner_self_nonneg (x := (show ℝ × ℝ from v).2)]
  · change minkowskiForm ℝ (1, 0) (show ℝ × ℝ from v) < 0
    rw [stretchForm_apply] at h2
    rw [minkowskiForm_apply]
    simpa using h2

end Quasilinear

end Lorentz
