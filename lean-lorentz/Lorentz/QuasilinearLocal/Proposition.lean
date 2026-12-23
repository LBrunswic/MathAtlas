import Lorentz.QuasilinearLocal.LocalUniqueness

/-!
# ERS Proposition 4.63: two globally hyperbolic developments have a common one

Programme target T-loc-quasilinear-local-development (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:819`, `:836–844`.

* **`ersprop:PropLocUniqueness`** — Proposition 4.63, `:836–838`: `Lorentz.Quasilinear.WaveData.ers_prop_4_63_exists_common`.

> Let $ u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$ be two globally hyperbolic developments for \eqref{QuasilinearEq} of the same initial data
> prescribed on a hypersurface $S \subseteq \R^{d+1}$. Then there exists a common globally hyperbolic development $v : V \to \R$.
> (Proposition 4.63; `\eqref{QuasilinearEq}` is (4.61))

> a \emph{common globally hyperbolic development} (CGHD), that is, a globally hyperbolic development $v : V \to \R$ of the initial data with
> $V \subseteq U_1 \cap U_2$ and $v = u_1|_V = u_2|_V$.
> (`:819`)

* `WaveData.ers_prop_4_63_printed`: **the proposition, for smooth `g` and `F`, with no cited hypothesis**; `ers_prop_4_63_exists_common`: the same with a `v`.
* `WaveData.ers_prop_4_63_of_uniqueNear`: for smooth `g` and any `F` with `UniqueNear g F`.
* `WaveData.isCommonDevelopment_localDevelopmentUnion`: the paper's `V = ⋃ DS_p`, for `g` C²; `S` a Cauchy surface in ETT's sense.
  `ers_prop_4_63_of_isTimelikeCauchyOn_one`: the same with `S` met once by the inextendible piecewise C¹ timelike curves.
* `WaveData.IsGHD.congr`: a GHD sees `u` on its domain only.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued | ✓ smooth; ⚠ weakened: Lorentzian along the solutions only (footnote at `:812`) |
| `F` smooth, `F(0, 0) = 0` | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| `u₁`, `u₂` GHDs of the same data | ✓ `IsGHD`: `S` met in exactly one point by every inextendible timelike curve, piecewise smooth (O'Neill's notion; the paper gives no definition); ⚠ weakened in `_of_uniqueNear`: `u₂` solves on `U₂ ⊇ S` with the data |
| `S` a connected hypersurface (`:814`) | ⚠ weakened: connectedness not used |

## SCOPE (disclosed)

* `V` is the union of all `O ⊆ U₁ ∩ U₂` on which `u₁ = u₂` and which have a Cauchy surface contained in `S`; it contains the union of the `DS_p`.
* That `V` is globally hyperbolic with Cauchy surface `S` is `Causal.Causality.ers_prop_4_63_globallyHyperbolicOn_secondCountable`; the paper calls
  it « immediate ». It uses that `(U₁, g(u₁, du₁))` is globally hyperbolic with Cauchy surface `S`.
* No cited hypothesis: the uniqueness theorem of `:843` is `Lorentz.Quasilinear.smoothUniqueNear`. No open question on Cauchy surfaces enters: `S` is
  spacelike, so the notion by timelike curves and ETT's agree in a GHD (`WaveData.isTimelikeCauchyOn_iff`).
* If only the timelike curves without corners were counted, a GHD would ask less of `S`; that reading is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace WaveData

universe u v w

private theorem natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

/-- A GHD sees `u` on its domain only. -/
theorem IsGHD.congr {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
    [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
    {u v : V → ℝ} {O : Opens V} (h : D.IsGHD F O u) (huv : EqOn u v O) : D.IsGHD F O v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨D.solves_solutionLocal huv h1, h2, h3.congr huv, ?_⟩
  rw [← metric_congr h3 (h3.congr huv) huv]
  exact h4

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V}

/-! ### `g` of class C² -/

section FiniteClass

variable (hU : UniqueNear g F) (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
  {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
  (hs₁ : D.Solves F U₁ u₁) (hS₁ : D.surface ⊆ U₁) (hG₁ : σ₁.causality.GloballyHyperbolic)
  (hs₂ : D.Solves F U₂ u₂) (hS₂ : D.surface ⊆ U₂)
include hU hg hs₁ hS₁ hG₁ hs₂ hS₂

/-- **ERS Proposition 4.63 for `g` of class C²**, `S` a Cauchy surface of `(U₁, g(u₁, du₁))` in ETT's sense: the union `V` of the local developments is a
common development, globally hyperbolic, causally convex in `U₁`. Of `u₂` only that it solves with the data on `U₂ ⊇ S` is used. -/
theorem isCommonDevelopment_localDevelopmentUnion (hC₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' D.surface)) :
    σ₁.ambientCausality.IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O)
        (σ₁.ambientCausality.localDevelopmentUnion D.surface (U₁ ⊓ U₂) fun O : Opens V ↦ EqOn u₁ u₂ O) ∧
      σ₁.ambientCausality.GloballyHyperbolicOn
        (σ₁.ambientCausality.localDevelopmentUnion D.surface (U₁ ⊓ U₂) fun O : Opens V ↦ EqOn u₁ u₂ O) ∧
      σ₁.ambientCausality.CausallyConvexIn
        ((σ₁.ambientCausality.localDevelopmentUnion D.surface (U₁ ⊓ U₂) fun O : Opens V ↦ EqOn u₁ u₂ O : Opens V) : Set V) U₁ := by
  haveI := FiniteDimensional.proper ℝ V
  exact Causal.Causality.ers_prop_4_63_globallyHyperbolicOn_secondCountable (Causal.agreementGlues_eqOn u₁ u₂)
    (σ₁.ambientCausality_globallyHyperbolicOn_iff.2 hG₁) (σ₁.ambientCausality_isCauchySurfaceOn_iff.2 hC₁)
    (σ₁.ambientCausality_causallyArcConnectedOn U₁) (D.localUniqueness_inf hU hg σ₁ hs₁ hs₂ hS₁ hS₂)

/-- **The same with `S` met once by the inextendible timelike curves**, piecewise C¹: the class that a C² metric allows. -/
theorem ers_prop_4_63_of_isTimelikeCauchyOn_one (hC₁ : σ₁.IsTimelikeCauchyOn 1 ⊤ (Subtype.val ⁻¹' D.surface)) :
    ∃ O ≤ U₁ ⊓ U₂, D.surface ⊆ O ∧ EqOn u₁ u₂ O ∧ σ₁.ambientCausality.GloballyHyperbolicOn O ∧
      σ₁.IsTimelikeCauchyOn 1 (Causal.GluingGeneric.traceOpens U₁ O) (Subtype.val ⁻¹' D.surface) ∧
      σ₁.ambientCausality.IsCauchySurfaceOn O D.surface := by
  haveI := FiniteDimensional.proper ℝ V
  haveI : IsManifold 𝓘(ℝ, K) 1 Sig := .of_le (n := ∞) (by simp)
  haveI : IsManifold 𝓘(ℝ, V) 3 U₁ := .of_le (n := ∞) (natCast_le_infty 3)
  have hk : (metric h₁).IsCkMetric 2 := metric_isCkMetric h₁ hg (hs₁.1.contDiffOn.of_le (natCast_le_infty 3))
  have e : Subtype.val ⁻¹' D.surface = range (fun p ↦ (⟨D.emb p, hS₁ ⟨p, rfl⟩⟩ : U₁)) := by
    ext x
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩⟩
  have hloc := (D.isSpacelikeHypersurface hs₁.2 hS₁ h₁).isLocallyAcausal (D.isEmbedding.codRestrict _ _) σ₁
  rw [← e] at hloc
  have hC : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' D.surface) :=
    TimeOrientation.IsTimelikeCauchyOn.isCauchySurface_of_isLocallyAcausal (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num)
      (by norm_num) hk hC₁ hG₁ hloc
  obtain ⟨h1, h2, h3⟩ := isCommonDevelopment_localDevelopmentUnion hU hg σ₁ hs₁ hS₁ hG₁ hs₂ hS₂ hC
  refine ⟨_, h1.le, h1.subset, h1.agree, h2, TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero ?_, h1.cauchy⟩
  -- the trace on `U₁` of a causally convex open set
  refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn (B := ⊤) hC ⟨subset_univ _, fun x hx y hy z hz ↦ ?_⟩ fun x hx ↦ h1.subset hx
  obtain ⟨a, b⟩ := Causal.Causality.mem_diamond.1 hz
  have key : ∀ a b : U₁, σ₁.causality.le ⊤ a b → σ₁.ambientCausality.le U₁ a b := fun a b h ↦ by
    refine (σ₁.ambientCausality_le_iff le_rfl a b).2 ?_
    have : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U₁))) U₁ = ⊤ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    rwa [this]
  exact h3.2 x hx y hy (Causal.Causality.mem_diamond.2 ⟨key _ _ a, key _ _ b⟩)

end FiniteClass

/-! ### `g` smooth: the paper's notions -/

/-- **ERS Proposition 4.63 for an equation with `UniqueNear g F`**, `g` smooth: `(U₁, u₁)` a GHD, `u₂` a solution with the same data on `U₂ ⊇ S`. They
have a common GHD, on which `u₁ = u₂`. -/
theorem ers_prop_4_63_of_uniqueNear (hU : UniqueNear g F) (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (h₁ : D.IsGHD F U₁ u₁) (hs₂ : D.Solves F U₂ u₂) (hS₂ : D.surface ⊆ U₂) :
    ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨hs₁, hS₁, h, σ₁, hG₁, hC₁⟩ := h₁
  have hC : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' D.surface) :=
    σ₁.ambientCausality_isCauchySurfaceOn_iff.1 ((D.isTimelikeCauchyOn_iff hg hs₁ hS₁ σ₁ hG₁).1 hC₁)
  obtain ⟨h1, h2, -⟩ := isCommonDevelopment_localDevelopmentUnion hU (hg.of_le (natCast_le_infty 2)) σ₁ hs₁ hS₁ hG₁ hs₂ hS₂ hC
  set O := σ₁.ambientCausality.localDevelopmentUnion D.surface (U₁ ⊓ U₂) fun O : Opens V ↦ EqOn u₁ u₂ O
  have hO : O ≤ U₁ := h1.le.trans inf_le_left
  -- the metric `g(u₁, du₁)` restricted to `O`
  have h' : IsHyperbolicOn g u₁ O := ⟨fun x hx ↦ h.lorentz x (hO hx), h.continuousOn.mono hO⟩
  let σ : TimeOrientation (metric h') := σ₁.restrictOfLE hO
  have e : ∀ N ≤ O, ∀ x y, σ.ambientCausality.le N x y ↔ σ₁.ambientCausality.le N x y := fun N hN x y ↦
    (σ₁.restrictOfLE_ambientCausality_iff hO hN x y).1
  have ed : ∀ x y, σ.ambientCausality.diamond O x y = σ₁.ambientCausality.diamond O x y := fun x y ↦ by
    ext z; rw [Causal.Causality.mem_diamond, Causal.Causality.mem_diamond, e O le_rfl, e O le_rfl]
  have hG : σ.causality.GloballyHyperbolic := σ.ambientCausality_globallyHyperbolicOn_iff.1
    ⟨fun x y a b ↦ h2.1 ((e O le_rfl x y).1 a) ((e O le_rfl y x).1 b), fun p q ↦ by rw [ed]; exact h2.2 p q⟩
  have hs := D.solves_solutionRestricts hO hs₁
  exact ⟨O, h1.le, ⟨hs, h1.subset, h', σ, hG, (D.isTimelikeCauchyOn_iff hg hs h1.subset σ hG).2
    (Causal.Causality.isCauchySurfaceOn_of_agree (fun N hN x y ↦ (e N hN x y).symm) h1.cauchy)⟩, h1.agree⟩

/-- **ERS Proposition 4.63 as printed** (`ghd_02_19.tex:836`, with the definition of a common GHD at `:819`), **no cited hypothesis**: `g` and `F` are
smooth; two globally hyperbolic developments `u₁ : U₁ → ℝ`, `u₂ : U₂ → ℝ` of the same data on `S` have a common one: `u₁` on an open `O ⊆ U₁ ∩ U₂` where
`u₁ = u₂`. It is the hypothesis `hlocal` of `ers_theorem_4_64_of_prop_4_63` and of its corollaries. -/
theorem ers_prop_4_63_printed (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) :
    ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O :=
  ers_prop_4_63_of_uniqueNear (smoothUniqueNear V g F hg hF) hg h₁ h₂.1 h₂.2.1

/-- **The same with the paper's `v : O → ℝ`** (`:819`): a GHD `v` on `O ⊆ U₁ ∩ U₂` with `v = u₁` and `v = u₂` on `O`. -/
theorem ers_prop_4_63_exists_common (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) :
    ∃ (O : Opens V) (v : V → ℝ), D.IsGHD F O v ∧ O ≤ U₁ ⊓ U₂ ∧ EqOn v u₁ O ∧ EqOn v u₂ O := by
  obtain ⟨O, h1, h2, h3⟩ := ers_prop_4_63_printed hg hF h₁ h₂
  exact ⟨O, u₁, h2, h1, fun _ _ ↦ rfl, h3⟩

end WaveData

end Quasilinear

end Lorentz
