import Lorentz.GluedRestart.Extension
import Lorentz.QuasilinearNesting

/-!
# ERS, Theorem 4.82, as printed

Programme target T-loc-quasilinear-glued-restart (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`.

* **`ersthm:ThmNotBlocking`** — Theorem 4.82, `:1100–1107`, proof `:1114–1139`: `Lorentz.Quasilinear.WaveData.ers_theorem_4_82_printed`.

> Let $u_1 : U_1 \to \R$ be a MGHD of given initial data for a quasilinear wave equation of the form \eqref{QuasilinearEq} and assume that
> for every $p \in (\partial U_1 \setminus \partial S)$ there exists a neighbourhood $V$ of $p$ together with a chart
> $\psi : V \to (-\varepsilon, \varepsilon)^{d+1}$, $\varepsilon >0$, and a continuous function $f : (-\varepsilon, \varepsilon)^d \to (-\varepsilon, \varepsilon)$
> such that $\psi^{-1}(\mathrm{graph} f) = \partial U_1 \cap V$, all points below $\mathrm{graph} f$ in $(-\varepsilon, \varepsilon)^{d+1}$ are mapped into
> $U_1$ and all points above $\mathrm{graph} f$ in $(-\varepsilon, \varepsilon)^{d+1}$ are mapped into $\R^{d+1} \setminus U_1$.
> Then $u_1 : U_1 \to \R$ is the unique MGHD, i.e., any other GHD $u : U \to \R$ satisfies $U \subseteq U_1$ and thus also $u_1|_U = u$.
> (Theorem 4.82)

> a GHD $u_1 : U_1 \to \R$ of given initial data posed on a hypersurface $S$ is called a maximal globally hyperbolic development (MGHD) iff there does not
> exist a GHD $u_2 : U_2 \to \R$ of the same initial data with $U_1 \subsetneq U_2$. (`:1094`)

* `WaveData.IsMaximalGHD`: a MGHD, `:1094`. `isMaximalGHD_iff_not_extendible`: the definition of `:117`, where the larger GHD extends `u₁`, is equivalent, for a connected `S`.
* `PrintedBoundaryAt.oneSidedAt`: (4.83) at `p` gives small neighbourhoods of `p` whose trace on `U₁` is connected, the only use of (4.83).
* `WaveData.ers_theorem_4_82_printed`: **the theorem**. `WaveData.ers_theorem_4_82_of_oneSidedBoundary`: the same in any `V` of finite dimension.
* `WaveData.ers_theorem_4_82_of_propertyTimelike`: with Lemma 4.86, for `S ⊆ {x⁰ = 0}` and (4.87).

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued (`:812`) | ✓ smooth; ⚠ weakened: Lorentzian along the solutions only |
| `F` smooth, `F(0, 0) = 0` | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| initial data on a connected hypersurface `S` of `ℝ^{d+1}` (`:814`) | ✓ `WaveData`, `[PreconnectedSpace Sig]`; `S` embedded, without boundary; `S` may be empty |
| GHD (`:814`) | ✓ `WaveData.IsGHD`: no time orientation is prescribed, as in the paper, and two GHDs may have opposite ones |
| a connected domain (`:100`) | not asked; it follows from `S` connected: `WaveData.IsGHD.isPreconnected_domain` |
| MGHD (`:1094`) | ✓ `IsMaximalGHD`; the definition of `:117`, « not extendible », is equivalent, `isMaximalGHD_iff_not_extendible` |
| (4.83) | ✓ `PrintedBoundaryAt`, a C^∞ chart onto the open cube, the conclusion of `ers_lemma_4_86_printed`. The proof uses no smoothness of the chart: it would work for a chart that is only a homeomorphism, a form that is not stated here |
| `∂S` | ✓ `closure S ∖ S`; the boundary `closure S` of `S` in `ℝ^{d+1}` gives the same hypothesis, `S` being in the open `U₁` |

## SCOPE (disclosed)

* No cited hypothesis: Theorem 4.64 is `Lorentz.Quasilinear.WaveData.ers_theorem_4_64_component_smooth`.
* No existence theorem: that a MGHD exists is not said.
* It rests on neither OQ-156 nor OQ-157: they are about the forms over an abstract solution predicate, with `Causal.GluedRestartAt`, which are not used.
* Instances with every hypothesis proved: `Lorentz.GluedRestart.Examples`. There the conclusion is also clear without the theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

/-! ### (4.83) and connected neighbourhoods -/

/-- **(4.83) at a boundary point `p` puts `U` on one side of its boundary near `p`**: `p` has arbitrarily small neighbourhoods `N` with `N ∩ U` connected (possibly
empty). -/
theorem PrintedBoundaryAt.oneSidedAt {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (h : PrintedBoundaryAt U p) (hU : IsOpen U) (hp : p ∈ frontier U) : Causal.Causality.OneSidedAt U p := by
  obtain ⟨ε, -, ψ, hpψ, ht, -, -, f, hf, -, hgr⟩ := h
  intro N hN
  set q := ψ p with hq
  have hqt : q ∈ ψ.target := ψ.map_source hpψ
  have hpq : ψ.symm q = p := ψ.left_inv hpψ
  have hq0 : q.1 = f q.2 := (hgr q hqt).1.1 (by rwa [hpq])
  have hN' : ψ.target ∩ ψ.symm ⁻¹' N ∈ 𝓝 q := inter_mem (ψ.open_target.mem_nhds hqt)
    ((ψ.continuousAt_symm hqt).preimage_mem_nhds (by rwa [hpq]))
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN'
  have hbox : ∀ w : ℝ × (Fin d → ℝ), |w.1 - q.1| < r → w.2 ∈ Metric.ball q.2 r → w ∈ ψ.target ∩ ψ.symm ⁻¹' N := fun w h1 h2 ↦
    hrN (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h1 h2)
  have hsub : ∀ y ∈ Metric.ball q.2 r, ∀ i, |y i| < ε := fun y hy ↦ by
    have := (hbox (q.1, y) (by simpa using hr) hy).1
    rw [ht] at this
    exact this.2
  have hfr : ContinuousOn f (Metric.ball q.2 r) := hf.mono hsub
  obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.1 (hfr.continuousAt (Metric.ball_mem_nhds q.2 hr)) r hr
  set ρ := min r η
  have hρ : 0 < ρ := lt_min hr hη
  have hfρ : ∀ y ∈ Metric.ball q.2 ρ, |f y - q.1| < r := fun y hy ↦ by
    rw [hq0]; exact hηf (lt_of_lt_of_le hy (min_le_right _ _))
  let B : Set (ℝ × (Fin d → ℝ)) := {w | |w.1 - q.1| < r ∧ w.2 ∈ Metric.ball q.2 ρ}
  have hBo : IsOpen B := (isOpen_lt (f := fun w : ℝ × (Fin d → ℝ) ↦ |w.1 - q.1|) (continuous_fst.sub continuous_const).abs
    continuous_const).inter (Metric.isOpen_ball.preimage continuous_snd)
  have hBt : ∀ w ∈ B, w ∈ ψ.target ∩ ψ.symm ⁻¹' N := fun w hw ↦
    hbox w hw.1 (Metric.ball_subset_ball (min_le_left _ _) hw.2)
  have hBt' : B ⊆ ψ.target := fun w hw ↦ (hBt w hw).1
  refine ⟨ψ.symm '' B, ?_, ?_, ?_⟩
  · refine (ψ.symm.isOpen_image_of_subset_source hBo hBt').mem_nhds ⟨q, ⟨by simpa using hr, Metric.mem_ball_self hρ⟩, hpq⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hBt w hw).2
  · -- the trace of `U` is the image of the part of the box below the graph
    have e : ψ.symm '' B ∩ U = (fun z : ℝ × (Fin d → ℝ) ↦ ψ.symm (q.1 - r + z.1 * (f z.2 - (q.1 - r)), z.2)) ''
        (Ioo 0 1 ×ˢ Metric.ball q.2 ρ) := by
      ext x
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hxU⟩
        have h1 := hgr w (hBt' hw)
        have h2 : w.1 < f w.2 := by
          rcases lt_trichotomy w.1 (f w.2) with h | h | h
          · exact h
          · exact absurd hxU (hU.frontier_eq ▸ h1.1.2 h).2
          · exact absurd hxU (h1.2.2 h)
        have h3 := abs_lt.1 hw.1
        have h4 : 0 < f w.2 - (q.1 - r) := by linarith
        refine ⟨((w.1 - (q.1 - r)) / (f w.2 - (q.1 - r)), w.2), ⟨⟨by apply div_pos <;> linarith, (div_lt_one h4).2 (by linarith)⟩, hw.2⟩, ?_⟩
        change ψ.symm (q.1 - r + (w.1 - (q.1 - r)) / (f w.2 - (q.1 - r)) * (f w.2 - (q.1 - r)), w.2) = ψ.symm w
        rw [div_mul_cancel₀ _ h4.ne']
        congr 1
        exact Prod.ext (by ring) rfl
      · rintro ⟨⟨s, y⟩, ⟨⟨hs0, hs1⟩, hy⟩, rfl⟩
        have h1 := abs_lt.1 (hfρ y hy)
        have h4 : 0 < f y - (q.1 - r) := by linarith
        have h5 : 0 < s * (f y - (q.1 - r)) := mul_pos hs0 h4
        have h6 : s * (f y - (q.1 - r)) < f y - (q.1 - r) := by nlinarith
        have hw : (q.1 - r + s * (f y - (q.1 - r)), y) ∈ B := ⟨abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, hy⟩
        exact ⟨⟨_, hw, rfl⟩, (hgr _ (hBt' hw)).2.1 (by simp only; linarith)⟩
    rw [e]
    refine (((convex_Ioo (0 : ℝ) 1).prod (convex_ball q.2 ρ)).isPreconnected).image _ ?_
    have hfρ' : ContinuousOn (fun z : ℝ × (Fin d → ℝ) ↦ f z.2) (Ioo 0 1 ×ˢ Metric.ball q.2 ρ) :=
      hfr.comp continuousOn_snd fun z hz ↦ Metric.ball_subset_ball (min_le_left _ _) hz.2
    refine ψ.continuousOn_symm.comp ((continuousOn_const.add (continuousOn_fst.mul (hfρ'.sub continuousOn_const))).prodMk
      continuousOn_snd) ?_
    rintro ⟨s, y⟩ ⟨⟨hs0, hs1⟩, hy⟩
    have h1 := abs_lt.1 (hfρ y hy)
    have h4 : 0 < f y - (q.1 - r) := by linarith
    have h5 : 0 < s * (f y - (q.1 - r)) := mul_pos hs0 h4
    have h6 : s * (f y - (q.1 - r)) < f y - (q.1 - r) := by nlinarith
    exact hBt' ⟨abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, hy⟩

namespace WaveData

/-! ### Maximal globally hyperbolic developments -/

section General

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]

variable (F) in
/-- **A maximal globally hyperbolic development (MGHD)** of the data `D` (`ghd_02_19.tex:1094`): a GHD `(U, u)` such that no GHD `(U', u')` of the same
data has `U ⊊ U'`. -/
def IsMaximalGHD (D : WaveData g K Sig) (U : Opens V) (u : V → ℝ) : Prop :=
  D.IsGHD F U u ∧ ∀ (U' : Opens V) (u' : V → ℝ), D.IsGHD F U' u' → ¬ U < U'

variable [FiniteDimensional ℝ V] [PreconnectedSpace Sig] {D : WaveData g K Sig} {u₁ : V → ℝ} {U₁ : Opens V}
  (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

/-- **The two definitions of the paper agree** (`:117`, `:1094`), `S` connected: a GHD is maximal iff it is not extendible, that is, iff no GHD on a strictly larger domain
is equal to `u₁` on `U₁`. This is Theorem 4.64, as the paper says at `:1094`. -/
theorem isMaximalGHD_iff_not_extendible : D.IsMaximalGHD F U₁ u₁ ↔ D.IsGHD F U₁ u₁ ∧
    ¬ ∃ (U' : Opens V) (u' : V → ℝ), D.IsGHD F U' u' ∧ U₁ < U' ∧ EqOn u₁ u' U₁ := by
  refine ⟨fun h ↦ ⟨h.1, fun ⟨U', u', h1, h2, _⟩ ↦ h.2 U' u' h1 h2⟩, fun h ↦ ⟨h.1, fun U' u' h1 h2 ↦ h.2 ⟨U', u', h1, h2, ?_⟩⟩⟩
  have e : U₁ ⊓ U' = U₁ := inf_eq_left.2 h2.le
  have key := ers_theorem_4_64 hg hF h.1 h1 (by rw [e]; exact h.1.isPreconnected_domain hg)
  rwa [e] at key

/-! ### Theorem 4.82 -/

/-- **ERS Theorem 4.82 in any `V` of finite dimension**, (4.83) in the topological form that its proof uses: near every boundary point off `closure S`, `U₁` is on one side of
its boundary. -/
theorem ers_theorem_4_82_of_oneSidedBoundary (h₁ : D.IsMaximalGHD F U₁ u₁)
    (hone : Causal.Causality.OneSidedBoundary U₁ (closure D.surface)) :
    (∀ (U : Opens V) (u : V → ℝ), D.IsGHD F U u → U ≤ U₁ ∧ EqOn u₁ u U) ∧
      ∀ (U : Opens V) (u : V → ℝ), D.IsMaximalGHD F U u → U = U₁ ∧ EqOn u₁ u U := by
  have key : ∀ (U : Opens V) (u : V → ℝ), D.IsGHD F U u → U ≤ U₁ ∧ EqOn u₁ u U := fun U u h ↦ by
    have hle : U ≤ U₁ := by
      by_contra hnot
      obtain ⟨O, u₃, -, hlt, h₃, -, -⟩ := exists_extension hg hF h₁.1 h hone hnot
      exact h₁.2 _ u₃ h₃ hlt
    have e : U₁ ⊓ U = U := inf_eq_right.2 hle
    have key := ers_theorem_4_64 hg hF h₁.1 h (by rw [e]; exact h.isPreconnected_domain hg)
    exact ⟨hle, by rwa [e] at key⟩
  refine ⟨key, fun U u h ↦ ⟨?_, (key U u h.1).2⟩⟩
  by_contra hne
  exact h.2 U₁ u₁ h₁.1 (lt_of_le_of_ne (key U u h.1).1 hne)

end General

section Printed

variable {d : ℕ}
  {g : ℝ → ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
  {F : ℝ → ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig}
  {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {U₁ : Opens (ℝ × EuclideanSpace ℝ (Fin d))}
  (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

/-- **ERS Theorem 4.82** (`ghd_02_19.tex:1100`): `u₁ : U₁ → ℝ` is a MGHD of data on a connected hypersurface `S` of `ℝ^{d+1}`, and (4.83) holds at every
`p ∈ ∂U₁ ∖ ∂S`. Then every GHD `u : U → ℝ` of the same data has `U ⊆ U₁` and `u₁ = u` on `U`; and `u₁ : U₁ → ℝ` is the unique MGHD. -/
theorem ers_theorem_4_82_printed (h₁ : D.IsMaximalGHD F U₁ u₁)
    (hb : ∀ p ∈ frontier (U₁ : Set (ℝ × EuclideanSpace ℝ (Fin d))) \ (closure D.surface \ D.surface),
      PrintedBoundaryAt (U₁ : Set (ℝ × EuclideanSpace ℝ (Fin d))) p) :
    (∀ (U : Opens (ℝ × EuclideanSpace ℝ (Fin d))) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), D.IsGHD F U u → U ≤ U₁ ∧ EqOn u₁ u U) ∧
      ∀ (U : Opens (ℝ × EuclideanSpace ℝ (Fin d))) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), D.IsMaximalGHD F U u → U = U₁ ∧ EqOn u₁ u U :=
  ers_theorem_4_82_of_oneSidedBoundary hg hF h₁ fun p hp ↦
    (hb p ⟨hp.1, fun h ↦ hp.2 h.1⟩).oneSidedAt U₁.isOpen hp.1

/-- **ERS Lemma 4.86 and Theorem 4.82 together** (`:1143–1153`): `u₁ : U₁ → ℝ` is a MGHD of data on a connected `S ⊆ {x⁰ = 0}` with (4.87). Then it contains and
extends every GHD of the data. -/
theorem ers_theorem_4_82_of_propertyTimelike (h₁ : D.IsMaximalGHD F U₁ u₁) (hS0 : ∀ q ∈ D.surface, q.1 = 0)
    (hp : PropertyTimelike g u₁ U₁) :
    (∀ (U : Opens (ℝ × EuclideanSpace ℝ (Fin d))) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), D.IsGHD F U u → U ≤ U₁ ∧ EqOn u₁ u U) ∧
      ∀ (U : Opens (ℝ × EuclideanSpace ℝ (Fin d))) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), D.IsMaximalGHD F U u → U = U₁ ∧ EqOn u₁ u U := by
  obtain ⟨-, hS, k, σ, -, hC⟩ := id h₁.1
  exact ers_theorem_4_82_printed hg hF h₁ (ers_lemma_4_86_printed hp σ hS hS0 hC)

end Printed

end WaveData

end Quasilinear

end Lorentz
