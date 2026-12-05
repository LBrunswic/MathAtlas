import GX.BBS.ClosureAchronal
import GX.Lorentz.StaticGraph
import GX.Lorentz.ParticleStaticCurves
import GX.Lorentz.StaticParticleDomain

/-!
# BBS § 6.2, the closure lemma: at `κ = −1`, in every particle structure, every cone angle, the closure in `M` of a closed edgeless achronal subset of `M*` is a closed edgeless achronal subset of `M`

Target `T-bbs-s6-closure-lemma` (`roadmap/roadmap.toml`; DEC-213 (widened), DEC-267 (a) (c),
DEC-287), the assembly of `T-bbs-s6-closure-achronal`, `T-bbs-s6-closure-graph` and
`T-bbs-s6-particle-static-curves`; route `papers/bbs/NOTES-3+1.md` N42 § 4, steps (L)(O)(C)(K)(E).
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.2338–2365. Imports the strict
`GX.BBS.ClosureAchronal`, `GX.Lorentz.StaticGraph`, `GX.Lorentz.ParticleStaticCurves` and
`GX.Lorentz.StaticParticleDomain` (the singular instance) only; lean-causal through them (DEC-33).
**0 `sorry`**, standard axioms only.

* **`bbslem:closure_closed_edgeless_achronal`** — `colI_v1.tex:2362` — in the statement of
  record of DEC-287: for every particle structure at κ = −1 (`A.IsParticleStructure`, every
  cone angle; DEC-267 (a)), « closed edgeless achronal subset of `M*` » read as in DEC-267 (c):
  `S ⊆ A.regOpens`, `closure S ∩ A.regOpens ⊆ S`, `IsEdgelessFor` and `IsAchronalIn` with the
  curves of record valued in `A.regOpens`; the closure is closed, edgeless (`A.IsEdgeless`, the
  definition of record of `bbsdef:locally_achronal_subset_edgeless`) and achronal (lean-causal's
  `IsAchronal` for the § 6 Causality, and FutPast's `A.IsAchronal`):
  `GX.SingularChartStructure.closure_isClosed_isEdgeless_isAchronal`; the massive form
  (l.2295–2298) `…closure_isClosed_isEdgeless_isAchronal_of_massive`.

> The acausal subset is then the graph of a $1$-Lipschitz map $\varphi$ over the disk minus the
> wedge. (l.2352–2353)

> This extension over the entire $D \setminus \{ 0 \}$ is then clearly $1$-Lipschitz. It
> therefore extends to $0$. We have just proved: (l.2359–2360)

> The closure of any closed edgeless achronal subset of $M^\ast$
> is a closed edgeless achronal subset of $M$. (l.2363–2364)

## Main declarations

* `GX.SingularChartStructure.IsCurveIn A R U`: the curves of record of `A` for `R` with values in
  `U` (with `U = A.regOpens`: the curves of `M*` of DEC-267 (c) and DEC-287).
* **At a regular point** `…exists_edgeCond_closure_of_notMem_sing`: a point of `closure S` off
  `A.sing` is in `S` (`S` closed in `M*`), and the edge condition of `S` in `M*` on `U` gives
  the one of `closure S` in `M` on `U ∩ M*`.
* **At a singular point** `…exists_edgeCond_closure_of_mem_sing` (N42 § 4): the static chart `e`
  of `exists_particleStaticChart` at `x`, `e x = (0, apex)`, a static diamond `D_δ` in its
  target, `S' = {p ∈ D_δ | e⁻¹ p ∈ S}`; (L) two points of `S'` with `d < Δt` would be `≪` in
  `D_δ` (`StaticGraph.staticDiamond_lt_iff`), hence `≪_U` in `M` through the `ChartIso`, against
  `not_lt_of_mem_closure`; (O) at `p ∈ S'`, the edge condition of `S` in `M*` at `e⁻¹ p` met by
  the pulled-back vertical segments over the points near `p.2`, their ends joined to `e⁻¹ p` by
  pulled-back time-like static segments (`Causal.staticLt_of_ball`, clause (v)); (C) from
  `closure S ∩ M* ⊆ S` and the continuity of `e⁻¹`; (K) `SphHemiCone.isPreconnected_ball_diff_apex`;
  then `StaticGraph.exists_lipschitz_graph` gives a 1-Lipschitz `f̄` with `f̄(apex) = 0` whose
  graph is `closure S'` over the half diamond `D'`; (E) on `U' = e⁻¹(D')`, the ends of a causal
  curve from `I⁻_{U'}(x)` to `I⁺_{U'}(x)` lie below and above `f̄` (clause (iv), the time-like
  form, and `StaticGraph.lt_of_lt_sub_dist`, `…lt_of_add_dist_lt`), and the intermediate value
  theorem (`StaticGraph.exists_mem_closure_of_continuousOn`) puts a point of the curve on
  `closure S`.
* **The statement of record** `…closure_isClosed_isEdgeless_isAchronal`; achronality and
  closedness from the strict `…closure_isClosed_isAchronal`, local achronality from achronality.
* **Instances**: `GX.adsCoverStructure_closure_isEdgeless_slice` (`ũAdS₃`, `sing = ∅`, the slice
  `θ = 0`: every hypothesis and the conclusion); **`GX.exists_closureEdgeless_singular_instance`**
  (the elliptic circle of cone angle `π`, the static diamond domain `M_c` about the vertex of
  `e(𝔢(L))` with the restricted structure, `S` the regular part of the slice `t = 0`: every
  hypothesis, `closure S` meets the singular set (the vertex), and the conclusion; the
  singular branch is exercised).

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS manifold, only massive particles, no interaction (l.2276–2277) | ⚠ weakened (DEC-287, DEC-267 (a)): `A.IsParticleStructure` at κ = −1, every cone angle; θ < 2π is not used; the massive form is a corollary |
| « closed … subset of `M*` » | ✓ reading DEC-287: `S ⊆ A.regOpens`, `closure S ∩ A.regOpens ⊆ S` |
| « edgeless … subset of `M*` » | ✓ reading DEC-287 / DEC-267 (c): `IsEdgelessFor` with the curves of record valued in `A.regOpens` (achronal, past/future and joining curves) |
| « achronal subset of `M*` » | ✓ reading DEC-267 (c): `A.IsAchronalIn A.regOpens S` |
| « closed » (conclusion) | ✓ `IsClosed (closure S)` |
| « edgeless » (conclusion) | ✓ `A.IsEdgeless (closure S)` (curves of record of `M`, through the line) |
| « achronal subset of `M` » (conclusion) | ✓ both readings: `(A.adsParticleCausality hA).IsAchronal` and `A.IsAchronal` |

## SCOPE (disclosed)

* **(a) Route.** The paper's argument (l.2338–2361: Hölder graphs, the wedge of angle `2απ` and
  its rotation) is replaced by N42 § 4's graph argument in the static chart of a line point,
  where the wedge does not appear and `θ < 2π` is not used. The statement is the paper's, in the
  readings of DEC-287; the local achronality of `S` in `M*` (a clause of « edgeless ») is a
  hypothesis that the proof does not use (`exists_edgeCond_closure_of_*` take only the edge
  condition).
* **(b) Not here**: the Lipschitz and Hölder description of closed edgeless acausal sets at a
  singular point (l.2341–2350) is prose before the lemma, not a labelled statement.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace

namespace GX

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M]

/-- **The curves of record of `A` for `R` with values in `U`** (DEC-287: with `U = A.regOpens`,
the curves of `M*` of « closed edgeless subset of `M*` »). -/
def IsCurveIn {κ : ℝ} (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop) (U : Set M)
    (γ : ℝ → M) : Prop :=
  A.IsCurve R γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U

variable {A : SingularKStructure (-1) M}

/-- **The edge condition of the closure at a regular point.** -/
theorem exists_edgeCond_closure_of_notMem_sing {S : Set M}
    (hScl : closure S ∩ A.regOpens ⊆ S)
    (hSedge : ∀ y ∈ S, ∃ U ∈ 𝓝 y, IsEdgeCond (A.IsCurveIn (KLt (-1)) A.regOpens)
      (A.IsCurveIn (KLe (-1)) A.regOpens) S U y)
    {x : M} (hx : x ∈ closure S) (hxs : x ∉ A.sing) :
    ∃ U ∈ 𝓝 x, IsEdgeCond (A.IsCurve (KLt (-1))) (A.IsCurve (KLe (-1))) (closure S) U x := by
  obtain ⟨U, hU, hE⟩ := hSedge x (hScl ⟨hx, hxs⟩)
  refine ⟨U ∩ A.regOpens, inter_mem hU (A.regOpens.isOpen.mem_nhds hxs), ?_⟩
  rintro γ hγ hγU ⟨β₀, hβ₀, hβ₀U, e0, e1⟩ ⟨β₁, hβ₁, hβ₁U, f0, f1⟩
  obtain ⟨s, hs, hsS⟩ := hE γ ⟨hγ, fun s hs => (hγU s hs).2⟩ (fun s hs => (hγU s hs).1)
    ⟨β₀, ⟨hβ₀, fun s hs => (hβ₀U s hs).2⟩, fun s hs => (hβ₀U s hs).1, e0, e1⟩
    ⟨β₁, ⟨hβ₁, fun s hs => (hβ₁U s hs).2⟩, fun s hs => (hβ₁U s hs).1, f0, f1⟩
  exact ⟨s, hs, subset_closure hsS⟩

/-- **The edge condition of the closure at a singular point** (N42 § 4, steps (L)(O)(C)(K)(E)). -/
theorem exists_edgeCond_closure_of_mem_sing (hA : A.IsParticleStructure) {S : Set M}
    (hSreg : S ⊆ A.regOpens) (hScl : closure S ∩ A.regOpens ⊆ S)
    (hSach : A.IsAchronalIn A.regOpens S)
    (hSedge : ∀ y ∈ S, ∃ U ∈ 𝓝 y, IsEdgeCond (A.IsCurveIn (KLt (-1)) A.regOpens)
      (A.IsCurveIn (KLe (-1)) A.regOpens) S U y)
    {x : M} (hx : x ∈ closure S) (hxs : x ∈ A.sing) :
    ∃ U ∈ 𝓝 x, IsEdgeCond (A.IsCurve (KLt (-1))) (A.IsCurve (KLe (-1))) (closure S) U x := by
  obtain ⟨α, hα, e, hxe, -, hex, hiso, hsing, -, hlt, hconv, -⟩ :=
    exists_particleStaticChart hA hxs univ_mem
  haveI := hα
  set H := SphHemiCone α
  set a : H := SphHemiCone.apex
  have hisoC := hiso _ (adsParticleCausality_toPrecausality A hA)
  -- the radius `δ`: the static diamond `D_δ` lies in the target
  have hT : e.target ∈ 𝓝 ((0 : ℝ), a) := by
    rw [← hex]; exact e.open_target.mem_nhds (e.map_source hxe)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
  set D := StaticGraph.staticDiamond a 0 δ
  have hDT : (D : Set (ℝ × H)) ⊆ e.target := by
    intro p hp
    rw [SetLike.mem_coe, StaticGraph.mem_staticDiamond, sub_zero] at hp
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_comm]
    exact max_lt (by linarith [dist_nonneg (x := a) (y := p.2)])
      (by linarith [abs_nonneg p.1])
  set U : Opens M := ⟨e.source ∩ e ⁻¹' D, e.isOpen_inter_preimage D.isOpen⟩
  have hUs : U ≤ Causal.chartSource e := fun _ hy => hy.1
  have hUimg : Causal.chartImage e U = D := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage_of_le hUs]
    ext p
    constructor
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
    · intro hp
      refine ⟨e.symm p, ⟨e.map_target (hDT hp), ?_⟩, e.right_inv (hDT hp)⟩
      show e (e.symm p) ∈ (D : Set (ℝ × H))
      rw [e.right_inv (hDT hp)]; exact hp
  -- the regular points of the chart are off the apex
  have hreg : ∀ y ∈ e.source, (e y).2 ≠ a ↔ y ∈ A.regOpens := fun y hy =>
    not_congr (hsing y hy)
  set S' : Set (ℝ × H) := {p | p ∈ D ∧ e.symm p ∈ S}
  have hS'S : e.symm '' S' ⊆ S := by rintro _ ⟨p, hp, rfl⟩; exact hp.2
  have hclS : ∀ p ∈ e.target, p ∈ closure S' → e.symm p ∈ closure S := fun p hp hpc =>
    closure_mono hS'S (mem_closure_image (e.continuousAt_symm hp) hpc)
  -- (C) and the position of `S'`
  have hSD : S' ⊆ (D : Set (ℝ × H)) \ {p | p.2 = a} := by
    intro p hp
    refine ⟨hp.1, fun hpa => ?_⟩
    have h := (hreg _ (e.map_target (hDT hp.1))).2 (hSreg hp.2)
    rw [e.right_inv (hDT hp.1)] at h
    exact h hpa
  have hSc : closure S' ∩ ((D : Set (ℝ × H)) \ {p | p.2 = a}) ⊆ S' := by
    rintro p ⟨hpc, hpD, hpa⟩
    refine ⟨hpD, hScl ⟨hclS p (hDT hpD) hpc, ?_⟩⟩
    refine (hreg _ (e.map_target (hDT hpD))).1 ?_
    rw [e.right_inv (hDT hpD)]; exact hpa
  -- (L)
  have hL1 : ∀ p ∈ S', ∀ q ∈ S', ¬ dist p.2 q.2 < q.1 - p.1 := by
    intro p hp q hq hd
    have hlt := (StaticGraph.staticDiamond_lt_iff hp.1 hq.1).2 hd
    have hpU : e.symm p ∈ U := ⟨e.map_target (hDT hp.1), by
      show e (e.symm p) ∈ (D : Set (ℝ × H)); rw [e.right_inv (hDT hp.1)]; exact hp.1⟩
    have hqU : e.symm q ∈ U := ⟨e.map_target (hDT hq.1), by
      show e (e.symm q) ∈ (D : Set (ℝ × H)); rw [e.right_inv (hDT hq.1)]; exact hq.1⟩
    have h := ((hisoC U hUs _ hpU _ hqU).2).2
    rw [hUimg, e.right_inv (hDT hp.1), e.right_inv (hDT hq.1)] at h
    exact not_lt_of_mem_closure hA hSreg (hSach.mono_open inter_subset_right)
      (subset_closure hp.2) (subset_closure hq.2) (h hlt)
  have hL : ∀ p ∈ S', ∀ q ∈ S', |p.1 - q.1| ≤ dist p.2 q.2 := by
    intro p hp q hq
    rw [abs_sub_le_iff]
    constructor
    · have := hL1 q hq p hp; rw [dist_comm] at this; linarith [not_lt.1 this]
    · linarith [not_lt.1 (hL1 p hp q hq)]
  -- a time-like static graph in the image of a regular open set is a regular curve of record
  have hcurve : ∀ W : Opens M, (W : Set M) ⊆ e.source → (W : Set M) ⊆ A.regOpens →
      ∀ p q : ℝ × H, Causal.staticLt (Causal.chartImage e W : Set (ℝ × H)) p q →
      ∃ β : ℝ → M, A.IsCurveIn (KLt (-1)) A.regOpens β ∧ (∀ s ∈ Icc (0 : ℝ) 1, β s ∈ W) ∧
        β 0 = e.symm p ∧ β 1 = e.symm q := by
    intro W hWs hWr p q ⟨hpq, c, hc, g, hg0, hg1, hg⟩
    obtain ⟨-, hlt', hmem⟩ := hconv W hWs c p.1 q.1 g hc.le hpq hg
    refine ⟨_, ⟨hlt' hc, fun s hs => hWr (hmem s hs)⟩, hmem, ?_, ?_⟩
    · simp only [mul_zero, add_zero, hg0]; rfl
    · simp only [mul_one, add_sub_cancel, hg1]; rfl
  -- (O)
  have hO : IsOpen (Prod.snd '' S') := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨p, hp, rfl⟩
    set y := e.symm p
    have hpT := hDT hp.1
    have hy : y ∈ U := ⟨e.map_target hpT, by
      show e (e.symm p) ∈ (D : Set (ℝ × H)); rw [e.right_inv hpT]; exact hp.1⟩
    obtain ⟨Uy, hUy, hE⟩ := hSedge y hp.2
    set W : Opens M := ⟨(U : Set M) ∩ interior Uy ∩ A.regOpens,
      (U.isOpen.inter isOpen_interior).inter A.regOpens.isOpen⟩
    have hWU : (W : Set M) ⊆ U := fun z hz => hz.1.1
    have hWs : (W : Set M) ⊆ e.source := fun z hz => hz.1.1.1
    have hWr : (W : Set M) ⊆ A.regOpens := fun z hz => hz.2
    have hWUy : (W : Set M) ⊆ Uy := fun z hz => interior_subset hz.1.2
    have hyW : y ∈ W := ⟨⟨hy, mem_interior_iff_mem_nhds.2 hUy⟩, hSreg hp.2⟩
    have hpW : p ∈ Causal.chartImage e W := by
      have := Causal.mem_chartImage_of_mem (U := W) (e.map_target hpT) hyW
      rwa [e.right_inv hpT] at this
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (Causal.chartImage e W).isOpen p hpW
    refine ⟨ε / 4, by positivity, fun z hz => ?_⟩
    rw [Metric.mem_ball] at hz
    have hmemW : ∀ τ : ℝ, |τ - p.1| < ε → ∀ w : H, dist w p.2 < ε →
        (τ, w) ∈ Causal.chartImage e W := fun τ hτ w hw => hεW (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]; exact max_lt hτ hw)
    set q₀ : ℝ × H := (p.1 - ε / 3, z)
    set q₁ : ℝ × H := (p.1 + ε / 3, z)
    -- the past and future ends
    have h₀ : Causal.staticLt (Causal.chartImage e W : Set (ℝ × H)) q₀ p := by
      refine Causal.staticLt_of_ball (ρ := 2 * ε / 3) (fun w hw => ?_) ?_ (by simp [q₀]; linarith)
      · rw [Prod.dist_eq, Real.dist_eq] at hw
        have h1 := (max_lt_iff.1 hw).1
        have h2 := (max_lt_iff.1 hw).2
        refine hmemW w.1 ?_ w.2 ?_
        · simp only [q₀] at h1; rw [abs_lt] at h1 ⊢; constructor <;> linarith
        · have := dist_triangle w.2 z p.2; simp only [q₀] at h2; linarith
      · simp only [q₀]; linarith
    have h₁ : Causal.staticLt (Causal.chartImage e W : Set (ℝ × H)) p q₁ := by
      refine Causal.staticLt_of_ball (ρ := ε) (fun w hw => ?_) ?_ (by simp [q₁]; linarith)
      · rw [Prod.dist_eq, Real.dist_eq] at hw
        exact hmemW w.1 (max_lt_iff.1 hw).1 w.2 (max_lt_iff.1 hw).2
      · simp only [q₁]; rw [dist_comm]; linarith
    obtain ⟨β₀, hβ₀, hβ₀W, e0, e1⟩ := hcurve W hWs hWr q₀ p h₀
    obtain ⟨β₁, hβ₁, hβ₁W, f0, f1⟩ := hcurve W hWs hWr p q₁ h₁
    -- the vertical segment over `z`
    have hseg : Causal.StaticCurve 0 (Causal.chartImage e W : Set (ℝ × H)) (fun _ => z)
        (p.1 - ε / 3) (p.1 + ε / 3) :=
      ⟨fun _ _ _ _ => by simp, fun τ hτ => hmemW τ (by rw [abs_lt]; constructor <;>
        linarith [hτ.1, hτ.2]) z (by linarith)⟩
    obtain ⟨hγle, -, hγW⟩ := hconv W hWs 0 _ _ (fun _ => z) zero_le_one (by linarith) hseg
    obtain ⟨s, hs, hsS⟩ := hE _ ⟨hγle, fun s hs => hWr (hγW s hs)⟩
      (fun s hs => hWUy (hγW s hs))
      ⟨β₀, hβ₀, fun s hs => hWUy (hβ₀W s hs), by rw [e0]; simp [q₀], e1⟩
      ⟨β₁, hβ₁, fun s hs => hWUy (hβ₁W s hs), f0, by rw [f1]; simp [q₁]⟩
    have hτ : |p.1 - ε / 3 + (p.1 + ε / 3 - (p.1 - ε / 3)) * s - p.1| < ε := by
      rw [abs_lt]; constructor <;> nlinarith [hs.1, hs.2]
    have hτW := hmemW _ hτ z (by linarith)
    obtain ⟨w, hw, hwW, hwe, -⟩ := Causal.exists_of_mem_chartImage hτW
    have hwD : (p.1 - ε / 3 + (p.1 + ε / 3 - (p.1 - ε / 3)) * s, z) ∈ (D : Set (ℝ × H)) := by
      rw [← hwe]; exact (hWU hwW).2
    exact ⟨_, ⟨hwD, hsS⟩, rfl⟩
  -- `(0, apex) ∈ closure S'`
  have hxU : x ∈ U := ⟨hxe, by
    show e x ∈ (D : Set (ℝ × H))
    rw [hex, SetLike.mem_coe, StaticGraph.mem_staticDiamond]; simpa using hδ⟩
  have hcl : ((0 : ℝ), a) ∈ closure S' := by
    rw [← hex]
    have h1 : x ∈ closure (S ∩ U) := by
      have := U.isOpen.inter_closure ⟨hxU, hx⟩
      rwa [inter_comm] at this
    refine closure_mono ?_ (mem_closure_image (e.continuousAt hxe) h1)
    rintro _ ⟨y, ⟨hyS, hyU⟩, rfl⟩
    exact ⟨hyU.2, by rw [e.left_inv hyU.1]; exact hyS⟩
  -- (K) and the graph
  obtain ⟨f, hf, hfa, -, h2, -⟩ := StaticGraph.exists_lipschitz_graph hSD hSc hL hO hcl
    (SphHemiCone.isPreconnected_ball_diff_apex _)
  -- (E)
  set D' := StaticGraph.diamondOverHalfBall a 0 δ
  set U' : Opens M := ⟨e.source ∩ e ⁻¹' D',
    e.isOpen_inter_preimage (StaticGraph.isOpen_diamondOverHalfBall a 0 δ)⟩
  have hxU' : x ∈ U' := ⟨hxe, by
    show e x ∈ D'
    rw [hex]
    refine ⟨?_, by simp only [dist_self]; linarith⟩
    rw [StaticGraph.mem_staticDiamond]; simpa using hδ⟩
  refine ⟨U', U'.isOpen.mem_nhds hxU', ?_⟩
  rintro γ hγ hγU ⟨β₀, hβ₀, hβ₀U, e0, e1⟩ ⟨β₁, hβ₁, hβ₁U, f0, f1⟩
  have hU's : (U' : Set M) ⊆ e.source := fun _ hz => hz.1
  have k0 := Causal.staticLt.dist_lt (hlt U' hU's β₀ hβ₀ hβ₀U 0 1 le_rfl zero_lt_one le_rfl)
  have k1 := Causal.staticLt.dist_lt (hlt U' hU's β₁ hβ₁ hβ₁U 0 1 le_rfl zero_lt_one le_rfl)
  rw [e0, e1, hex] at k0
  rw [f0, f1, hex] at k1
  have hb0 : (e (γ 0)).1 < f (e (γ 0)).2 :=
    StaticGraph.lt_of_lt_sub_dist hf hfa (by rw [dist_comm]; simp only at k0; linarith)
  have hb1 : f (e (γ 1)).2 < (e (γ 1)).1 :=
    StaticGraph.lt_of_add_dist_lt hf hfa (by simp only at k1; linarith)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, hs, hsc⟩ := StaticGraph.exists_mem_closure_of_continuousOn hf.continuous h2
    isPreconnected_Icc (e.continuousOn.comp hγ.1 fun s hs => (hγU s hs).1)
    (fun s hs => (hγU s hs).2) hI0 hI1 hb0 hb1
  refine ⟨s, hs, ?_⟩
  have := hclS _ (e.map_source (hγU s hs).1) hsc
  rwa [e.left_inv (hγU s hs).1] at this

/-- **`bbslem:closure_closed_edgeless_achronal`** (DEC-287). -/
theorem closure_isClosed_isEdgeless_isAchronal (hA : A.IsParticleStructure) {S : Set M}
    (hSreg : S ⊆ A.regOpens) (hScl : closure S ∩ A.regOpens ⊆ S)
    (hSedge : IsEdgelessFor (A.IsCurveIn (KLt (-1)) A.regOpens)
      (A.IsCurveIn (KLt (-1)) A.regOpens) (A.IsCurveIn (KLe (-1)) A.regOpens) S)
    (hSach : A.IsAchronalIn A.regOpens S) :
    IsClosed (closure S) ∧ A.IsEdgeless (closure S) ∧
      (A.adsParticleCausality hA).IsAchronal (closure S) ∧ A.IsAchronal (closure S) := by
  obtain ⟨hcl, hach, hachc⟩ := A.closure_isClosed_isAchronal hA hSreg hSach
  refine ⟨hcl, ⟨hachc.isLocallyAchronal, fun x hx => ?_⟩, hach, hachc⟩
  by_cases hxs : x ∈ A.sing
  · exact exists_edgeCond_closure_of_mem_sing hA hSreg hScl hSach hSedge.2 hx hxs
  · exact exists_edgeCond_closure_of_notMem_sing hScl hSedge.2 hx hxs

/-- **The massive form** (l.2295–2298, « only massive particules », cone angle `< 2π`): a
corollary of `closure_isClosed_isEdgeless_isAchronal`. -/
theorem closure_isClosed_isEdgeless_isAchronal_of_massive (hA : A.IsMassiveParticleStructure)
    {S : Set M} (hSreg : S ⊆ A.regOpens) (hScl : closure S ∩ A.regOpens ⊆ S)
    (hSedge : IsEdgelessFor (A.IsCurveIn (KLt (-1)) A.regOpens)
      (A.IsCurveIn (KLt (-1)) A.regOpens) (A.IsCurveIn (KLe (-1)) A.regOpens) S)
    (hSach : A.IsAchronalIn A.regOpens S) :
    IsClosed (closure S) ∧ A.IsEdgeless (closure S) ∧
      (A.adsParticleCausality hA.isParticleStructure).IsAchronal (closure S) ∧
      A.IsAchronal (closure S) :=
  closure_isClosed_isEdgeless_isAchronal hA.isParticleStructure hSreg hScl hSedge hSach

end SingularChartStructure

/-! ## Instance: the slice `θ = 0` of `ũAdS₃` -/

section Instance

open AdSCover SingularChartStructure

/-- **Instance of every hypothesis of `closure_isClosed_isEdgeless_isAchronal`, and of its
conclusion**: in `ũAdS₃` (a particle structure, `sing = ∅`), the slice `S = {θ = 0}` lies in
`M*`, is closed in `M*`, edgeless in `M*` for the curves of record with values in `M*` (the
edge condition with `U = univ`, by the intermediate value theorem on `θ`, which increases
strictly along time-like curves) and achronal in `M*`; its closure is closed, edgeless and
achronal in `M`. -/
theorem adsCoverStructure_closure_isEdgeless_slice :
    {z : AdSCover 2 | z.angle = 0} ⊆ adsCoverStructure.regOpens ∧
      closure {z : AdSCover 2 | z.angle = 0} ∩ adsCoverStructure.regOpens ⊆
        {z : AdSCover 2 | z.angle = 0} ∧
      IsEdgelessFor (adsCoverStructure.IsCurveIn (KLt (-1)) adsCoverStructure.regOpens)
        (adsCoverStructure.IsCurveIn (KLt (-1)) adsCoverStructure.regOpens)
        (adsCoverStructure.IsCurveIn (KLe (-1)) adsCoverStructure.regOpens)
        {z : AdSCover 2 | z.angle = 0} ∧
      adsCoverStructure.IsAchronalIn adsCoverStructure.regOpens {z : AdSCover 2 | z.angle = 0} ∧
      IsClosed (closure {z : AdSCover 2 | z.angle = 0}) ∧
      adsCoverStructure.IsEdgeless (closure {z : AdSCover 2 | z.angle = 0}) ∧
      (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).IsAchronal
        (closure {z : AdSCover 2 | z.angle = 0}) ∧
      adsCoverStructure.IsAchronal (closure {z : AdSCover 2 | z.angle = 0}) := by
  set S : Set (AdSCover 2) := {z | z.angle = 0} with hS
  obtain ⟨hreg, hach, -⟩ := adsCoverStructure_closure_isAchronal_slice
  have hclosed : IsClosed S := isClosed_eq continuous_angle continuous_const
  have hScl : closure S ∩ adsCoverStructure.regOpens ⊆ S := fun z hz => by
    rw [hclosed.closure_eq] at hz; exact hz.1
  have hlt : ∀ β : ℝ → AdSCover 2, adsCoverStructure.IsCurve (KLt (-1)) β →
      (β 0).angle < (β 1).angle := fun β hβ =>
    angle_lt_of_isCausalCurve_klt ((adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).1 hβ)
  have hedge : IsEdgelessFor (adsCoverStructure.IsCurveIn (KLt (-1)) adsCoverStructure.regOpens)
      (adsCoverStructure.IsCurveIn (KLt (-1)) adsCoverStructure.regOpens)
      (adsCoverStructure.IsCurveIn (KLe (-1)) adsCoverStructure.regOpens) S := by
    refine ⟨IsAchronalFor.isLocallyAchronalFor fun γ hγ _ h0 h1 => hach γ hγ.1 hγ.2 h0 h1,
      fun x hx => ⟨univ, univ_mem, ?_⟩⟩
    rintro γ hγ - ⟨β₀, hβ₀, -, e0, e1⟩ ⟨β₁, hβ₁, -, f0, f1⟩
    have k0 := hlt β₀ hβ₀.1
    have k1 := hlt β₁ hβ₁.1
    rw [e0, e1, show x.angle = 0 from hx] at k0
    rw [f0, f1, show x.angle = 0 from hx] at k1
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one
      (continuous_angle.comp_continuousOn hγ.1.1) ⟨k0.le, k1.le⟩
    exact ⟨s, hs, hs0⟩
  exact ⟨hreg, hScl, hedge, hach, adsCoverStructure.closure_isClosed_isEdgeless_isAchronal
    adsCoverStructure_isParticleStructure hreg hScl hedge hach⟩

/-- **A singular instance, exercising the line point**: the elliptic circle of cone angle `π`; on
the static diamond domain `M_c = e⁻¹(D_c)` about the vertex of its model `e(𝔢(L))` at κ = −1,
with the restricted structure `B` (a particle structure), the regular part `S` of the slice
`t = 0` satisfies every hypothesis of `closure_isClosed_isEdgeless_isAchronal`, its closure
contains a singular point (the vertex `e⁻¹(0, apex)`), and the conclusion holds. -/
theorem exists_closureEdgeless_singular_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = Real.pi ∧ ∃ (Mc : Opens (Susp (BiSusp L))) (B : SingularKStructure (-1) Mc),
        B = (Δ.liftedSusp.kSuspStructure (-1)).restrictOpens Mc ∧
        ∃ (hB : B.IsParticleStructure) (S : Set Mc),
          S ⊆ B.regOpens ∧ closure S ∩ B.regOpens ⊆ S ∧
          IsEdgelessFor (B.IsCurveIn (KLt (-1)) B.regOpens) (B.IsCurveIn (KLt (-1)) B.regOpens)
            (B.IsCurveIn (KLe (-1)) B.regOpens) S ∧
          B.IsAchronalIn B.regOpens S ∧ (closure S ∩ B.sing).Nonempty ∧
          IsClosed (closure S) ∧ B.IsEdgeless (closure S) ∧
          (B.adsParticleCausality hB).IsAchronal (closure S) ∧ B.IsAchronal (closure S) := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  haveI := P.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStaticChartIso
  obtain ⟨e, hsrc, htgt, h0, -, -, hsing, -, hiso⟩ := hgood ε₀ hε₀ le_rfl
  obtain ⟨c₀, hc₀, -, hsub⟩ := exists_sphDiamond_subset htgt h0
  have hD := hsub c₀ le_rfl
  set A := Δ.liftedSusp.kSuspStructure (-1) with hAdef
  have hA : A.IsParticleStructure := Δ.isParticleStructure (-1) hp
  set Mc := diamondDomain e c₀ with hMc
  set B := A.restrictOpens Mc with hBdef
  have hB : B.IsParticleStructure := hA.restrictOpens
  have hsing' : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing :=
    fun y hy => hsing (-1) y (hsrc ▸ hy)
  -- the time `t ∘ e` increases along the chronology of record of `B`
  have hrec : B.adsParticleCausality hB = ((A.adsParticleCausality hA).restrict Mc).toSubtype :=
    causality_eq_of_toPrecausality_eq
      ((toPrecausality_restrict_toSubtype (A.adsParticleCausality_toPrecausality hA)).symm)
  have hcI := isCausalIso_restrict_of_chartIso (hiso _ (A.adsParticleCausality_toPrecausality hA))
    (chartPreimage_le_chartSource _) (image_chartPreimage hD)
  have htime : ∀ a b : Mc, (B.adsParticleCausality hB).lt ⊤ a b → (e a).1 < (e b).1 := by
    intro a b hab
    rw [hrec] at hab
    exact (hcI.lt_top_iff.1 hab).1
  have hcurve : ∀ γ : ℝ → Mc, B.IsCurve (KLt (-1)) γ → (e (γ 0)).1 < (e (γ 1)).1 :=
    fun γ hγ => htime _ _ (Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, rfl, rfl⟩)
  have hcont : Continuous fun y : Mc => (e y).1 :=
    continuous_fst.comp (e.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1)
  set S : Set Mc := {y | (e y).1 = 0} ∩ B.regOpens with hS
  have hSreg : S ⊆ B.regOpens := fun _ hy => hy.2
  have hScl : closure S ∩ B.regOpens ⊆ S := fun y hy =>
    ⟨closure_minimal (fun _ hz => hz.1) (isClosed_eq hcont continuous_const) hy.1, hy.2⟩
  have hach : B.IsAchronalIn B.regOpens S := by
    intro γ hγ _ h0 h1
    have := hcurve γ hγ
    rw [show (e (γ 0)).1 = 0 from h0.1, show (e (γ 1)).1 = 0 from h1.1] at this
    exact absurd this (lt_irrefl 0)
  have hedge : IsEdgelessFor (B.IsCurveIn (KLt (-1)) B.regOpens)
      (B.IsCurveIn (KLt (-1)) B.regOpens) (B.IsCurveIn (KLe (-1)) B.regOpens) S := by
    refine ⟨IsAchronalFor.isLocallyAchronalFor fun γ hγ _ h0 h1 => hach γ hγ.1 hγ.2 h0 h1,
      fun x hx => ⟨univ, univ_mem, ?_⟩⟩
    rintro γ hγ - ⟨β₀, hβ₀, -, e0, e1⟩ ⟨β₁, hβ₁, -, f0, f1⟩
    have k0 := hcurve β₀ hβ₀.1
    have k1 := hcurve β₁ hβ₁.1
    rw [e0, e1, show (e x).1 = 0 from hx.1] at k0
    rw [f0, f1, show (e x).1 = 0 from hx.1] at k1
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one
      (hcont.comp_continuousOn hγ.1.1) ⟨k0.le, k1.le⟩
    exact ⟨s, hs, hs0, hγ.2 s hs⟩
  -- the vertex lies in the closure
  have hv0 := hD (zero_apex_mem_sphDiamond (α := C.coneAngle) hc₀)
  have hvMc : e.symm ((0 : ℝ), SphHemiCone.apex) ∈ Mc := ⟨e.map_target hv0, by
    show e (e.symm ((0 : ℝ), SphHemiCone.apex)) ∈ (sphDiamond C.coneAngle c₀ : Set _)
    rw [e.right_inv hv0]; exact zero_apex_mem_sphDiamond hc₀⟩
  set v : Mc := ⟨_, hvMc⟩
  have hvs : v ∈ B.sing := by
    rw [hBdef, restrictOpens_sing]
    exact (hsing' _ (e.map_target hv0)).1 (by rw [e.right_inv hv0])
  set T' : Set (ℝ × SphHemiCone C.coneAngle) :=
    {p | p.1 = 0 ∧ p.2 ≠ SphHemiCone.apex ∧ p ∈ sphDiamond C.coneAngle c₀}
  have hT' : ((0 : ℝ), (SphHemiCone.apex : SphHemiCone C.coneAngle)) ∈ closure T' := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set σ := min (min ε c₀) (Real.pi / 2) / 2 with hσ
    have hσ0 : 0 < σ := by positivity
    have hσ1 : σ < min (min ε c₀) (Real.pi / 2) := by linarith
    have hσε : σ < ε := lt_of_lt_of_le hσ1 ((min_le_left _ _).trans (min_le_left _ _))
    have hσc : σ < c₀ := lt_of_lt_of_le hσ1 ((min_le_left _ _).trans (min_le_right _ _))
    have hσπ : σ < Real.pi / 2 := lt_of_lt_of_le hσ1 (min_le_right _ _)
    let y : SphHemiCone C.coneAngle := SphHemiCone.mk ⟨σ, 0, hσ0.le, hσπ⟩
    have hy : SphHemiCone.rad y = σ := SphHemiCone.rad_mk _
    refine ⟨(0, y), ⟨rfl, fun h => ?_, ?_⟩, ?_⟩
    · have h' : y = SphHemiCone.apex := h
      have := SphHemiCone.rad_eq_zero.2 h'
      linarith
    · rw [mem_sphDiamond, hy, abs_zero]; linarith
    · have hd : dist SphHemiCone.apex y = σ := hy
      show max (dist (0 : ℝ) 0) (dist SphHemiCone.apex y) < ε
      rw [dist_self, hd, max_eq_right hσ0.le]
      exact hσε
  have hvcl : v ∈ closure S := by
    rw [closure_subtype]
    have hm := mem_closure_image (e.continuousAt_symm hv0) hT'
    refine closure_mono (s := e.symm '' T') ?_ hm
    rintro _ ⟨p, ⟨hp1, hpa, hpD⟩, rfl⟩
    have hpT := hD hpD
    have hyMc : e.symm p ∈ Mc := ⟨e.map_target hpT, by
      show e (e.symm p) ∈ (sphDiamond C.coneAngle c₀ : Set _); rw [e.right_inv hpT]; exact hpD⟩
    refine ⟨⟨_, hyMc⟩, ⟨?_, ?_⟩, rfl⟩
    · show (e (e.symm p)).1 = 0; rw [e.right_inv hpT]; exact hp1
    · show e.symm p ∉ A.sing
      rw [← hsing' _ (e.map_target hpT), e.right_inv hpT]; exact hpa
  exact ⟨L, inferInstance, C, Δ, hθ, Mc, B, rfl, hB, S, hSreg, hScl, hedge, hach, ⟨v, hvcl, hvs⟩,
    B.closure_isClosed_isEdgeless_isAchronal hB hSreg hScl hedge hach⟩

end Instance

end GX
