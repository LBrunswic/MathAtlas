import GX.Lorentz.ParticleGHLocal
import GX.BBS.CauchyEmbedding

/-!
# BBS § 6, the static chart at a singular point of any particle structure (κ = −1), kept concrete: a `Causal.ChartIso` from every Causality of record onto `staticCausality H_α`, the singular set read as `ℝ × {apex}`, and the curves of record crossing it both ways (causal curves of record to static curves; static Lipschitz graphs, vertical segments among them, to curves of record)

Target `T-bbs-s6-particle-static-curves` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label` of its own, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N42 § 4b; DEC-213,
DEC-214, DEC-287). Imports the strict `GX.Lorentz.ParticleGHLocal` and `GX.BBS.CauchyEmbedding`
only (lean-causal through them, DEC-33). **0 `sorry`**, standard axioms only.

> **§ 4b, the curve bridge.** At every singular point `x` of a particle structure `A` at `κ = −1`,
> put together what exists only in the model `e(𝔢(L))`:
> - **(i)** `e = φ ≫ lineStaticChart`, with `φ` the vertex reading of `x`
>   (`IsSingLinePointVia`, from `hA x hx`), `e x = (t₀, apex)`;
> - **(ii)** the `ChartIso` from every Causality of record on a neighbourhood `U` of `x`;
> - **(iii)** `e⁻¹(ℝ × {apex}) ∩ U = A.sing ∩ U`;
> - **(iv)** every causal curve of record of `A` in an open `V ⊆ U` gives `staticLe` in `e(V)`
>   between any two parameters […];
> - **(v)** every static `c`-Lipschitz graph in `e(V)`, `c ≤ 1`, pulls back to a causal curve of
>   record of `A`, time-like if `c < 1`. […]
> - in particular, a vertical segment over a point other than the apex is a time-like curve of
>   record with values in `V ∩ A.regOpens`.
>
> (N42 § 4b)

## Main declarations

* § 1 **Model-free.** `GX.chartIso_restrOpen`: a `Causal.ChartIso` restricted to an open set is a
  `Causal.ChartIso` (the chart image of an open set of the smaller source is the same).
* § 2 **The bridge.** `GX.SingularChartStructure.exists_particleStaticChart`: for `A` a particle
  structure at κ = −1, `x ∈ A.sing` and every neighbourhood `N` of `x`, a cone angle `α > 0` and
  an open partial homeomorphism `e : M → ℝ × H_α` (`H_α = SphHemiCone α`), namely
  `φ ≫ lineStaticChart` restricted to `U = φ.source ∩ φ⁻¹(lineWin (φ x) (π/4)) ∩ int N`, with
  `φ` the vertex reading of `x` (`hA x hx`), such that
  - **(i)** `x ∈ e.source ⊆ N` and `e x = (0, apex)`;
  - **(ii)** `e` is a `Causal.ChartIso C (staticCausality H_α)` for every `C` with
    `C.toPrecausality = A.precausality`;
  - **(iii)** for `y ∈ e.source`, `(e y).2 = apex ↔ y ∈ A.sing`;
  - **(iv)** for every open `V ⊆ e.source` and every causal (resp. time-like) curve of record
    `γ` of `A` with values in `V`: `staticLe (e(V)) (e (γ u)) (e (γ v))` for `0 ≤ u ≤ v ≤ 1`
    (resp. `staticLt` for `u < v`);
  - **(v)** for every open `V ⊆ e.source`, every `c ≤ 1`, `t₀ < t₁` and every static
    `c`-Lipschitz graph `g` over `[t₀, t₁]` in `e(V)`, the curve
    `u ↦ e⁻¹(t₀ + (t₁ − t₀)u, g(t₀ + (t₁ − t₀)u))` is a causal curve of record of `A` with
    values in `V`, time-like when `c < 1`;
  - **(vi)** the vertical segment over `p ≠ apex`, `[t₀, t₁] × {p} ⊆ e(V)`, pulls back to a
    time-like curve of record of `A` with values in `V ∩ A.regOpens`;
  - **(vii)** (N43 § 4, folded in by T-gx-static-diamond-dedup) every regular `y ∈ e.source` lies
    in the source of an isomorphism `Γ` onto `ũAdS₃` with `(Γ z).angle = (e z).1` on
    `Γ.source ∩ e.source` (`Γ = φ ≫ regChart`, through `exists_mem_regChart_source`,
    `isIso_regChart`, `regChart_apply`).
* § 3 **Instance.** `GX.exists_particleStaticCurves_instance`: at the vertex of `e(𝔢(L))` for the
  elliptic circle of cone angle `π` (a singular point of a particle structure), the chart sends
  the vertex to `(0, apex)`, is a `ChartIso` from `adsParticleCausality`, and the vertical-segment
  clause (vi) holds at an explicit `p ≠ apex` (radius `min (δ/2) (π/4)`) over `[−δ/2, δ/2]`: a
  time-like curve of record in the regular part, so (v)–(vi) are not vacuous.

## Hypothesis checklist

| N42 § 4b / the target | here |
|---|---|
| `A.IsParticleStructure`, `x ∈ A.sing`, κ = −1 | ✓ verbatim; no Hausdorff, countability or cone-angle hypothesis |
| `e = φ ≫ lineStaticChart`, `φ` the vertex reading `hA x hx` | ✓ in the proof (the statement is existential in `e`, so a consumer sees only the clauses) |
| `U` the preimage of `lineWin` of radius `η ≤ π/4` shrunk into `φ.source` | ✓ `η = π/4`, and generalised: also shrunk into any given neighbourhood `N`; `e` is restricted to `U`, so `e.source = U` |
| (i) `e x = (t₀, apex)` | ✓ with `t₀ = 0` |
| (ii) `ChartIso` on `U` from every Causality of record | ✓ |
| (iii) `e⁻¹(ℝ × {apex}) ∩ U = A.sing ∩ U` | ✓ pointwise on `e.source = U` |
| (iv) causal curve of record in `V ⊆ U` ⇒ `staticLe` in `e(V)` between any two parameters | ✓ and the time-like form (`staticLt`, `u < v`) |
| (v) static `c`-Lipschitz graph in `e(V)`, `c ≤ 1`, pulls back to a causal curve of record, time-like for `c < 1` | ✓ with values in `V` |
| vertical segment over `p ≠ apex` time-like with values in `V ∩ A.regOpens` | ✓ |
| (N43 § 4) (vii) `hreg`: a sector chart `Γ = φ ≫ regChart` at every regular point, its angle the static time | ✓ |
| instance at the vertex of `e(𝔢(L))`, elliptic circle of angle `π` | ✓ `exists_particleStaticCurves_instance` |

## SCOPE (disclosed)

* **(a) Route of (iv).** N42 § 4b routes (iv) through `staticLe_of_isCurve_kle` and
  `IsIso.isCurve_model_all`. Here (iv) is read off (ii): the sub-arc `γ|[u,v]` is one
  `CurveJoin` in `V`, so `(adsParticleCausality hA).le V (γ u) (γ v)`, which the `ChartIso`
  carries to `staticLe (e(V))`. The statement is the same; the route is shorter. (v) goes through
  `isCurve_lineStaticGraph` and `IsIso.isCurve_symm_comp`, as N42 § 4b says.
* **(b) Existential chart.** The chart is concrete in the proof; the statement exposes its
  clauses (i)–(vii), not its formula. Every clause a consumer of N42 § 4 (steps (O), (E)) asks is
  among them.
* **(c) Not here**: the graph lemma (T-bbs-s6-closure-graph) and the closure lemma's assembly
  (T-bbs-s6-closure-lemma).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-! ## 1. Model-free -/

/-- **A chart isomorphism restricted to an open set** is a chart isomorphism. -/
theorem chartIso_restrOpen {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] {C : Causal.Causality M} {D : Causal.Causality X}
    {e : OpenPartialHomeomorph M X} (he : Causal.ChartIso C D e) {s : Set M} (hs : IsOpen s) :
    Causal.ChartIso C D (e.restrOpen s hs) := by
  intro V hV a ha b hb
  have hV' : V ≤ Causal.chartSource e := fun z hz => (hV hz).1
  have himg : Causal.chartImage (e.restrOpen s hs) V = Causal.chartImage e V := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage_of_le hV, Causal.coe_chartImage_of_le hV']
    rfl
  rw [himg]
  exact he V hV' a ha b hb

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-! ## 2. The static chart at a singular point, curves included -/

/-- **The static chart at a singular point of a particle structure, curves of record included**
(κ = −1, N42 § 4b): for every neighbourhood `N` of `x ∈ A.sing`, an open partial homeomorphism
`e : M → ℝ × H_α` (the vertex reading followed by the static chart of `e(𝔢(L))`, restricted to a
window) with (i) `x ∈ e.source ⊆ N`, `e x = (0, apex)`; (ii) a `ChartIso` from every Causality of
record; (iii) the singular set read as `ℝ × {apex}`; (iv) causal (time-like) curves of record in
`V ⊆ e.source` give `staticLe` (`staticLt`) in `e(V)`; (v) static `c`-Lipschitz graphs in `e(V)`,
`c ≤ 1`, pull back to causal curves of record in `V`, time-like for `c < 1`; (vi) vertical
segments off the apex pull back to time-like curves of record in `V ∩ A.regOpens`; (vii) every
regular `y ∈ e.source` lies in the source of an isomorphism `Γ` onto `ũAdS₃` whose angle is the
static time of `e` on `Γ.source ∩ e.source` (`Γ = φ ≫ regChart`; the hypothesis `hreg` of
`diamondDomain_isCauchySurfaceFor`). -/
theorem exists_particleStaticChart (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)),
      x ∈ e.source ∧ e.source ⊆ N ∧ e x = (0, SphHemiCone.apex) ∧
      (∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality (SphHemiCone α)) e) ∧
      (∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing) ∧
      (∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ γ : ℝ → M, A.IsCurve (KLe (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) →
        ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
          Causal.staticLe (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) (e (γ u)) (e (γ v))) ∧
      (∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ γ : ℝ → M, A.IsCurve (KLt (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          Causal.staticLt (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) (e (γ u)) (e (γ v))) ∧
      (∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ (c t₀ t₁ : ℝ) (g : ℝ → SphHemiCone α), c ≤ 1 → t₀ < t₁ →
        Causal.StaticCurve c (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) g t₀ t₁ →
          A.IsCurve (KLe (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))) ∧
            (c < 1 → A.IsCurve (KLt (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)))) ∧
            ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)) ∈ V) ∧
      (∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ (p : SphHemiCone α) (t₀ t₁ : ℝ), p ≠ SphHemiCone.apex → t₀ < t₁ →
        (∀ τ ∈ Icc t₀ t₁, (τ, p) ∈ Causal.chartImage e V) →
          A.IsCurve (KLt (-1)) (fun u => e.symm (t₀ + (t₁ - t₀) * u, p)) ∧
            ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, p) ∈ V ⊓ A.regOpens) ∧
      (∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph M (AdSCover 2),
        A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
          ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1) := by
  obtain ⟨L, _, C₀, Δ, ⟨φ, hxφ, hφO, hφ⟩, hp⟩ := hA x hx
  have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
  haveI hα : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
  haveI := C₀.nonempty
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp'
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  set ls := P.lineStaticChart h hT with hls
  set W := P.lineWin h hT (φ x) (Real.pi / 4) with hW
  have hφxb : φ x ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hφO
  have hφxW : φ x ∈ W := P.mem_lineWin_self h hT hφxb (by positivity)
  have hWb : (W : Set (Susp (BiSusp L))) ⊆ ls.source := P.lineWin_subset_ball h hT _ _
  set s : Set M := (φ.source ∩ φ ⁻¹' W) ∩ interior N with hsdef
  have hs : IsOpen s := (φ.isOpen_inter_preimage W.isOpen).inter isOpen_interior
  set e := (φ.trans ls).restrOpen s hs with hedef
  have hes : e.source = s := by
    rw [hedef, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    ext y
    constructor
    · rintro ⟨-, hy⟩; exact hy
    · intro hy; exact ⟨⟨hy.1.1, hWb hy.1.2⟩, hy⟩
  have happ : ∀ y, e y = ls (φ y) := fun _ => rfl
  have hsymm : ∀ q, e.symm q = φ.symm (ls.symm q) := fun _ => rfl
  have hsφ : ∀ y ∈ e.source, y ∈ φ.source ∧ φ y ∈ W := fun y hy => by
    rw [hes] at hy; exact hy.1
  -- (iii)
  have hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing := fun y hy => by
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    rw [happ, hls, P.lineStaticChart_apply h hT (hWb hyW)]
    rw [P.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨φ y, hWb hyW⟩]
    exact hφ.1 y hyφ
  -- (ii)
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp'⟩
  have hiso : ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
      Causal.ChartIso C (Causal.staticCausality (SphHemiCone C₀.coneAngle)) e := fun C hC =>
    chartIso_restrOpen (E0.chartIso_trans
      (hφ.chartIso (D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) hC rfl)
      (P.chartIso_lineStaticChart h hT rfl)) hs
  have hxs : x ∈ e.source := by
    rw [hes]; exact ⟨⟨hxφ, hφxW⟩, mem_interior_iff_mem_nhds.2 hN⟩
  -- (v), the converse bridge
  have hconv : ∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
      ∀ (c t₀ t₁ : ℝ) (g : ℝ → SphHemiCone C₀.coneAngle), c ≤ 1 → t₀ < t₁ →
      Causal.StaticCurve c (Causal.chartImage e V : Set (ℝ × SphHemiCone C₀.coneAngle)) g t₀ t₁ →
        A.IsCurve (KLe (-1))
            (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))) ∧
          (c < 1 → A.IsCurve (KLt (-1))
            (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)))) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)) ∈ V := by
    intro V hV c t₀ t₁ g hc ht hg
    have hVφ : (V : Set M) ⊆ φ.source := fun y hy => (hsφ y (hV hy)).1
    set WV := Causal.chartImage φ V with hWV
    have hWVW : WV ≤ W := by
      intro z hz
      obtain ⟨y, -, hyV, rfl, -⟩ := Causal.exists_of_mem_chartImage hz
      exact (hsφ y (hV hyV)).2
    have hsub : (Causal.chartImage e V : Set (ℝ × SphHemiCone C₀.coneAngle)) ⊆
        Causal.chartImage ls WV := by
      rintro _ ⟨y, ⟨-, hyV⟩, rfl⟩
      exact ⟨φ y, ⟨hWb (hsφ y (hV hyV)).2, ⟨y, ⟨hVφ hyV, hyV⟩, rfl⟩⟩, rfl⟩
    have hg' : Causal.StaticCurve c (Causal.chartImage ls WV : Set _) g t₀ t₁ :=
      ⟨hg.lip, fun τ hτ => hsub (hg.mem τ hτ)⟩
    obtain ⟨hle, hlt⟩ := P.isCurve_lineStaticGraph h hT hcos (le_refl (Real.pi / 4)) hWVW hc ht hg'
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, P.lineStaticGraph h hT t₀ t₁ g u ∈ φ '' V := by
      intro u hu
      have hτ : t₀ + (t₁ - t₀) * u ∈ Icc t₀ t₁ := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      obtain ⟨y, ⟨hys, hyV⟩, hye⟩ := hg.mem _ hτ
      refine ⟨y, hyV, ?_⟩
      show φ y = ls.symm _
      rw [← hye, happ, ls.left_inv (hWb (hsφ y hys).2)]
    have hR := fun (R : KAmb 2 → KAmb 2 → Prop) (hRi : IsKInvariant (-1) R)
        (hγ : Δ.IsCurve (-1) R (P.lineStaticGraph h hT t₀ t₁ g)) =>
      hφ.isCurve_symm_comp hRi hVφ ((Δ.isCurve_kSuspStructure_iff hRi).2 hγ) hmem
    refine ⟨(hR _ (isKInvariant_kle (-1)) hle).1, fun hc1 => (hR _ (isKInvariant_klt (-1))
      (hlt hc1)).1, fun u hu => ((hR _ (isKInvariant_kle (-1)) hle).2 u hu).1⟩
  -- (vii), `hreg`: the sector charts of the model, read through `φ`
  have hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph M (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 := by
    intro y hy hys
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    have hyb : φ y ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := hWb hyW
    have hys' : φ y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun h' => hys ((hφ.1 y hyφ).1 h')
    obtain ⟨φ₀, δ, hδα, hδ2, hyΓ⟩ := P.exists_mem_regChart_source h hT hyb hys'
    refine ⟨φ.trans (P.regChart h hT φ₀ δ hδα hδ2), hφ.trans (P.isIso_regChart h hT φ₀ δ hδα hδ2),
      ⟨hyφ, hyΓ⟩, fun z hz _ => ?_⟩
    rw [OpenPartialHomeomorph.trans_source] at hz
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      P.regChart_apply h hT φ₀ δ hδα hδ2 hz.2, AdSCover.angle_mk]
    rfl
  refine ⟨C₀.coneAngle, hα, e, hxs, fun y hy => ?_, ?_, hiso, hsing, ?_, ?_, hconv, ?_, hreg⟩
  · rw [hes] at hy; exact interior_subset hy.2
  · rw [happ, hls, P.lineStaticChart_apply h hT (hWb hφxW)]
    exact P.lineStaticHomeo_of_mem_O h hT ⟨φ x, hWb hφxW⟩ hφO
  · -- (iv), causal
    intro V hV γ hγ hγV u v hu huv hv
    rcases huv.lt_or_eq with huv | rfl
    · have hj : CurveJoin (A.IsCurve (KLe (-1))) V (γ u) (γ v) :=
        ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun r hr =>
          hγV _ (affine_mem_Icc hu huv hv hr), by simp, by simp⟩
      have hle : (A.adsParticleCausality hA).le V (γ u) (γ v) := by
        show (A.adsParticleCausality hA).toPrecausality.le _ _ _
        rw [adsParticleCausality_toPrecausality]
        exact Relation.TransGen.single hj
      exact ((hiso _ (adsParticleCausality_toPrecausality A hA) V hV _ (curveJoin_mem_left hj) _
        (curveJoin_mem_right hj)).1.1 hle)
    · exact Causal.staticLe_refl (Causal.mem_chartImage_of_mem (hV (hγV u ⟨hu, hv⟩))
        (hγV u ⟨hu, hv⟩))
  · -- (iv), time-like
    intro V hV γ hγ hγV u v hu huv hv
    have hj : CurveJoin (A.IsCurve (KLt (-1))) V (γ u) (γ v) :=
      ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun r hr =>
        hγV _ (affine_mem_Icc hu huv hv hr), by simp, by simp⟩
    have hlt : (A.adsParticleCausality hA).lt V (γ u) (γ v) := by
      show (A.adsParticleCausality hA).toPrecausality.lt _ _ _
      rw [adsParticleCausality_toPrecausality]
      exact Relation.TransGen.single hj
    exact ((hiso _ (adsParticleCausality_toPrecausality A hA) V hV _ (curveJoin_mem_left hj) _
      (curveJoin_mem_right hj)).2.1 hlt)
  · -- the vertical segments
    intro V hV p t₀ t₁ hp ht hseg
    have hg : Causal.StaticCurve 0 (Causal.chartImage e V : Set _) (fun _ => p) t₀ t₁ :=
      ⟨fun τ _ τ' _ => by simp, hseg⟩
    obtain ⟨-, hlt, hmem⟩ := hconv V hV 0 t₀ t₁ (fun _ => p) zero_le_one ht hg
    refine ⟨hlt zero_lt_one, fun u hu => ⟨hmem u hu, fun hsg => hp ?_⟩⟩
    have hτ : t₀ + (t₁ - t₀) * u ∈ Icc t₀ t₁ := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    obtain ⟨y, ⟨hys, -⟩, hye⟩ := hseg _ hτ
    have hyy : e.symm (t₀ + (t₁ - t₀) * u, p) = y := by rw [← hye, e.left_inv hys]
    rw [hyy] at hsg
    have := (hsing y hys).2 hsg
    rw [hye] at this
    exact this

end SingularChartStructure

/-! ## 3. Instance -/

/-- **Instance**: the elliptic circle of cone angle `π`; at the vertex of its model `e(𝔢(L))` at
κ = −1, a singular point of a particle structure, the static chart of
`exists_particleStaticChart` (with `N = univ`) sends the vertex to `(0, apex)`, is a chart
isomorphism from the Causality of record `adsParticleCausality`, and its vertical-segment clause
is non-vacuous: some point `p ≠ apex` and some `t₀ < t₁` give a time-like curve of record with
values in the regular part. -/
theorem exists_particleStaticCurves_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ ∃ x : Susp (BiSusp L), x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ ∃ (α : ℝ) (_ : Fact (0 < α))
        (e : OpenPartialHomeomorph (Susp (BiSusp L)) (ℝ × SphHemiCone α)),
        x ∈ e.source ∧ e x = (0, SphHemiCone.apex) ∧
        Causal.ChartIso ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA)
          (Causal.staticCausality (SphHemiCone α)) e ∧
        ∃ (p : SphHemiCone α) (t₀ t₁ : ℝ), p ≠ SphHemiCone.apex ∧ t₀ < t₁ ∧
          (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1))
            (fun u => e.symm (t₀ + (t₁ - t₀) * u, p)) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, p) ∈
            (Δ.liftedSusp.kSuspStructure (-1)).regOpens := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := hpC ▸ minkQ_pole_neg
  haveI := C.nonempty
  have hP : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure :=
    Δ.isParticleStructure (-1) hp
  have hys : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq (-1)]; exact ⟨0, rfl⟩
  obtain ⟨α, hα, e, hxs, -, hex, hiso, -, -, -, -, hvert, -⟩ :=
    SingularChartStructure.exists_particleStaticChart hP hys univ_mem
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  refine ⟨L, inferInstance, C, Δ, hP, hθ, singLine L 0, hO, hys, α, hα, e, hxs, hex,
    hiso _ (SingularChartStructure.adsParticleCausality_toPrecausality _ hP), ?_⟩
  have hT : e.target ∈ 𝓝 ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) := by
    rw [← hex]; exact e.open_target.mem_nhds (e.map_source hxs)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
  set r := min (δ / 2) (Real.pi / 4) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by positivity)
  have hr1 : r < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  set p : SphHemiCone α := SphHemiCone.mk ⟨r, 0, hr0.le, hr1⟩ with hpdef
  have hpr : SphHemiCone.rad p = r := SphHemiCone.rad_mk _
  have hpa : p ≠ SphHemiCone.apex := fun h => by
    rw [← SphHemiCone.rad_eq_zero, hpr] at h; linarith
  have hseg : ∀ τ ∈ Icc (-(δ / 2)) (δ / 2),
      (τ, p) ∈ Causal.chartImage e (Causal.chartSource e) := by
    intro τ hτ
    have hmem : (τ, p) ∈ e.target := by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_comm]
      have h1 : |τ| ≤ δ / 2 := abs_le.2 hτ
      have h2 : dist SphHemiCone.apex p = r := hpr
      rw [h2]
      exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))
    exact ⟨e.symm (τ, p), ⟨e.map_target hmem, e.map_target hmem⟩, e.right_inv hmem⟩
  obtain ⟨hc, hv⟩ := hvert (Causal.chartSource e) subset_rfl p (-(δ / 2)) (δ / 2) hpa
    (by linarith) hseg
  exact ⟨p, -(δ / 2), δ / 2, hpa, by linarith, hc, fun u hu => (hv u hu).2⟩

end GX
