import GX.Lorentz.StaticParticleCauchy
import GX.Lorentz.ParticleStaticCurves

/-!
# BBS § 6.4, research: every singular point of every particle structure at κ = −1 has arbitrarily small open neighbourhoods in the Cauchy class, the point on a Cauchy surface of record

Target `T-bbs-s6-particle-cauchy-local` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N43 § 4; DEC-213, DEC-214, DEC-286, DEC-287). No ledger label, so nothing
is marked. Imports strict GX modules only (lean-causal through them, DEC-33). **0 `sorry`**,
standard axioms only.

> The one hypothesis of `StaticParticleCauchy`'s general form, `hreg`, holds for the chart of
> `exists_particleStaticChart`. That chart is `φ ≫ lineStaticChart`, and its time is
> `regChart`'s angle. So every singular point of every particle structure has arbitrarily small
> open neighbourhoods `M` that are members of `cauchyExtensionTargets`, with the point on a
> Cauchy surface of record. (N43 § 4, a **[r]** claim, proved here)

## Main declarations

* **§ 1, `H_α` and the diamond domain.** `GX.SphHemiCone.instSigmaCompactSpace` (`H_α`, `α > 0`, is
  σ-compact: the closed balls of radius `< π/2` about the apex are compact and exhaust it; hence
  second countable), and `GX.diamondDomain_t2Space_secondCountable`: the diamond domain
  `M_c = e⁻¹(D_c)` of any static chart `e` with `D_c ⊆ e.target` is Hausdorff and second
  countable, being homeomorphic to `D_c ⊆ ℝ × H_α`, with no hypothesis on the ambient space.
* **§ 2, the static chart with clause (vii).**
  `GX.SingularChartStructure.exists_particleStaticChart_reg`: the clauses (i)–(vi) of the strict
  `exists_particleStaticChart` (`GX/Lorentz/ParticleStaticCurves.lean`), for the same chart
  `φ ≫ lineStaticChart` restricted to a window, plus **(vii)** `hreg`: every regular
  `y ∈ e.source` lies in the source of an isomorphism `Γ` onto `ũAdS₃` with
  `(Γ z).angle = (e z).1` on `Γ.source ∩ e.source` (`Γ = φ ≫ regChart`).
* **§ 3, the target's statement.** **`GX.exists_particleCauchyLocal`**: for `A` a particle
  structure at κ = −1, `x ∈ A.sing` and `N ∈ 𝓝 x`, an open `M' ⊆ N` containing `x`, connected,
  and `T ⊆ M'` with `x ∈ T ∩ B.sing` (`B = A.restrictOpens M'`) such that, for every Causality
  `C'` of record, with `D = (C'.restrict M').toSubtype`, `(M', B, D) ∈ cauchyExtensionTargets`
  and `B.IsCauchySurfaceFor D T`. No Hausdorff or countability hypothesis on `M`.
* **§ 4, instance.** `GX.exists_particleCauchyLocal_instance`: the elliptic circle of cone angle
  `π`, at the vertex of `e(𝔢(L))`, with the Causality of record `adsParticleCausality`.

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| (1) clause (vii) `hreg` of `exists_particleStaticChart` | ✓ as a new theorem `exists_particleStaticChart_reg` (clauses (i)–(vi) verbatim plus (vii)); the strict file is not edited (dispatch) |
| `Γ = φ ≫ P.regChart …` | ✓ `exists_mem_regChart_source`, `isIso_regChart`, `IsIso.trans`, `regChart_apply` |
| (2) `A.IsParticleStructure`, `x ∈ A.sing`, `N ∈ 𝓝 x` | ✓ verbatim |
| open `M' ⊆ N`, `x ∈ M'`, `T ⊆ M'`, `x ∈ T ∩ B.sing` | ✓ (`M'` an `Opens`); also `ConnectedSpace M'` |
| every Causality `C'` of record: `cauchyExtensionTargets M' B D ∧ B.IsCauchySurfaceFor D T` | ✓ |
| `[T2Space M] [SecondCountableTopology M]`, or derived on `M'` from the chart homeomorphism | ✓ derived (the preferred form): no such hypothesis on `M` |
| `sphDiamond` only through its lemmas | ✓ `exists_sphDiamond_subset`, `zero_apex_mem_sphDiamond`, and the strict diamond-domain lemmas |
| instance: the elliptic circle of angle `π` | ✓ `exists_particleCauchyLocal_instance` |

## SCOPE (disclosed)

* **(a) Universe.** `M : Type`, as every diamond-domain lemma of `StaticParticleDomain` and
  `StaticParticleCauchy` (`N : Type`); § 2 keeps `M : Type*`.
* **(b) Clause (vii) beside, not inside, the strict chart lemma.** The proof of
  `exists_particleStaticChart_reg` repeats the construction of `exists_particleStaticChart`
  (whose chart is existential, so (vii) cannot be read off its statement) and adds (vii). The
  master may fold it into `ParticleStaticCurves`.
* **(c) The regular points** (T-bbs-s6-cauchy-local-regular) are not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology NNReal TopologicalSpace

namespace GX

/-! ## 1. `H_α` is σ-compact; the diamond domain is Hausdorff and second countable -/

namespace SphHemiCone

variable {α : ℝ} [Fact (0 < α)]

/-- **`H_α` is σ-compact**: the closed balls about the apex of radius `π/2 − 1/(n+1)` are compact
and exhaust it (every point is at distance `< π/2` from the apex). -/
instance instSigmaCompactSpace : SigmaCompactSpace (SphHemiCone α) := by
  refine ⟨⟨fun n : ℕ => Metric.closedBall (apex : SphHemiCone α)
    (Real.pi / 2 - 1 / ((n : ℝ) + 1)), fun n => isCompact_closedBall_apex ?_, ?_⟩⟩
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (rad_lt x))
    refine ⟨n, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    show rad x ≤ _
    linarith

end SphHemiCone

/-- **The diamond domain of a static chart is Hausdorff and second countable**, with no hypothesis
on the ambient space: it is homeomorphic, through `e`, to `D_c ⊆ ℝ × H_α`. -/
theorem diamondDomain_t2Space_secondCountable {N : Type} [TopologicalSpace N] {α : ℝ}
    [Fact (0 < α)] {e : OpenPartialHomeomorph N (ℝ × SphHemiCone α)} {c : ℝ}
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    T2Space (diamondDomain e c) ∧ SecondCountableTopology (diamondDomain e c) := by
  have hh := e.homeomorphOfImageSubsetSource (s := (diamondDomain e c : Set N))
    (t := (sphDiamond α c : Set (ℝ × SphHemiCone α))) (chartPreimage_le_chartSource _)
    (image_chartPreimage hD)
  exact ⟨hh.isEmbedding.t2Space, hh.isEmbedding.secondCountableTopology⟩

/-! ## 2. The static chart at a singular point, with clause (vii) -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The static chart at a singular point of a particle structure, with clause (vii)** (κ = −1,
N43 § 4): clauses (i)–(vi) of `exists_particleStaticChart`, for the same chart (the vertex reading
`φ` of `x` followed by `lineStaticChart`, restricted to a window inside `N`), and (vii): every
regular point `y` of `e.source` lies in the source of an isomorphism `Γ` onto `ũAdS₃` whose angle
is the static time of `e` on `Γ.source ∩ e.source` (`Γ = φ ≫ regChart`), the hypothesis `hreg` of
`diamondDomain_isCauchySurfaceFor`. -/
theorem exists_particleStaticChart_reg (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing)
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

/-! ## 3. Cauchy-class neighbourhoods at every singular point -/

open SingularChartStructure in
/-- **Every singular point of a particle structure has arbitrarily small open neighbourhoods in
the Cauchy class, the point on a Cauchy surface of record** (κ = −1, N43 § 4, DEC-286): for
`x ∈ A.sing` and every neighbourhood `N` of `x`, an open `M' ⊆ N` containing `x`, connected, and
`T ⊆ M'` containing `x`, with `x` singular for `B = A.restrictOpens M'`, such that for every
Causality `C'` of record, with `D = (C'.restrict M').toSubtype`, `(M', B, D)` is a member of
`cauchyExtensionTargets` and `T` is a Cauchy surface of record of `B` for `D`. No Hausdorff or
countability hypothesis on `M`. -/
theorem exists_particleCauchyLocal {M : Type} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ M' : Opens M, (M' : Set M) ⊆ N ∧ ∃ hxM : x ∈ M', ∃ T : Set M',
      (⟨x, hxM⟩ : M') ∈ T ∩ (A.restrictOpens M').sing ∧ ConnectedSpace M' ∧
      ∀ C' : Causal.Causality M, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets M' (A.restrictOpens M') ((C'.restrict M').toSubtype) ∧
          (A.restrictOpens M').IsCauchySurfaceFor ((C'.restrict M').toSubtype) T := by
  obtain ⟨α, hα, e, hxs, hsN, hex, hiso, -, -, -, -, -, hreg⟩ :=
    exists_particleStaticChart_reg hA hx hN
  have h0 : ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) ∈ e.target := hex ▸ e.map_source hxs
  obtain ⟨c, hc0, hcπ, hsub⟩ := exists_sphDiamond_subset e.open_target h0
  have hD := hsub c le_rfl
  obtain ⟨hT2, hSC⟩ := diamondDomain_t2Space_secondCountable hD
  have hB : (A.restrictOpens (diamondDomain e c)).IsParticleStructure := hA.restrictOpens
  have hxM : x ∈ diamondDomain e c :=
    ⟨hxs, by
      show e x ∈ (sphDiamond α c : Set (ℝ × SphHemiCone α))
      rw [hex]
      exact zero_apex_mem_sphDiamond hc0⟩
  refine ⟨diamondDomain e c, fun y hy => hsN hy.1, hxM, diamondSlice e c, ⟨?_, ?_⟩,
    diamondDomain_connectedSpace hc0 hD, fun C' hC' => ?_⟩
  · show (e x).1 = 0
    rw [hex]
  · show x ∈ A.sing
    exact hx
  · have hS := diamondDomain_isCauchySurfaceFor hiso hreg hcπ hD hC'
    obtain ⟨hcaus, -⟩ := diamondDomain_causal (hiso C' hC') hcπ hD
    exact ⟨⟨⟨⟨hT2, hSC, hB⟩, hcaus⟩, _, hS⟩, hS⟩

/-! ## 4. Instance -/

open SingularChartStructure in
/-- **Instance**: the elliptic circle of cone angle `π`. At the vertex `x` of its model `e(𝔢(L))`
at κ = −1 (a singular point of a particle structure), `exists_particleCauchyLocal` with `N = univ`
gives an open `M'` containing `x` and `T ⊆ M'` through `x`, `x` singular for the restricted
structure `B`, `(M', B, D)` in the Cauchy class and `T` a Cauchy surface of record of `B` for `D`,
`D` the restriction of the Causality of record `adsParticleCausality`. -/
theorem exists_particleCauchyLocal_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ ∃ x : Susp (BiSusp L), x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      ∃ (M' : Opens (Susp (BiSusp L))) (hxM : x ∈ M') (T : Set M'),
        (⟨x, hxM⟩ : M') ∈ T ∩ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M').sing ∧
        cauchyExtensionTargets M' ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M')
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M').toSubtype) ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M').IsCauchySurfaceFor
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M').toSubtype)
          T := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := hpC ▸ minkQ_pole_neg
  haveI := C.nonempty
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure :=
    Δ.isParticleStructure (-1) hp
  have hys : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq (-1)]; exact ⟨0, rfl⟩
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  obtain ⟨M', -, hxM, T, hxT, -, hall⟩ := exists_particleCauchyLocal hA hys univ_mem
  obtain ⟨hK, hS⟩ := hall _ ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality_toPrecausality
    hA)
  exact ⟨L, inferInstance, C, Δ, hA, hθ, singLine L 0, hO, hys, M', hxM, T, hxT, hK, hS⟩

end GX
