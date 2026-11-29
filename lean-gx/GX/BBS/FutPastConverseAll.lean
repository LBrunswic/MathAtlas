import GX.BBS.FutPastConverse
import GX.BBS.VertexGermRigidityAll

/-!
# BBS § 3.6, l.1040–1042 in an arbitrary singular κ-spacetime, every link: germ independence of the local models, the curves of record read in every local model and `I^±_U(x) = U ∩ φ⁻¹(e(ℍ^±))` near `x`, light-like parabolic lines included

Target `T-bbs-futpast-converse` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional choices,
generalisation), DEC-214 (every `κ`), DEC-255 (a), (c), DEC-256 (a), DEC-263 (a) amended by
DEC-264, DEC-268), on `T-bbs-futpast-converse-semisimple` and `T-bbs-vertex-germ-rigidity-all`;
route `papers/bbs/NOTES-3+1.md` N13 § 1. Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.531–546 and l.1019–1060. Imports the strict `GX.BBS.FutPastConverse` and
`GX.BBS.VertexGermRigidityAll` only. **0 `sorry`**, standard axioms only. It removes the hypothesis
`Q(p) ≠ 0 ∨ ρ = 1` from every statement of `GX.BBS.FutPastConverse` that carries it (its SCOPE (a));
each such statement there is the corollary of its `_all` namesake here, which is not restated.

* `bbsprop:classising` — `colI_v1.tex:531` — partial, unmarked: what l.1040–1042 needs in an
  arbitrary singular AdS spacetime, the converse of `IsSingLinePointVia.image_subset`, is proved
  here at **every** singular-line point and for **every** local model, light-like lines with
  parabolic holonomy included (`GX.SingularChartStructure.futIn_subset_of_vertex_all`,
  `…futIn_ball_eq_all`), with germ independence of record for every pair of local models
  (`GX.SingularChartStructure.germ_independence_all`). In every `M` this gives
  `I^±_{U_ε}(x) = U_ε ∩ φ⁻¹(e(ℍ^±))` (with the Misner clauses of `GX.BBS.FutPastConverse`); the
  per-type clauses (counts, connectedness) are stated in the model only
  (`bbsprop_classising_spacetime`, `bbsprop_classising_line`), and no assembly theorem states them
  in `M`: they reduce to the model ones through `futIn_ball_eq_all`. The row also stays partial for
  its link half: its Lean (`GXScaffold.BBS.HSClassification`) awaits curation under DEC-229, and the
  occurrence of the BTZ-like, cuspidal and extreme types is not formalized (DEC-229 (c)).

> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in
> $e(\Sigma_{x})$ is $e(\HH^-_{x})$. (l.1040–1042)

## Main declarations

* **Germ independence at the vertex, every pair of links** (§ 1, every `κ`):
  `GX.GammaLinkCircle.DevData.vertex_reading_lineVal_all` — near the vertex a vertex germ
  isomorphism `ψ` reads as the `diag(1, B)` of `vertex_germ_rigidity_all`, on the line
  (`lineVal′ (ψ z) = diag(1, B) lineVal z`, `vertex_lineVal_all`) and in the charts
  (`e′(ψ z) = diag(1, A B) e(z)`, `A p′ = p′`); hence `vertex_devTransfer_all`, and at every
  singular point of the source of an isomorphism `devTransfer_of_isIso_all`. The one new argument
  (N13 § 1): along `u ↦ (0, u, r)`, `u ∈ ]0, π[`, the coordinate `s′` of the reading is constant
  (`radial_plane_const_of_reading` with `h = diag(1, B)`, which sends `e₀` to `e₀` and `(0, p)` to
  `(0, c p′)`), so `w′(s′)` is constant and `pageB → 0` kills it, with no case split on `p′`.
* **In a singular κ-spacetime** (§ 2, every `κ`, every invariant `R`, every `L`): a curve of record
  is read in every local model (`GX.SingularChartStructure.IsIso.isCurve_model_all`), so
  `φ(I^±_U(x)) = I^±_{φ(U)}(φ x)` (`…IsIso.image_futIn_model_all`); germ independence of record
  with no hypothesis on either model (`GX.SingularChartStructure.germ_independence_all`).
* **l.1040–1042** (§ 2, `κ = −1`): `futIn_subset_of_vertex_all` (`⊆` in every `U` in the source),
  `futIn_ball_eq_all` (equality in `U_ε = φ⁻¹{r < ε}`).
* **Instance** (§ 3): `GX.exists_germ_independence_flip_lightlike` — the degree-2 cuspidal
  light-like `L` of `vertex_germ_rigidity_all_flip` (`Q(p) = 0`, `ρ ≠ 1`, and the same for `L⁻`),
  the vertex with the identity and the flip `e(𝔢(L)) → e(𝔢(L⁻))`: no statement of
  `GX.BBS.FutPastConverse` applies to either model, the new ones give germ independence (every
  `κ`) and `I^±_{U_ε}(x₀) = U_ε ∩ flip⁻¹(e(ℍ^±(𝔢(L⁻))))` at `κ = −1`.

## Hypothesis checklist

| BBS / target | here |
|---|---|
| `M` a singular AdS spacetime (l.1026) | ✓ every singular κ-structure (DEC-214), `κ = −1` for l.1040–1042 |
| `x` a point of a singular line (l.1040), « for every such local model » | ✓ every local model `φ` at `x` sending `x` to the vertex, **no hypothesis on its `L`** |
| « germ independence » (reading of record, DEC-263 (a) amended by DEC-264) | ✓ `germ_independence_all`, no hypothesis on either model |
| `I^±_U(x) = φ⁻¹(e(ℍ^±))` near `x` (l.1040–1042) | ✓ `futIn_ball_eq_all` (`U_ε = φ⁻¹{r < ε}`, `ε ≤ ε₀`), `⊆` for every `U` in the source |
| light-like lines with `ρ ≠ 1` (FutPastConverse SCOPE (a)) | ✓ included; instance `exists_germ_independence_flip_lightlike` |

## SCOPE (disclosed)

* **(a) The reading of « germ independence »** is FutPastConverse's SCOPE (b), unchanged: the line
  values agree up to one `diag(1, B) ∈ G_κ`, the developed relations literally; the line-value
  clause is stated at the vertex models, the other line points carried by the centring
  translations (`devTransfer_of_isIso_all`).
* **(b) Not here.** The link half of `bbsprop:classising` (its Lean `GXScaffold.BBS.HSClassification` awaits curation under DEC-229; occurrence of types unformalized, DEC-229 (c)); an assembly theorem stating the per-type clauses in `M`; the openness of `I^±_U` at
  time-like line points; the causal `J^±` are carried (every result is for every invariant `R`) but
  not computed. The Misner clause `IsSingLinePointVia.futIn_eq_empty_of_misner` needs no change
  (a Misner `p` has `Q(p) > 0`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Germ independence in the local models, every pair of links -/

section Transfer

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L']
  {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}

namespace GammaLinkCircle.DevData

/-- **The reading of a vertex germ isomorphism near the vertex, for every pair of links** (every
`κ`, no hypothesis on `L′`; `vertex_reading_lineVal` without `Q(p′) ≠ 0 ∨ ρ′ = 1`): on a
neighbourhood `N` of the vertex, with the `diag(1, B)` of `vertex_germ_rigidity_all`
(`B p = c p′`, `c ≠ 0`; `ρ = 1 ↔ ρ′ = 1`), the line values go by `diag(1, B)` and the chart values
by `diag(1, A B)`, `A p′ = p′`. The line values come from the identity `D′ ∘ Ψ = diag(1, B) D`
along `u ↦ (0, u, r)`, where `s′` is constant (`radial_plane_const_of_reading`), so `w′` is
constant and `pageB → 0` kills it. -/
theorem vertex_reading_lineVal_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ):
    ∃ N ∈ 𝓝 x₀, ∃ B : Causal.Flat.lorentz 2, N ⊆ ψ.source ∧
      (∃ c : ℝ, c ≠ 0 ∧ (B : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = c • (C'.pt : 𝕄)) ∧
      (Δ.hol = 1 ↔ Δ'.hol = 1) ∧
      (∀ z ∈ N, z ∈ (Δ.liftedSusp.kSuspStructure κ).sing →
        C'.lineVal κ (ψ z) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (C.lineVal κ z)) ∧
      (∀ z ∈ N, z ∉ (Δ.liftedSusp.kSuspStructure κ).sing →
        ∀ e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas, z ∈ e.source →
        ∀ e' ∈ (Δ'.liftedSusp.kSuspStructure κ).atlas, ψ z ∈ e'.source →
          ∃ A : Causal.Flat.lorentz 2, (A : 𝕄 ≃ₗ[ℝ] 𝕄) (C'.pt : 𝕄) = C'.pt ∧
            (e' (ψ z) : KAmb 2) = kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : KAmb 2))) := by
  obtain ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, -, -, hholiff, hax, -⟩ :=
    vertex_germ_rigidity_all κ Δ Δ' hx₀ hO hO' hψ
  set P : 𝕄 := ((C.pt : HS 2) : 𝕄)
  set P' : 𝕄 := ((C'.pt : HS 2) : 𝕄)
  -- `B p = c p′`, `c ≠ 0`
  have hBp : ∃ c : ℝ, c ≠ 0 ∧ (B : 𝕄 ≃ₗ[ℝ] 𝕄) P = c • P' := by
    have hne : (B : 𝕄 ≃ₗ[ℝ] 𝕄) P ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _)
    have hn : ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) P‖ ≠ 0 := norm_ne_zero_iff.2 hne
    rcases hax with h | h
    · have h2 := congrArg (fun σ : HS 2 => (σ : 𝕄)) h
      simp only [coe_hs_smul] at h2
      change ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) P‖⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄) P = P' at h2
      refine ⟨‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) P‖, hn, ?_⟩
      rw [← h2, smul_smul, mul_inv_cancel₀ hn, one_smul]
    · have h2 := congrArg (fun σ : HS 2 => (σ : 𝕄)) h
      simp only [coe_hs_smul, coe_neg_sphere] at h2
      change ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) P‖⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄) P = -P' at h2
      refine ⟨-‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) P‖, neg_ne_zero.2 hn, ?_⟩
      rw [neg_smul, ← smul_neg, ← h2, smul_smul, mul_inv_cancel₀ hn, one_smul]
  obtain ⟨c, hc0, hc⟩ := hBp
  set δN : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδN : 0 < δN := hδ
  set N := ψ.source ∩ Susp.ball δN
  have hN : N ∈ 𝓝 x₀ := inter_mem (ψ.open_source.mem_nhds hx₀)
    ((Susp.isOpen_ball δN).mem_nhds (Susp.O_subset_ball hδN hO))
  refine ⟨N, hN, B, inter_subset_left, ⟨c, hc0, hc⟩, hholiff, ?_, ?_⟩
  · intro z hz hzs
    have hzsrc : z ∈ ψ.source := hz.1
    by_cases hz0 : z ∈ (Susp.O : Set (Susp (BiSusp L)))
    · have e1 : z = x₀ := Susp.eq_of_mem_O hz0 hO
      subst e1
      unfold GammaLinkCircle.lineVal
      rw [pageA_of_mem_O hz0, pageA_of_mem_O hO', zero_smul, zero_smul,
        ← kStraight_lorentz κ B.2, map_zero]
    -- `z = [y, ρ]`, `y` a pole, `ρ > 0`
    rcases hzs with hz0' | ⟨⟨y, ρ⟩, ⟨hy, -⟩, rfl⟩
    · exact absurd hz0' hz0
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    have hρ : 0 < ρ := lt_of_le_of_ne bot_le fun h => hz0 (Susp.mk_mem_O.2 h.symm)
    have hρδ : (ρ : ℝ) < δ := hz.2
    change BiSusp.ht (BiSusp.mk σ t) = 0 ∨ BiSusp.ht (BiSusp.mk σ t) = Real.pi at hy
    rw [BiSusp.ht_mk] at hy
    set t₀ : ℝ := (t : ℝ)
    set r : ℝ := (ρ : ℝ)
    have hsin : Real.sin t₀ = 0 := by
      rcases hy with h | h <;> rw [h] <;> simp
    set F : Filter ℝ := 𝓝[Ioo 0 Real.pi] t₀
    haveI : F.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ioo Real.pi_pos.ne]; exact t.2)
    set f : ℝ → ℝ × ℝ × ℝ := fun u => (0, u, r)
    have hfc : Continuous f := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hfz : Δ.kPt (f t₀) = Susp.mk (BiSusp.mk σ t, ρ) := by
      show Susp.mk (BiSusp.mk (Δ.E 0) (projIcc 0 Real.pi Real.pi_pos.le t₀), r.toNNReal) = _
      rw [Real.toNNReal_coe, projIcc_val]
      congr 2
      rw [BiSusp.mk_eq_mk]
      rcases hy with h | h
      · exact Or.inr (Or.inl ⟨h, h⟩)
      · exact Or.inr (Or.inr ⟨h, h⟩)
    have hkt : Tendsto (fun u => Δ.kPt (f u)) F (𝓝 (Susp.mk (BiSusp.mk σ t, ρ))) := by
      rw [← hfz]
      exact ((Δ.continuous_kPt.comp hfc).tendsto t₀).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ u in F, f u ∈ vRegion δ :=
      eventually_nhdsWithin_of_forall fun u hu => ⟨hu.1, hu.2, NNReal.coe_pos.2 hρ, hρδ⟩
    have hψt := ((ψ.continuousAt hzsrc).tendsto).comp hkt
    haveI : CompactSpace L' := by obtain ⟨e⟩ := C'.isCircle; exact e.symm.compactSpace
    have hA := ((continuous_pageA (L := L')).tendsto _).comp hψt
    have hB := ((continuous_pageB (L := L')).tendsto _).comp hψt
    have hsing' : ψ (Susp.mk (BiSusp.mk σ t, ρ)) ∈ (Δ'.liftedSusp.kSuspStructure κ).sing :=
      (hψ.1 _ hzsrc).2 (Or.inr ⟨(BiSusp.mk σ t, ρ), ⟨by
        change BiSusp.ht (BiSusp.mk σ t) = 0 ∨ BiSusp.ht (BiSusp.mk σ t) = Real.pi
        rw [BiSusp.ht_mk]; exact hy, trivial⟩, rfl⟩)
    rw [Δ'.pageB_of_mem_sing hsing'] at hB
    set a : ℝ → ℝ := fun u => pageA (ψ (Δ.kPt (f u)))
    set b : ℝ → ℝ := fun u => pageB (ψ (Δ.kPt (f u)))
    set W : ℝ → 𝕄 := fun u => Δ'.vlift (Ψ (f u)).1
    set V : ℝ → 𝕄 := fun u => (B : 𝕄 ≃ₗ[ℝ] 𝕄) (r • arcVec C.pt (Δ.vlift 0) u)
    have hid : ∀ᶠ u in F, a u • P' + b u • W u = V u := by
      filter_upwards [hev] with u hu
      obtain ⟨-, ⟨h1, h2, h3⟩, hψe, hdev, -⟩ := hΨ (f u) hu
      have e1 := congrArg kStraightInv hdev
      rw [kStraightInv_kLin, kDev, kDev, kStraightInv_kStraight, kStraightInv_kStraight] at e1
      simp only [a, b, W, V, hψe]
      rw [← e1]
      show pageA (Susp.mk (BiSusp.mk (Δ'.E (Ψ (f u)).1) (projIcc 0 Real.pi Real.pi_pos.le
          (Ψ (f u)).2.1), (Ψ (f u)).2.2.toNNReal)) • P' + pageB (Susp.mk (BiSusp.mk
          (Δ'.E (Ψ (f u)).1) (projIcc 0 Real.pi Real.pi_pos.le (Ψ (f u)).2.1),
          (Ψ (f u)).2.2.toNNReal)) • Δ'.vlift (Ψ (f u)).1 = _
      rw [pageA_mk, pageB_mk, Real.coe_toNNReal _ h3.le, projIcc_of_mem _ ⟨h1.le, h2.le⟩, arcVec,
        smul_add, smul_smul, smul_smul]
    have hV : Tendsto V F (𝓝 ((r * Real.cos t₀) • (B : 𝕄 ≃ₗ[ℝ] 𝕄) P)) := by
      have hc : Continuous V := by
        refine (B : 𝕄 ≃ₗ[ℝ] 𝕄).toLinearMap.continuous_of_finiteDimensional.comp ?_
        exact continuous_const.smul ((Real.continuous_cos.smul continuous_const).add
          (Real.continuous_sin.smul continuous_const))
      have h := (hc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Ioo 0 Real.pi))
      convert h using 2
      simp only [V, arcVec, hsin, zero_smul, add_zero, map_smul, smul_smul]
      rfl
    -- the key equality `pageA (ψ z) p′ = r cos t₀ B p`
    have key : pageA (ψ (Susp.mk (BiSusp.mk σ t, ρ))) • P' = (r * Real.cos t₀) • (B : 𝕄 ≃ₗ[ℝ] 𝕄) P := by
      -- `s′` is constant along the segment `u ↦ (0, u, r)`, `u ∈ ]0, π[`
      -- (`radial_plane_const_of_reading`, `h = diag(1, B)`), so `W` is eventually constant
      have hmid : ((0 : ℝ), Real.pi / 2, r) ∈ vRegion δ :=
        ⟨by positivity, by linarith [Real.pi_pos], NNReal.coe_pos.2 hρ, hρδ⟩
      have h0B : ∃ c : ℝ, (((kLinGroup κ 2 B : kGroup κ 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2)).2 =
          c • P' :=
        ⟨0, by simp [kLinGroup, kBase]⟩
      have hpB : ∃ c : ℝ, (((kLinGroup κ 2 B : kGroup κ 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2)
          ((0 : ℝ), P)).2 = c • P' := ⟨c, hc⟩
      have hW : ∀ᶠ u in F, W u = Δ'.vlift (Ψ ((0 : ℝ), Real.pi / 2, r)).1 := by
        filter_upwards [hev] with u hu
        simp only [W]
        rw [radial_plane_const_of_reading κ Δ Δ' (h := kLinGroup κ 2 B) hΨc
          (fun x hx => ⟨(hΨ x hx).2.1, (hΨ x hx).2.2.2.1⟩) h0B hpB hu hmid rfl]
      have hbd : IsBoundedUnder (· ≤ ·) F (norm ∘ W) :=
        isBoundedUnder_of_eventually_le (a := ‖Δ'.vlift (Ψ ((0 : ℝ), Real.pi / 2, r)).1‖)
          (hW.mono fun u hu => by simp only [Function.comp_apply, hu, le_refl])
      have h0 := hB.zero_smul_isBoundedUnder_le hbd
      have hl := (hA.smul_const P').add h0
      rw [add_zero] at hl
      exact tendsto_nhds_unique hl (hV.congr' (hid.mono fun u hu => hu.symm))
    unfold GammaLinkCircle.lineVal
    rw [key, pageA_mk, ← kStraight_lorentz κ B.2, map_smul]
  · intro z hz hzs e he hze e' he' hze'
    obtain ⟨x, hx, rfl⟩ := Δ.exists_vRegion_kPt_eq hzs (δ := δ) hz.2
    obtain ⟨-, ⟨h1, h2, h3⟩, hψe, hdev, -⟩ := hΨ x hx
    obtain ⟨g, hg⟩ := Δ.kChart_kPt_eq he hx.1.le hx.2.1.le hx.2.2.1.le hze
    rw [hψe] at hze' ⊢
    obtain ⟨g', hg'⟩ := Δ'.kChart_kPt_eq he' h1.le h2.le h3.le hze'
    set A : Causal.Flat.lorentz 2 := (g' : Causal.Flat.lorentz 2) * B *
      (g : Causal.Flat.lorentz 2)⁻¹ * B⁻¹
    refine ⟨A, ?_, ?_⟩
    · have hBi : ((B⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) P' = c⁻¹ • P := by
        have : (B : 𝕄 ≃ₗ[ℝ] 𝕄) (c⁻¹ • P) = P' := by
          rw [map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [← this]
        exact LinearEquiv.symm_apply_apply _ _
      have hgi : (((g : Causal.Flat.lorentz 2)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) P = P := by
        have := (g⁻¹ : GammaP C.pt).2
        exact this
      have hg'p : ((g' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) P' = P' := g'.2
      show ((g' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((B : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((((g : Causal.Flat.lorentz 2)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (((B⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) P'))) = P'
      rw [hBi, map_smul, hgi, map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul, hg'p]
    · rw [hg', hdev, hg]
      ext <;> simp [A, kLin]

/-- **Line values at a vertex germ, for every pair of links** (every `κ`): a vertex germ
isomorphism `ψ` reads, on the singular line near the vertex, as the Lorentz element `diag(1, B)` of
`vertex_germ_rigidity_all`: `lineVal′ (ψ z) = diag(1, B) lineVal z`. -/
theorem vertex_lineVal_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ):
    ∃ N ∈ 𝓝 x₀, ∃ B : Causal.Flat.lorentz 2, N ⊆ ψ.source ∧
      ∀ z ∈ N, z ∈ (Δ.liftedSusp.kSuspStructure κ).sing →
        C'.lineVal κ (ψ z) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (C.lineVal κ z) := by
  obtain ⟨N, hN, B, hNs, -, -, h, -⟩ := vertex_reading_lineVal_all κ Δ Δ' hx₀ hO hO' hψ
  exact ⟨N, hN, B, hNs, h⟩

/-- **Germ independence at the vertex, for every pair of links** (every `κ`): a vertex germ
isomorphism carries the developed relations near the vertex. -/
theorem vertex_devTransfer_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ):
    ∃ N ∈ 𝓝 x₀, N ⊆ ψ.source ∧ DevTransfer κ Δ Δ' ψ N := by
  obtain ⟨N, hN, B, hNs, -, -, hline, hreg⟩ := vertex_reading_lineVal_all κ Δ Δ' hx₀ hO hO' hψ
  refine ⟨N, hN, hNs, ?_⟩
  -- every developed value at `ψ z` is `diag(1, A B)` of one at `z`, `A p′ = p′`; `A = 1` on the line
  have dec : ∀ z ∈ N, ∀ q', Δ'.IsDevVal κ (ψ z) q' → ∃ A : Causal.Flat.lorentz 2,
      (A : 𝕄 ≃ₗ[ℝ] 𝕄) (C'.pt : 𝕄) = C'.pt ∧ ∃ q, Δ.IsDevVal κ z q ∧
        q' = kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q) := by
    intro z hz q' hq'
    by_cases hzs : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing
    · have hs' := (hψ.1 z (hNs hz)).2 hzs
      rcases hq' with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd hs' h
      refine ⟨1, rfl, _, Or.inr ⟨hzs, rfl⟩, ?_⟩
      rw [hline z hz hzs]
      ext <;> simp [kLin]
    · have hs' : ψ z ∉ (Δ'.liftedSusp.kSuspStructure κ).sing := fun h => hzs ((hψ.1 z (hNs hz)).1 h)
      rcases hq' with ⟨-, e', he', hze', rfl⟩ | ⟨h, -⟩
      swap
      · exact absurd h hs'
      obtain ⟨e, he, hze⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hzs
      obtain ⟨A, hA, hAe⟩ := hreg z hz hzs e he hze e' he' hze'
      exact ⟨A, hA, _, Or.inl ⟨hzs, e, he, hze, rfl⟩, hAe⟩
  -- `diag(1, A)` fixes the line values of `e(𝔢(L′))` when `A p′ = p′`
  have hfix : ∀ (A : Causal.Flat.lorentz 2), (A : 𝕄 ≃ₗ[ℝ] 𝕄) (C'.pt : 𝕄) = C'.pt →
      ∀ y : Susp (BiSusp L'), kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (C'.lineVal κ y) = C'.lineVal κ y := by
    intro A hA y
    unfold GammaLinkCircle.lineVal
    rw [← kStraight_lorentz κ A.2, map_smul, hA]
  have hmul : ∀ (A : Causal.Flat.lorentz 2) (q : KAmb 2),
      ((kLinGroup κ 2 A * kLinGroup κ 2 B : kGroup κ 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) q =
        kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q) := fun A q => rfl
  intro R hR z₁ h₁ z₂ h₂ hor hrel q₁' q₂' hq₁' hq₂'
  obtain ⟨A₁, hA₁, q₁, hq₁, rfl⟩ := dec z₁ h₁ q₁' hq₁'
  obtain ⟨A₂, hA₂, q₂, hq₂, rfl⟩ := dec z₂ h₂ q₂' hq₂'
  have h := hrel q₁ q₂ hq₁ hq₂
  have hm₁ := (IsDevVal.mem Δ hq₁).1
  -- the line value is `lineVal′ (ψ z)`, fixed by both `diag(1, Aᵢ)`
  have hl : ∀ {z q} {A : Causal.Flat.lorentz 2}, z ∈ N →
      z ∈ (Δ.liftedSusp.kSuspStructure κ).sing → Δ.IsDevVal κ z q →
      kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q = C'.lineVal κ (ψ z) := by
    intro z q A hz hzs hq
    rcases hq with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact absurd hzs h
    · exact (hline z hz hzs).symm
  rcases hor with hs | hs
  · have e1 : kLin (A₁ : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q₁) =
        kLin (A₂ : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q₁) := by
      rw [hl (A := A₁) h₁ hs hq₁, hfix A₁ hA₁, hfix A₂ hA₂]
    rw [e1, ← hmul, ← hmul]
    exact (hR _ q₁ q₂ hm₁).2 h
  · have e2 : kLin (A₂ : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q₂) =
        kLin (A₁ : 𝕄 ≃ₗ[ℝ] 𝕄) (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) q₂) := by
      rw [hl (A := A₂) h₂ hs hq₂, hfix A₂ hA₂, hfix A₁ hA₁]
    rw [e2, ← hmul, ← hmul]
    exact (hR _ q₁ q₂ hm₁).2 h

/-- **Germ independence at every point of the line, for every pair of links** (every `κ`): an
isomorphism `ψ` of open subsets of `e(𝔢(L))` and `e(𝔢(L′))` carries the developed relations near
every singular point of its source (centred by the translations). -/
theorem devTransfer_of_isIso_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))}
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    {z : Susp (BiSusp L)}
    (hz : z ∈ ψ.source) (hzs : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    ∃ N ∈ 𝓝 z, N ⊆ ψ.source ∧ DevTransfer κ Δ Δ' ψ N := by
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty L' := C'.nonempty
  have hzs' := hzs
  rw [Δ.kSuspStructure_sing_eq κ] at hzs'
  obtain ⟨s, rfl⟩ := hzs'
  have hψs : ψ (singLine L s) ∈ (Δ'.liftedSusp.kSuspStructure κ).sing := (hψ.1 _ hz).2 hzs
  rw [Δ'.kSuspStructure_sing_eq κ] at hψs
  obtain ⟨s', hs'⟩ := hψs
  obtain ⟨hcs, hcO, hc⟩ := Δ.centrePH_spec κ s
  obtain ⟨hcs', hcO', hc'⟩ := Δ'.centrePH_spec κ s'
  set c := Δ.centrePH κ s
  set c' := Δ'.centrePH κ s'
  set χ := c.symm.trans (ψ.trans c')
  have hψc' : ψ (singLine L s) ∈ c'.source := hs' ▸ hcs'
  have hχs : c (singLine L s) ∈ χ.source := by
    simp only [χ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    rw [c.left_inv hcs]
    exact ⟨c.map_source hcs, hz, hψc'⟩
  have hχO : χ (c (singLine L s)) ∈ (Susp.O : Set (Susp (BiSusp L'))) := by
    simp only [χ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [c.left_inv hcs, ← hs']
    exact hcO'
  have hχ := hc.symm.trans (hψ.trans hc')
  obtain ⟨N₀, hN₀, hN₀s, hT⟩ := vertex_devTransfer_all κ Δ Δ' hχs hcO hχO hχ
  set N := c.source ∩ c ⁻¹' N₀ ∩ ψ.source ∩ ψ ⁻¹' c'.source
  have hN : N ∈ 𝓝 (singLine L s) :=
    inter_mem (inter_mem (inter_mem (c.open_source.mem_nhds hcs)
      ((c.continuousAt hcs).preimage_mem_nhds hN₀)) (ψ.open_source.mem_nhds hz))
      ((ψ.continuousAt hz).preimage_mem_nhds (c'.open_source.mem_nhds hψc'))
  refine ⟨N, hN, fun y hy => hy.1.2, ?_⟩
  have T1 : DevTransfer κ Δ Δ c c.source :=
    Δ.devTransfer_trMap (neg_one_lt_trTau κ _ s) (trTau_lt_one κ _ s) (kTrD_kTrMu_pos κ _ s)
  have T3 : DevTransfer κ Δ' Δ' c'.symm c'.target :=
    Δ'.devTransfer_trMap (μ := -kTrMu κ ((C'.pt : HS 2) : 𝕄) s') (neg_one_lt_trTau κ _ s')
      (trTau_lt_one κ _ s') (by rw [kTrD_neg]; exact kTrD_kTrMu_pos κ _ s')
  have hmap1 : MapsTo c N N₀ := fun y hy => hy.1.1.2
  have hmap2 : MapsTo χ N₀ c'.target := fun y hy => by
    have h := hN₀s hy
    simp only [χ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply] at h ⊢
    exact c'.map_source h.2.2
  have T := (T1.mono fun y hy => hy.1.1.1).comp hT hmap1 fun y hy hys => (hc.1 y hy.1.1.1).2 hys
  have T' := T.comp T3 (fun y hy => hmap2 (hmap1 hy))
    fun y hy hys => (hχ.1 _ (hN₀s (hmap1 hy))).2 ((hc.1 y hy.1.1.1).2 hys)
  refine T'.congr fun y hy => ?_
  simp only [χ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [c.left_inv hy.1.1.1, c'.left_inv hy.2]

end GammaLinkCircle.DevData

end Transfer

/-! ## 2. In a singular κ-spacetime, every local model -/

section Spacetime

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]
variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **A curve of record is read in every local model** (every `κ`, every invariant `R`, every `L`,
light-like parabolic lines included): if `φ` is an isomorphism of an open subset of `M` onto an
open subset of `e(𝔢(L))`, every curve of record of `M` with values in its source reads in `φ` as a
curve of the model. -/
theorem SingularChartStructure.IsIso.isCurve_model_all {A : SingularKStructure κ M} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M} (hγ : A.IsCurve R γ)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.source) : Δ.IsCurve κ R (φ ∘ γ) := by
  have hsing : ∀ s ∈ Icc (0 : ℝ) 1, (φ (γ s) ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔
      γ s ∈ A.sing) := fun s hs => hφ.1 _ (hS s hs)
  refine ⟨φ.continuousOn.comp hγ.1 hS, fun s hs hreg => ?_, fun s hs hline => ?_⟩
  · have hreg' : γ s ∉ A.sing := fun h => hreg ((hsing s hs).2 h)
    exact hφ.regClause hR hγ.1 hs (hS s hs) hreg' (hγ.2.1 s hs hreg')
  · -- the clause of record at `s`, read in some local model `φ′`
    have hsA : γ s ∈ A.sing := (hsing s hs).1 hline
    have hA : A.IsSingLinePoint (γ s) :=
      ⟨hsA, L, inferInstance, C, Δ, hφ.isSingLinePointVia (hS s hs) hsA⟩
    obtain ⟨L', _, C', Δ', φ', hφ', ε, hε, hsrc, hw⟩ := hγ.2.2 s hs hA
    -- `ψ = φ′⁻¹ ≫ φ` carries the developed relations near `φ′ (γ s)`
    set ψ := φ'.symm.trans φ
    have hψ := hφ'.symm.trans hφ
    have hs₀ : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
    have hz : φ' (γ s) ∈ ψ.source := by
      simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage]
      rw [φ'.left_inv (hsrc s hs₀)]
      exact ⟨φ'.map_source (hsrc s hs₀), hS s hs⟩
    have hzs : φ' (γ s) ∈ (Δ'.liftedSusp.kSuspStructure κ).sing := (hφ'.1 _ (hsrc s hs₀)).2 hsA
    obtain ⟨N, hN, -, hT⟩ := GammaLinkCircle.DevData.devTransfer_of_isIso_all κ Δ' Δ hψ hz hzs
    -- near `s`, the curve stays in `φ′⁻¹ N`
    have hcont : ContinuousWithinAt (fun u => φ' (γ u)) (Icc 0 1) s :=
      (φ'.continuousAt (hsrc s hs₀)).comp_continuousWithinAt (hγ.1 s hs)
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.preimage_mem_nhdsWithin hN)
    refine ⟨min ε ε₂, lt_min hε hε₂, fun s₁ hs₁ s₂ hs₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
    have hW : ∀ u ∈ parWin s (min ε ε₂), u ∈ parWin s ε ∧ φ' (γ u) ∈ N := fun u hu => by
      refine ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε₂], by linarith [hu.1.2, min_le_left ε ε₂]⟩,
        hu.2⟩, hball ⟨?_, hu.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1.1, min_le_right ε ε₂], by linarith [hu.1.2, min_le_right ε ε₂]⟩
    have hψe : ∀ u ∈ parWin s (min ε ε₂), ψ (φ' (γ u)) = φ (γ u) := fun u hu => by
      simp only [ψ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [φ'.left_inv (hsrc u (hW u hu).1)]
    have hor' : φ' (γ s₁) ∈ (Δ'.liftedSusp.kSuspStructure κ).sing ∨
        φ' (γ s₂) ∈ (Δ'.liftedSusp.kSuspStructure κ).sing := by
      simp only [Function.comp_apply] at hor
      rcases hor with h | h
      · exact Or.inl ((hφ'.1 _ (hsrc s₁ (hW s₁ hs₁).1)).2 ((hsing s₁ hs₁.2).1 h))
      · exact Or.inr ((hφ'.1 _ (hsrc s₂ (hW s₂ hs₂).1)).2 ((hsing s₂ hs₂.2).1 h))
    have hrel := hT R hR _ (hW s₁ hs₁).2 _ (hW s₂ hs₂).2 hor'
      (hw s₁ (hW s₁ hs₁).1 s₂ (hW s₂ hs₂).1 h12 (by
        rcases hor' with h | h
        · exact Or.inl ((hφ'.1 _ (hsrc s₁ (hW s₁ hs₁).1)).1 h)
        · exact Or.inr ((hφ'.1 _ (hsrc s₂ (hW s₂ hs₂).1)).1 h)))
    rw [hψe s₁ hs₁, hψe s₂ hs₂] at hrel
    exact hrel q₁ q₂ hq₁ hq₂

/-- **The local futures and pasts of `M` are those of every local model** (every `κ`, every
invariant `R`, every `L`): for `U` and `x` in the source of `φ`,
`φ(I^±_U(x)) = I^±_{φ(U)}(φ x)` computed in `e(𝔢(L))`. -/
theorem SingularChartStructure.IsIso.image_futIn_model_all {A : SingularKStructure κ M}
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {U : Set M} (hU : U ⊆ φ.source)
    {x : M} (hx : x ∈ φ.source) :
    φ '' A.FutIn R U x = Δ.FutIn κ R (φ '' U) (φ x) ∧
      φ '' A.PastIn R U x = Δ.PastIn κ R (φ '' U) (φ x) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fwd : ∀ {γ : ℝ → M}, A.IsCurve R γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) →
      Δ.IsCurve κ R (φ ∘ γ) ∧ ∀ s ∈ Icc (0 : ℝ) 1, (φ ∘ γ) s ∈ φ '' U := fun hγ hγU =>
    ⟨hφ.isCurve_model_all hR hγ fun s hs => hU (hγU s hs), fun s hs => ⟨_, hγU s hs, rfl⟩⟩
  have bwd : ∀ {γ' : ℝ → Susp (BiSusp L)}, Δ.IsCurve κ R γ' →
      (∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ φ '' U) →
      A.IsCurve R (φ.symm ∘ γ') ∧ ∀ s ∈ Icc (0 : ℝ) 1, (φ.symm ∘ γ') s ∈ U ∧
        φ ((φ.symm ∘ γ') s) = γ' s := fun {γ'} hγ' hγU => by
    have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ φ.target := fun s hs => by
      obtain ⟨u, hu, hue⟩ := hγU s hs
      rw [← hue]
      exact φ.map_source (hU hu)
    refine ⟨A.isCurve_of_model hφ hR hγ' hT, fun s hs => ?_⟩
    obtain ⟨u, hu, hue⟩ := hγU s hs
    have hinv : φ.symm (γ' s) = u := by rw [← hue]; exact φ.left_inv (hU hu)
    simp only [Function.comp_apply, hinv]
    exact ⟨hu, hue⟩
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨y, ⟨γ, hγ, hγU, hγ0, hγ1⟩, rfl⟩
    obtain ⟨c, hc⟩ := fwd hγ hγU
    exact ⟨φ ∘ γ, c, hc, by simp [hγ0], by simp [hγ1]⟩
  · rintro ⟨γ', hγ', hγU, hγ0, hγ1⟩
    obtain ⟨hγ, hs⟩ := bwd hγ' hγU
    refine ⟨(φ.symm ∘ γ') 1, ⟨_, hγ, fun s hs' => (hs s hs').1, ?_, rfl⟩,
      by rw [(hs 1 h1).2, hγ1]⟩
    exact φ.injOn (hU (hs 0 h0).1) hx (by rw [(hs 0 h0).2, hγ0])
  · rintro ⟨y, ⟨γ, hγ, hγU, hγ0, hγ1⟩, rfl⟩
    obtain ⟨c, hc⟩ := fwd hγ hγU
    exact ⟨φ ∘ γ, c, hc, by simp [hγ0], by simp [hγ1]⟩
  · rintro ⟨γ', hγ', hγU, hγ0, hγ1⟩
    obtain ⟨hγ, hs⟩ := bwd hγ' hγU
    refine ⟨(φ.symm ∘ γ') 0, ⟨_, hγ, fun s hs' => (hs s hs').1, rfl, ?_⟩,
      by rw [(hs 0 h0).2, hγ0]⟩
    exact φ.injOn (hU (hs 1 h1).1) hx (by rw [(hs 1 h1).2, hγ1])

/-- **Germ independence of the local models, with no hypothesis on either** (the reading of
record, DEC-213, DEC-263 (a) amended by DEC-264): two local models `φ`, `φ′` at a singular-line
point `x` read the same developed relations — every invariant `R`, so `KLe κ` and `KLt κ` — and, up
to one Lorentz element `diag(1, B)`, the same line values, on a neighbourhood of `x`. -/
theorem SingularChartStructure.germ_independence_all {A : SingularKStructure κ M} {x : M}
    {Δ : C.DevData} {Δ' : C'.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    {φ' : OpenPartialHomeomorph M (Susp (BiSusp L'))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    (hx' : x ∈ φ'.source) (hO' : φ' x ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hφ' : A.IsIso (Δ'.liftedSusp.kSuspStructure κ) φ'):
    ∃ V ∈ 𝓝 x, V ⊆ φ.source ∩ φ'.source ∧ ∃ B : Causal.Flat.lorentz 2,
      (∀ y ∈ V, y ∈ A.sing → C.lineVal κ (φ y) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (C'.lineVal κ (φ' y))) ∧
      ∀ R : KAmb 2 → KAmb 2 → Prop, IsKInvariant κ R → ∀ y₁ ∈ V, ∀ y₂ ∈ V,
        (y₁ ∈ A.sing ∨ y₂ ∈ A.sing) →
          (Δ'.DevRel κ R (φ' y₁) (φ' y₂) ↔ Δ.DevRel κ R (φ y₁) (φ y₂)) := by
  -- the vertex germ `ψ = φ′⁻¹ ≫ φ`, from `e(𝔢(L′))` to `e(𝔢(L))`, and its inverse `χ`
  set ψ := φ'.symm.trans φ
  have hψ := hφ'.symm.trans hφ
  have hψx : φ' x ∈ ψ.source := by
    simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    rw [φ'.left_inv hx']
    exact ⟨φ'.map_source hx', hx⟩
  have hψe : ∀ y ∈ φ'.source, ψ (φ' y) = φ y := fun y hy => by
    simp only [ψ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [φ'.left_inv hy]
  have hψO : ψ (φ' x) ∈ (Susp.O : Set (Susp (BiSusp L))) := by rw [hψe x hx']; exact hO
  set χ := φ.symm.trans φ'
  have hχ := hφ.symm.trans hφ'
  have hχx : φ x ∈ χ.source := by
    simp only [χ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    rw [φ.left_inv hx]
    exact ⟨φ.map_source hx, hx'⟩
  have hχe : ∀ y ∈ φ.source, χ (φ y) = φ' y := fun y hy => by
    simp only [χ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [φ.left_inv hy]
  have hχO : χ (φ x) ∈ (Susp.O : Set (Susp (BiSusp L'))) := by rw [hχe x hx]; exact hO'
  obtain ⟨N, hN, B, -, -, -, hline, -⟩ :=
    GammaLinkCircle.DevData.vertex_reading_lineVal_all κ Δ' Δ hψx hO' hψO hψ
  obtain ⟨N₁, hN₁, -, hT⟩ :=
    GammaLinkCircle.DevData.vertex_devTransfer_all κ Δ' Δ hψx hO' hψO hψ
  obtain ⟨N₂, hN₂, -, hT₂⟩ := GammaLinkCircle.DevData.vertex_devTransfer_all κ Δ Δ' hχx hO hχO hχ
  set V := φ.source ∩ φ'.source ∩ φ' ⁻¹' (N ∩ N₁) ∩ φ ⁻¹' N₂
  have hV : V ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem (φ.open_source.mem_nhds hx) (φ'.open_source.mem_nhds hx'))
      ((φ'.continuousAt hx').preimage_mem_nhds (inter_mem hN hN₁)))
      ((φ.continuousAt hx).preimage_mem_nhds hN₂)
  have hs : ∀ y ∈ V, (φ y ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔ y ∈ A.sing) :=
    fun y hy => hφ.1 y hy.1.1.1
  have hs' : ∀ y ∈ V, (φ' y ∈ (Δ'.liftedSusp.kSuspStructure κ).sing ↔ y ∈ A.sing) :=
    fun y hy => hφ'.1 y hy.1.1.2
  refine ⟨V, hV, fun y hy => ⟨hy.1.1.1, hy.1.1.2⟩, B, fun y hy hys => ?_,
    fun R hR y₁ h₁ y₂ h₂ hor => ⟨fun hrel => ?_, fun hrel => ?_⟩⟩
  · rw [← hψe y hy.1.1.2]
    exact hline (φ' y) hy.1.2.1 ((hs' y hy).2 hys)
  · have h := hT R hR _ h₁.1.2.2 _ h₂.1.2.2 (hor.imp (hs' y₁ h₁).2 (hs' y₂ h₂).2) hrel
    rwa [hψe y₁ h₁.1.1.2, hψe y₂ h₂.1.1.2] at h
  · have h := hT₂ R hR _ h₁.2 _ h₂.2 (hor.imp (hs y₁ h₁).2 (hs y₂ h₂).2) hrel
    rwa [hχe y₁ h₁.1.1.1, hχe y₂ h₂.1.1.1] at h

/-- **l.1040–1042 in an arbitrary singular AdS spacetime, `⊆`, every `L`**: for every local
model `φ` at `x` and every subset `U` of its source, the local future (past) of `x` in `U` lies in
`φ⁻¹(e(ℍ^±(𝔢(L))))`: the converse of `IsSingLinePointVia.image_subset`. -/
theorem SingularChartStructure.futIn_subset_of_vertex_all {A : SingularKStructure (-1) M} {x : M}
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    {U : Set M} (hU : U ⊆ φ.source) :
    A.FutIn (KLt (-1)) U x ⊆ U ∩ φ ⁻¹' suspCone (Δ.hypPart true) ∧
      A.PastIn (KLt (-1)) U x ⊆ U ∩ φ ⁻¹' suspCone (Δ.hypPart false) := by
  obtain ⟨hF, hP⟩ := hφ.image_futIn_model_all (isKInvariant_klt (-1)) hU hx
  refine ⟨fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · obtain ⟨γ, -, hγU, -, rfl⟩ := hy; exact hγU 1 ⟨zero_le_one, le_rfl⟩
  · have h1 : φ y ∈ Δ.FutIn (-1) (KLt (-1)) (φ '' U) (φ x) := hF ▸ mem_image_of_mem _ hy
    obtain ⟨γ, hγ, -, h0, h1⟩ := h1
    show φ y ∈ suspCone (Δ.hypPart true)
    rw [← Δ.chronFuture_vertex hO]
    exact ⟨γ, hγ, h0, h1⟩
  · obtain ⟨γ, -, hγU, rfl, -⟩ := hy; exact hγU 0 ⟨le_rfl, zero_le_one⟩
  · have h1 : φ y ∈ Δ.PastIn (-1) (KLt (-1)) (φ '' U) (φ x) := hP ▸ mem_image_of_mem _ hy
    obtain ⟨γ, hγ, -, h0, h1⟩ := h1
    show φ y ∈ suspCone (Δ.hypPart false)
    rw [← Δ.chronPast_vertex hO]
    exact ⟨γ, hγ, h0, h1⟩

/-- **l.1040–1042 in an arbitrary singular AdS spacetime, every `L`**: for every local model `φ`
at `x` and every small `ε`, in `U_ε = φ⁻¹{r < ε}` the local future of `x` is
`U_ε ∩ φ⁻¹(e(ℍ⁺(𝔢(L))))`, the local past `U_ε ∩ φ⁻¹(e(ℍ⁻(𝔢(L))))`. -/
theorem SingularChartStructure.futIn_ball_eq_all {A : SingularKStructure (-1) M} {x : M}
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ):
    ∃ ε₀ > 0, Susp.ball ε₀ ⊆ φ.target ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
          φ.source ∩ φ ⁻¹' (suspCone (Δ.hypPart true) ∩ Susp.ball ε) ∧
        A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
          φ.source ∩ φ ⁻¹' (suspCone (Δ.hypPart false) ∩ Susp.ball ε) := by
  obtain ⟨ε₀, hε₀, hball⟩ := Susp.exists_ball_subset_of_isOpen φ.open_target hO (φ.map_source hx)
  refine ⟨ε₀, hε₀, hball, fun ε hε hεε₀ => ?_⟩
  set U := φ.source ∩ φ ⁻¹' Susp.ball ε
  have hU : U ⊆ φ.source := inter_subset_left
  have hballε : Susp.ball ε ⊆ φ.target := (Susp.ball_mono hεε₀).trans hball
  obtain ⟨hsF, hsP⟩ := A.futIn_subset_of_vertex_all hx hO hφ hU
  -- the radial curves of the model, read back in `M`
  have radial : ∀ b : Bool, ∀ y ∈ φ.source, φ y ∈ suspCone (Δ.hypPart b) → φ y ∈ Susp.ball ε →
      ∃ γ, A.IsCurve (KLt (-1)) γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧
        γ (if b then 0 else 1) = x ∧ γ (if b then 1 else 0) = y := by
    intro b y hy hyc hyb
    obtain ⟨γ', hγ', h0, h1, hr⟩ := Δ.suspCone_subset_radial hO b hyc
    have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ Susp.ball ε := fun s hs =>
      lt_of_le_of_lt (hr s hs) hyb
    refine ⟨φ.symm ∘ γ', A.isCurve_of_model hφ (isKInvariant_klt _) hγ'
      (fun s hs => hballε (hT s hs)), fun s hs => ⟨φ.map_target (hballε (hT s hs)), ?_⟩, ?_, ?_⟩
    · show φ (φ.symm (γ' s)) ∈ Susp.ball ε
      rw [φ.right_inv (hballε (hT s hs))]; exact hT s hs
    · simp only [Function.comp_apply]; rw [h0, φ.left_inv hx]
    · simp only [Function.comp_apply]; rw [h1, φ.left_inv hy]
  refine ⟨Set.ext fun y => ⟨fun hy => ?_, fun ⟨hys, hyc, hyb⟩ => ?_⟩,
    Set.ext fun y => ⟨fun hy => ?_, fun ⟨hys, hyc, hyb⟩ => ?_⟩⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hsF hy
    exact ⟨h1, h3, h2⟩
  · obtain ⟨γ, hγ, hγU, h0, h1⟩ := radial true y hys hyc hyb
    exact ⟨γ, hγ, hγU, h0, h1⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hsP hy
    exact ⟨h1, h3, h2⟩
  · obtain ⟨γ, hγ, hγU, h0, h1⟩ := radial false y hys hyc hyb
    exact ⟨γ, hγ, hγU, h1, h0⟩

/-! ## 3. Instance -/

/-- **Instance of the light-like case** (the dispatch's, audit-demands-instance): the degree-2
cuspidal light-like `L` of `GX.vertex_germ_rigidity_all_flip` (`Q(p) = 0`, `ρ ≠ 1`; the same for
`L⁻ = C.antipode`), the vertex `x₀` of `e(𝔢(L))` with its two local models, the identity and the
flip `e(𝔢(L)) → e(𝔢(L⁻))`. The hypothesis `Q ≠ 0 ∨ ρ = 1` of `GX.BBS.FutPastConverse` fails for
both. Every `κ`: the two readings agree near `x₀` (line values up to one `diag(1, B)`, developed
relations for every invariant `R`). At `κ = −1`: in `e(𝔢(L))`, read through the flip,
`I^±_{U_ε}(x₀) = U_ε ∩ flip⁻¹(e(ℍ^±(𝔢(L⁻))))` for small `ε`. -/
theorem exists_germ_independence_flip_lightlike :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Δ.hol ≠ 1 ∧
      Causal.Flat.minkQ (C.antipode.pt : 𝕄) = 0 ∧ Δ.antipode.hol ≠ 1 ∧
      ∃ x₀ : Susp (BiSusp L), x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        suspCongr (BiSusp.flip (S := L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        (∀ κ : ℝ,
          (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.antipode.liftedSusp.kSuspStructure κ)
            (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph ∧
          ∃ V ∈ 𝓝 x₀, ∃ B : Causal.Flat.lorentz 2,
            (∀ y ∈ V, y ∈ (Δ.liftedSusp.kSuspStructure κ).sing →
              C.lineVal κ y = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄)
                (C.antipode.lineVal κ (suspCongr (BiSusp.flip (S := L)) y))) ∧
            ∀ R : KAmb 2 → KAmb 2 → Prop, IsKInvariant κ R → ∀ y₁ ∈ V, ∀ y₂ ∈ V,
              (y₁ ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∨
                y₂ ∈ (Δ.liftedSusp.kSuspStructure κ).sing) →
              (Δ.antipode.DevRel κ R (suspCongr (BiSusp.flip (S := L)) y₁)
                  (suspCongr (BiSusp.flip (S := L)) y₂) ↔ Δ.DevRel κ R y₁ y₂)) ∧
        ∃ ε₀ > 0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
          (Δ.liftedSusp.kSuspStructure (-1)).FutIn (KLt (-1))
              (suspCongr (BiSusp.flip (S := L)) ⁻¹' Susp.ball ε) x₀ =
            suspCongr (BiSusp.flip (S := L)) ⁻¹'
              (suspCone (Δ.antipode.hypPart true) ∩ Susp.ball ε) ∧
          (Δ.liftedSusp.kSuspStructure (-1)).PastIn (KLt (-1))
              (suspCongr (BiSusp.flip (S := L)) ⁻¹' Susp.ball ε) x₀ =
            suspCongr (BiSusp.flip (S := L)) ⁻¹'
              (suspCone (Δ.antipode.hypPart false) ∩ Susp.ball ε) := by
  obtain ⟨L, _, C, Δ, hQ, hhol, hQ', hhol', hall⟩ := vertex_germ_rigidity_all_flip
  refine ⟨L, inferInstance, C, Δ, hQ, hhol, hQ', hhol', ?_⟩
  obtain ⟨σ⟩ := C.nonempty
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩, 0)
  have hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  have hO' : suspCongr (BiSusp.flip (S := L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) :=
    Susp.mk_mem_O.2 rfl
  refine ⟨x₀, hx₀, hO', fun κ => ?_, ?_⟩
  · have hF := Δ.isLiftedIso_flip.kSusp_isIso_congr κ
    obtain ⟨V, hV, -, B, hl, hr⟩ := (Δ.liftedSusp.kSuspStructure κ).germ_independence_all
      (φ := OpenPartialHomeomorph.refl _) (x := x₀) trivial hx₀
      (Δ.liftedSusp.kSuspStructure κ).isIso_refl (by simp) hO' hF
    exact ⟨hF, V, hV, B, hl, hr⟩
  · have hF := Δ.isLiftedIso_flip.kSusp_isIso_congr (-1)
    obtain ⟨ε₀, hε₀, -, h⟩ := (Δ.liftedSusp.kSuspStructure (-1)).futIn_ball_eq_all
      (φ := (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph) (x := x₀) (by simp) hO' hF
    refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
    obtain ⟨h1, h2⟩ := h ε hε hεε₀
    simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter,
      Homeomorph.toOpenPartialHomeomorph_apply] at h1 h2
    exact ⟨h1, h2⟩

end Spacetime

end GX
