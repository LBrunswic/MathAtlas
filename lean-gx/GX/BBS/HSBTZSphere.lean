import GX.BBS.HSCausal
import GX.BBS.PositiveEvery
import GX.BBS.HSIsotropicFoliation

/-!
# BBS, research: the BTZ-like `(Γ_p, ℓ(p))`-circles occur at every `p ∈ dS²`, and the suspension `𝔢(L)` of each is a causal positive singular HS-sphere with exactly the two singular points `p̄, −p̄`

Target `T-bbs-btz-hs-sphere` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N51 § 2).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`. Imports strict `GX.BBS` modules only
(`HSCausal`, `PositiveEvery`, `HSIsotropicFoliation`; no `Causal.*`, DEC-33).

No label is marked. `bbsthm:thierry` (2) (l.2184–2185) is not stated: the case predicates (de Sitter
regions, discs) do not exist yet (T-bbs-hs-regions, T-bbs-thierry-cases); this file is the instance
that T-bbs-thierry-realised states once they do. It closes HSClassification SCOPE (a) for the
BTZ-like types (« that the BTZ-like [...] types occur »); the cuspidal and extreme BTZ-like types
remain open there.

> If $I=i^+(\ell(p))$, then $L=i^+(L)$ and $i^-(L)=\emptyset$. The singularity is then called a
> \textit{BTZ-like past singularity}. If $I=i^-(\ell(p))$, then $L=i^-(L)$ and $i^+(L)=\emptyset$.
> The singularity is then called a \textit{BTZ-like future singularity}. (l.872–876)

> \textit{Interaction of black holes or white holes: } There is no past or no future hyperbolic
> region, and every de Sitter region is a either a disk containing a unique BTZ-like singularity,
> or a disk with an extreme BTZ-like singularity removed. (l.2184–2185)

> Consider the HS-surface $\Sigma_{m}$ associated to the BTZ black hole $\mathcal{B}_{m}$. (l.2234)

## Main declarations (all proved, 0 `sorry`)

* **A lifted circle through every non-null direction.** `GX.exists_isLiftedDev_mem_image`: at
  `p ∈ dS²`, for every direction `σ ∈ ℓ(p)` with `Q(π_p σ) ≠ 0`, a `(Γ_p, ℓ(p))`-circle at `p` with
  an oriented lifted developing pair `(D, f)`, `f` hyperbolic with a fixed point, whose developed
  image contains `σ`: Misner's construction (`GX.exists_misner`) with `σ` in place of a space-like
  direction (the quotient of the component of `{x < f x}` through a lift of `σ`,
  `GX.exists_gammaLinkCircle_quotient_of_lt_apply`).
* **The BTZ-like types occur.** `GX.exists_hasType_btzPast`, `GX.exists_hasType_btzFuture`,
  `GX.exists_hasType_btz`: with `σ` future (resp. past) time-like, the degree-`0` trichotomy
  `GX.GammaLinkCircle.IsLiftedDev.spacelike_degree_zero` leaves only `I = i⁺(ℓ(p))`
  (resp. `i⁻(ℓ(p))`).
* **The BTZ-like HS-sphere.** For every circle `C` of type `.btzPast` or `.btzFuture` and every
  developing data `Δ`: `GX.GammaLinkCircle.DevData.btz_isCausal` (no singularity of degree `≥ 4`,
  no CCC: `GX.GammaLinkCircle.isCausalLine_iff`), `…btz_isPositive` (`GX.GammaLinkCircle.isPositive_of_fixed`,
  `GX.GammaLinkCircle.DevData.isPositive_iff`), `…btz_isPositiveGlue` (the paper's convention,
  DEC-232; `GX.GammaLinkCircle.DevData.isPositiveGlue_iff`), and the assembly `…btz_hsSphere`:
  `IsSingularHSSurface`, `BiSusp L ≃ₜ 𝕊²`, causal, positive in both readings, `sing = {p̄, −p̄}`,
  the link at `p̄`
  of the type of `C` and the link at `−p̄` of the same type (`LinkType.antipode` fixes both).
* **Instance.** `GX.exists_btz_hsSphere_isoBasePt`: at `p₀ = isoBasePt` both types, each with
  developing data, its suspension a causal positive singular HS-sphere with two singular points.

## Hypothesis checklist

| N51 § 2 / BBS | here |
|---|---|
| `p ∈ dS²` | ✓ carried (`HS.piece 2 .deSitter`) |
| « BTZ-like past / future » (l.872–876) | ✓ `LinkType.btzPast` / `.btzFuture`, `GammaLinkCircle.HasType` (HSClassification) |
| « every `Δ` » | ✓ the sphere statements hold for every `Δ : C.DevData`; one exists (`nonempty_devData`) |
| « causal » (`bbsdef:Hcausal`) | ✓ `SingularHSStructure.IsCausal` (HSCausal) |
| « positive » | ✓ both readings: `SingularHSStructure.IsPositive` (library) and `…IsPositiveGlue` (the paper's convention, DEC-232) |
| « sphere » | ✓ `Nonempty (BiSusp L ≃ₜ Sph2)` through `suspHomeomorph` and `hs2HomeomorphSph2` |

## SCOPE (disclosed)

* **(a)** The identification of `𝔢(L)`, `L` of type `.btzFuture`, with the paper's
  `Σ_m = U/⟨γ₀⟩ ∪ {p̄, −p̄}` (l.2234–2242) is not in this file: `GX.PrintedCut.sigma_eq` (`GX.BBS.WhiteBlackCut`); the target asks for « the BTZ-like
  HS-sphere ».
* **(b)** `bbsthm:thierry` (2) is not stated (no de Sitter region of a singular HS-surface yet).
* **(c)** The cuspidal and extreme BTZ-like types (light-like, degree `0`) are not shown to occur
  here.
* **(d)** `exists_isLiftedDev_mem_image` returns the circle as `GammaLinkCircle.mk p cs hcs hL`
  (its point is `p` by definition, so `σ : Link p` lies in its link); the existence statements
  repackage it with `C.pt = p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A lifted circle through a given non-null direction -/

/-- **A degree-`0` `(Γ_p, ℓ(p))`-circle through a given non-null direction**: at `p ∈ dS²`, for
every `σ ∈ ℓ(p)` with `Q(π_p σ) ≠ 0` there is a circle at `p` with an oriented lifted developing
pair `(D, f)`, `f` hyperbolic with a fixed point, whose developed image contains `σ`. Misner's
construction (`GX.exists_misner`) through a lift of `σ`. -/
theorem exists_isLiftedDev_mem_image {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {σ : Link p}
    (hσ : Causal.Flat.minkQ (dsProj p σ) ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L)
      (θ : TpHS p ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
        IsOrientedTangent p θ ∧ (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D f ∧
        GTilde.IsHyperbolic f ∧ (∃ x, f x = x) ∧ σ ∈ linkCover p θ '' range D := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
  obtain ⟨A, g, hA1, hg, hfix, hh⟩ := exists_gammaP_lift_fixed hp θ
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective p θ σ
  have main : ∀ (ρ : GammaP p) (f : GTilde),
      (∀ t, linkCover p θ (f t) = ρ • linkCover p θ t) → (∃ x, f x = x) →
      GTilde.IsHyperbolic f → t₀ < f t₀ →
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L)
        (θ' : TpHS p ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f' : GTilde),
          IsOrientedTangent p θ' ∧ (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ' E D f' ∧
          GTilde.IsHyperbolic f' ∧ (∃ x, f' x = x) ∧ σ ∈ linkCover p θ' '' range D := by
    intro ρ f hf hfix' hh' hlt
    obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψr, hψf, hdev⟩ :=
      exists_gammaLinkCircle_quotient_of_lt_apply p (isCoveringMap_linkCover p θ).isLocalHomeomorph
        hlt hf
    refine ⟨L, inferInstance, cs, hcs, hL, θ, E, ψ, f, hθ, ⟨hE, hψc, hψm, hdev, hψf⟩, hh',
      hfix', t₀, ?_, ht₀⟩
    rw [hψr]
    exact mem_connectedComponentIn (show t₀ ∈ {x : ℝ | x < f x} from hlt)
  have hne : g t₀ ≠ t₀ := fun h => hσ (ht₀ ▸ (fixed_iff_null hp hA1 hg hfix t₀).1 h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine main A⁻¹ g⁻¹ (fun t => ?_) ?_ ?_ ?_
    · have := hg (g⁻¹ t)
      rw [GTilde.apply_inv_apply] at this
      rw [this, inv_smul_smul]
    · obtain ⟨x, hx⟩ := hfix
      refine ⟨x, ?_⟩
      conv_lhs => rw [← hx]
      exact GTilde.inv_apply_apply g x
    · unfold GTilde.IsHyperbolic PSL2.IsHyperbolic
      rw [map_inv, GTilde.trSq_inv]
      exact hh
    · have := (GTilde.strictMono g⁻¹) hlt
      rwa [GTilde.inv_apply_apply] at this
  · exact main A g hg hfix hh hlt

/-! ## 2. The BTZ-like types occur -/

/-- **A BTZ-like past singularity at every `p ∈ dS²`** (l.872–874): a circle `L` at `p` with
`I = i⁺(ℓ(p))`. -/
theorem exists_hasType_btzPast {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType .btzPast := by
  have hr := HS.region_eq_of_mem hp
  obtain ⟨σ, hσ⟩ := (isConnected_dsFutureDirs hp).nonempty
  have hσP : σ ∈ iPlus p := by rw [iPlus_of_deSitter hp]; exact hσ
  have hσ0 : Causal.Flat.minkQ (dsProj p σ) ≠ 0 :=
    (minkQ_neg_of_timelike (Or.inl hσ)).ne
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, hθ, h, hh, hfix, hmem⟩ :=
    exists_isLiftedDev_mem_image hp hσ0
  have himg : linkCover p θ '' range D = iPlus p := by
    rcases GammaLinkCircle.IsLiftedDev.spacelike_degree_zero (C := ⟨p, cs, hcs, hL⟩) hθ h hp hh
        hfix with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
    · exact hi
    · have hσM : σ ∈ iMinus p := by
        have := hmem; rw [show linkCover p θ '' range D = iMinus p from hi] at this; exact this
      exact (iPlus_not_iMinus_ds hr σ hσP hσM).elim
    · exact (iPlus_not_spacelike_ds hr σ hσP (hi hmem)).elim
  exact ⟨L, inferInstance, ⟨p, cs, hcs, hL⟩, rfl, θ, hθ, E, D, f, h, hr, hh, hfix, himg⟩

/-- **A BTZ-like future singularity at every `p ∈ dS²`** (l.875–876): a circle `L` at `p` with
`I = i⁻(ℓ(p))`. -/
theorem exists_hasType_btzFuture {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType .btzFuture := by
  have hr := HS.region_eq_of_mem hp
  obtain ⟨σ, hσ⟩ := (isConnected_dsPastDirs hp).nonempty
  have hσM : σ ∈ iMinus p := by rw [iMinus_of_deSitter hp]; exact hσ
  have hσ0 : Causal.Flat.minkQ (dsProj p σ) ≠ 0 :=
    (minkQ_neg_of_timelike (Or.inr hσ)).ne
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, hθ, h, hh, hfix, hmem⟩ :=
    exists_isLiftedDev_mem_image hp hσ0
  have himg : linkCover p θ '' range D = iMinus p := by
    rcases GammaLinkCircle.IsLiftedDev.spacelike_degree_zero (C := ⟨p, cs, hcs, hL⟩) hθ h hp hh
        hfix with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
    · have hσP : σ ∈ iPlus p := by
        have := hmem; rw [show linkCover p θ '' range D = iPlus p from hi] at this; exact this
      exact (iPlus_not_iMinus_ds hr σ hσP hσM).elim
    · exact hi
    · exact (iMinus_not_spacelike_ds hr σ hσM (hi hmem)).elim
  exact ⟨L, inferInstance, ⟨p, cs, hcs, hL⟩, rfl, θ, hθ, E, D, f, h, hr, hh, hfix, himg⟩

/-- **Both BTZ-like types occur at every `p ∈ dS²`** (HSClassification SCOPE (a), BTZ-like half). -/
theorem exists_hasType_btz {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType .btzPast) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType .btzFuture) :=
  ⟨exists_hasType_btzPast hp, exists_hasType_btzFuture hp⟩

/-! ## 3. The BTZ-like HS-sphere -/

namespace GammaLinkCircle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A BTZ-like type at `p` puts `p` in `dS²` and gives an oriented lifted pair whose holonomy
fixes a point. -/
theorem btz_data (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    C.pt ∈ HS.piece 2 .deSitter ∧ ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
      IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D f ∧ ∃ x, f x = x := by
  rcases hC with ⟨θ, hθ, E, D, f, h, hr, -, hfix, -⟩ | ⟨θ, hθ, E, D, f, h, hr, -, hfix, -⟩ <;>
    exact ⟨HS.mem_piece_iff_region.2 hr, θ, E, D, f, hθ, h, hfix⟩

/-- **A BTZ-like circle is positive** (its clauses are vacuous: `p ∈ dS²` and degree `0`). -/
theorem btz_isPositive (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    C.IsPositive := by
  obtain ⟨hp, θ, E, D, f, hθ, h, hfix⟩ := btz_data hC
  exact isPositive_of_fixed (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from hp).le hθ h hfix

/-- **A BTZ-like circle is positive in the paper's convention** (`IsPositiveGlue`, DEC-232; its
clauses are vacuous as well). -/
theorem btz_isPositiveGlue (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    C.IsPositiveGlue := by
  obtain ⟨hp, θ, E, D, f, hθ, h, hfix⟩ := btz_data hC
  have hq : (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  refine ⟨fun h' => absurd h' (not_lt.2 hq.le), fun _ θ' hθ' E' D' f' h' k g hg hfg hk => ?_,
    fun h' => absurd h' hq.ne'⟩
  exact (GTilde.degree_clash (h.fixed_of_fixed hθ hfix hθ' h') (by omega) hfg hg).elim

/-- **A BTZ-like singular line is causal**: neither Misner nor of degree `≥ 4`. -/
theorem btz_isCausalLine (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    C.IsCausalLine := by
  refine isCausalLine_iff.2 ⟨fun hm => ?_, fun hd => ?_⟩ <;>
  · rcases hC with hC | hC <;> rw [hasType_iff.1 hC] at * <;>
      first | exact absurd hm (by decide) | exact hd

namespace DevData

/-- **The suspension of a BTZ-like circle is causal**, for every developing data. -/
theorem btz_isCausal (Δ : C.DevData) (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    Δ.suspStructure.IsCausal :=
  btz_isCausalLine hC Δ

/-- **The suspension of a BTZ-like circle is positive**, for every developing data. -/
theorem btz_isPositive (Δ : C.DevData) (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    Δ.suspStructure.IsPositive :=
  (Δ.isPositive_iff).2 (GammaLinkCircle.btz_isPositive hC)

/-- **The suspension of a BTZ-like circle is positive in the paper's convention** (DEC-232), for
every developing data. -/
theorem btz_isPositiveGlue (Δ : C.DevData) (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    Δ.suspStructure.IsPositiveGlue :=
  (Δ.isPositiveGlue_iff).2 (GammaLinkCircle.btz_isPositiveGlue hC)

/-- **The BTZ-like HS-sphere** (N51 § 2; the paper's `Σ_m`, l.2234, up to the identification of
SCOPE (a)): for a circle `C` of type `t ∈ {btzPast, btzFuture}` and every developing data `Δ`,
`𝔢(L)` is a singular HS-surface homeomorphic to `𝕊²`, causal and positive, whose singular set is
the two apices `p̄, −p̄`; the link at `p̄` is `C`, of type `t`, and the link at `−p̄` is
`C.antipode`, of the same type `t`. -/
theorem btz_hsSphere (Δ : C.DevData) {t : LinkType} (ht : t = .btzPast ∨ t = .btzFuture)
    (hC : C.HasType t) :
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
      Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧
      Δ.suspStructure.IsApexLink (@BiSusp.south L C.nonempty) C.antipode ∧
      C.HasType t ∧ C.antipode.HasType t := by
  haveI := C.nonempty
  have hC' : C.HasType .btzPast ∨ C.HasType .btzFuture := by
    rcases ht with rfl | rfl
    · exact Or.inl hC
    · exact Or.inr hC
  have hanti : t.antipode = t := by rcases ht with rfl | rfl <;> rfl
  exact ⟨Δ.isSingularHSSurface, ⟨C.suspHomeomorph.trans hs2HomeomorphSph2⟩, Δ.btz_isCausal hC',
    Δ.btz_isPositive hC', Δ.btz_isPositiveGlue hC', BiSusp.poles_eq, Δ.isApexLink_north, Δ.isApexLink_south, hC,
    hanti ▸ hC.antipode⟩

end DevData

end GammaLinkCircle

/-! ## 4. The instance -/

/-- **Both BTZ-like HS-spheres at `p₀ = isoBasePt`**: for each `t ∈ {btzPast, btzFuture}`, a circle
`C` at `p₀` of type `t`, with developing data `Δ`, whose suspension is a causal positive singular
HS-surface homeomorphic to `𝕊²` with exactly the two singular points `p̄, −p̄`. -/
theorem exists_btz_hsSphere_isoBasePt (t : LinkType) (ht : t = .btzPast ∨ t = .btzFuture) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType t ∧
      IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} := by
  obtain ⟨L, _, C, hCp, hC⟩ : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType t := by
    rcases ht with rfl | rfl
    · exact exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
    · exact exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h1, h2, h3, h4, h4', h5, -⟩ := Δ.btz_hsSphere ht hC
  exact ⟨L, inferInstance, C, Δ, hCp, hC, h1, h2, h3, h4, h4', h5⟩

end GX
