import GX.BTZ.SurjConstruct
import GX.BTZ.DeformationSpace

/-!
# btz § 4 and § 6: the holonomy is a bijection from the deformation space onto the classes of admissible representations

Targets `T-btz-hol-map`, `T-btz-surjective`, `T-btz-headline` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. 0 `sorry`, standard axioms.

* **`btzprop:hol_map`** — l.1172–1176: `btzprop_hol_map`.
* **`btzprop:surjective`** — l.1250–1253: `btzprop_surjective`, the orientation fixed (first clause).
* **`btzthm:princ`** — l.1648, **`btzthm:princ_intro`** — l.291, the same sentence: `btzthm_princ`, the orientation fixed (first clause), with « `s ≥ 1` » added (DEC-394).

The reading of the two spaces is DEC-393.

> The deformation space of globally hyperbolic Cauchy-maximal `𝔼₀`-manifolds homeomorphic to `Σ × ℝ` with exactly `s` marked singular lines can be identified
> to the tangent bundle of the Teichmüller space of `Σ*`. (l.291, l.1648)
>
> The holonomy of a globally hyperbolic Cauchy-compact `𝔼₀`-manifold is admissible and the map `M_{g,s}(𝔼₀) → T𝒯_{g,s}` (`Hol ∘ Reg`) is well defined. (l.1172)
>
> The holonomy map `M_{g,s}(𝔼₀) → T𝒯_{g,s}` is surjective. (l.1250)

* `btzprop_hol_map`, `btzprop_surjective`, `btzthm_princ`: the three statements; the last two have the form with the orientation of `Σ*` fixed (the direct parts) and the
  form with it free.
* `MarkedMfd.exists_product`: the manifolds of the deformation space are `Σ × ℝ` with the lines `{q_j} × ℝ`.
* `exists_markedMfd_zero_three`: an instance, `(g, s) = (0, 3)`, with a linear holonomy. For `(1, 1)`, the marked manifolds over one class of linear parts, in bijection with `ℝ²`:
  `GX.TorusInstance.bijOn_pt` (`GX/BTZ/TorusInstance.lean`).

## Hypothesis checklist

| the text | here |
|---|---|
| « deformation space » | ⚠ definition: `DefSpace g s`, the marked manifolds up to isomorphism; its choices are in the table of `DeformationSpace.lean` |
| homeomorphic to `Σ × ℝ`, exactly `s` marked singular lines | ✓ `MarkedMfd.exists_product`; that the genus of `Σ` is `g` is by hand |
| « Cauchy-compact » | ⚠ a field of `MarkedMfd`; l.184, l.313 and l.1124 say it, l.291 and l.1648 do not. By hand it follows from `Σ × ℝ`, `Σ` closed, a smooth Cauchy surface (l.227) being granted |
| an orientation of `Σ*` (not named) | ⚠ fixed in the first clauses: each `cⱼ` goes once around its line in the direct sense (DEC-393). In Lean the holonomy `ρ(cⱼ)` is then conjugate to `θ ↦ θ − 2π`, the reverse of l.1242, because of the order of the products in `π₁`: a convention. The second clauses leave it free |
| `T𝒯_{g,s}` | ⚠ the direct classes of admissible representations under `Isom₀(𝕄)` (DEC-393); all the classes in the second clauses. That this is the tangent bundle is cited (Goldman, Troyanov–Hulin), as at l.1166; it is not a hypothesis and not a theorem here |
| « can be identified » | ⚠ a bijection, the holonomy, as in the proof (l.1652–1655); no topology |
| `2 − 2g − s < 0` | ✓ |
| `s = 0` | allowed in `btzprop_hol_map`: there is no `cⱼ`, the direct part is everything, and the two orientations are together. Excluded in `btzprop_surjective`, as at l.1181; ⚠ excluded in `btzthm_princ`, where l.291 and l.1648 allow it: « `s ≥ 1` » is added by the author (DEC-394). By hand the holonomy is then not injective (on representatives, for one closed surface, `GX.CocompactFuchsian.hol_not_injective`) |

## SCOPE (disclosed)

* Teichmüller space, its tangent bundle and `btzprop:mr_mr` (l.1166) are not in Lean. No topology is put on the two sets.
* With the orientation left free the two sets are, by hand, two copies of what the text names: the second clause of `btzthm_princ` is not the sentence of l.1648 to the letter.
* The proof of the surjectivity is not the text's: no triangulation (`SurjConstruct.lean`). Barbot's Remark 4.19 (l.1653) is not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Function

namespace DeformationSpace

open EGeZeroBridge E0Class BTZAdm HolonomyPrinted

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

variable {g s : ℕ}

/-! ## 1. The marked manifolds are `Σ × ℝ` -/

/-- **« homeomorphic to `Σ × ℝ` with exactly `s` marked singular lines »** (l.291): a marked manifold `X` has a compact connected Cauchy surface `Σ`, smooth, space-like at
its regular points, and a homeomorphism `ψ : Σ × ℝ ≅ X`, the inclusion on `Σ × {0}`, for which the `j`-th line is `{q_j} × ℝ`, the `q_j` being `s` distinct points and there being no
other singular point; `Σ ∖ {q_1, …, q_s}` has the `π₁` of the surface of genus `g` with `s` punctures. -/
theorem MarkedMfd.exists_product (X : MarkedMfd g s) : ∃ Sig : Set X.carrier, CuspCauchy.IsSmoothCauchySurface X.C Sig ∧ EGeZeroAddParam.IsSurface (⊤ : ℕ∞) Sig ∧
    IsCompact Sig ∧ IsConnected Sig ∧ ∃ (ψ : Sig × ℝ ≃ₜ X.carrier) (q : Fin s → Sig), (∀ x, ψ (x, 0) = x) ∧ Injective q ∧
      (∀ j, (X.marking.line j).1 = ψ '' ({q j} ×ˢ univ)) ∧ Sing 𝐆 𝐗 X.carrier = ψ '' (range q ×ˢ univ) ∧
        ∀ c : ((range q)ᶜ : Set Sig), Nonempty (SurfaceGroup g s ≃* FundamentalGroup ((range q)ᶜ : Set Sig) c) := by
  obtain ⟨Sig, h1, h2, h3⟩ := X.cauchyCompact
  obtain ⟨h4, h5⟩ := SurjConstruct.exists_product_of_marking X.isSpacetime X.globallyHyperbolic h1.cauchy X.marking
  exact ⟨Sig, h1, h2, h3, h4, h5⟩

/-! ## 2. The three statements -/

variable (hgs : 0 < 2 * (g : ℤ) - 2 + s)

/-- **`Hol ∘ Reg` is well defined** (l.1172–1176). The holonomy of a marked, connected, globally hyperbolic, Cauchy-compact `𝔼₀`-manifold, Cauchy-maximal or not, is admissible;
there is one and only one map from the deformation space to the classes of admissible representations that sends the class of `X` to that of each holonomy of `X`; it is `hol`,
and it sends the direct part to the direct part. `s = 0` is allowed. -/
theorem btzprop_hol_map :
    (∀ {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [T2Space M] [ConnectedSpace M] {C : Causal.Causality M}, IsSpacetime C → BTZType.IsEManifold M {0} →
      C.GloballyHyperbolic → CuspCauchy.IsCauchyCompact C → ∀ {x₀ : regOpens M} {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗}
        {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}, Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ → ∀ μ : Marking M g s x₀,
          IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom)) ∧
    (∃! H : DefSpace g s → AdmClass g s, ∀ (X : MarkedMfd g s) (ρ : SurfaceGroup g s →* 𝐆) (h : IsAdmissible ρ), X.IsHol ρ → H (.mk X) = .mk ρ h) ∧
    (∀ (X : MarkedMfd g s) (ρ : SurfaceGroup g s →* 𝐆) (h : IsAdmissible ρ), X.IsHol ρ → hol hgs (.mk X) = .mk ρ h) ∧
    MapsTo (hol hgs) {x : DefSpace g s | x.IsDirect} {a | a.IsDirect} := by
  have h1 : ∀ (X : MarkedMfd g s) (ρ : SurfaceGroup g s →* 𝐆) (h : IsAdmissible ρ), X.IsHol ρ → hol hgs (.mk X) = .mk ρ h := fun X ρ h => (hol_mk_eq_iff hgs).2
  refine ⟨fun hC hM hG hK _ _ _ hp μ => isAdmissible_holonomy_printed hC hM hG hK hgs hp μ, ⟨hol hgs, h1, fun H hH => funext fun x => ?_⟩, h1,
    fun x hx => (isDirect_hol_iff hgs x).2 hx⟩
  obtain ⟨X, rfl⟩ := x.exists_mk
  obtain ⟨ρ, h⟩ := X.exists_isHol
  exact (hH X ρ (h.isAdmissible hgs) h).trans (h1 X ρ _ h).symm

/-- **`Hol ∘ Reg` is surjective** (l.1250–1253), `s ≥ 1` as at l.1181: onto the direct classes from the direct part, and onto all the classes. -/
theorem btzprop_surjective (hs : 0 < s) :
    SurjOn (hol hgs) {x : DefSpace g s | x.IsDirect} {a | a.IsDirect} ∧ Surjective (hol (g := g) hgs) := by
  have h : Surjective (hol (g := g) hgs) := (hol_surjective_iff hgs).2 fun ρ h => SurjConstruct.exists_realization hgs hs h
  exact ⟨(bijective_of_surjective hgs hs h).2.1.surjOn, h⟩

/-- **The main theorem** (l.291, l.1648), `s ≥ 1`, `2 − 2g − s < 0`: `Hol ∘ Reg` is a bijection from the deformation space onto the classes of admissible representations, the
orientation of `Σ*` being fixed (first clause) or left free (second). -/
theorem btzthm_princ (hs : 0 < s) :
    BijOn (hol hgs) {x : DefSpace g s | x.IsDirect} {a | a.IsDirect} ∧ Bijective (hol (g := g) hgs) :=
  have h := bijective_of_surjective hgs hs (btzprop_surjective hgs hs).2
  ⟨h.2.1, h.1⟩

/-- **An instance**, `(g, s) = (0, 3)`: there is a marked manifold, direct, with the holonomy of level 2. -/
theorem exists_markedMfd_zero_three : ∃ X : MarkedMfd 0 3, X.IsDirect ∧ X.IsHol LevelTwo.rep ∧ X.reflect.IsOpposite := by
  obtain ⟨X, hX⟩ := (show IsRealized LevelTwo.rep from SurjConstruct.exists_realization (by norm_num) (by norm_num) LevelTwo.isAdmissible_rep.1).exists_isHol
  have h := hX.isDirect_iff.1 LevelTwo.isAdmissible_rep.2
  exact ⟨X, h, hX, X.reflect.isOpposite_iff_reflect.2 (X.reflect_reflect.symm.isDirect_iff.1 h)⟩

end DeformationSpace

end GX
