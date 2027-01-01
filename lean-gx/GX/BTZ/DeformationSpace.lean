import GX.BTZ.LevelFourInstance
import GX.BTZ.CommonRegPrinted
import GX.BTZ.CuspCover

/-!
# btz § 4.1 and § 6: the deformation space, the classes of admissible representations, and the holonomy between them

Target `T-btz-deformation-core` (`roadmap/roadmap.toml`; `campaign/T-btz-headline-repr/PLAN.md`, § 1.4). `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`**, standard axioms, no cited input. No row is marked here: `btzprop:hol_map` (l.1172) and `btzthm:princ` (l.1648) are certified in `GX/BTZ/Headline.lean`.

> The deformation space of globally hyperbolic Cauchy-maximal `𝔼₀`-manifolds homeomorphic to `Σ × ℝ` with exactly `s` marked singular lines can be identified
> to the tangent bundle of the Teichmüller space of `Σ*`. (l.1648)
>
> The holonomy of a globally hyperbolic Cauchy-compact `𝔼₀`-manifold is admissible and the map `M_{g,s}(𝔼₀) → T𝒯_{g,s}` (`Hol ∘ Reg`) is well defined. (l.1172)
>
> the holonomy map obtained in Proposition prop:hol_map is injective. (l.1654)

## The two sets

* `MarkedMfd g s`: a connected `𝔼₀`-manifold, globally hyperbolic, Cauchy-compact, Cauchy-maximal, with a `GX.HolonomyPrinted.Marking`. `MarkedMfd.IsIso`: an
  isomorphism `F` with `μ_Y = w⁻¹ · F_*μ_X · w` for a path `w`; that is « up to conjugation » (`isIso_iff`). `DefSpace g s`: the classes.
* `AdmClass g s`: the admissible `ρ : Γ → Isom₀(𝕄)` up to conjugation by `Isom₀(𝕄)`.
* `IsDirect`, `IsOpposite`, `reflect`, on each: `cⱼ`, or `cⱼ⁻¹`, goes around its line in the positive sense, or turns so; and `μ ∘ r`, `ρ ∘ r`, `r` the reflection of `Γ`.

## The map, `2g − 2 + s > 0`

* `hol`, `hol_mk_eq_iff`: it is well defined; `X` goes to `ρ` if and only if `ρ` is the holonomy of `X` for some developing pair. That `ρ` is admissible, for `M` not Cauchy-maximal
  too, is `GX.HolonomyPrinted.isAdmissible_holonomy_printed`.
* `isDirect_hol_iff`, `isOpposite_hol_iff`, `hol_reflect`: it keeps the sense and commutes with the reflections.
* For `s ≥ 1`: `hol_injective`; `DefSpace.isOpposite_iff`, `AdmClass.isOpposite_iff`: each class is direct or opposite, not both (`GX.CuspCover.same_direction`).
* `bijective_of_surjective`: if the map is onto it is a bijection, with the sense left free, and one of the direct part with the direct part. `bijective_iff_bijOn_direct`:
  the two statements are equivalent, nothing being supposed.
* `hol_surjective_iff`: it is onto if and only if each admissible `ρ` is `IsRealized`, by a marked manifold **not asked Cauchy-maximal**: what l.1181–1250 constructs. The
  passage to the maximal Cauchy extension (l.318) is done here: `exists_marking_of_isCauchyEmb`, `surjective_map_regIncl`. `hol_surjective_of_direct`: direct `ρ` are enough.

**The proof.** Well defined: a path and `F` give a lift of `F` to the universal covers (`liftOf`), and `GX.BTZHolInj.exists_conj_of_lift`. Injective: the
uniformization gives injective developing maps with one image (`dev_injective_range`), so an isometry `reg(X) → reg(Y)`, which extends (`btzcor_common_reg`); its lift comes from a
path (`exists_eq_liftOf`).

## The choices, with the other sides

| the text | here |
|---|---|
| « deformation space » (not defined) | the classes, a set. ⚠ No topology is put on it: « identified » is a bijection |
| Cauchy-compact (l.227; said at l.184 and l.1124, not at l.1648, where it follows from `Σ` closed, by hand, with l.227 for the smooth surface) | ✓ the strong form of DEC-365: the surface is smooth on the lines too. Other side, the weak form: `exists_iso_of_conj` is for it, and if the map is onto the two forms are one (`isSmoothCauchyCompact_of_surjective`), `s ≥ 1` |
| Cauchy-maximal (l.233) | ✓ among the `𝔼₀`-manifolds; the same among the `𝔼_A`, `0 ∈ A` (`GX.E0Class.isCauchyMaximal_iff_of_subset`) |
| « homeomorphic to `Σ × ℝ` » | ⚠ not a field: it follows. `M ≅ Σ' × ℝ`, `Σ'` a compact connected smooth surface, the lines being the `{q_j} × ℝ`, with `π₁(Σ'*) ≅ Γ`: `exists_product_of_marking` of `SurjConstruct.lean`, not imported. By hand: `Σ'` is orientable, so its genus is read on `π₁(Σ'*)`, and is `g` |
| « exactly `s` marked singular lines » | ✓ the numbering `Fin s ≃ SingLine M` of the marking. An isomorphism is not asked to keep it: it does (`IsIso.image_line`) |
| « marked by `Σ* × ℝ` » (l.1651) | ⚠ on `π₁`, up to conjugation (DEC-367). See below |
| the structure group | ✓ `Isom₀(𝕄)` (l.261): `F` keeps the orders (`rel_iff`) and the orientation |
| « equivalence classes » (l.1167, no group named) | ⚠ under `Isom₀(𝕄)`. Under a group with the reflections of `ℍ²` the two parts become one, by hand the direct one. Under one with `−1`, `(ρ_L, τ)` and `(ρ_L, −τ)` would be one class |
| an orientation of `Σ*` (not named) | both: `IsDirect` fixes one, as the main theorem does (DEC-393), `DefSpace g s` leaves it free. ⚠ For `s = 0`, which l.1166 and l.1172 allow, `IsDirect` says nothing: `hol` is well defined, and by hand its target is two copies of `T𝒯_{g,0}` |
| `s ≥ 1` (not in l.1648) | ⚠ added where it is written, and in the theorem by the author (DEC-394). For `s = 0`: `hol` is defined, `IsDirect` and `IsOpposite` are void, so the two orientations are not told apart; `hol` is not injective, by hand from `GX.CocompactFuchsian.hol_not_injective`, for one closed surface, by hand of genus 4: no `MarkedMfd g 0` is in Lean |

**A marking by a homeomorphism.** Another definition: `f : Σ × ℝ ≅ M` that sends `S × ℝ` to the lines, up to homotopy on `Σ* × ℝ`. By hand it is the same: `reg(M)` is
aspherical, so `f` up to homotopy is `f_*` up to conjugation, and an isomorphism of `π₁` that keeps the peripheral classes comes from a homeomorphism of `Σ*` (Dehn–Nielsen–Baer).
It is not the same **up to isotopy**: `f` and `f ∘ (x, t ↦ −t)` are homotopic, not isotopic. With `f` asked to keep the orientation and the time orientation, and the `cⱼ` direct on `Σ*`, one has the direct part.

## SCOPE (disclosed)

* **The surjectivity** is a hypothesis of `bijective_of_surjective`, and of what is said to need it. For `s ≥ 1` it is proved in
  `SurjConstruct.lean` (`exists_realization`, not imported), through `hol_surjective_iff`.
* **`T𝒯_{g,s}`** is not defined: that `AdmClass`, or its direct part, is the tangent bundle (l.1166) is cited in the text and not stated here.
* **The universe.** The carriers are in `Type`, so `DefSpace g s : Type 1`; for `s ≥ 1` it is small (`small_defSpace`). Nothing is lost, by hand: a manifold in any universe has a
  copy in `Type` (`GX.EGeZeroExtensions.PgcdPpcm.exists_copy`), but `Marking` is stated in `Type`.
* **Instances.** `exists_zero_three`: both parts of `AdmClass 0 3` have a point, and those of `DefSpace 0 3` if the map is onto. No Lean term of `MarkedMfd g s` with
  `2g − 2 + s > 0` is given here; `exists_level_two` of `SurjConstruct.lean` has all the fields, for `(0, 3)`, the strong form of Cauchy-compact by `exists_of_isAdmissible`.
  Terms: `exists_markedMfd_zero_three` of `Headline.lean`, and for `(1, 1)` `GX.TorusInstance.instance_two_zero`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped unitInterval

namespace DeformationSpace

open EGeZeroBridge E0Class BTZAdm HolonomyPrinted

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr e0YStr

/-! ## 1. Change of the base point, on `π₁` and on the universal cover -/

section Topological

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- `γ ↦ w⁻¹ · γ · w`, from `π₁(A, a)` to `π₁(A, b)`, for a path `w` from `a` to `b`. -/
noncomputable def bc {a b : A} (w : Path a b) : FundamentalGroup A a ≃* FundamentalGroup A b := FundamentalGroup.fundamentalGroupMulEquivOfPath w

theorem bc_mk {a b : A} (w : Path a b) (p : Path a a) :
    bc w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (w.symm.trans (p.trans w))) := rfl

theorem toPath_bc {a b : A} (w : Path a b) (γ : FundamentalGroup A a) : FundamentalGroup.toPath (bc w γ) =
    (Path.Homotopic.Quotient.mk w).symm.trans ((FundamentalGroup.toPath γ).trans (Path.Homotopic.Quotient.mk w)) := rfl

theorem quot_symm_trans_cancel' {a b d : A} (P : Path.Homotopic.Quotient a b) (Q : Path.Homotopic.Quotient a d) : P.trans (P.symm.trans Q) = Q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- **Another path gives a conjugate**: « up to a path » is « up to conjugation ». -/
theorem exists_bc_eq_conj {a b : A} (w w₀ : Path a b) : ∃ δ : FundamentalGroup A b, ∀ γ, bc w γ = δ * bc w₀ γ * δ⁻¹ := by
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (w₀.symm.trans w)), fun γ => ?_⟩
  refine eq_mul_inv_iff_mul_eq.2 ?_
  show (Path.Homotopic.Quotient.mk (w₀.symm.trans w)).trans (FundamentalGroup.toPath (bc w γ)) =
    (FundamentalGroup.toPath (bc w₀ γ)).trans (Path.Homotopic.Quotient.mk (w₀.symm.trans w))
  rw [toPath_bc, toPath_bc]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, quot_symm_trans_cancel']

/-- And each conjugate comes from a path. -/
theorem exists_path_of_conj {a b : A} (w₀ : Path a b) (δ : FundamentalGroup A b) : ∃ w : Path a b, ∀ γ, bc w γ = δ * bc w₀ γ * δ⁻¹ := by
  obtain ⟨d, hd⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ)
  refine ⟨w₀.trans d, fun γ => eq_mul_inv_iff_mul_eq.2 ?_⟩
  show (FundamentalGroup.toPath δ).trans (FundamentalGroup.toPath (bc (w₀.trans d) γ)) = (FundamentalGroup.toPath (bc w₀ γ)).trans (FundamentalGroup.toPath δ)
  rw [toPath_bc, toPath_bc, ← hd]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [show (Path.Homotopic.Quotient.mk w₀).trans (Path.Homotopic.Quotient.mk d) = Path.Homotopic.Quotient.mk (w₀.trans d) from rfl,
    ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, quot_symm_trans_cancel']

theorem bc_refl (a : A) (γ : FundamentalGroup A a) : bc (Path.refl a) γ = γ := by
  show FundamentalGroup.toPath (bc (Path.refl a) γ) = FundamentalGroup.toPath γ
  rw [toPath_bc, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem map_id_apply (a : A) (γ : FundamentalGroup A a) : FundamentalGroup.map (ContinuousMap.id A) a γ = γ := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain rfl : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := hp.symm
  rfl

/-- The inverse. -/
theorem bc_map_symm {f : C(A, B)} {g : C(B, A)} (h : ∀ a, g (f a) = a) {a : A} {b : B} (w : Path (f a) b) :
    ∃ w' : Path (g b) a, ∀ γ : FundamentalGroup A a, bc w' (FundamentalGroup.map g b (bc w (FundamentalGroup.map f a γ))) = γ := by
  let v : Path a (g b) := ⟨⟨fun t => g (w t), by fun_prop⟩, by simp [h], by simp⟩
  have hv : ∀ t, v t = g (w t) := fun _ => rfl
  refine ⟨v.symm, fun γ => ?_⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain rfl : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := hp.symm
  have h1 : (w.symm.trans ((p.map f.continuous).trans w)).map g.continuous = v.symm.trans (p.trans v) := by
    refine Path.ext (funext fun t => ?_)
    rw [Path.map_coe, comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact h _
      · rfl
  show Path.Homotopic.Quotient.mk (v.symm.symm.trans (((w.symm.trans ((p.map f.continuous).trans w)).map g.continuous).trans v.symm)) = Path.Homotopic.Quotient.mk p
  rw [h1, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, quot_symm_trans_cancel',
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- The composition. -/
theorem bc_map_trans {D : Type*} [TopologicalSpace D] {f : C(A, B)} {g : C(B, D)} {a : A} {b : B} {d : D} (w : Path (f a) b) (v : Path (g b) d)
    (γ : FundamentalGroup A a) : bc v (FundamentalGroup.map g b (bc w (FundamentalGroup.map f a γ))) =
      bc ((w.map g.continuous).trans v) (FundamentalGroup.map (g.comp f) a γ) := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain rfl : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := hp.symm
  show Path.Homotopic.Quotient.mk (v.symm.trans (((w.symm.trans ((p.map f.continuous).trans w)).map g.continuous).trans v)) =
    Path.Homotopic.Quotient.mk (((w.map g.continuous).trans v).symm.trans ((p.map (g.comp f).continuous).trans ((w.map g.continuous).trans v)))
  rw [Path.map_trans, Path.map_trans, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

theorem bc_cls {a b c : A} (w : Path a b) (v : Path a c) (K : Path c c) : bc w (cls v K) = cls (w.symm.trans v) K := by
  show Path.Homotopic.Quotient.mk (w.symm.trans ((v.trans (K.trans v.symm)).trans w)) = Path.Homotopic.Quotient.mk ((w.symm.trans v).trans (K.trans (w.symm.trans v).symm))
  rw [Path.trans_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The map of the universal covers for a change of base point. -/
noncomputable def bcCover {a b : A} (w : Path a b) (c : Causal.UniversalCover A a) : Causal.UniversalCover A b :=
  ⟨c.pt, (Path.Homotopic.Quotient.mk w).symm.trans c.cls⟩

theorem continuous_bcCover {a b : A} (w : Path a b) : Continuous (bcCover w) := by
  refine continuous_iff_continuousAt.2 fun c s hs => ?_
  obtain ⟨U, hU, hc, hs⟩ := Causal.UniversalCover.mem_nhds_iff.1 hs
  refine mem_map.2 (mem_of_superset (Causal.UniversalCover.basic_mem_nhds hU hc) ?_)
  rintro c' ⟨δ, hδ, e⟩
  refine hs ⟨δ, hδ, ?_⟩
  show (Path.Homotopic.Quotient.mk w).symm.trans c'.cls = ((Path.Homotopic.Quotient.mk w).symm.trans c.cls).trans _
  rw [e, Path.Homotopic.Quotient.trans_assoc]; rfl

theorem bcCover_deckHom {a b : A} (w : Path a b) (γ : FundamentalGroup A a) (c : Causal.UniversalCover A a) :
    bcCover w ((Causal.UniversalCover.deckHom γ).1 c) = (Causal.UniversalCover.deckHom (bc w γ)).1 (bcCover w c) := by
  rw [Causal.UniversalCover.deckHom_apply, Causal.UniversalCover.deckHom_apply, ← map_inv]
  refine Causal.UniversalCover.ext rfl (heq_of_eq ?_)
  show (Path.Homotopic.Quotient.mk w).symm.trans ((FundamentalGroup.toPath γ⁻¹).trans c.cls) =
    (FundamentalGroup.toPath (bc w γ⁻¹)).trans ((Path.Homotopic.Quotient.mk w).symm.trans c.cls)
  rw [toPath_bc]
  simp only [Path.Homotopic.Quotient.trans_assoc, quot_symm_trans_cancel']

/-- The lift of `f` to the universal covers given by a path `w` from `f(a)` to `b`. -/
noncomputable def liftOf (f : C(A, B)) {a : A} {b : B} (w : Path (f a) b) (z : Causal.UniversalCover A a) : Causal.UniversalCover B b := bcCover w (coverMap f a z)

theorem continuous_liftOf (f : C(A, B)) {a : A} {b : B} (w : Path (f a) b) : Continuous (liftOf f w) := (continuous_bcCover w).comp (continuous_coverMap f a)

theorem liftOf_deckHom (f : C(A, B)) {a : A} {b : B} (w : Path (f a) b) (γ : FundamentalGroup A a) (z : Causal.UniversalCover A a) :
    liftOf f w ((Causal.UniversalCover.deckHom γ).1 z) = (Causal.UniversalCover.deckHom (bc w (FundamentalGroup.map f a γ))).1 (liftOf f w z) := by
  rw [liftOf, coverMap_deckHom, bcCover_deckHom]; rfl

/-- **Each lift of `f` comes from a path.** -/
theorem exists_eq_liftOf [LocPathConnectedSpace B] (hB : Causal.SemilocallySimplyConnected B) (f : C(A, B)) {a : A} {b : B}
    {L : Causal.UniversalCover A a → Causal.UniversalCover B b} (hL : Continuous L)
    (h : ∀ z, f (Causal.UniversalCover.proj A a z) = Causal.UniversalCover.proj B b (L z)) : ∃ w : Path (f a) b, L = liftOf f w := by
  have h0 : (L (Causal.UniversalCover.base a)).pt = f a := (h (Causal.UniversalCover.base a)).symm
  obtain ⟨v, hv⟩ := Path.Homotopic.Quotient.mk_surjective ((L (Causal.UniversalCover.base a)).cls.cast rfl h0.symm)
  refine ⟨v.symm, (Causal.UniversalCover.isCoveringMap_proj (y₀ := b) hB).eq_of_comp_eq hL (continuous_liftOf f _) (funext fun z => (h z).symm)
    (Causal.UniversalCover.base a) ?_⟩
  refine Causal.UniversalCover.ext h0 ?_
  show HEq _ ((Path.Homotopic.Quotient.mk v.symm).symm.trans ((Path.Homotopic.Quotient.refl a).map f))
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, hv,
    show (Path.Homotopic.Quotient.refl a).map f = Path.Homotopic.Quotient.refl (f a) from rfl, Path.Homotopic.Quotient.trans_refl]
  exact (Path.Homotopic.Quotient.cast_heq _ _).symm

/-- A map with a right inverse up to a homotopy that keeps its image is onto on `π₁`. -/
theorem map_surjective_of_homotopy (j : C(A, B)) (r : C(B, A)) {H : I × A → A} (hH : Continuous H) (h0 : ∀ a, H (0, a) = a)
    (h1 : ∀ a, H (1, a) = r (j a)) {K : I × B → B} (hK : Continuous K) (k0 : ∀ b, K (0, b) = b) (k1 : ∀ b, K (1, b) = j (r b))
    (hHK : ∀ s a, j (H (s, a)) = K (s, j a)) (a₀ : A) : Surjective (FundamentalGroup.map j a₀) := by
  intro δ
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ)
  obtain rfl : δ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := hp.symm
  let β : Path a₀ (r (j a₀)) := ⟨⟨fun s => H (s, a₀), by fun_prop⟩, h0 _, h1 _⟩
  let F : (ContinuousMap.id B).Homotopy (j.comp r) := ⟨⟨K, hK⟩, k0, k1⟩
  have h2 : (p.trans (β.map j.continuous)).Homotopic ((β.map j.continuous).trans ((p.map r.continuous).map j.continuous)) :=
    homotopic_of_eq (Path.Homotopic.map_trans_evalAt F p)
      (fun t => by
        rw [Path.trans_apply, Path.trans_apply]; split_ifs
        · rfl
        · exact hHK _ _)
      (fun t => by
        rw [Path.trans_apply, Path.trans_apply]; split_ifs
        · exact hHK _ _
        · rfl)
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β.trans ((p.map r.continuous).trans β.symm))), ?_⟩
  show Path.Homotopic.Quotient.mk ((β.trans ((p.map r.continuous).trans β.symm)).map j.continuous) = Path.Homotopic.Quotient.mk p
  have h3 : (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (β.map j.continuous)) =
      (Path.Homotopic.Quotient.mk (β.map j.continuous)).trans (Path.Homotopic.Quotient.mk ((p.map r.continuous).map j.continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]; exact Quotient.sound h2
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [← Path.Homotopic.Quotient.trans_assoc, ← h3, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

end Topological

/-! ## 2. The holonomy, read by a marking, on representatives -/

section Representatives

open Causal.Flat

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N}

/-- An isomorphism of `𝔼₀`-manifolds between the regular parts. -/
def regMap (F : M ≃ₜ N) (hF : IsAEMorphism 𝐆 𝐗 F) : C(regOpens M, regOpens N) :=
  ⟨fun x => ⟨F x, (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding F.isOpenEmbedding hF _).2 x.2⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A loop around a line, for another base point. -/
theorem isLoopAround_bc {p : M} {x₀ x₁ : regOpens M} (w : Path x₀ x₁) {γ : FundamentalGroup (regOpens M) x₀} (h : IsLoopAround (regOpens M) p γ) :
    IsLoopAround (regOpens M) p (bc w γ) := by
  obtain ⟨e, τ, r, he, hp, h0, hr, hd, c, K, v, hK, rfl⟩ := h
  exact ⟨e, τ, r, he, hp, h0, hr, hd, c, K, _, hK, bc_cls w v K⟩

variable [T2Space M] [ConnectedSpace M] [T2Space N] [ConnectedSpace N]

theorem locPathConnectedSpace_regOpens : LocPathConnectedSpace (regOpens M) := locPathConnectedSpace_of_flat 2 (regFlat M)

theorem semilocallySimplyConnected_regOpens : Causal.SemilocallySimplyConnected (regOpens M) := semilocallySimplyConnected_of_flat 2 (regFlat M)

variable {x₀ : regOpens M} {y₀ : regOpens N} {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗}
  {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆} {𝒟' : Causal.UniversalCover (regFlat N) y₀ → 𝐗}
  {ρ' : Causal.Deck (Causal.UniversalCover.proj (regFlat N) y₀) →* 𝐆}

/-- **A Cauchy embedding conjugates the holonomies**, the base points being joined by any path. -/
theorem exists_conj_of_isCauchyEmb {φ : M → N} (h : IsCauchyEmb C D φ) (w : Path (regIncl h x₀) y₀)
    (hpair : IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ) (hpair' : IsDevelopingPair (M := regFlat N) y₀ 𝒟' ρ') :
    ∃ k : 𝐆, ∀ γ : FundamentalGroup (regOpens M) x₀,
      ρ' (Causal.UniversalCover.deckHom (bc w (FundamentalGroup.map (regIncl h) x₀ γ))) = k * ρ (Causal.UniversalCover.deckHom γ) * k⁻¹ := by
  let L : Causal.UniversalCover (regFlat M) x₀ → Causal.UniversalCover (regFlat N) y₀ := liftOf (regIncl h) w
  have hL : Continuous L := continuous_liftOf (regIncl h) w
  have hLd : ∀ (γ : FundamentalGroup (regOpens M) x₀) z, L ((Causal.UniversalCover.deckHom (Y := regFlat M) (y₀ := x₀) γ).1 z) =
      (Causal.UniversalCover.deckHom (Y := regFlat N) (y₀ := y₀) (bc w (FundamentalGroup.map (regIncl h) x₀ γ))).1 (L z) := liftOf_deckHom (regIncl h) w
  obtain ⟨g, hg, -⟩ := BTZHolInj.exists_conj_of_lift hpair hpair' (isLocalIsometry_regIncl h) hL (fun _ => rfl)
  refine ⟨g, fun γ => ?_⟩
  haveI : Nonempty (Causal.UniversalCover (regFlat M) x₀) := ⟨Causal.UniversalCover.base _⟩
  refine BTZHolInj.isom_eq_of_smul_dev (E := fun z => 𝒟' (L z)) ?_ fun z => ?_
  · simp only [hg]
    letI := flatCoverChartedSpace 2 (regFlat M) x₀
    exact (Homeomorph.smul g).isOpenMap.comp (BTZHolInj.isLocalIsometry_dev hpair).isOpenMap
  · refine (hpair'.equiv _ (L z)).symm.trans ?_
    rw [← hLd, hg, hpair.equiv, hg, mul_smul, mul_smul, inv_smul_smul]

/-- **The developing map of `reg(M)` is injective, and its image depends on the group of the holonomy only**: `GX.btz_uniformization_regFuture` for the
`𝔼₀`-manifolds of l.261–273. `M` has a singular line; the surface is not asked smooth on it. -/
theorem dev_injective_range (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hK : CuspCauchy.IsCauchyCompact C)
    (hmax : IsCauchyMaximal C {0}) (hs : (Sing 𝐆 𝐗 M).Nonempty) (hnm : ¬ IsMetabelianGroup (FundamentalGroup (regOpens M) x₀))
    (hpair : IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ) : Injective 𝒟 ∧ range 𝒟 = omegaPlus (limitSetJ ρ.range) := by
  letI := e0ChartedSpace hM
  have h := isSame_e0ChartedSpace hM
  haveI := h.hasGroupoid
  haveI := hC.secondCountable
  have hC1 : ∃ S : Set M, E0Surgery.IsE0C1SpacelikeCauchy M S := by
    obtain ⟨S, hS, hSc⟩ := hK
    exact ⟨S, (h.isC1SpacelikeCauchy_iff hC).1 (hS.isC1SpacelikeCauchy hC hM hSc)⟩
  have hmax' := (h.isCauchyMaximal_iff hC (mem_singleton 0)).1 hmax
  have hs' : (Causal.CBG.chartedSing e0SingY M 0).Nonempty := by
    have := hs; rwa [h.sing_eq] at this
  have hd : ¬ IsMetabelianGroup (Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀)) :=
    not_isMetabelianGroup_of_injective _ (Causal.UniversalCover.deckHom_injective (Y := regFlat M) (y₀ := x₀)) hnm
  obtain ⟨-, -, rfl⟩ := h.isSpacetime_iff.1 hC
  have key : ∀ (U : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U], U = E0LM.e0RegM M → ∀ (x₀ : U)
      (D : Causal.UniversalCover (flatOf U hU) x₀ → 𝐗) (ρ : Causal.Deck (Causal.UniversalCover.proj (flatOf U hU) x₀) →* 𝐆),
      ¬ IsMetabelianGroup (Causal.Deck (Causal.UniversalCover.proj (flatOf U hU) x₀)) → IsDevelopingPair (M := flatOf U hU) x₀ D ρ →
        Injective D ∧ range D = omegaPlus (limitSetJ ρ.range) := by
    rintro U hU _ rfl x₀ D ρ hnm hpair
    obtain ⟨-, h1, -, -, -, -, -, h2, -⟩ :=
      btz_uniformization_regFuture hG hC1 hmax' hs' x₀ hnm D ρ ((h.isDevelopingPair_iff x₀ D ρ).2 hpair)
    exact ⟨h1, h2⟩
  exact key (regOpens M) subset_rfl h.e0RegM_eq.symm x₀ 𝒟 ρ hd hpair

/-- **The holonomy is injective, on representatives** (l.1652–1655), with the surface of l.227 not asked smooth at the singular points. `M`, `N` are
globally hyperbolic, Cauchy-compact, Cauchy-maximal, marked, `s ≥ 1` and `2g − 2 + s > 0`. If the holonomies read by the markings are conjugate, there is an
isomorphism `F : M → N`, and a path `w`, with `μ' = w⁻¹ · F_*μ · w`. -/
theorem exists_iso_of_conj (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hK : CuspCauchy.IsCauchyCompact C)
    (hm : IsCauchyMaximal C {0}) (hD : IsSpacetime D) (hN : BTZType.IsEManifold N {0}) (hG' : D.GloballyHyperbolic) (hK' : CuspCauchy.IsCauchyCompact D)
    (hm' : IsCauchyMaximal D {0}) {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (μ : Marking M g s x₀) (μ' : Marking N g s y₀)
    (hpair : IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ) (hpair' : IsDevelopingPair (M := regFlat N) y₀ 𝒟' ρ')
    (h : IsConjRep ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) ((ρ'.comp Causal.UniversalCover.deckHom).comp μ'.equiv.toMonoidHom)) :
    ∃ (F : M ≃ₜ N) (hF : IsAEMorphism 𝐆 𝐗 F) (_ : IsAEMorphism 𝐆 𝐗 F.symm) (w : Path (regMap F hF x₀) y₀),
      ∀ c, μ'.equiv c = bc w (FundamentalGroup.map (regMap F hF) x₀ (μ.equiv c)) := by
  obtain ⟨k, hk⟩ := h
  have hnm : ¬ IsMetabelianGroup (FundamentalGroup (regOpens M) x₀) :=
    not_isMetabelianGroup_of_injective μ.equiv.toMonoidHom μ.equiv.injective (SurfaceGroup.not_isMetabelianGroup hgs)
  have hnm' : ¬ IsMetabelianGroup (FundamentalGroup (regOpens N) y₀) :=
    not_isMetabelianGroup_of_injective μ'.equiv.toMonoidHom μ'.equiv.injective (SurfaceGroup.not_isMetabelianGroup hgs)
  have hsM : (Sing 𝐆 𝐗 M).Nonempty := (μ.line ⟨0, hs⟩).2.imp fun _ h => h.1
  have hsN : (Sing 𝐆 𝐗 N).Nonempty := (μ'.line ⟨0, hs⟩).2.imp fun _ h => h.1
  have hpair₁ := BTZHolInj.isDevelopingPair_conj (P := regFlat M) (p₀ := x₀) hpair k
  obtain ⟨hi, hr⟩ := dev_injective_range hC hM hG hK hm hsM hnm hpair₁
  obtain ⟨hi', hr'⟩ := dev_injective_range hD hN hG' hK' hm' hsN hnm' hpair'
  haveI := locPathConnectedSpace_of_flat 2 (regFlat M)
  haveI := locPathConnectedSpace_of_flat 2 (regFlat N)
  let e : FundamentalGroup (regFlat M) x₀ ≃* Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) :=
    (Causal.UniversalCover.deckEquiv (semilocallySimplyConnected_of_flat 2 (regFlat M))).symm
  let e' : FundamentalGroup (regFlat N) y₀ ≃* Causal.Deck (Causal.UniversalCover.proj (regFlat N) y₀) :=
    (Causal.UniversalCover.deckEquiv (semilocallySimplyConnected_of_flat 2 (regFlat N))).symm
  let ν : SurfaceGroup g s ≃* Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) := μ.equiv.trans e
  let ν' : SurfaceGroup g s ≃* Causal.Deck (Causal.UniversalCover.proj (regFlat N) y₀) := μ'.equiv.trans e'
  have hν : ∀ c, ν c = Causal.UniversalCover.deckHom (Y := regFlat M) (y₀ := x₀) (μ.equiv c) := fun _ => rfl
  have hν' : ∀ c, ν' c = Causal.UniversalCover.deckHom (Y := regFlat N) (y₀ := y₀) (μ'.equiv c) := fun _ => rfl
  have hk' : ∀ c, ρ' (ν' c) = k * ρ (ν c) * k⁻¹ := hk
  set ρ₁ := (MulAut.conj k).toMonoidHom.comp ρ with hρ₁
  have hθ : ∀ γ, ρ' ((ν.symm.trans ν') γ) = ρ₁ γ := fun γ => by
    obtain ⟨c, rfl⟩ := ν.surjective γ
    rw [MulEquiv.trans_apply, ν.symm_apply_apply, hk']; rfl
  have hrange : ρ₁.range = ρ'.range := by
    ext a; constructor
    · rintro ⟨γ, rfl⟩; exact ⟨_, hθ γ⟩
    · rintro ⟨δ, rfl⟩
      exact ⟨(ν.symm.trans ν').symm δ, by rw [← hθ, MulEquiv.apply_symm_apply]⟩
  obtain ⟨L, f, hf, hfs, -, hLθ, hLf⟩ := BTZHolInj.exists_isometry_of_range_eq hpair₁ hpair' hi hi' (by rw [hr, hr', hrange]) (ν.symm.trans ν') hθ
  obtain ⟨h1, h2⟩ := (EGeZeroExtensions.CommonReg.isIsometricEmbedding_iff f).1 ⟨hf, hfs⟩
  obtain ⟨F, ⟨hF, hF', hFf⟩, -⟩ := EGeZeroExtensions.CommonReg.btzcor_common_reg hC hD hM hN hG hG' hK.weak hK'.weak hm hm' h1 h2
  have hlift : ∀ z, regMap F hF (Causal.UniversalCover.proj (regOpens M) x₀ z) = Causal.UniversalCover.proj (regOpens N) y₀ (L z) := fun z =>
    Subtype.ext ((hFf _).trans (congrArg (fun y : regFlat N => (show regOpens N from y).1) (hLf z)))
  haveI := locPathConnectedSpace_regOpens (M := N)
  obtain ⟨w, hw⟩ := exists_eq_liftOf semilocallySimplyConnected_regOpens (regMap F hF) L.continuous hlift
  refine ⟨F, hF, hF', w, fun c => ?_⟩
  let z := Causal.UniversalCover.base (Y := regFlat M) x₀
  have h3 : L ((ν c).1 z) = (ν' c).1 (L z) :=
    (hLθ (ν c) z).trans (congrArg (fun a => (ν' a).1 (L z)) (ν.symm_apply_apply c))
  have h4 : L ((ν c).1 z) = (Causal.UniversalCover.deckHom (Y := regFlat N) (y₀ := y₀) (bc w (FundamentalGroup.map (regMap F hF) x₀ (μ.equiv c)))).1 (L z) := by
    have h5 := liftOf_deckHom (regMap F hF) w (μ.equiv c) z
    rw [← hw] at h5; exact h5
  exact Causal.UniversalCover.deckHom_injective (Y := regFlat N) (y₀ := y₀) (BTZHolInj.deck_eq_of_apply_eq (h3.symm.trans h4))

end Representatives

/-! ## 3. A marking goes through a Cauchy embedding -/

section Extension

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N}

/-- **A Cauchy embedding is onto on the `π₁` of the regular parts**; it is injective by `GX.HolonomyPrinted.injective_map_regIncl`. -/
theorem surjective_map_regIncl (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) (x₀ : regOpens M) :
    Surjective (FundamentalGroup.map (regIncl h) x₀) := by
  haveI := hD.t2
  haveI := hD.secondCountable
  have hE := HolonomyPrinted.isCauchyEmbedding hC hD h
  obtain ⟨S, hS⟩ := h.exists_cauchy
  obtain ⟨H, hH, h0, h1, hreg, hle⟩ := exists_retraction hD h.2 hS.2
  have hcv : D.CausallyConvexIn (range φ) ⊤ := by
    have h2 : (hE.rangeOpens : Set N) = range φ := hE.coe_rangeOpens
    rw [← h2]
    exact Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hE.2.1 (EGeZeroCausality.singularFlatAxioms hD).causallyArcConnected
      le_top (by rw [h2]; exact image_subset_range _ _) ((hE.isEMorphism.isCauchySurface_iff hE.injective S).1 hS.1) hS.2
  have hφ := h.isOpenEmbedding
  have h1' : ∀ y, H (1, y) ∈ range φ := fun y => image_subset_range _ _ (h1 y)
  have hr : ∀ (s : I) (x : M), H (s, φ x) ∈ range φ := fun s x => by
    rcases hle s (φ x) with h2 | h2
    · exact hcv.2 _ (h1' _) _ ⟨x, rfl⟩ (Causal.Causality.mem_diamond.2 h2)
    · exact hcv.2 _ ⟨x, rfl⟩ _ (h1' _) (Causal.Causality.mem_diamond.2 h2)
  let e := hφ.isEmbedding.toHomeomorph
  have he : ∀ y, φ (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  have hm : ∀ y : range φ, (y : N) ∈ Reg 𝐆 𝐗 N → e.symm y ∈ Reg 𝐆 𝐗 M := fun y hy =>
    (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hφ h.isAEMorphism _).1 ((he y).symm ▸ hy)
  let r : C(regOpens N, regOpens M) := ⟨fun y => ⟨e.symm ⟨H (1, y), h1' y⟩, hm _ (hreg 1 y y.2)⟩,
    (e.symm.continuous.comp ((hH.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)).subtype_mk _⟩
  refine map_surjective_of_homotopy (regIncl h) r (H := fun q => ⟨e.symm ⟨H (q.1, φ q.2), hr _ _⟩, hm _ (hreg _ _ (regIncl h q.2).2)⟩) ?_ ?_ (fun _ => rfl)
    (K := fun q => ⟨H (q.1, q.2), hreg _ _ q.2.2⟩) ?_ (fun b => Subtype.ext (h0 _)) (fun b => Subtype.ext (he ⟨H (1, (b : N)), h1' b⟩).symm) (fun s a => Subtype.ext (he _)) x₀
  · exact (e.symm.continuous.comp ((hH.comp (continuous_fst.prodMk (hφ.continuous.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
  · refine fun a => Subtype.ext (hφ.injective ?_)
    exact (he _).trans (h0 _)
  · exact (hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- **A marking of `M` gives one of each Cauchy extension**, with the same generators and the lines prolonged. -/
theorem exists_marking_of_isCauchyEmb (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) {g s : ℕ} {x₀ : regOpens M} (μ : Marking M g s x₀) :
    ∃ μ' : Marking N g s (regIncl h x₀), (∀ c, μ'.equiv c = FundamentalGroup.map (regIncl h) x₀ (μ.equiv c)) ∧ ∀ j, φ '' (μ.line j).1 ⊆ (μ'.line j).1 := by
  obtain ⟨L, hL⟩ := LevelFour.exists_singLineEquiv hC hD h
  let j := FundamentalGroup.map (regIncl h) x₀
  refine ⟨⟨μ.equiv.trans (MulEquiv.ofBijective j ⟨injective_map_regIncl hC hD h x₀, surjective_map_regIncl hC hD h x₀⟩), μ.line.trans L, fun i => ?_⟩,
    fun _ => rfl, fun i => hL _⟩
  obtain ⟨p, hp, h1⟩ := μ.peripheral i
  refine ⟨φ p, hL _ ⟨p, hp, rfl⟩, h1.imp (fun h1 => h1.map_regIncl h) fun h1 => ?_⟩
  have h2 := h1.map_regIncl h
  rwa [map_inv] at h2

end Extension

/-! ## 4. The marked manifolds, and their classes -/

section Marked

open Causal.Flat

/-- **A marked manifold** (l.291, l.1124–1140, l.1648–1651): a connected `𝔼₀`-manifold `M` with its causality `C`, globally hyperbolic, Cauchy-compact with a
surface that is smooth on the lines too, Cauchy-maximal, with a marking of `reg(M)` by the surface group of genus `g` with `s` punctures; so with exactly `s`
singular lines, which the marking numbers. The carrier is in `Type`. -/
structure MarkedMfd (g s : ℕ) where
  /-- The set of points. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [str : SingularGXStructure 𝐆 𝐗 carrier]
  /-- The causality; the structure determines it. -/
  C : Causal.Causality carrier
  isSpacetime : IsSpacetime C
  [connected : ConnectedSpace carrier]
  isEManifold : BTZType.IsEManifold carrier {0}
  globallyHyperbolic : C.GloballyHyperbolic
  cauchyCompact : SmoothCauchy.IsSmoothCauchyCompact C
  cauchyMaximal : IsCauchyMaximal C {0}
  /-- The base point of `π₁(reg(M))`. -/
  pt : regOpens carrier
  /-- The marking. -/
  marking : Marking carrier g s pt

attribute [instance] MarkedMfd.top MarkedMfd.str MarkedMfd.connected

variable {g s : ℕ}

namespace MarkedMfd

variable (X Y Z : MarkedMfd g s)

instance : T2Space X.carrier := X.isSpacetime.t2

instance : LocallyConnectedSpace X.carrier := X.isSpacetime.isEManifold.locallyConnectedSpace

/-- **An isomorphism of marked manifolds**: a homeomorphism `F`, an a.e. `𝕄`-morphism with its inverse, that carries the marking of `X` to that of `Y` on `π₁`,
the base points being joined by a path `w`: `μ_Y(c) = w⁻¹ · F_*(μ_X(c)) · w`. As `w` is any path, this is « up to conjugation » (`isIso_iff`). Nothing is asked
of the numbering of the lines, which `F` keeps (`IsIso.image_line`). -/
def IsIso : Prop := ∃ (F : X.carrier ≃ₜ Y.carrier) (hF : IsAEMorphism 𝐆 𝐗 F) (_ : IsAEMorphism 𝐆 𝐗 F.symm) (w : Path (regMap F hF X.pt) Y.pt),
  ∀ c, Y.marking.equiv c = bc w (FundamentalGroup.map (regMap F hF) X.pt (X.marking.equiv c))

variable {X Y Z}

/-- « Up to conjugation »: the path that joins the base points is fixed for each `F`, and an element `δ` of `π₁(reg(Y))` is free. -/
theorem isIso_iff (w₀ : ∀ (F : X.carrier ≃ₜ Y.carrier) (hF : IsAEMorphism 𝐆 𝐗 F), Path (regMap F hF X.pt) Y.pt) :
    X.IsIso Y ↔ ∃ (F : X.carrier ≃ₜ Y.carrier) (hF : IsAEMorphism 𝐆 𝐗 F) (_ : IsAEMorphism 𝐆 𝐗 F.symm) (δ : FundamentalGroup (regOpens Y.carrier) Y.pt),
      ∀ c, Y.marking.equiv c = δ * bc (w₀ F hF) (FundamentalGroup.map (regMap F hF) X.pt (X.marking.equiv c)) * δ⁻¹ := by
  constructor
  · rintro ⟨F, hF, hF', w, h⟩
    obtain ⟨δ, hδ⟩ := exists_bc_eq_conj w (w₀ F hF)
    exact ⟨F, hF, hF', δ, fun c => (h c).trans (hδ _)⟩
  · rintro ⟨F, hF, hF', δ, h⟩
    obtain ⟨w, hw⟩ := exists_path_of_conj (w₀ F hF) δ
    exact ⟨F, hF, hF', w, fun c => (h c).trans (hw _).symm⟩

theorem IsIso.refl (X : MarkedMfd g s) : X.IsIso X := by
  refine ⟨Homeomorph.refl _, isAEMorphism_id, isAEMorphism_id, Path.refl _, fun c => ?_⟩
  exact ((bc_refl _ _).trans (map_id_apply _ _)).symm

theorem IsIso.symm (h : X.IsIso Y) : Y.IsIso X := by
  obtain ⟨F, hF, hF', w, h⟩ := h
  obtain ⟨w', hw'⟩ := bc_map_symm (f := regMap F hF) (g := regMap F.symm hF') (fun a => Subtype.ext (F.symm_apply_apply _)) w
  exact ⟨F.symm, hF', hF, w', fun c => by rw [h, hw']⟩

theorem IsIso.trans (h : X.IsIso Y) (h' : Y.IsIso Z) : X.IsIso Z := by
  obtain ⟨F, hF, hF', w, h⟩ := h
  obtain ⟨G, hG, hG', v, h'⟩ := h'
  refine ⟨F.trans G, hG.comp hF, hF'.comp hG', (w.map (regMap G hG).continuous).trans v, fun c => ?_⟩
  rw [h', h, bc_map_trans]; rfl

/-- An isomorphism is a Cauchy embedding. -/
theorem isCauchyEmb (F : X.carrier ≃ₜ Y.carrier) (hF : IsAEMorphism 𝐆 𝐗 F) : IsCauchyEmb X.C Y.C F :=
  EGeZeroAbsMax.isCauchyEmb_of_isCompact X.isSpacetime Y.isSpacetime X.globallyHyperbolic X.cauchyCompact.weak.weak Y.globallyHyperbolic hF F.injective

/-- An isomorphism keeps the causal and the chronological orders, so the time orientation. -/
theorem rel_iff (F : X.carrier ≃ₜ Y.carrier) (hF : IsAEMorphism 𝐆 𝐗 F) (hF' : IsAEMorphism 𝐆 𝐗 F.symm) (x y : X.carrier) :
    (X.C.le ⊤ x y ↔ Y.C.le ⊤ (F x) (F y)) ∧ (X.C.lt ⊤ x y ↔ Y.C.lt ⊤ (F x) (F y)) := by
  have hE := EGeZeroAbsMax.isEMorphism X.isSpacetime Y.isSpacetime hF F.injective
  have hE' := EGeZeroAbsMax.isEMorphism Y.isSpacetime X.isSpacetime hF' F.symm.injective
  refine ⟨⟨fun h => hE.map_le ⊤ ⊤ le_rfl (mapsTo_univ _ _) h, fun h => ?_⟩, ⟨fun h => hE.map_lt ⊤ ⊤ le_rfl (mapsTo_univ _ _) h, fun h => ?_⟩⟩
  · simpa using hE'.map_le ⊤ ⊤ le_rfl (mapsTo_univ _ _) h
  · simpa using hE'.map_lt ⊤ ⊤ le_rfl (mapsTo_univ _ _) h

/-- **An isomorphism keeps the numbering of the lines**, for `2g − 2 + s > 0`: it is not a condition to add. -/
theorem IsIso.image_line (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : X.IsIso Y) : ∃ (F : X.carrier ≃ₜ Y.carrier), IsAEMorphism 𝐆 𝐗 F ∧ IsAEMorphism 𝐆 𝐗 F.symm ∧
    ∀ j, F '' (X.marking.line j).1 = (Y.marking.line j).1 := by
  obtain ⟨F, hF, hF', w, h⟩ := h
  refine ⟨F, hF, hF', fun j => ?_⟩
  have he := isCauchyEmb F hF
  obtain ⟨p, hp, h1⟩ := X.marking.peripheral j
  obtain ⟨q, hq, h2⟩ := Y.marking.peripheral j
  have hcomp : ∀ (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] (Δ : SingLine M) (p : M), p ∈ Δ.1 → Δ.1 = connectedComponentIn (Sing 𝐆 𝐗 M) p := by
    rintro M _ _ ⟨_, x, hx, rfl⟩ p hp
    exact connectedComponentIn_eq hp
  have h3 : IsLoopAround (regOpens Y.carrier) (F p) (Y.marking.equiv (SurfaceGroup.c j)) ∨
      IsLoopAround (regOpens Y.carrier) (F p) (Y.marking.equiv (SurfaceGroup.c j))⁻¹ := by
    rw [h]
    refine h1.imp (fun h1 => isLoopAround_bc w (h1.map_regIncl he)) fun h1 => ?_
    have h4 : IsLoopAround (regOpens Y.carrier) (F p) (bc w (FundamentalGroup.map (regMap F hF) X.pt (X.marking.equiv (SurfaceGroup.c j))⁻¹)) :=
      isLoopAround_bc w (h1.map_regIncl he)
    rwa [map_inv, map_inv] at h4
  have h5 : connectedComponentIn (Sing 𝐆 𝐗 Y.carrier) (F p) = connectedComponentIn (Sing 𝐆 𝐗 Y.carrier) q := by
    rcases h3 with h3 | h3
    · exact Y.marking.connectedComponentIn_eq hgs Y.isEManifold h3 h2
    · exact Y.marking.connectedComponentIn_eq hgs Y.isEManifold h3 (by rw [inv_inv]; exact h2.symm)
  have hps : p ∈ Sing 𝐆 𝐗 X.carrier := h1.elim (fun h => h.mem_sing) fun h => h.mem_sing
  rw [hcomp _ _ _ hq, ← h5, hcomp _ _ _ hp, F.image_connectedComponentIn hps]
  congr 1
  rw [← (hF.preimage_reg_sing F.isLocalHomeomorph).2, image_preimage_eq _ F.surjective]

/-- `X` is **direct**: each `cⱼ` goes around its line in the positive direction. -/
def IsDirect (X : MarkedMfd g s) : Prop := ∀ j, ∃ p ∈ (X.marking.line j).1, IsLoopAround (regOpens X.carrier) p (X.marking.equiv (SurfaceGroup.c j))

/-- `X` is **opposite**: each `cⱼ⁻¹` does. -/
def IsOpposite (X : MarkedMfd g s) : Prop := ∀ j, ∃ p ∈ (X.marking.line j).1, IsLoopAround (regOpens X.carrier) p (X.marking.equiv (SurfaceGroup.c j))⁻¹

/-- `X` with the marking reflected, `μ ∘ r`. -/
noncomputable def reflect (X : MarkedMfd g s) : MarkedMfd g s := { X with marking := X.marking.reflect }

theorem IsIso.reflect (h : X.IsIso Y) : X.reflect.IsIso Y.reflect := by
  obtain ⟨F, hF, hF', w, h⟩ := h
  exact ⟨F, hF, hF', w, fun c => h (BTZAdm.reflect c)⟩

theorem reflect_reflect (X : MarkedMfd g s) : X.reflect.reflect.IsIso X := by
  obtain ⟨F, hF, hF', w, h⟩ := IsIso.refl X
  exact ⟨F, hF, hF', w, fun c => (h c).trans (congrArg (fun c => bc w (FundamentalGroup.map (regMap F hF) X.pt (X.marking.equiv c))) (BTZAdm.reflect_reflect c).symm)⟩

/-! ### The holonomy -/

/-- `ρ` is **the holonomy** of `X`, `Hol ∘ Reg`: that of a developing pair of `reg(X)`, read on `Γ` by the marking. -/
def IsHol (X : MarkedMfd g s) (ρ : SurfaceGroup g s →* 𝐆) : Prop :=
  ∃ (𝒟 : Causal.UniversalCover (regFlat X.carrier) X.pt → 𝐗) (ρ₀ : Causal.Deck (Causal.UniversalCover.proj (regFlat X.carrier) X.pt) →* 𝐆),
    IsDevelopingPair (M := regFlat X.carrier) X.pt 𝒟 ρ₀ ∧ ρ = (ρ₀.comp Causal.UniversalCover.deckHom).comp X.marking.equiv.toMonoidHom

theorem exists_isHol (X : MarkedMfd g s) : ∃ ρ, X.IsHol ρ := by
  obtain ⟨𝒟, ρ₀, h⟩ := Causal.Flat.exists_isDevelopingPair (d := 2) (M := regFlat X.carrier) X.pt
  exact ⟨_, 𝒟, ρ₀, h, rfl⟩

variable {ρ ρ' : SurfaceGroup g s →* 𝐆}

/-- **Isomorphic marked manifolds have conjugate holonomies**, for any developing pairs. -/
theorem IsHol.isConjRep (h : X.IsHol ρ) (h' : Y.IsHol ρ') (hi : X.IsIso Y) : IsConjRep ρ ρ' := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  obtain ⟨𝒟', ρ₀', hp', rfl⟩ := h'
  obtain ⟨F, hF, hF', w, hw⟩ := hi
  obtain ⟨k, hk⟩ := exists_conj_of_isCauchyEmb (isCauchyEmb F hF) w hp hp'
  refine ⟨k, fun c => (congrArg (fun γ => ρ₀' (Causal.UniversalCover.deckHom (Y := regFlat Y.carrier) (y₀ := Y.pt) γ)) (hw c)).trans (hk _)⟩

/-- The conjugates of a holonomy are holonomies. -/
theorem IsHol.of_isConjRep (h : X.IsHol ρ) (hc : IsConjRep ρ ρ') : X.IsHol ρ' := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  obtain ⟨k, hk⟩ := hc
  exact ⟨_, _, BTZHolInj.isDevelopingPair_conj (P := regFlat X.carrier) (p₀ := X.pt) hp k, MonoidHom.ext hk⟩

/-- **The holonomy is admissible.** -/
theorem IsHol.isAdmissible (h : X.IsHol ρ) (hgs : 0 < 2 * (g : ℤ) - 2 + s) : IsAdmissible ρ := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  exact isAdmissible_holonomy_printed X.isSpacetime X.isEManifold X.globallyHyperbolic X.cauchyCompact.weak hgs hp X.marking

/-- **The holonomy keeps the sense.** -/
theorem IsHol.isDirect_iff (h : X.IsHol ρ) : BTZAdm.IsDirect ρ ↔ X.IsDirect := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  exact X.marking.isDirect_iff X.isEManifold hp

theorem IsHol.reflect (h : X.IsHol ρ) : X.reflect.IsHol (ρ.comp BTZAdm.reflect) := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  exact ⟨𝒟, ρ₀, hp, rfl⟩

/-- The other sense. -/
theorem IsHol.isOpposite_iff (h : X.IsHol ρ) : BTZAdm.IsOpposite ρ ↔ X.IsOpposite := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  refine forall_congr' fun j => ?_
  have h1 : (linOf (((ρ₀.comp Causal.UniversalCover.deckHom).comp X.marking.equiv.toMonoidHom) (SurfaceGroup.c j)))⁻¹ =
      linOf (ρ₀ (Causal.UniversalCover.deckHom (Y := regFlat X.carrier) (y₀ := X.pt) (X.marking.equiv (SurfaceGroup.c j))⁻¹)) := by
    refine (linOf_inv _).symm.trans (congrArg linOf ((map_inv ρ₀ _).symm.trans (congrArg ρ₀ ?_)))
    exact (map_inv (Causal.UniversalCover.deckHom (Y := regFlat X.carrier) (y₀ := X.pt)) (X.marking.equiv (SurfaceGroup.c j))).symm
  rw [h1]
  obtain ⟨p, hp', h2⟩ := X.marking.peripheral j
  refine ⟨fun h3 => ⟨p, hp', (turnsDirect_iff_isLoopAround X.isEManifold hp (by rw [inv_inv]; exact h2.symm)).1 h3⟩, ?_⟩
  rintro ⟨q, -, h3⟩
  exact turnsDirect_of_isLoopAround X.isEManifold hp h3

/-- **The holonomy is injective on representatives**: for `s ≥ 1`, two marked manifolds with conjugate holonomies are isomorphic as marked manifolds. -/
theorem IsHol.isIso (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : X.IsHol ρ) (h' : Y.IsHol ρ') (hc : IsConjRep ρ ρ') : X.IsIso Y := by
  obtain ⟨𝒟, ρ₀, hp, rfl⟩ := h
  obtain ⟨𝒟', ρ₀', hp', rfl⟩ := h'
  exact exists_iso_of_conj X.isSpacetime X.isEManifold X.globallyHyperbolic X.cauchyCompact.weak X.cauchyMaximal Y.isSpacetime Y.isEManifold
    Y.globallyHyperbolic Y.cauchyCompact.weak Y.cauchyMaximal hgs hs X.marking Y.marking hp hp' hc

theorem IsIso.isDirect_iff (h : X.IsIso Y) : X.IsDirect ↔ Y.IsDirect := by
  obtain ⟨ρ, hρ⟩ := X.exists_isHol
  obtain ⟨ρ', hρ'⟩ := Y.exists_isHol
  have hc := hρ.isConjRep hρ' h
  rw [← hρ.isDirect_iff, ← hρ'.isDirect_iff]
  exact ⟨fun h => h.of_isConjRep hc, fun h => h.of_isConjRep hc.symm⟩

theorem isOpposite_iff_reflect (X : MarkedMfd g s) : X.IsOpposite ↔ X.reflect.IsDirect := by
  obtain ⟨ρ, hρ⟩ := X.exists_isHol
  rw [← hρ.isOpposite_iff, ← hρ.reflect.isDirect_iff, isDirect_comp_reflect_iff]

theorem IsIso.isOpposite_iff (h : X.IsIso Y) : X.IsOpposite ↔ Y.IsOpposite := by
  rw [isOpposite_iff_reflect, isOpposite_iff_reflect]; exact h.reflect.isDirect_iff

end MarkedMfd

/-- The marked manifolds, up to isomorphism. -/
instance markedSetoid (g s : ℕ) : Setoid (MarkedMfd g s) := ⟨MarkedMfd.IsIso, MarkedMfd.IsIso.refl, MarkedMfd.IsIso.symm, MarkedMfd.IsIso.trans⟩

/-- **The deformation space** of l.291 and l.1648, `M_{g,s}(𝔼₀)` in l.1172 and l.1250, as a set: the marked manifolds up to isomorphism. -/
def DefSpace (g s : ℕ) : Type 1 := Quotient (markedSetoid g s)

/-- The admissible representations, up to conjugation by `Isom₀(𝕄)`. -/
instance admSetoid (g s : ℕ) : Setoid {ρ : SurfaceGroup g s →* 𝐆 // IsAdmissible ρ} :=
  ⟨fun ρ ρ' => IsConjRep ρ.1 ρ'.1, fun _ => ⟨1, fun _ => by group⟩, IsConjRep.symm, fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l * k, fun c => by rw [hl, hk]; group⟩⟩

/-- **The set of the classes of admissible representations** (l.1166–1168), the two senses together. -/
def AdmClass (g s : ℕ) : Type := Quotient (admSetoid g s)

/-- The class of a marked manifold. -/
def DefSpace.mk (X : MarkedMfd g s) : DefSpace g s := Quotient.mk _ X

/-- The class of an admissible representation. -/
def AdmClass.mk (ρ : SurfaceGroup g s →* 𝐆) (h : IsAdmissible ρ) : AdmClass g s := Quotient.mk _ ⟨ρ, h⟩

theorem DefSpace.mk_eq_iff {X Y : MarkedMfd g s} : DefSpace.mk X = DefSpace.mk Y ↔ X.IsIso Y := Quotient.eq (r := markedSetoid g s)

theorem AdmClass.mk_eq_iff {ρ ρ' : SurfaceGroup g s →* 𝐆} {h : IsAdmissible ρ} {h' : IsAdmissible ρ'} :
    AdmClass.mk ρ h = AdmClass.mk ρ' h' ↔ IsConjRep ρ ρ' := Quotient.eq (r := admSetoid g s)

theorem DefSpace.exists_mk (x : DefSpace g s) : ∃ X, DefSpace.mk X = x := Quotient.exists_rep x

theorem AdmClass.exists_mk (a : AdmClass g s) : ∃ ρ h, AdmClass.mk ρ h = a := by
  obtain ⟨⟨ρ, h⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨ρ, h, rfl⟩

/-- The **direct part** of the deformation space. -/
def DefSpace.IsDirect : DefSpace g s → Prop := Quotient.lift (s := markedSetoid g s) MarkedMfd.IsDirect fun _ _ h => propext h.isDirect_iff

/-- The **opposite part** of the deformation space. -/
def DefSpace.IsOpposite : DefSpace g s → Prop := Quotient.lift (s := markedSetoid g s) MarkedMfd.IsOpposite fun _ _ h => propext h.isOpposite_iff

/-- The reflection of the deformation space, `μ ↦ μ ∘ r`. -/
noncomputable def DefSpace.reflect : DefSpace g s → DefSpace g s :=
  Quotient.map' (s₁ := markedSetoid g s) (s₂ := markedSetoid g s) MarkedMfd.reflect fun _ _ h => h.reflect

/-- The **direct part** of the classes of admissible representations. -/
def AdmClass.IsDirect : AdmClass g s → Prop :=
  Quotient.lift (s := admSetoid g s) (fun ρ => BTZAdm.IsDirect ρ.1) fun _ _ h => propext ⟨fun h1 => h1.of_isConjRep h, fun h1 => h1.of_isConjRep h.symm⟩

/-- The reflection of the classes, `ρ ↦ ρ ∘ r`. -/
noncomputable def AdmClass.reflect : AdmClass g s → AdmClass g s :=
  Quotient.map' (s₁ := admSetoid g s) (s₂ := admSetoid g s) (fun ρ => ⟨ρ.1.comp BTZAdm.reflect, ρ.2.reflect⟩) fun _ _ h => h.comp_reflect

/-- The **opposite part** of the classes of admissible representations. -/
def AdmClass.IsOpposite : AdmClass g s → Prop :=
  Quotient.lift (s := admSetoid g s) (fun ρ => BTZAdm.IsOpposite ρ.1) fun _ _ h => propext (by
    rw [← isDirect_comp_reflect_iff, ← isDirect_comp_reflect_iff]
    exact ⟨fun h1 => h1.of_isConjRep h.comp_reflect, fun h1 => h1.of_isConjRep h.comp_reflect.symm⟩)

/-! ## 5. The holonomy map -/

/-- **`Hol ∘ Reg`** (l.1172–1176), from the deformation space to the classes of admissible representations, `2g − 2 + s > 0`. -/
noncomputable def hol (hgs : 0 < 2 * (g : ℤ) - 2 + s) : DefSpace g s → AdmClass g s :=
  Quotient.lift (s := markedSetoid g s) (fun X => AdmClass.mk X.exists_isHol.choose (X.exists_isHol.choose_spec.isAdmissible hgs)) fun X Y h =>
    AdmClass.mk_eq_iff.2 (X.exists_isHol.choose_spec.isConjRep Y.exists_isHol.choose_spec h)

variable (hgs : 0 < 2 * (g : ℤ) - 2 + s)

/-- **`Hol ∘ Reg` is well defined**: the class of `X` goes to that of `ρ` if and only if `ρ` is the holonomy of `X` for some developing pair of `reg(X)`; so
neither the developing pair, nor the base point, nor the manifold in its class matters. -/
theorem hol_mk_eq_iff {X : MarkedMfd g s} {ρ : SurfaceGroup g s →* 𝐆} {h : IsAdmissible ρ} : hol hgs (.mk X) = .mk ρ h ↔ X.IsHol ρ := by
  have h1 := X.exists_isHol.choose_spec
  refine (AdmClass.mk_eq_iff (h := h1.isAdmissible hgs)).trans ⟨h1.of_isConjRep, fun h2 => h1.isConjRep h2 (.refl X)⟩

theorem isDirect_hol_iff (x : DefSpace g s) : (hol hgs x).IsDirect ↔ x.IsDirect := by
  obtain ⟨X, rfl⟩ := x.exists_mk
  obtain ⟨ρ, h⟩ := X.exists_isHol
  rw [(hol_mk_eq_iff hgs (h := h.isAdmissible hgs)).2 h]; exact h.isDirect_iff

theorem isOpposite_hol_iff (x : DefSpace g s) : (hol hgs x).IsOpposite ↔ x.IsOpposite := by
  obtain ⟨X, rfl⟩ := x.exists_mk
  obtain ⟨ρ, h⟩ := X.exists_isHol
  rw [(hol_mk_eq_iff hgs (h := h.isAdmissible hgs)).2 h]; exact h.isOpposite_iff

/-- The holonomy commutes with the reflections. -/
theorem hol_reflect (x : DefSpace g s) : hol hgs x.reflect = (hol hgs x).reflect := by
  obtain ⟨X, rfl⟩ := x.exists_mk
  obtain ⟨ρ, h⟩ := X.exists_isHol
  rw [(hol_mk_eq_iff hgs (h := h.isAdmissible hgs)).2 h]
  exact (hol_mk_eq_iff hgs (h := (h.isAdmissible hgs).reflect)).2 h.reflect

theorem DefSpace.reflect_reflect (x : DefSpace g s) : x.reflect.reflect = x := by
  obtain ⟨X, rfl⟩ := x.exists_mk
  exact DefSpace.mk_eq_iff.2 X.reflect_reflect

theorem AdmClass.reflect_reflect (a : AdmClass g s) : a.reflect.reflect = a := by
  obtain ⟨ρ, h, rfl⟩ := a.exists_mk
  exact AdmClass.mk_eq_iff.2 (by rw [comp_reflect_reflect]; exact ⟨1, fun _ => by group⟩)

theorem DefSpace.isDirect_reflect_iff (x : DefSpace g s) : x.reflect.IsDirect ↔ x.IsOpposite := by
  obtain ⟨X, rfl⟩ := x.exists_mk
  exact X.isOpposite_iff_reflect.symm

theorem AdmClass.isDirect_reflect_iff (a : AdmClass g s) : a.reflect.IsDirect ↔ a.IsOpposite := by
  obtain ⟨ρ, h, rfl⟩ := a.exists_mk
  exact isDirect_comp_reflect_iff

include hgs in
/-- **A class of admissible representations is direct or opposite, and not both**, `s ≥ 1`. -/
theorem AdmClass.isOpposite_iff (hs : 0 < s) (a : AdmClass g s) : a.IsOpposite ↔ ¬ a.IsDirect := by
  obtain ⟨ρ, h, rfl⟩ := a.exists_mk
  exact ⟨fun h1 h2 => h.false_of_isDirect_of_isOpposite hs h2 h1, (CuspCover.same_direction hgs hs h).resolve_left⟩

include hgs in
/-- **A marked manifold is direct or opposite, and not both**, `s ≥ 1`: the lines are all turned around in one sense. -/
theorem DefSpace.isOpposite_iff (hs : 0 < s) (x : DefSpace g s) : x.IsOpposite ↔ ¬ x.IsDirect := by
  rw [← isDirect_hol_iff hgs, ← isOpposite_hol_iff hgs]; exact AdmClass.isOpposite_iff hgs hs _

/-- **`Hol ∘ Reg` is injective for `s ≥ 1`** (l.1652–1655). -/
theorem hol_injective (hs : 0 < s) : Injective (hol (g := g) hgs) := by
  intro x y hxy
  obtain ⟨X, rfl⟩ := x.exists_mk
  obtain ⟨Y, rfl⟩ := y.exists_mk
  obtain ⟨ρ, h⟩ := Y.exists_isHol
  rw [(hol_mk_eq_iff hgs (h := h.isAdmissible hgs)).2 h, hol_mk_eq_iff] at hxy
  exact DefSpace.mk_eq_iff.2 (hxy.isIso hgs hs h ⟨1, fun _ => by group⟩)

include hgs in
/-- The classes of the marked manifolds are a set in `Type`, though the manifolds are not; `s ≥ 1`. -/
theorem small_defSpace (hs : 0 < s) : Small.{0} (DefSpace g s) := small_of_injective (hol_injective hgs hs)

/-! ## 6. With the surjectivity -/

/-- **The two forms of the main theorem at once.** `s ≥ 1`, `2g − 2 + s > 0`, and suppose `Hol ∘ Reg` onto. Then
1. it is a bijection of the deformation space with the classes of admissible representations, the sense left free;
2. it is a bijection of the direct part with the direct part; 3. and of the opposite part with the opposite part;
4. each space is the disjoint union of its two parts; 5. the reflections exchange the parts and commute with the map. -/
theorem bijective_of_surjective (hs : 0 < s) (h : Surjective (hol (g := g) hgs)) :
    Bijective (hol (g := g) hgs) ∧
    BijOn (hol hgs) {x | x.IsDirect} {a | a.IsDirect} ∧ BijOn (hol hgs) {x | x.IsOpposite} {a | a.IsOpposite} ∧
    ((∀ x : DefSpace g s, x.IsOpposite ↔ ¬ x.IsDirect) ∧ ∀ a : AdmClass g s, a.IsOpposite ↔ ¬ a.IsDirect) ∧
    (∀ x : DefSpace g s, hol hgs x.reflect = (hol hgs x).reflect ∧ x.reflect.reflect = x ∧ (x.reflect.IsDirect ↔ x.IsOpposite)) := by
  have hi := hol_injective (g := g) hgs hs
  refine ⟨⟨hi, h⟩, ⟨fun x hx => (isDirect_hol_iff hgs x).2 hx, hi.injOn, fun a ha => ?_⟩, ⟨fun x hx => (isOpposite_hol_iff hgs x).2 hx, hi.injOn, fun a ha => ?_⟩,
    ⟨DefSpace.isOpposite_iff hgs hs, AdmClass.isOpposite_iff hgs hs⟩, fun x => ⟨hol_reflect hgs x, x.reflect_reflect, x.isDirect_reflect_iff⟩⟩
  · obtain ⟨x, rfl⟩ := h a
    exact ⟨x, (isDirect_hol_iff hgs x).1 ha, rfl⟩
  · obtain ⟨x, rfl⟩ := h a
    exact ⟨x, (isOpposite_hol_iff hgs x).1 ha, rfl⟩

/-- **The form with the orientation fixed and the form with it free are equivalent**, `s ≥ 1`: the map is a bijection if and only if it is one on the direct
parts. No surjectivity is supposed. -/
theorem bijective_iff_bijOn_direct (hs : 0 < s) : Bijective (hol (g := g) hgs) ↔ BijOn (hol hgs) {x : DefSpace g s | x.IsDirect} {a | a.IsDirect} := by
  refine ⟨fun h => (bijective_of_surjective hgs hs h.2).2.1, fun h => ⟨hol_injective hgs hs, fun a => ?_⟩⟩
  by_cases ha : a.IsDirect
  · obtain ⟨x, -, hx⟩ := h.surjOn ha
    exact ⟨x, hx⟩
  · obtain ⟨x, -, hx⟩ := h.surjOn (show a.reflect.IsDirect from (a.isDirect_reflect_iff).2 ((AdmClass.isOpposite_iff hgs hs a).2 ha))
    exact ⟨x.reflect, by rw [hol_reflect, hx, a.reflect_reflect]⟩

/-- `ρ` is **realized**: it is the holonomy of a marked, connected, globally hyperbolic, Cauchy-compact `𝔼₀`-manifold, *not asked Cauchy-maximal*. This is what
the construction of l.1181–1250 gives. -/
def IsRealized (ρ : SurfaceGroup g s →* 𝐆) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (_ : T2Space M) (_ : ConnectedSpace M) (C : Causal.Causality M) (x₀ : regOpens M)
    (μ : Marking M g s x₀) (𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗) (ρ₀ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆),
    IsSpacetime C ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧ IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ₀ ∧
      ρ = (ρ₀.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom

/-- **The passage to the Cauchy-maximal extension** (l.318): a realized `ρ` is the holonomy of a marked manifold, the maximal Cauchy extension. -/
theorem IsRealized.exists_isHol {ρ : SurfaceGroup g s →* 𝐆} (h : IsRealized ρ) : ∃ X : MarkedMfd g s, X.IsHol ρ := by
  obtain ⟨M, _, _, _, _, C, x₀, μ, 𝒟, ρ₀, hC, hM, hG, hK, hp, rfl⟩ := h
  obtain ⟨N, _, st, D, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hC) hG
  letI : SingularGXStructure 𝐆 𝐗 N := (strEquiv 𝐆 𝐗 N).symm st
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb C D φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hC hD).2 h2
  haveI := hφ.connectedSpace hD
  haveI := hD.t2
  have hN := hφ.isEManifold hD hM
  obtain ⟨μ', hμ', -⟩ := exists_marking_of_isCauchyEmb hC hD hφ μ
  let X : MarkedMfd g s := ⟨N, D, hD, hN, hφ.2, LevelFour.isSmoothCauchyCompact_of_isCauchyEmb hC hD hφ hK,
    (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hD hN).2 h3, regIncl hφ x₀, μ'⟩
  obtain ⟨𝒟', ρ₀', hp'⟩ := Causal.Flat.exists_isDevelopingPair (d := 2) (M := regFlat N) (regIncl hφ x₀)
  obtain ⟨k, hk⟩ := holonomy_regIncl hφ hp hp'
  refine ⟨X, MarkedMfd.IsHol.of_isConjRep (ρ := (ρ₀'.comp Causal.UniversalCover.deckHom).comp μ'.equiv.toMonoidHom) ⟨𝒟', ρ₀', hp', rfl⟩
    (IsConjRep.symm ⟨k, fun c => ?_⟩)⟩
  exact (congrArg (fun γ => ρ₀' (Causal.UniversalCover.deckHom (Y := regFlat N) (y₀ := regIncl hφ x₀) γ)) (hμ' c)).trans (hk _)

/-- **The surjectivity** (l.1250) is the construction: `Hol ∘ Reg` is onto if and only if each admissible representation is realized. -/
theorem hol_surjective_iff : Surjective (hol (g := g) hgs) ↔ ∀ ρ : SurfaceGroup g s →* 𝐆, IsAdmissible ρ → IsRealized ρ := by
  constructor
  · intro h ρ hρ
    obtain ⟨x, hx⟩ := h (.mk ρ hρ)
    obtain ⟨X, rfl⟩ := x.exists_mk
    obtain ⟨𝒟, ρ₀, hp, h1⟩ := (hol_mk_eq_iff hgs).1 hx
    exact ⟨X.carrier, _, _, inferInstance, inferInstance, X.C, X.pt, X.marking, 𝒟, ρ₀, X.isSpacetime, X.isEManifold, X.globallyHyperbolic, X.cauchyCompact, hp, h1⟩
  · intro h a
    obtain ⟨ρ, hρ, rfl⟩ := a.exists_mk
    obtain ⟨X, hX⟩ := (h ρ hρ).exists_isHol
    exact ⟨.mk X, (hol_mk_eq_iff hgs).2 hX⟩

/-- It is enough to realize the direct ones, `s ≥ 1`. -/
theorem hol_surjective_of_direct (hs : 0 < s) (h : ∀ ρ : SurfaceGroup g s →* 𝐆, IsAdmissible ρ → BTZAdm.IsDirect ρ → IsRealized ρ) :
    Surjective (hol (g := g) hgs) := by
  refine ((bijective_iff_bijOn_direct hgs hs).2 ⟨fun x hx => (isDirect_hol_iff hgs x).2 hx, (hol_injective hgs hs).injOn, fun a ha => ?_⟩).2
  obtain ⟨ρ, hρ, rfl⟩ := a.exists_mk
  obtain ⟨X, hX⟩ := (h ρ hρ ha).exists_isHol
  exact ⟨.mk X, hX.isDirect_iff.1 ha, (hol_mk_eq_iff hgs).2 hX⟩

include hgs in
/-- **The form of « Cauchy-compact » does not matter**, once `Hol ∘ Reg` is onto, `s ≥ 1`: a marked, globally hyperbolic, Cauchy-maximal `𝔼₀`-manifold with a
compact Cauchy surface that is smooth and space-like off the singular lines has one that is smooth on the lines too. -/
theorem isSmoothCauchyCompact_of_surjective (hs : 0 < s) (h : Surjective (hol (g := g) hgs)) {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]
    [T2Space M] [ConnectedSpace M] {C : Causal.Causality M} (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hK : CuspCauchy.IsCauchyCompact C) (hm : IsCauchyMaximal C {0}) {x₀ : regOpens M} (μ : Marking M g s x₀) : SmoothCauchy.IsSmoothCauchyCompact C := by
  obtain ⟨𝒟, ρ₀, hp⟩ := Causal.Flat.exists_isDevelopingPair (d := 2) (M := regFlat M) x₀
  obtain ⟨x, hx⟩ := h (.mk _ (isAdmissible_holonomy_printed hC hM hG hK hgs hp μ))
  obtain ⟨X, rfl⟩ := x.exists_mk
  obtain ⟨𝒟', ρ₀', hp', h1⟩ := (hol_mk_eq_iff hgs).1 hx
  obtain ⟨F, hF, -, -⟩ := exists_iso_of_conj X.isSpacetime X.isEManifold X.globallyHyperbolic X.cauchyCompact.weak X.cauchyMaximal hC hM hG hK hm hgs hs
    X.marking μ hp' hp ⟨1, fun c => by rw [← h1]; group⟩
  exact LevelFour.isSmoothCauchyCompact_of_isCauchyEmb X.isSpacetime hC
    (EGeZeroAbsMax.isCauchyEmb_of_isCompact X.isSpacetime hC X.globallyHyperbolic X.cauchyCompact.weak.weak hG hF F.injective) X.cauchyCompact

/-! ## 7. An instance of the classes -/

/-- **`(g, s) = (0, 3)`**: both parts of `AdmClass 0 3` have a point, and these are exchanged by the reflection and are not equal. If `Hol ∘ Reg` is onto, both
parts of `DefSpace 0 3` have one. -/
theorem exists_zero_three : ∃ a : AdmClass 0 3, a.IsDirect ∧ a.reflect.IsOpposite ∧ a ≠ a.reflect ∧
    (Surjective (hol (g := 0) (s := 3) (by norm_num)) → ∃ x : DefSpace 0 3, x.IsDirect ∧ x.reflect.IsOpposite ∧ hol (by norm_num) x = a) := by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := exists_two_copies
  refine ⟨.mk ρ h1, h2, h4, fun h => h5 (AdmClass.mk_eq_iff (h' := h3).1 h), fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (.mk ρ h1)
  have h6 : x.IsDirect := (isDirect_hol_iff (by norm_num) x).1 (by rw [hx]; exact h2)
  exact ⟨x, h6, by rw [← DefSpace.isDirect_reflect_iff, x.reflect_reflect]; exact h6, hx⟩

end Marked

end DeformationSpace

end GX
