import GX.BBS.SheetType

/-!
# When the sheet of a model is regular; the circles at one point; one type along a connected part of the singular set

Written by the auditor of `T-gx-sheet-type` (`lean-gx/campaign/T-gx-sheet-type/AUDIT-1.json`), for Theorem `thm:type` of Chapter 4 of
`lectures/particles`, in every dimension `n + 1`, `n = 2 + m`. No ledger label is claimed. 0 `sorry`.

* `SheetDev.regular_iff`, **(1)**: in the model along `P` over a circle `L`, the points of the sheet are regular if and only if `L` is
  isomorphic to the circle of all the directions at `P`. So a circle which covers that of the directions `k ≥ 2` times (by hand: for a
  time-like `P`, the angle `2πk`) gives a singular sheet, although its holonomy is `1`. `SheetDev.regular_iff_injective`: iff the holonomy is `1` and the developing map is
  injective on one turn.
* `isSheetIso_of_isIso`, **(2)**: if a singular point is on a sheet over `L`, along `P`, and on a sheet over `L'`, along `P'`, an element of
  `SO₀(1, n)` carries `P` to `P'` and `L` to `L'`. With `exists_isIso_of_isSheetIso`: two singular points on sheets have isomorphic
  neighbourhoods iff their circles are isomorphic in this sense, `exists_isIso_iff`.
* `onSheet_of_isPreconnected`, **(3)**: along a connected set of singular points which are all on sheets, the model is the same, so the
  circle too, up to an isometry. `HasSheetType.of_isPreconnected`: the type is the same.

## Hypothesis checklist

| `thm:type` of the chapter | here |
|---|---|
| (1) « the points of the sheet are regular if `L` is regular, and singular if it is not » | ✓ `SheetDev.regular_iff`, for each point; « regular » is « isomorphic to `S(P)` », `S(P) = Dir P` |
| (2) « `x` a singular point » | ✓ carried, and needed: a regular point is on the sheets of the regular models along every `P`, time-like or not |
| (2) « `B(P) = P'`, and `L'` is isomorphic to `L` carried by `B` » | ✓ `IsSheetIso` |
| (3) « two points of one particle » | ✓ two points of a preconnected set of points which are on sheets; a particle is a component of the set of all of them |

## SCOPE (disclosed)

* **(a)** Flat only, `n ≥ 2`, `P` of any kind, every developing datum `Δ` of the circle.
* **(b)** The names of the chapter (angle, number of turns, sign, beginning or end) are read on the class `{t, t⁻}` of `HasSheetType`, with
  `HasSheetType.unique`. The rapidity of a tachyon is not in the type; by (2) and (3) it is constant too, by hand.
* **(c)** That the component of a point is a sub-manifold is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz)
open Module

section Regular

variable {m : ℕ} {P : Submodule ℝ (𝕄 (2 + m))}

/-- **The standard model is `ℝ^{1,2+m}`**: the circle of all the directions at `P` has developing data for which `(0, v)` is a regular
point of the model, for every `v`. -/
theorem exists_sheetDev_regular (hP : finrank ℝ P = m + 1) : ∃ Δ : SheetDev P (Dir P),
    ∀ v : P, letI := Δ.model; ((0 : ℂ), v) ∉ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × P) := by
  obtain ⟨R⟩ := nonempty_reading hP
  let e : (𝕄 (2 + m) ⧸ P) ≃ₗ[ℝ] ℂ := R.quot.trans (tpHSEquiv R.p)
  let φ : Dir P ≃ₜ Circle := (raySphereHomeomorph e).trans raySphereComplexHomeomorph
  obtain ⟨s, hs⟩ := P.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective P))
  have hs' : ∀ z, (Submodule.Quotient.mk (s z) : 𝕄 (2 + m) ⧸ P) = z := fun z => LinearMap.congr_fun hs z
  let k : ℂ →ₗ[ℝ] 𝕄 (2 + m) := s ∘ₗ (e.symm : ℂ →ₗ[ℝ] 𝕄 (2 + m) ⧸ P)
  have hk : ∀ z, (Submodule.Quotient.mk (k z) : 𝕄 (2 + m) ⧸ P) = e.symm z := fun z => hs' _
  have hkc : Continuous k := LinearMap.continuous_of_finiteDimensional k
  have hp : ∀ θ : ℝ, RP1.proj (θ + 1) = RP1.proj θ := fun θ => (isPeriodicCover_of_homeomorph φ).add_one θ |> φ.symm.injective
  let Δ : SheetDev P (Dir P) :=
    { E := φ.symm ∘ RP1.proj
      periodic := isPeriodicCover_of_homeomorph φ
      δ := φ.symm ∘ RP1.proj
      dev := fun θ => ⟨1, Eventually.of_forall fun t => by rw [one_smul, chartAt_self_eq]; rfl⟩
      A := 1
      u := fun θ => k (RP1.proj θ : Circle)
      continuous_u := hkc.comp (RP1.continuous_coe.comp RP1.continuous_proj)
      points := fun θ => by
        have h0 : ((RP1.proj θ : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
        have h1 : 0 < ‖e.symm ((RP1.proj θ : Circle) : ℂ)‖ := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 h0)
        refine ⟨_, h1, ?_⟩
        have h2 : (((φ.symm ∘ RP1.proj) θ : Dir P) : 𝕄 (2 + m) ⧸ P) =
            ‖e.symm ((RP1.proj θ : Circle) : ℂ)‖⁻¹ • e.symm ((RP1.proj θ : Circle) : ℂ) := rfl
        rw [h2, smul_inv_smul₀ h1.ne']
        exact hk _
      add_one := fun θ => by rw [hp]; rfl }
  refine ⟨Δ, fun v => ?_⟩
  -- the developing map is a linear isomorphism after the projection of the cylinder
  let Λ : (ℂ × P) →ₗ[ℝ] 𝕄 (2 + m) := P.subtype ∘ₗ LinearMap.snd ℝ ℂ P + k ∘ₗ LinearMap.fst ℝ ℂ P
  have hΛ : ∀ x : ℂ × P, Λ x = (x.2 : 𝕄 (2 + m)) + k x.1 := fun _ => rfl
  have hinj : Function.Injective Λ := (injective_iff_map_eq_zero Λ).2 fun x hx => by
    rw [hΛ] at hx
    have h1 := congrArg (fun v => (Submodule.Quotient.mk v : 𝕄 (2 + m) ⧸ P)) hx
    simp only [Submodule.Quotient.mk_add, hk, (Submodule.Quotient.mk_eq_zero P).2 x.2.2, zero_add, Submodule.Quotient.mk_zero] at h1
    have h2 : x.1 = 0 := e.symm.map_eq_zero_iff.1 h1
    rw [h2, map_zero, add_zero] at hx
    exact Prod.ext h2 (Subtype.ext hx)
  have hsurj : Function.Surjective Λ := fun w => by
    refine ⟨(e (Submodule.Quotient.mk w), ⟨w - k (e (Submodule.Quotient.mk w)), ?_⟩), ?_⟩
    · refine (Submodule.Quotient.mk_eq_zero P).1 ?_
      rw [Submodule.Quotient.mk_sub, hk, LinearEquiv.symm_apply_apply, sub_self]
    · rw [hΛ]; exact sub_add_cancel _ _
  let ψ : (ℂ × P) ≃ₜ 𝕄 (2 + m) := (LinearEquiv.ofBijective Λ ⟨hinj, hsurj⟩).toContinuousLinearEquiv.toHomeomorph
  letI := Δ.model
  refine not_not.2 ((cylinder_regular_iff Δ.isLocalHomeomorph_leafDev (leafDev_add_one Δ.A Δ.add_one)
    Δ.model.isMaximalAEAtlas_aeAtlas Δ.cylCharts_subset v).2 ⟨ψ.toOpenPartialHomeomorph, trivial, fun y _ => ?_⟩)
  show Λ (cylProj P y) = leafDev P Δ.u y
  rw [hΛ]
  have h1 : (cylProj P y).1 = (y.1 : ℝ) • ((RP1.proj y.2.1 : Circle) : ℂ) := by
    rw [RP1.proj, Circle.coe_exp]; rfl
  rw [h1, map_smul]; rfl

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L]

/-- At a regular point of the sheet the holonomy is `1`, and the developing map is injective on one turn. -/
theorem SheetDev.injective_of_regular (Δ : SheetDev P L) {v : P}
    (h : letI := Δ.model; ((0 : ℂ), v) ∉ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × P)) :
    Δ.A = 1 ∧ ∀ s t, Δ.δ s = Δ.δ t → ∃ n : ℤ, t = s + n := by
  letI := Δ.model
  have hA : Δ.A = 1 := by
    by_contra hA
    exact h (by rw [Δ.sing_eq_of_ne_one hA]; rfl)
  refine ⟨hA, fun s t hst => ?_⟩
  obtain ⟨ψ, h0, hψ⟩ := (cylinder_regular_iff Δ.isLocalHomeomorph_leafDev (leafDev_add_one Δ.A Δ.add_one)
    Δ.model.isMaximalAEAtlas_aeAtlas Δ.cylCharts_subset v).1 (not_not.1 h)
  obtain ⟨b, hb, h1⟩ := Δ.points s
  obtain ⟨c, hc, h2⟩ := Δ.points t
  rw [← hst] at h2
  -- `c u(s) − b u(t)` is in `P`
  have hw : c • Δ.u s - b • Δ.u t ∈ P := (Submodule.Quotient.mk_eq_zero P).1 (by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, h1, h2, smul_comm, sub_self])
  -- two points of the cylinder near the sheet with the same image
  let y : ℕ → Ioi (0 : ℝ) × ℝ × P := fun j => (⟨c / ((j : ℝ) + 1), mem_Ioi.2 (by positivity)⟩, s, v)
  let y' : ℕ → Ioi (0 : ℝ) × ℝ × P := fun j => (⟨b / ((j : ℝ) + 1), mem_Ioi.2 (by positivity)⟩, t, v + (1 / ((j : ℝ) + 1)) • ⟨_, hw⟩)
  have hlim : ∀ a : ℝ, Tendsto (fun j : ℕ => a / ((j : ℝ) + 1)) atTop (𝓝 0) := fun a =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hy : Tendsto (fun j => cylProj P (y j)) atTop (𝓝 ((0 : ℂ), v)) := by
    refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ((hlim c).congr fun j => ?_)) tendsto_const_nhds
    exact (norm_cylProj_fst (y j)).symm
  have hy' : Tendsto (fun j => cylProj P (y' j)) atTop (𝓝 ((0 : ℂ), v)) := by
    refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ((hlim b).congr fun j => ?_)) ?_
    · exact (norm_cylProj_fst (y' j)).symm
    · have := ((hlim 1).smul_const (⟨_, hw⟩ : P)).const_add v
      rwa [zero_smul, add_zero] at this
  obtain ⟨j, hj, hj'⟩ := ((hy.eventually (ψ.open_source.mem_nhds h0)).and (hy'.eventually (ψ.open_source.mem_nhds h0))).exists
  have hD : leafDev P Δ.u (y j) = leafDev P Δ.u (y' j) := by
    show (v : 𝕄 (2 + m)) + (c / ((j : ℝ) + 1)) • Δ.u s =
      ((v : 𝕄 (2 + m)) + (1 / ((j : ℝ) + 1)) • (c • Δ.u s - b • Δ.u t)) + (b / ((j : ℝ) + 1)) • Δ.u t
    module
  have h3 : cylProj P (y j) = cylProj P (y' j) := ψ.injOn hj hj' (by rw [hψ _ hj, hψ _ hj', hD])
  obtain ⟨n, hn⟩ := cylProj_eq_iff.1 h3
  exact ⟨n, congrArg (fun z => z.2.1) hn⟩

/-- If the holonomy is `1` and the developing map is injective on one turn, the circle is the circle of the directions at `P`. -/
theorem SheetDev.exists_homeo_of_injective (hP : finrank ℝ P = m + 1) (hC : IsCircle L) (Δ : SheetDev P L) (hA : Δ.A = 1)
    (hi : ∀ s t, Δ.δ s = Δ.δ t → ∃ n : ℤ, t = s + n) :
    ∃ φ : L ≃ₜ Dir P, ∀ x, ∃ a : fixer P, ∀ᶠ y in 𝓝 x, φ y = a • chartAt (Dir P) x y := by
  have hq : IsOpenQuotientMap Δ.E := ⟨Δ.periodic.surjective, Δ.periodic.isCoveringMap.continuous,
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have hper : Function.Periodic Δ.δ 1 := fun θ => by rw [Δ.δ_add_one, hA, one_smul]
  have hδ : ∀ s t, Δ.E s = Δ.E t → Δ.δ s = Δ.δ t := fun s t h => by
    obtain ⟨n, rfl⟩ := Δ.periodic.fiber _ _ h
    have := hper.int_mul n s
    rw [mul_one] at this; exact this.symm
  let f : L → Dir P := fun x => Δ.δ (Classical.choose (Δ.periodic.surjective x))
  have hf : ∀ θ, f (Δ.E θ) = Δ.δ θ := fun θ => hδ _ _ (Classical.choose_spec (Δ.periodic.surjective (Δ.E θ)))
  have hfc : Continuous f := hq.isQuotientMap.continuous_iff.2 (by
    rw [show f ∘ Δ.E = Δ.δ from funext hf]; exact Δ.isLocalHomeomorph_δ.continuous)
  have hinj : Function.Injective f := fun x x' h => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective x
    obtain ⟨t, rfl⟩ := Δ.periodic.surjective x'
    rw [hf, hf] at h
    obtain ⟨n, rfl⟩ := hi _ _ h
    exact (Δ.periodic.add_int s n).symm
  obtain ⟨χ⟩ := hC
  haveI : CompactSpace L := χ.symm.compactSpace
  obtain ⟨R⟩ := nonempty_reading hP
  obtain ⟨χ'⟩ := isCircle_link (p := R.p)
  haveI : PreconnectedSpace (Dir P) := ⟨by
    rw [← (R.dir.trans χ').symm.surjective.range_eq]; exact isPreconnected_range (R.dir.trans χ').symm.continuous⟩
  -- the image is open and compact
  have hsurj : Function.Surjective f := by
    have h1 : IsClopen (range f) := ⟨(isCompact_range hfc).isClosed, by
      have : range f = range Δ.δ := by
        ext z; constructor
        · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨θ, rfl⟩; exact ⟨Δ.E θ, hf θ⟩
      rw [this]; exact Δ.isLocalHomeomorph_δ.isOpenMap.isOpen_range⟩
    exact range_eq_univ.1 (h1.eq_univ ⟨_, mem_range_self (Δ.E 0)⟩)
  let φ : L ≃ₜ Dir P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc
  refine ⟨φ, fun x => ?_⟩
  obtain ⟨θ, rfl⟩ := Δ.periodic.surjective x
  obtain ⟨a, ha⟩ := Δ.dev θ
  refine ⟨a, ?_⟩
  rw [← Δ.periodic.isCoveringMap.isLocalHomeomorph.map_nhds_eq θ, eventually_map]
  exact ha.mono fun t ht => (hf t).trans ht

/-- The identity carries the directions to themselves. -/
theorem dirMap_one (h : P.map ((1 : lorentz (2 + m)).1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P) (σ : Dir P) : dirMap 1 h σ = σ := by
  obtain ⟨v, hv⟩ := exists_vector σ
  exact (hv.map 1 h).unique hv

/-- **(1) When the sheet of a model is regular.** In the model along `P` over a circle `L`, a point of the sheet is regular if and only if
`L` is isomorphic to the circle of the directions at `P`: a homeomorphism `φ : L → S(V/P)` which, read in each chart, is an element of `Γ_P`. -/
theorem SheetDev.regular_iff (hP : finrank ℝ P = m + 1) (hC : IsCircle L) (Δ : SheetDev P L) (v : P) :
    (letI := Δ.model; ((0 : ℂ), v) ∉ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × P)) ↔
      ∃ φ : L ≃ₜ Dir P, ∀ x, ∃ a : fixer P, ∀ᶠ y in 𝓝 x, φ y = a • chartAt (Dir P) x y := by
  constructor
  · intro h
    obtain ⟨hA, hi⟩ := Δ.injective_of_regular h
    exact Δ.exists_homeo_of_injective hP hC hA hi
  · rintro ⟨φ, hφ⟩
    have h1 : P.map ((1 : lorentz (2 + m)).1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P := Submodule.map_id P
    have H : IsSheetIso P P L (Dir P) := ⟨1, h1, φ, fun x => by
      obtain ⟨a, ha⟩ := hφ x
      refine ⟨a, ha.mono fun y hy => ?_⟩
      rw [chartAt_self_eq, dirMap_one h1]; exact hy⟩
    obtain ⟨Δ₀, h0⟩ := exists_sheetDev_regular hP
    obtain ⟨I⟩ := H.nonempty_iso hP Δ Δ₀
    obtain ⟨Ψ, h2, -, h3, -⟩ := I.exists_model_iso hP
    have h4 := (isIso_of_isAEMorphismOf h3).1 (0, v) trivial
    have h5 : Ψ (0, v) = (0, (Ψ (0, v)).2) := Prod.ext (h2 v).1 rfl
    intro h6
    have h7 : Ψ (0, v) ∈ Δ₀.model.toChartStructure.sing := h4.2 h6
    rw [h5] at h7
    exact h0 _ h7

/-- The same, on the developing data: the holonomy is `1` and the developing map is injective on one turn. -/
theorem SheetDev.regular_iff_injective (hP : finrank ℝ P = m + 1) (hC : IsCircle L) (Δ : SheetDev P L) (v : P) :
    (letI := Δ.model; ((0 : ℂ), v) ∉ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × P)) ↔
      Δ.A = 1 ∧ ∀ s t, Δ.δ s = Δ.δ t → ∃ n : ℤ, t = s + n :=
  ⟨Δ.injective_of_regular, fun h => (Δ.regular_iff hP hC v).2 (Δ.exists_homeo_of_injective hP hC h.1 h.2)⟩

end Regular

section Point

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M]

/-- **(2) The circles at one singular point are isomorphic.** Let `x` be a singular point with two neighbourhoods isomorphic to open sets of
the models along `P`, over `L`, and along `P'`, over `L'`, in which `x` goes to the sheet. An element of `SO₀(1, 2 + m)` carries `P` to `P'`
and, followed by a homeomorphism `L → L'`, the structure of `L` to that of `L'`. It is enough that `x` is singular in `M`; for a regular `x` it is
false, `P` and `P'` may be of different kinds. -/
theorem isSheetIso_of_isIso {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L]
    [TopologicalSpace L'] [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] (hP : finrank ℝ P = m + 1)
    (hP' : finrank ℝ P' = m + 1) {Δ : SheetDev P L} {Δ' : SheetDev P' L'} {φ : OpenPartialHomeomorph M (ℂ × P)}
    {φ' : OpenPartialHomeomorph M (ℂ × P')} {x : M} (hx : x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) M) (hxφ : x ∈ φ.source)
    (h0 : (φ x).1 = 0) (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) (hxφ' : x ∈ φ'.source) (h0' : (φ' x).1 = 0)
    (hφ' : S.toChartStructure.IsIso Δ'.model.toChartStructure φ') : IsSheetIso P P' L L' := by
  have hsrc : φ x ∈ (φ.symm.trans φ').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hxφ, by rw [mem_preimage, φ.left_inv hxφ]; exact hxφ'⟩
  obtain ⟨I⟩ := Δ.nonempty_iso_of_germ hP hP' Δ' (ψ := φ.symm.trans φ') hsrc h0
    (by rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hxφ]; exact h0')
    ((hφ.1 x hxφ).2 hx) (hφ.symm.trans hφ')
  exact I.isSheetIso

/-- **Two singular points on sheets have isomorphic neighbourhoods if and only if their circles are isomorphic.** -/
theorem exists_isIso_iff {N : Type*} [TopologicalSpace N] [S' : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) N]
    {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
    [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] (hP : finrank ℝ P = m + 1) (hP' : finrank ℝ P' = m + 1)
    {Δ : SheetDev P L} {Δ' : SheetDev P' L'} {φ : OpenPartialHomeomorph M (ℂ × P)}
    {φ' : OpenPartialHomeomorph N (ℂ × P')} {x : M} {y : N} (hxs : x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) M)
    (hx : x ∈ φ.source) (hx0 : (φ x).1 = 0)
    (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) (hy : y ∈ φ'.source) (hy0 : (φ' y).1 = 0)
    (hφ' : S'.toChartStructure.IsIso Δ'.model.toChartStructure φ') :
    (∃ ψ : OpenPartialHomeomorph M N, x ∈ ψ.source ∧ ψ x = y ∧ S.toChartStructure.IsIso S'.toChartStructure ψ) ↔
      IsSheetIso P P' L L' := by
  refine ⟨?_, fun H => exists_isIso_of_isSheetIso hP' H hx hx0 hφ hy hy0 hφ'⟩
  rintro ⟨ψ, hxψ, rfl, hψ⟩
  refine isSheetIso_of_isIso hP hP' (φ' := ψ.trans φ') hxs hx hx0 hφ ?_ ?_ (hψ.trans hφ')
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxψ, hy⟩
  · exact hy0

/-- **« `x` is on a sheet with the model `Δ` »**: an open neighbourhood of `x` is isomorphic to an open set of the model, and `x` goes to the
sheet. It is not asked that `x` is singular. -/
def OnSheet {P : Submodule ℝ (𝕄 (2 + m))} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] (Δ : SheetDev P L) (x : M) : Prop :=
  ∃ φ : OpenPartialHomeomorph M (ℂ × P), x ∈ φ.source ∧ (φ x).1 = 0 ∧ S.toChartStructure.IsIso Δ.model.toChartStructure φ

/-- If one singular point has the two models `Δ` and `Δ'`, every point with the model `Δ'` has the model `Δ`. -/
theorem OnSheet.transfer {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
    [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] (hP : finrank ℝ P = m + 1) (hP' : finrank ℝ P' = m + 1)
    {Δ : SheetDev P L} {Δ' : SheetDev P' L'} {x y : M} (hx : x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) M) (h : OnSheet Δ x)
    (h' : OnSheet Δ' x) (hy : OnSheet Δ' y) : OnSheet Δ y := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  obtain ⟨φ', h1', h2', h3'⟩ := h'
  obtain ⟨χ, k1, k2, k3⟩ := hy
  obtain ⟨I⟩ := (isSheetIso_of_isIso hP' hP hx h1' h2' h3' h1 h2 h3).nonempty_iso hP Δ' Δ
  obtain ⟨Ψ, -, e2, e3, -⟩ := I.exists_model_iso hP
  exact ⟨χ.trans Ψ.toOpenPartialHomeomorph, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨k1, trivial⟩, (e2 _).2 k2,
    k3.trans (isIso_of_isAEMorphismOf e3)⟩

/-- **(3) One model along a connected set of singular points**: if each point of a preconnected set `T` of singular points is on a sheet, and
one of them has the model `Δ`, over a circle `L`, all of them have it. So the whole circle, and not only its type, is the same along a particle. -/
theorem onSheet_of_isPreconnected {P : Submodule ℝ (𝕄 (2 + m))} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L]
    (hP : finrank ℝ P = m + 1) {Δ : SheetDev P L} {T : Set M} (hT : IsPreconnected T) (hall : ∀ y ∈ T, ∃ c, HasSheetType m y c)
    {x y : M} (hx : x ∈ T) (hy : y ∈ T) (h : OnSheet Δ x) : OnSheet Δ y := by
  have h1 : OnSheet Δ y = OnSheet Δ x := by
    refine eq_of_locally_const hT (f := fun z => OnSheet Δ z) (fun z hz => ?_) hy hx
    obtain ⟨_, hzs, P', hP', L', _, _, _, -, Δ', φ, hzφ, h0, hφ, -⟩ := hall z hz
    filter_upwards [φ.open_source.mem_nhds hzφ] with w hw hwT
    have hws : w ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) M := (hall w hwT).choose_spec.1
    have h2 : OnSheet Δ' w := ⟨φ, hw, Δ'.sing_subset ((hφ.1 w hw).2 hws), hφ⟩
    have h3 : OnSheet Δ' z := ⟨φ, hzφ, h0, hφ⟩
    exact propext ⟨fun h => h.transfer hP hP' hws h2 h3, fun h => h.transfer hP hP' hzs h3 h2⟩
  rw [h1]; exact h

/-- **One type along a connected set of singular points**: if each point of a preconnected set of singular points is on a sheet, and one of
them on a sheet of type `c`, all are on sheets of type `c`. -/
theorem HasSheetType.of_isPreconnected {T : Set M} (hT : IsPreconnected T) (hall : ∀ y ∈ T, ∃ c, HasSheetType m y c) {x y : M}
    (hx : x ∈ T) (hy : y ∈ T) {c : Set LinkType} (h : HasSheetType m x c) : HasSheetType m y c := by
  choose! f hf using hall
  have h1 : f y = f x := by
    refine eq_of_locally_const hT (f := f) (fun z hz => ?_) hy hx
    filter_upwards [(hf z hz).eventually] with w hw hwT
    exact (hf w hwT).unique (hw (hf w hwT).1)
  rw [h.unique (hf x hx), ← h1]
  exact hf y hy

end Point

end GX.Leaf
