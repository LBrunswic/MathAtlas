import GX.BBS.ScatterPairAngle

/-!
# The product of turns around points of `ℍ²` which are not all equal is a submersion, and `2N − 6` parameters are left

Research target `T-gx-scatter-submersion` (`roadmap/roadmap.toml`), for Chapter 8 of `lectures/particles`.
Source: `lectures/particles/audit/dossier-5-scattering.md`, § 3, step 1, and § 10, F3. No ledger label is
claimed. 0 `sorry`.

> `μ` is a submersion at `p` if the `p_i` are not all equal. […] So `μ⁻¹(1)`, without the points where all the
> `p_i` coincide, is a submanifold of dimension `2N − 3`. `G` acts on it freely […] and properly […]. So the
> quotient is a Hausdorff manifold of dimension `2N − 6`. (dossier 5, § 3)

## Main declarations (namespace `GX.Scatter`)

`𝔼 = End(ℝ^{1,2})`, a normed algebra. `mu a b u = A₁(u₁) ⋯ A_N(u_N) ∈ 𝔼`, with `A_i(u) = axial (a_i) (b_i) u`, an
element of axis `u`: a turn, a boost or a null turn, as `Q(u) < 0`, `> 0`, `= 0`. It is an isometry if
`a² = 2b + b² Q(u)`, and then, for `u ≠ 0`, the identity only if `b = 0`. `turnProd α p` is the case of the turns of angles `α_i`.

* **The differential.** `hasStrictFDerivAt_mu`: `dmu` is the derivative of `mu` on `(ℝ^{1,2})^N`. The axis `u_i`
  moves on the surface `{Q = Q(u_i)}`, of tangent space `u_i^⊥`. The Lie algebra is `{X antisymmetric}`, and it is
  `{v ↦ x × v}`: `antisymm_iff`.
  `mu_submersion`: if the `u_i` are not all on one line, every `X ∘ μ(u)`, `X` antisymmetric, is the image of
  a tangent vector. `mu_submersion_iff`: and only then.
* **The stabiliser.** `eq_one_of_fixed`, `action_free`: an element of `SO₀(1,2)` which fixes two vectors not on
  one line is `1`.
* **The count.** `count`: if `μ(u) = 1`, the tangent space of the fibre has dimension `2N − 3`, it contains the
  one of the orbit, of dimension `3`, and the quotient has dimension `2N − 6`.
* `turn_submersion`: the three together for turns of angles not in `2πℤ` around points of `ℍ²` not all equal.
  `turnProd_eq`: the product is in `SO₀(1,2)`, the image of the product of the lifts in `G̃`.
* **The action is proper**: `action_proper`, for `N ≥ 1` points of `ℍ²`: for `K` compact, the set of the `g` with
  `g K ∩ K ≠ ∅` is compact.
* **`2N − 6` parameters, without a quotient.** `Slice i j`: `p_i` is the base point and `p_j` is on a fixed
  half-line from it. `existsUnique_slice`: every system with `p_i ≠ p_j` has one and only one image in the slice.
  By `mu_lorentz` the image has the product `1` if the system has. `slice_chart`: near each of its points, the part
  `μ = 1` of the slice is homeomorphic to an open set of a vector space of dimension `2N − 6`. There are such points
  only for `N ≥ 3`; for `N = 3` they are isolated in the slice. `exists_chart`, with no slice: the fibre itself, dimension `2N − 3`.
* **Boosts.** The submersion, the freeness, the count and `exists_chart` hold for boosts and null turns as well. **Properness
  does not**: `action_boost_unbounded`, and `boost_orbits_not_separated`: two different orbits of pairs of axes of
  boosts, not on one line, which no neighbourhoods separate.
* **Instances.** `two_into_two`: angles `θ₁, θ₂, −θ₂, −θ₁` around `o, p, p, o`; all the hypotheses hold, `N = 4`, and
  the dimension is `2`. `example_golden_two_into_two`: with the numbers of `GX.Scatter.example_golden`.
  `axial_boost`: a boost of the library in the formula.

## Hypothesis checklist

| target | here |
|---|---|
| « turns of given angles, not multiples of 2π » | ✓ `cos α_i ≠ 1`; for general axes `b_i ≠ 0` |
| « points of ℍ², not all equal » | ✓ `∃ i j, p_i ≠ p_j`; for general axes, two of them not on one line |
| « submersion » | ✓ the derivative, on `∏ T_{p_i}ℍ²`, is onto the tangent space of `SO₀(1,2)` at the product |
| « acts freely » | ✓ |
| « and properly » | ✓ for points of `ℍ²`; false for axes of boosts |
| « 2N − 6 parameters are left » | ⚠ read: `turn_submersion` (3), and `existsUnique_slice` with `slice_chart`; the quotient as a topological manifold of dimension `2N − 6` is in `GX.BBS.ScatterQuotient` |

## SCOPE (disclosed)

* **(a) The quotient is not built here.** `{μ = 1, not all equal}/SO₀(1,2)`, with the quotient topology, is a
  topological manifold of dimension `2N − 6`, for points of `ℍ²`: `GX.BBS.ScatterQuotient`. That the charts and their
  changes are smooth is not stated, there or here.
* **(b)** `Q = const` and `SO₀(1,2)` are not given as manifolds: their tangent spaces `u^⊥` and `{X ∘ μ}` are written down.
  The charts of `slice_chart` are homeomorphisms; the library gives them from the implicit function theorem.
* **(c)** The step from the representations to the spheres with singularities (§ 3, step 2, of the dossier) is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal (`Causal.Flat`) through
`GX.BBS.ScatterPairAngle`, no `Causal.*` import (DEC-33).
-/

noncomputable section

open Set Real Filter Topology
open GX.ConeRecutCircle (lor lor_mul)

namespace GX.Scatter

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The continuous endomorphisms of `ℝ^{1,2}`, a normed algebra of dimension `9`. -/
local notation "𝔼" => (Causal.Minkowski 2 →L[ℝ] Causal.Minkowski 2)

open Causal.Flat (minkB)

/-! ### The Lie algebra -/

/-- `u ↦ (v ↦ u × v)`, a linear map from `ℝ^{1,2}` to its endomorphisms. -/
def ad : 𝕄 →L[ℝ] 𝔼 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap (cross u)
      map_add' := fun u v => by
        refine ContinuousLinearMap.ext fun w => ?_
        simp only [LinearMap.coe_toContinuousLinearMap', add_apply, cross_apply]
        apply mink3_ext <;> simp <;> ring
      map_smul' := fun r u => by
        refine ContinuousLinearMap.ext fun w => ?_
        simp only [LinearMap.coe_toContinuousLinearMap', smul_apply, cross_apply,
          RingHom.id_apply]
        apply mink3_ext <;> simp <;> ring }

theorem ad_apply (u v : 𝕄) : ad u v = cross u v := rfl

/-- The form as a linear form in its first argument. -/
def formL (u : 𝕄) : 𝕄 →ₗ[ℝ] ℝ where
  toFun v := minkB v u
  map_add' v w := by simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
  map_smul' r v := by
    simp only [minkB_coords, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The plane `u^⊥`. For `u ≠ 0` it is the tangent space at `u` of the surface `{Q = Q(u)}`. -/
def perp (u : 𝕄) : Submodule ℝ 𝕄 := LinearMap.ker (formL u)

theorem mem_perp {u v : 𝕄} : v ∈ perp u ↔ minkB v u = 0 := Iff.rfl

theorem finrank_mink : Module.finrank ℝ 𝕄 = 3 := by
  rw [LinearEquiv.finrank_eq coord3]; simp

theorem formL_ne_zero {u : 𝕄} (hu : u ≠ 0) : formL u ≠ 0 := fun h => hu <|
  eq_of_minkB fun w => by
    have := congrArg (fun f : 𝕄 →ₗ[ℝ] ℝ => f w) h
    have h1 : minkB w u = 0 := this
    rw [Causal.Flat.minkB_comm, h1, minkB_coords]; simp

theorem finrank_perp {u : 𝕄} (hu : u ≠ 0) : Module.finrank ℝ (perp u) = 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (formL u)
  have h2 : LinearMap.range (formL u) = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective (formL_ne_zero hu))
  rw [h2, finrank_top, Module.finrank_self, finrank_mink] at h1
  show Module.finrank ℝ (LinearMap.ker (formL u)) = 2
  omega

theorem cross_mem_perp (u v : 𝕄) : cross u v ∈ perp u := by
  rw [mem_perp, minkB_cross, vol3_eq]; ring

theorem ker_cross {u : 𝕄} (hu : u ≠ 0) : LinearMap.ker (cross u) = ℝ ∙ u := by
  ext v
  rw [LinearMap.mem_ker, cross_eq_zero_iff hu, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

/-- A linear map with values in `u^⊥`, whose kernel is the line of `u`, is onto `u^⊥`. -/
theorem range_eq_perp {u : 𝕄} (hu : u ≠ 0) {T : 𝕄 →ₗ[ℝ] 𝕄} (h1 : ∀ v, T v ∈ perp u)
    (h2 : ∀ v, T v = 0 → cross u v = 0) : LinearMap.range T = perp u := by
  refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, rfl⟩; exact h1 v) ?_
  have h3 := LinearMap.finrank_range_add_finrank_ker T
  have h4 : Module.finrank ℝ (LinearMap.ker T) ≤ 1 := by
    have : LinearMap.ker T ≤ ℝ ∙ u := by
      rw [← ker_cross hu]; exact fun v hv => h2 v hv
    exact (Submodule.finrank_mono this).trans (finrank_span_singleton hu).le
  rw [finrank_mink] at h3
  rw [finrank_perp hu]; omega

/-- Every vector tangent to the surface at `u` is `x × u`: the surface is an orbit. -/
theorem exists_cross_eq {u : 𝕄} (hu : u ≠ 0) {ξ : 𝕄} (h : ξ ∈ perp u) : ∃ x, cross x u = ξ := by
  rw [← range_eq_perp hu (cross_mem_perp u) (fun _ h => h)] at h
  obtain ⟨x, hx⟩ := h
  refine ⟨-x, ?_⟩
  rw [← hx]; simp only [cross_apply]; apply mink3_ext <;> simp <;> ring

/-- **The Lie algebra of `SO(1,2)`**: the antisymmetric endomorphisms are the `v ↦ x × v`. -/
theorem antisymm_iff {X : 𝔼} : (∀ v w, minkB (X v) w + minkB v (X w) = 0) ↔ ∃ x, X = ad x := by
  constructor
  · intro h
    have h00 := h (mink3 1 0 0) (mink3 1 0 0)
    have h01 := h (mink3 1 0 0) (mink3 0 1 0)
    have h02 := h (mink3 1 0 0) (mink3 0 0 1)
    have h11 := h (mink3 0 1 0) (mink3 0 1 0)
    have h12 := h (mink3 0 1 0) (mink3 0 0 1)
    have h22 := h (mink3 0 0 1) (mink3 0 0 1)
    simp only [minkB_coords, mink3_fst, mink3_snd_zero, mink3_snd_one] at h00 h01 h02 h11 h12 h22
    refine ⟨mink3 ((X (mink3 0 1 0)).2 1) (-(X (mink3 1 0 0)).2 1) ((X (mink3 1 0 0)).2 0), ?_⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : X v = v.1 • X (mink3 1 0 0) + v.2 0 • X (mink3 0 1 0) + v.2 1 • X (mink3 0 0 1) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      apply mink3_ext <;> simp
    rw [hv, ad_apply, cross_apply]
    apply mink3_ext <;> simp
    · linear_combination -v.1 / 2 * h00 - v.2 0 * h01 - v.2 1 * h02
    · linear_combination v.2 0 / 2 * h11 + v.2 1 * h12
    · linear_combination v.2 1 / 2 * h22
  · rintro ⟨x, rfl⟩ v w
    rw [ad_apply, ad_apply, minkB_cross, Causal.Flat.minkB_comm, minkB_cross, vol3_eq, vol3_eq]; ring

theorem ad_injective : Function.Injective ad := by
  refine (injective_iff_map_eq_zero ad).2 fun x hx => ?_
  have h0 := congrArg (fun X : 𝔼 => X (mink3 1 0 0)) hx
  have h1 := congrArg (fun X : 𝔼 => X (mink3 0 1 0)) hx
  simp only [ad_apply, cross_apply, zero_apply] at h0 h1
  have h2 := congrArg (fun w : 𝕄 => w.2 0) h0
  have h3 := congrArg (fun w : 𝕄 => w.2 1) h0
  have h4 := congrArg (fun w : 𝕄 => w.2 1) h1
  simp at h2 h3 h4
  exact mink3_ext h4 h3 h2

/-- The bracket: `ad (x × u) = ad x ad u − ad u ad x`. -/
theorem ad_cross (x u : 𝕄) : ad (cross x u) = ad x * ad u - ad u * ad x := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sub_apply, mul_apply_eq_comp, ad_apply, cross_apply]
  apply mink3_ext <;> simp <;> ring

/-! ### Isometries -/

/-- An endomorphism which preserves the form and the cross product. -/
def IsIsom (X : 𝔼) : Prop :=
  (∀ v w, minkB (X v) (X w) = minkB v w) ∧ ∀ v w, cross (X v) (X w) = X (cross v w)

theorem isIsom_one : IsIsom 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsIsom.mul {X Y : 𝔼} (hX : IsIsom X) (hY : IsIsom Y) : IsIsom (X * Y) :=
  ⟨fun v w => by rw [mul_apply_eq_comp, mul_apply_eq_comp, hX.1, hY.1],
    fun v w => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hX.2, hY.2]; rfl⟩

theorem IsIsom.surjective {X : 𝔼} (hX : IsIsom X) : Function.Surjective X := by
  have : Function.Injective (X : 𝕄 →ₗ[ℝ] 𝕄) := fun v w h => eq_of_minkB fun z => by
    rw [← hX.1 v z, ← hX.1 w z]
    exact congrArg (fun y => minkB y (X z)) h
  exact LinearMap.injective_iff_surjective.1 this

theorem IsIsom.mul_ad {X : 𝔼} (hX : IsIsom X) (y : 𝕄) : X * ad y = ad (X y) * X :=
  ContinuousLinearMap.ext fun v => (hX.2 y v).symm

theorem IsIsom.ad_mul_injective {X : 𝔼} (hX : IsIsom X) : Function.Injective fun x => ad x * X :=
  fun x y h => ad_injective <| ContinuousLinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := hX.surjective v
    exact congrArg (fun Y : 𝔼 => Y v) h

theorem isIsom_lorentz {X : 𝔼} (g : Causal.Flat.lorentz 2) (hg : ∀ v, X v = (g : 𝕄 ≃ₗ[ℝ] 𝕄) v) :
    IsIsom X :=
  ⟨fun v w => by rw [hg, hg, minkB_lorentz], fun v w => by rw [hg, hg, hg, lorentz_cross]⟩

/-! ### One element of given axis -/

/-- `GX.Scatter.axial` as a continuous map. -/
def axialL (a b : ℝ) (u : 𝕄) : 𝔼 := 1 + a • ad u + b • (ad u * ad u)

theorem axialL_apply (a b : ℝ) (u v : 𝕄) : axialL a b u v = axial a b u v := rfl

theorem det_axial {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u) :
    LinearMap.det (axial a b u) = 1 := by
  rw [minkQ_coords] at h
  rw [det_eq_vol3, vol3_eq]
  simp only [axial_apply, cross_apply, mink3_fst, mink3_snd_zero, mink3_snd_one,
    Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination (-(-u.1 ^ 2 + u.2 0 ^ 2 + u.2 1 ^ 2)) * h

theorem isIsom_axialL {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u) :
    IsIsom (axialL a b u) := by
  have h1 : ∀ v w, minkB (axialL a b u v) (axialL a b u w) = minkB v w := minkB_axial h
  have hs : Function.Surjective (axialL a b u) := by
    have : Function.Injective (axial a b u) := fun v w h => eq_of_minkB fun z => by
      rw [← h1 v z, ← h1 w z]
      exact congrArg (fun y => minkB y (axialL a b u z)) h
    exact LinearMap.injective_iff_surjective.1 this
  refine ⟨h1, fun v w => eq_of_minkB fun z => ?_⟩
  obtain ⟨z, rfl⟩ := hs z
  rw [h1, minkB_cross, minkB_cross, axialL_apply, axialL_apply, axialL_apply, vol3_map, det_axial h,
    one_mul]

/-- The derivative of `u ↦ axialL a b u`. -/
def dax (a b : ℝ) (u : 𝕄) : 𝕄 →L[ℝ] 𝔼 :=
  a • ad + b • ((ContinuousLinearMap.compL ℝ 𝕄 𝕄 𝕄 (ad u)).comp ad +
    ((ContinuousLinearMap.compL ℝ 𝕄 𝕄 𝕄).flip (ad u)).comp ad)

theorem dax_apply (a b : ℝ) (u ξ : 𝕄) :
    dax a b u ξ = a • ad ξ + b • (ad u * ad ξ + ad ξ * ad u) := rfl

theorem hasStrictFDerivAt_axialL (a b : ℝ) (u : 𝕄) : HasStrictFDerivAt (axialL a b) (dax a b u) u := by
  have h := ad.hasStrictFDerivAt (x := u)
  exact ((h.const_smul a).const_add 1).add ((h.clm_comp h).const_smul b)

/-- Along the orbit, the derivative is a bracket. -/
theorem dax_cross (a b : ℝ) (x u : 𝕄) :
    dax a b u (cross x u) = ad x * axialL a b u - axialL a b u * ad x := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [dax_apply, ad_cross]
  simp only [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, axialL_apply, axial_apply, ad_apply,
    map_add, map_sub, map_smul]
  module

theorem dax_cross' {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u) (x : 𝕄) :
    dax a b u (cross x u) = ad (x - axialL a b u x) * axialL a b u := by
  rw [dax_cross, (isIsom_axialL h).mul_ad, map_sub, sub_mul]

/-- `1 − A` is onto the plane `u^⊥`. -/
theorem range_one_sub {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u) (hb : b ≠ 0)
    (hu : u ≠ 0) {y : 𝕄} : y ∈ perp u ↔ ∃ x, x - axialL a b u x = y := by
  have := range_eq_perp hu (T := (LinearMap.id : 𝕄 →ₗ[ℝ] 𝕄) - axial a b u) (fun v => ?_) (fun v hv => ?_)
  · rw [← this]; rfl
  · have e : ((LinearMap.id : 𝕄 →ₗ[ℝ] 𝕄) - axial a b u) v = -cross u (a • v + b • cross u v) := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, axial_apply, map_add, map_smul, map_smul]; module
    rw [e]; exact Submodule.neg_mem _ (cross_mem_perp _ _)
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact (axial_eq_self_iff h hb).1 hv.symm

/-! ### The product -/

/-- **The product** `A₁(u₁) ⋯ A_N(u_N)` as a function of the axes. -/
def mu {N : ℕ} (a b : Fin N → ℝ) (u : Fin N → 𝕄) : 𝔼 :=
  (List.ofFn fun i => axialL (a i) (b i) (u i)).prod

theorem mu_succ {N : ℕ} (a b : Fin (N + 1) → ℝ) (u : Fin (N + 1) → 𝕄) : mu a b u =
    axialL (a 0) (b 0) (u 0) * mu (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ) := by
  rw [mu, List.ofFn_succ, List.prod_cons]; rfl

/-- The derivative of the product, by Leibniz' rule. -/
def dmu : ∀ {N : ℕ} (_ _ : Fin N → ℝ) (_ : Fin N → 𝕄), (Fin N → 𝕄) →L[ℝ] 𝔼
  | 0, _, _, _ => 0
  | _ + 1, a, b, u =>
    ((ContinuousLinearMap.compL ℝ 𝕄 𝕄 𝕄).flip (mu (fun i => a i.succ) (fun i => b i.succ) fun i => u i.succ)).comp
      ((dax (a 0) (b 0) (u 0)).comp (ContinuousLinearMap.proj 0)) +
    (ContinuousLinearMap.compL ℝ 𝕄 𝕄 𝕄 (axialL (a 0) (b 0) (u 0))).comp
      ((dmu (fun i => a i.succ) (fun i => b i.succ) fun i => u i.succ).comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ))

theorem dmu_succ {N : ℕ} (a b : Fin (N + 1) → ℝ) (u ξ : Fin (N + 1) → 𝕄) : dmu a b u ξ =
    dax (a 0) (b 0) (u 0) (ξ 0) * mu (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ) +
    axialL (a 0) (b 0) (u 0) *
      dmu (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ) fun i => ξ i.succ := rfl

/-- `dmu` is the derivative of `mu`. -/
theorem hasStrictFDerivAt_mu {N : ℕ} (a b : Fin N → ℝ) (u : Fin N → 𝕄) :
    HasStrictFDerivAt (mu a b) (dmu a b u) u := by
  induction N with
  | zero =>
    have e : mu a b = fun _ => (1 : 𝔼) := funext fun v => by simp [mu]
    rw [e]
    exact hasStrictFDerivAt_const (𝕜 := ℝ) (1 : 𝔼) u
  | succ N ih =>
    have h0 := (hasStrictFDerivAt_axialL (a 0) (b 0) (u 0)).comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => 𝕄) 0).hasStrictFDerivAt
    have h1 := (ih (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ)).comp u
      (ContinuousLinearMap.pi fun i : Fin N =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => 𝕄) i.succ).hasStrictFDerivAt
    refine ((h0.clm_comp h1).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun v => (mu_succ a b v).symm)
    exact add_comm _ _

section Submersion

variable {N : ℕ} {a b : Fin N → ℝ} {u : Fin N → 𝕄}

theorem isIsom_mu (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i)) :
    IsIsom (mu a b u) := by
  induction N with
  | zero => exact isIsom_one
  | succ N ih => rw [mu_succ]; exact (isIsom_axialL (h 0)).mul (ih fun i => h i.succ)

/-- **The image of the differential.** The axes `u_i` move on the surfaces `{Q = Q(u_i)}`, whose tangent
spaces are the `u_i^⊥`. The image of `∏ u_i^⊥` is `{ad x ∘ μ(u)}`, `x` in the sum of the planes `u_i^⊥`. -/
theorem dmu_image (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i)) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, u i ≠ 0) : (∀ ξ, (∀ i, ξ i ∈ perp (u i)) → ∃ x ∈ ⨆ i, perp (u i), dmu a b u ξ = ad x * mu a b u) ∧
    ∀ x ∈ ⨆ i, perp (u i), ∃ ξ, (∀ i, ξ i ∈ perp (u i)) ∧ dmu a b u ξ = ad x * mu a b u := by
  induction N with
  | zero =>
    refine ⟨fun ξ _ => ⟨0, Submodule.zero_mem _, by simp [dmu]⟩, fun x hx => ⟨0, fun i => i.elim0, ?_⟩⟩
    rw [iSup_of_empty, Submodule.mem_bot] at hx
    rw [hx]; simp [dmu]
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih (a := fun i => a i.succ) (b := fun i => b i.succ) (u := fun i => u i.succ)
      (fun i => h i.succ) (fun i => hb i.succ) (fun i => hu i.succ)
    have hsup : ⨆ i, perp (u i) = perp (u 0) ⊔ ⨆ i : Fin N, perp (u i.succ) := by
      refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup (fun i => perp (u i)) 0)
        (iSup_le fun i => le_iSup (fun i => perp (u i)) i.succ))
      refine Fin.cases le_sup_left (fun j => ?_) i
      exact (le_iSup (fun i : Fin N => perp (u i.succ)) j).trans le_sup_right
    have key : ∀ (x y : 𝕄), dax (a 0) (b 0) (u 0) (cross x (u 0)) *
        mu (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ) +
        axialL (a 0) (b 0) (u 0) * (ad y * mu (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ)) =
        ad (x - axialL (a 0) (b 0) (u 0) x + axialL (a 0) (b 0) (u 0) y) * mu a b u := fun x y => by
      rw [dax_cross' (h 0), ← mul_assoc, (isIsom_axialL (h 0)).mul_ad, mu_succ, map_add, add_mul]
      simp only [mul_assoc]
    have hinv : ∀ y, y - axialL (a 0) (b 0) (u 0) y ∈ perp (u 0) := fun y =>
      (range_one_sub (h 0) (hb 0) (hu 0)).2 ⟨y, rfl⟩
    rw [hsup]
    constructor
    · intro ξ hξ
      obtain ⟨y, hy, hy'⟩ := ih1 (fun i => ξ i.succ) fun i => hξ i.succ
      obtain ⟨x, hx⟩ := exists_cross_eq (hu 0) (hξ 0)
      refine ⟨_, ?_, by rw [dmu_succ, hy', ← hx, key x y]⟩
      rw [show x - axialL (a 0) (b 0) (u 0) x + axialL (a 0) (b 0) (u 0) y =
        (x - axialL (a 0) (b 0) (u 0) x - (y - axialL (a 0) (b 0) (u 0) y)) + y by abel]
      exact Submodule.add_mem_sup (Submodule.sub_mem _ (hinv x) (hinv y)) hy
    · intro z hz
      obtain ⟨y₀, hy₀, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨η, hη, hη'⟩ := ih2 y hy
      obtain ⟨x, hx⟩ := (range_one_sub (h 0) (hb 0) (hu 0)).1 (Submodule.add_mem _ hy₀ (hinv y))
      have hc : cross x (u 0) ∈ perp (u 0) := by
        have : cross x (u 0) = -cross (u 0) x := by
          simp only [cross_apply]; apply mink3_ext <;> simp <;> ring
        rw [this]; exact Submodule.neg_mem _ (cross_mem_perp _ _)
      refine ⟨Fin.cons (cross x (u 0)) η, fun i => Fin.cases hc (fun j => hη j) i, ?_⟩
      rw [dmu_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hη', key x y, hx]
      congr 2; abel

/-- Two planes `u^⊥`, `v^⊥` span the space if `u`, `v` are not on one line. -/
theorem sup_eq_top (hu : ∀ i, u i ≠ 0) {i j : Fin N} (hij : cross (u i) (u j) ≠ 0) :
    ⨆ i, perp (u i) = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (sup_le (le_iSup (fun i => perp (u i)) i)
    (le_iSup (fun i => perp (u i)) j)))
  rw [top_le_iff]
  by_contra hn
  have h1 : Module.finrank ℝ ↥(perp (u i) ⊔ perp (u j)) < 3 := by
    rw [← finrank_mink]; exact Submodule.finrank_lt hn
  have h2 : perp (u i) = perp (u i) ⊔ perp (u j) :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [finrank_perp (hu i)]; omega)
  have h3 : perp (u j) = perp (u i) ⊔ perp (u j) :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (by rw [finrank_perp (hu j)]; omega)
  refine hij (eq_of_minkB fun x => ?_)
  have h4 : cross (u i) x ∈ perp (u j) := by rw [h3, ← h2]; exact cross_mem_perp _ _
  rw [mem_perp, minkB_cross, vol3_eq] at h4
  rw [minkB_cross, vol3_eq, minkB_coords]
  simp
  linarith

/-- **The product is a submersion where the axes are not all on one line.** `u_i ≠ 0` an axis, `A_i(u_i)`
an element of axis `u_i`, not the identity (a turn, a boost or a null turn: the sign of `Q(u_i)` is free).
If two of the `u_i` are not on one line, then the differential at `u` of
`(u_i) ↦ A₁(u₁) ⋯ A_N(u_N)`, `u_i` in the surface `{Q = Q(u_i)}` of tangent space `u_i^⊥`, is onto the
tangent space `{X ∘ μ(u)}`, `X` antisymmetric, of `SO(1,2)` at `μ(u)`. -/
theorem mu_submersion (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i))
    (hb : ∀ i, b i ≠ 0) (hu : ∀ i, u i ≠ 0) (hne : ∃ i j, cross (u i) (u j) ≠ 0) {X : 𝔼}
    (hX : ∀ v w, minkB (X v) w + minkB v (X w) = 0) :
    ∃ ξ, (∀ i, minkB (ξ i) (u i) = 0) ∧ dmu a b u ξ = X * mu a b u := by
  obtain ⟨x, rfl⟩ := antisymm_iff.1 hX
  obtain ⟨i, j, hij⟩ := hne
  exact (dmu_image h hb hu).2 x (by rw [sup_eq_top hu hij]; trivial)

/-- **And only there**: if all the axes are on one line, it is not a submersion. -/
theorem mu_submersion_iff (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i))
    (hb : ∀ i, b i ≠ 0) (hu : ∀ i, u i ≠ 0) :
    (∀ x, ∃ ξ, (∀ i, minkB (ξ i) (u i) = 0) ∧ dmu a b u ξ = ad x * mu a b u) ↔
      ∃ i j, cross (u i) (u j) ≠ 0 := by
  refine ⟨fun hs => ?_, fun hne x => mu_submersion h hb hu hne (antisymm_iff.2 ⟨x, rfl⟩)⟩
  by_contra hn
  push Not at hn
  have hle : ∀ x, x ∈ ⨆ i, perp (u i) := fun x => by
    obtain ⟨ξ, hξ, hx⟩ := hs x
    obtain ⟨y, hy, hy'⟩ := (dmu_image h hb hu).1 ξ hξ
    rwa [(isIsom_mu h).ad_mul_injective (hx.symm.trans hy')]
  rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i⟩⟩
  · have := hle (mink3 1 0 0)
    rw [iSup_of_empty, Submodule.mem_bot] at this
    simpa using congrArg Prod.fst this
  · have h1 : ⨆ j, perp (u j) ≤ perp (u i) := iSup_le fun j v hv => by
      obtain ⟨c, hc⟩ := (cross_eq_zero_iff (hu i)).1 (hn i j)
      have hc0 : c ≠ 0 := fun h0 => hu j (by rw [hc, h0, zero_smul])
      have h2 : c * minkB v (u i) = 0 := by
        rw [← (show minkB v (u j) = 0 from hv), hc]
        simp only [minkB_coords, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.1 h2).resolve_left hc0
    have h3 := Submodule.finrank_mono (show (⊤ : Submodule ℝ 𝕄) ≤ perp (u i) from fun x _ => h1 (hle x))
    rw [finrank_top, finrank_mink, finrank_perp (hu i)] at h3
    omega

/-! ### The count -/

variable (u) in
/-- `ξ ↦ (⟨ξ_i | u_i⟩)_i`, half the differential of `u ↦ (Q(u_i))_i`. -/
def dQ : (Fin N → 𝕄) →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun i => formL (u i) ∘ₗ LinearMap.proj i

variable (u) in
/-- The tangent space `∏ u_i^⊥` of the product of the surfaces `{Q = Q(u_i)}`. -/
def Tan : Submodule ℝ (Fin N → 𝕄) := LinearMap.ker (dQ u)

theorem mem_tan {ξ : Fin N → 𝕄} : ξ ∈ Tan u ↔ ∀ i, minkB (ξ i) (u i) = 0 := by
  rw [Tan, LinearMap.mem_ker, funext_iff]; rfl

theorem dQ_surjective (hu : ∀ i, u i ≠ 0) : Function.Surjective (dQ u) := fun r => by
  choose ξ hξ using fun i => LinearMap.surjective (formL_ne_zero (hu i)) (r i)
  exact ⟨ξ, funext hξ⟩

theorem finrank_conf (N : ℕ) : Module.finrank ℝ (Fin N → 𝕄) = 3 * N := by
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun i _ => finrank_mink]
  simp [mul_comm]

theorem finrank_tan (hu : ∀ i, u i ≠ 0) : Module.finrank ℝ (Tan u) = 2 * N := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (dQ u)
  rw [LinearMap.range_eq_top.2 (dQ_surjective hu), finrank_top, finrank_conf] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  show Module.finrank ℝ (LinearMap.ker (dQ u)) = 2 * N
  omega

variable (a b u) in
/-- **The tangent space of the fibre** of the product through `u`: the tangent vectors killed by the
differential. -/
def FibreTan : Submodule ℝ (Fin N → 𝕄) := Tan u ⊓ LinearMap.ker (dmu a b u : (Fin N → 𝕄) →ₗ[ℝ] 𝔼)

variable (u) in
/-- The infinitesimal action of `SO₀(1,2)`: `x ↦ (x × u_i)_i`. -/
def orb : 𝕄 →ₗ[ℝ] (Fin N → 𝕄) where
  toFun x i := cross x (u i)
  map_add' x y := funext fun i => congrArg (fun X : 𝔼 => X (u i)) (map_add ad x y)
  map_smul' r x := funext fun i => congrArg (fun X : 𝔼 => X (u i)) (map_smul ad r x)

variable (u) in
/-- The tangent space of the orbit of `u`. -/
def OrbitTan : Submodule ℝ (Fin N → 𝕄) := LinearMap.range (orb u)

/-- **The tangent space of the fibre has dimension `2N − 3`.** -/
theorem finrank_fibreTan (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i))
    (hb : ∀ i, b i ≠ 0) (hu : ∀ i, u i ≠ 0) (hne : ∃ i j, cross (u i) (u j) ≠ 0) :
    Module.finrank ℝ (FibreTan a b u) + 3 = 2 * N := by
  let R : 𝕄 →ₗ[ℝ] 𝔼 :=
    (((ContinuousLinearMap.compL ℝ 𝕄 𝕄 𝕄).flip (mu a b u)).comp ad : 𝕄 →L[ℝ] 𝔼)
  let D : Tan u →ₗ[ℝ] 𝔼 := (dmu a b u : (Fin N → 𝕄) →ₗ[ℝ] 𝔼).domRestrict (Tan u)
  have h1 : LinearMap.range D = LinearMap.range R := by
    apply le_antisymm
    · rintro _ ⟨ξ, rfl⟩
      obtain ⟨x, -, hx⟩ := (dmu_image h hb hu).1 ξ.1 (mem_tan.1 ξ.2)
      exact ⟨x, hx.symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨ξ, hξ, hx⟩ := (mu_submersion_iff h hb hu).2 hne x
      exact ⟨⟨ξ, mem_tan.2 hξ⟩, hx⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker D
  have h3 : Module.finrank ℝ (LinearMap.ker D) = Module.finrank ℝ (FibreTan a b u) := by
    rw [FibreTan, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]; rfl
  rw [h1, LinearMap.finrank_range_of_inj (f := R) (fun x y hxy => (isIsom_mu h).ad_mul_injective hxy),
    finrank_mink, finrank_tan hu, h3] at h2
  omega

/-- The orbits have dimension `3`. -/
theorem orb_injective (hne : ∃ i j, cross (u i) (u j) ≠ 0) : Function.Injective (orb u) := by
  refine (injective_iff_map_eq_zero (orb u)).2 fun x hx => ?_
  have h1 : ∀ i, cross x (u i) = 0 := fun i => congrFun hx i
  by_contra hx0
  obtain ⟨i, j, hij⟩ := hne
  obtain ⟨c, hc⟩ := (cross_eq_zero_iff hx0).1 (h1 i)
  obtain ⟨d, hd⟩ := (cross_eq_zero_iff hx0).1 (h1 j)
  apply hij
  rw [hc, hd, map_smul, show cross (c • x) x = c • cross x x from
    congrArg (fun X : 𝔼 => X x) (map_smul ad c x), cross_self]
  simp

/-- The differential along the orbit is a bracket. -/
theorem dmu_orb (x : 𝕄) : dmu a b u (orb u x) = ad x * mu a b u - mu a b u * ad x := by
  induction N with
  | zero => simp [dmu, mu]
  | succ N ih =>
    have e := ih (a := fun i => a i.succ) (b := fun i => b i.succ) (u := fun i => u i.succ)
    rw [dmu_succ, show (fun i : Fin N => orb u x i.succ) = orb (fun i => u i.succ) x from rfl, e,
      show orb u x 0 = cross x (u 0) from rfl, dax_cross, mu_succ]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel

/-- **`2N − 6` parameters are left.** Where `A₁(u₁) ⋯ A_N(u_N) = 1` and the axes are not all on one line:
the tangent space of the orbit, of dimension `3`, is in the tangent space of the fibre, of dimension
`2N − 3`, and the quotient has dimension `2N − 6`. -/
theorem count (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i)) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hne : ∃ i j, cross (u i) (u j) ≠ 0) (h1 : mu a b u = 1) :
    OrbitTan u ≤ FibreTan a b u ∧ Module.finrank ℝ (OrbitTan u) = 3 ∧
    Module.finrank ℝ (FibreTan a b u) + 3 = 2 * N ∧
    Module.finrank ℝ (FibreTan a b u ⧸ (OrbitTan u).submoduleOf (FibreTan a b u)) + 6 = 2 * N := by
  have hle : OrbitTan u ≤ FibreTan a b u := by
    rintro _ ⟨x, rfl⟩
    refine ⟨mem_tan.2 fun i => ?_, ?_⟩
    · show minkB (cross x (u i)) (u i) = 0
      rw [minkB_cross, vol3_eq]; ring
    · show dmu a b u (orb u x) = 0
      rw [dmu_orb, h1, mul_one, one_mul, sub_self]
  have h2 : Module.finrank ℝ (OrbitTan u) = 3 := by
    rw [OrbitTan, LinearMap.finrank_range_of_inj (orb_injective hne), finrank_mink]
  have h3 := finrank_fibreTan h hb hu hne
  refine ⟨hle, h2, h3, ?_⟩
  have h4 := Submodule.finrank_quotient_add_finrank ((OrbitTan u).submoduleOf (FibreTan a b u))
  rw [LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle), h2] at h4
  omega

end Submersion

/-! ### The group acts freely -/

/-- The product is equivariant: `μ(g u) = g μ(u) g^{−1}`. So `SO₀(1,2)` acts on the fibre over `1`. -/
theorem mu_lorentz {N : ℕ} (a b : Fin N → ℝ) (u : Fin N → 𝕄) (g : Causal.Flat.lorentz 2) (v : 𝕄) :
    mu a b (fun i => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (u i)) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (mu a b u v) := by
  induction N generalizing v with
  | zero => simp [mu]
  | succ N ih =>
    rw [mu_succ, mu_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, axialL_apply, axialL_apply, lorentz_axial]

theorem cross_cross (d u v : 𝕄) : cross d (cross u v) = minkB d u • v - minkB d v • u := by
  simp only [cross_apply, minkB_coords]; apply mink3_ext <;> simp <;> ring

/-- **The stabiliser is trivial**: an element of `SO₀(1,2)` which fixes two vectors not on one line is
the identity. No condition on the type of the vectors, nor on the plane which they span. -/
theorem eq_one_of_fixed {g : Causal.Flat.lorentz 2} {u v : 𝕄} (hu : (g : 𝕄 ≃ₗ[ℝ] 𝕄) u = u)
    (hv : (g : 𝕄 ≃ₗ[ℝ] 𝕄) v = v) (hne : cross u v ≠ 0) : g = 1 := by
  set w := cross u v with hw
  -- `g y − y` is a multiple of `w`
  have h1 : ∀ y, ∃ c : ℝ, (g : 𝕄 ≃ₗ[ℝ] 𝕄) y = y + c • w := fun y => by
    have h2 : ∀ z, (g : 𝕄 ≃ₗ[ℝ] 𝕄) z = z → minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y - y) z = 0 := fun z hz => by
      have := minkB_lorentz g y z
      rw [hz] at this
      rw [sub_eq_add_neg, show minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y + -y) z = minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y) z - minkB y z by
        simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.fst_neg, Prod.snd_neg,
          PiLp.neg_apply]; ring, this, sub_self]
    have h3 : cross w ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y - y) = 0 := by
      have h4 : cross ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y - y) w = 0 := by
        rw [hw, cross_cross, h2 u hu, h2 v hv]; simp
      have h5 : cross w ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y - y) = -cross ((g : 𝕄 ≃ₗ[ℝ] 𝕄) y - y) w := by
        simp only [cross_apply]; apply mink3_ext <;> simp <;> ring
      rw [h5, h4, neg_zero]
    obtain ⟨c, hc⟩ := (cross_eq_zero_iff hne).1 h3
    exact ⟨c, by rw [← hc]; abel⟩
  -- it is zero if `⟨y | w⟩ ≠ 0`
  have h2 : ∀ y, minkB y w ≠ 0 → (g : 𝕄 ≃ₗ[ℝ] 𝕄) y = y := fun y hy => by
    obtain ⟨c, hc⟩ := h1 y
    have hgw : (g : 𝕄 ≃ₗ[ℝ] 𝕄) w = w := by rw [hw, lorentz_cross, hu, hv]
    have h3 := minkB_lorentz g y w
    have h4 := minkB_lorentz g y y
    have e1 : ∀ z, minkB (y + c • w) z = minkB y z + c * minkB w z := fun z => by
      simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd,
        PiLp.smul_apply, smul_eq_mul]; ring
    have h5 : c * minkB w w = 0 := by rw [hgw, hc, e1] at h3; linarith
    have h6 : c * minkB y w = 0 := by
      rw [hc, e1, Causal.Flat.minkB_comm y (y + c • w), e1, Causal.Flat.minkB_comm w (y + c • w), e1] at h4
      rw [Causal.Flat.minkB_comm w y] at h4
      linear_combination h4 / 2 - c / 2 * h5
    rw [hc, (mul_eq_zero.1 h6).resolve_right hy]; simp
  obtain ⟨y, hy⟩ : ∃ y, minkB y w ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hne (eq_of_minkB fun z => by
      rw [Causal.Flat.minkB_comm, hn z, minkB_coords]; simp)
  refine Subtype.ext (LinearEquiv.ext fun z => ?_)
  show (g : 𝕄 ≃ₗ[ℝ] 𝕄) z = z
  by_cases hz : minkB z w = 0
  · have h3 := h2 (z + y) (by
      rw [show minkB (z + y) w = minkB z w + minkB y w by
        simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring, hz, zero_add]
      exact hy)
    rw [map_add, h2 y hy] at h3
    exact add_right_cancel h3
  · exact h2 z hz

/-- **`SO₀(1,2)` acts freely** on the systems of axes which are not all on one line. -/
theorem action_free {N : ℕ} {u : Fin N → 𝕄} (hne : ∃ i j, cross (u i) (u j) ≠ 0)
    {g g' : Causal.Flat.lorentz 2} (h : ∀ i, (g : 𝕄 ≃ₗ[ℝ] 𝕄) (u i) = (g' : 𝕄 ≃ₗ[ℝ] 𝕄) (u i)) : g = g' := by
  obtain ⟨i, j, hij⟩ := hne
  have h1 : ∀ k, ((g'⁻¹ * g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (u k) = u k := fun k => by
    show (g' : 𝕄 ≃ₗ[ℝ] 𝕄).symm ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (u k)) = u k
    rw [h k, LinearEquiv.symm_apply_apply]
  exact (inv_mul_eq_one.1 (eq_one_of_fixed (h1 i) (h1 j) hij)).symm

/-! ### The action on `ℍ²` is proper -/

/-- The elements of `SO₀(1,2)`, as a part of the normed algebra `End(ℝ^{1,2})`. -/
def LorSet : Set 𝔼 := {X | ∃ g : Causal.Flat.lorentz 2, ∀ v, X v = (g : 𝕄 ≃ₗ[ℝ] 𝕄) v}

/-- `SO₀(1,2)` is closed in `End(ℝ^{1,2})`. For every dimension: `Causal.Flat.Lox.isClosed_range_lorentz_linToCLM`, in a
module of lean-causal which this file does not import (DEC-33). -/
theorem isClosed_lorSet : IsClosed LorSet := by
  have e : LorSet = {X : 𝔼 | ∀ v, Causal.Flat.minkQ (X v) = Causal.Flat.minkQ v} ∩
      ({X : 𝔼 | ∀ v, Causal.Flat.IsFutureCausal v → Causal.Flat.IsFutureCausal (X v)} ∩
      {X : 𝔼 | vol3 (X (mink3 1 0 0)) (X (mink3 0 1 0)) (X (mink3 0 0 1)) = 1}) := by
    ext X
    have hdet : LinearMap.det (X : 𝕄 →ₗ[ℝ] 𝕄) =
      vol3 (X (mink3 1 0 0)) (X (mink3 0 1 0)) (X (mink3 0 0 1)) := det_eq_vol3 _
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨fun v => by rw [hg]; exact g.2.1 v, fun v hv => by rw [hg]; exact g.2.2.1 v hv, ?_⟩
      have : (X : 𝕄 →ₗ[ℝ] 𝕄) = ((g : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄) := LinearMap.ext hg
      show vol3 _ _ _ = 1
      rw [← hdet, this]; exact g.2.2.2
    · rintro ⟨h1, h2, h3⟩
      have h3' : LinearMap.det (X : 𝕄 →ₗ[ℝ] 𝕄) = 1 := hdet.trans h3
      let g := LinearEquiv.ofIsUnitDet (f := (X : 𝕄 →ₗ[ℝ] 𝕄)) (v := basis3) (v' := basis3)
        (by rw [LinearMap.det_toMatrix, h3']; exact isUnit_one)
      have hg : ∀ v, g v = X v := fun v => rfl
      refine ⟨⟨g, fun v => by rw [hg]; exact h1 v, fun v hv => by rw [hg]; exact h2 v hv, ?_⟩,
        fun v => (hg v).symm⟩
      rw [show (g : 𝕄 →ₗ[ℝ] 𝕄) = X from LinearMap.ext hg, h3']
  have hev : ∀ v, Continuous fun X : 𝔼 => X v := fun v => (ContinuousLinearMap.apply ℝ 𝕄 v).continuous
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [setOf_forall]
    exact isClosed_iInter fun v => isClosed_eq (Causal.Flat.continuous_minkQ.comp (hev v)) continuous_const
  · simp only [setOf_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact (isClosed_le continuous_const (continuous_fst.comp (hev v))).inter
      (isClosed_le (Causal.Flat.continuous_minkQ.comp (hev v)) continuous_const)
  · refine isClosed_eq ?_ continuous_const
    simp only [vol3_eq]
    fun_prop

/-- The square of the Euclidean norm of `ℝ^{1,2}` is `Q + 2⟨· | e⟩²`. -/
theorem euclid_eq (v : 𝕄) : v.1 ^ 2 + v.2 0 ^ 2 + v.2 1 ^ 2 = Causal.Flat.minkQ v + 2 * minkB v base ^ 2 := by
  rw [minkQ_coords, base, timeUnit_eq, minkB_coords]; simp; ring

/-- For `q ∈ ℍ²`: `|v|² ≤ 4 q₀² (Q(v) + 2⟨v | q⟩²)`, and the same with the two forms exchanged. -/
theorem form_le {q : 𝕄} (hq : q ∈ Hyp) (v : 𝕄) :
    Causal.Flat.minkQ v + 2 * minkB v q ^ 2 ≤ 4 * q.1 ^ 2 * (v.1 ^ 2 + v.2 0 ^ 2 + v.2 1 ^ 2) := by
  have h1 := hq.1
  rw [minkQ_coords] at h1
  rw [minkQ_coords, minkB_coords]
  have hcs : (-(v.1 * q.1) + v.2 0 * q.2 0 + v.2 1 * q.2 1) ^ 2 ≤
      (v.1 ^ 2 + v.2 0 ^ 2 + v.2 1 ^ 2) * (q.1 ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2) := by
    nlinarith [sq_nonneg (v.1 * q.2 0 + v.2 0 * q.1), sq_nonneg (v.1 * q.2 1 + v.2 1 * q.1),
      sq_nonneg (v.2 0 * q.2 1 - v.2 1 * q.2 0)]
  rw [show q.1 ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2 = 2 * q.1 ^ 2 - 1 by linarith] at hcs
  nlinarith [sq_nonneg v.1]

/-- `cosh (a + b) ≤ 2 cosh a cosh b`, for three points of `ℍ²`. -/
theorem minkB_le {x y z : 𝕄} (hx : x ∈ Hyp) (hy : y ∈ Hyp) (hz : z ∈ Hyp) :
    -minkB x z ≤ 2 * (-minkB x y) * (-minkB y z) := by
  obtain ⟨h, rfl⟩ := exists_lor_base hy
  obtain ⟨x, rfl⟩ := (lor h : 𝕄 ≃ₗ[ℝ] 𝕄).surjective x
  obtain ⟨z, rfl⟩ := (lor h : 𝕄 ≃ₗ[ℝ] 𝕄).surjective z
  have h1 := lorentz_mem_hyp (lor h)⁻¹ hx
  have h2 := lorentz_mem_hyp (lor h)⁻¹ hz
  rw [show (((lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) x) = x from
    LinearEquiv.symm_apply_apply _ _] at h1
  rw [show (((lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) z) = z from
    LinearEquiv.symm_apply_apply _ _] at h2
  rw [minkB_lorentz, minkB_lorentz, minkB_lorentz]
  obtain ⟨hx1, hx0⟩ := h1
  obtain ⟨hz1, hz0⟩ := h2
  rw [minkQ_coords] at hx1 hz1
  rw [base, timeUnit_eq, minkB_coords, minkB_coords, minkB_coords]
  simp
  have h3 : (x.2 0 * z.2 0 + x.2 1 * z.2 1) ^ 2 ≤ (x.1 * z.1) ^ 2 := by
    have h4 : (x.2 0 * z.2 0 + x.2 1 * z.2 1) ^ 2 ≤
        (x.2 0 ^ 2 + x.2 1 ^ 2) * (z.2 0 ^ 2 + z.2 1 ^ 2) := by
      nlinarith [sq_nonneg (x.2 0 * z.2 1 - x.2 1 * z.2 0)]
    nlinarith [sq_nonneg x.1, sq_nonneg z.1, sq_nonneg (x.2 0), sq_nonneg (x.2 1),
      mul_nonneg (sq_nonneg x.1) (sq_nonneg z.1)]
  have h5 := abs_le_of_sq_le_sq h3 (mul_pos hx0 hz0).le
  linarith [neg_abs_le (x.2 0 * z.2 0 + x.2 1 * z.2 1)]

/-- An isometry which sends `p` to `q`, both at height at most `C`, is bounded by a function of `C`. -/
theorem norm_le_of_move {X : 𝔼} (hX : X ∈ LorSet) {p : 𝕄} (hp : p ∈ Hyp) {C : ℝ} (h1 : p.1 ≤ C)
    (h2 : (X p).1 ≤ C) : ‖X‖ ≤ 6 * C ^ 2 := by
  obtain ⟨g, hg⟩ := hX
  have hC : 0 < C := hp.2.trans_le h1
  have hq := lorentz_mem_hyp g hp
  rw [hg] at h2
  have hb : ∀ x : 𝕄, -minkB x base = x.1 := fun x => by
    rw [base, timeUnit_eq, minkB_coords]; simp
  -- the height of `g e`, which is the one of `g⁻¹ e`
  have h3 : ((g : 𝕄 ≃ₗ[ℝ] 𝕄) base).1 ≤ 2 * C ^ 2 := by
    have h4 := minkB_le (lorentz_mem_hyp g base_mem) hq base_mem
    rw [hb, hb, minkB_lorentz, Causal.Flat.minkB_comm, hb] at h4
    nlinarith [hp.2, hq.2]
  set k := ((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) base with hk
  have hk1 : k.1 = ((g : 𝕄 ≃ₗ[ℝ] 𝕄) base).1 := by
    rw [← hb, ← hb ((g : 𝕄 ≃ₗ[ℝ] 𝕄) base), ← minkB_lorentz g k base, hk,
      show (g : 𝕄 ≃ₗ[ℝ] 𝕄) (((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) base) = base from
        LinearEquiv.apply_symm_apply _ _, Causal.Flat.minkB_comm]
  have hkH : k ∈ Hyp := lorentz_mem_hyp g⁻¹ base_mem
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h5 : ∀ w : 𝕄, ‖w‖ ^ 2 ≤ w.1 ^ 2 + w.2 0 ^ 2 + w.2 1 ^ 2 := fun w => by
    have := norm_sq_snd_two w
    rw [Prod.norm_def]
    rcases max_choice ‖w.1‖ ‖w.2‖ with h | h <;> rw [h]
    · rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (w.2 0), sq_nonneg (w.2 1)]
    · rw [this]; nlinarith [sq_nonneg w.1]
  have h6 : v.1 ^ 2 + v.2 0 ^ 2 + v.2 1 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have := norm_sq_snd_two v
    have h7 := norm_fst_le v
    have h8 := norm_snd_le v
    rw [Real.norm_eq_abs] at h7
    have h9 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; gcongr
    have h10 : ‖v.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
    linarith
  have h7 : ‖X v‖ ^ 2 ≤ (6 * C ^ 2 * ‖v‖) ^ 2 := by
    refine (h5 (X v)).trans ?_
    have h8 : minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) base = minkB v k := by
      rw [← minkB_lorentz g v k, hk,
        show (g : 𝕄 ≃ₗ[ℝ] 𝕄) (((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) base) = base from
          LinearEquiv.apply_symm_apply _ _]
    rw [euclid_eq, hg, Causal.Flat.lorentz.minkQ_apply g.2, h8]
    refine (form_le hkH v).trans ?_
    have h9 : k.1 ^ 2 ≤ (2 * C ^ 2) ^ 2 := by
      have := hkH.2
      rw [hk1] at this ⊢
      gcongr
    have h10 := norm_nonneg v
    calc 4 * k.1 ^ 2 * (v.1 ^ 2 + v.2 0 ^ 2 + v.2 1 ^ 2) ≤ 4 * (2 * C ^ 2) ^ 2 * (2 * ‖v‖ ^ 2) := by
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (C ^ 2)) (sq_nonneg ‖v‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h7

/-- **The action of `SO₀(1,2)` on the systems of `N ≥ 1` points of `ℍ²` is proper**: for every compact set
`K` of systems, the set of the `g` such that `g K` meets `K` is compact (in `End(ℝ^{1,2})`). -/
theorem action_proper {N : ℕ} [NeZero N] {K : Set (Fin N → 𝕄)} (hK : IsCompact K)
    (hH : ∀ p ∈ K, ∀ i, p i ∈ Hyp) :
    IsCompact {X : 𝔼 | X ∈ LorSet ∧ ∃ p ∈ K, (fun i => X (p i)) ∈ K} := by
  have hc : Continuous fun p : Fin N → 𝕄 => (p 0).1 := by fun_prop
  obtain ⟨C, hC⟩ := (hK.image hc).bddAbove
  have hC' : ∀ p ∈ K, (p 0).1 ≤ C := fun p hp => hC ⟨p, hp, rfl⟩
  have hcomp : IsCompact (Metric.closedBall (0 : 𝔼) (6 * C ^ 2) ×ˢ K) :=
    (ProperSpace.isCompact_closedBall _ _).prod hK
  have hact : Continuous fun z : 𝔼 × (Fin N → 𝕄) => fun i => z.1 (z.2 i) := by fun_prop
  have hS : IsClosed {z : 𝔼 × (Fin N → 𝕄) | z.1 ∈ LorSet ∧ (fun i => z.1 (z.2 i)) ∈ K} :=
    (isClosed_lorSet.preimage continuous_fst).inter (hK.isClosed.preimage hact)
  have e : {X : 𝔼 | X ∈ LorSet ∧ ∃ p ∈ K, (fun i => X (p i)) ∈ K} = Prod.fst ''
      (Metric.closedBall (0 : 𝔼) (6 * C ^ 2) ×ˢ K ∩
        {z : 𝔼 × (Fin N → 𝕄) | z.1 ∈ LorSet ∧ (fun i => z.1 (z.2 i)) ∈ K}) := by
    ext X
    constructor
    · rintro ⟨hX, p, hp, hq⟩
      refine ⟨(X, p), ⟨⟨?_, hp⟩, hX, hq⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_move hX (hH p hp 0) (hC' p hp) (hC' _ hq)
    · rintro ⟨⟨X', p⟩, ⟨⟨-, hp⟩, hX, hq⟩, rfl⟩
      exact ⟨hX, p, hp, hq⟩
  rw [e]
  exact (hcomp.inter_right hS).image continuous_fst

/-! ### For boosts the action is free but not proper -/

/-- The boost of axis `e_y` in the formula `GX.Scatter.axial`. -/
theorem axial_boost (ζ : ℝ) (v : 𝕄) : (HS.boost (d := 2) 0 ζ : 𝕄 ≃ₗ[ℝ] 𝕄) v =
    axial (Real.sinh ζ) (Real.cosh ζ - 1) (mink3 0 0 1) v := by
  rw [HS.boost_apply, axial_apply]
  simp only [cross_apply]
  apply mink3_ext <;> simp <;> ring

/-- Two paths of pairs of axes of boosts, `s ∈ [0, 1]`. The first axis is `e_y`. -/
def bF (s : ℝ) : Fin 2 → 𝕄 := ![mink3 0 0 1, mink3 ((1 + s) / 2) ((1 - s) / 2) (√(1 + s))]

/-- The second path, the image of the first one by the reflection `x ↦ −x`. -/
def bG (s : ℝ) : Fin 2 → 𝕄 := ![mink3 0 0 1, mink3 ((s + 1) / 2) ((s - 1) / 2) (√(1 + s))]

theorem continuous_bFG : Continuous bF ∧ Continuous bG := by
  have hm : Continuous fun z : ℝ × ℝ × ℝ => mink3 z.1 z.2.1 z.2.2 := by
    unfold mink3
    refine continuous_fst.prodMk ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  constructor
  · refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact hm.comp (by fun_prop : Continuous fun s : ℝ => ((1 + s) / 2, (1 - s) / 2, √(1 + s)))
  · refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact hm.comp (by fun_prop : Continuous fun s : ℝ => ((s + 1) / 2, (s - 1) / 2, √(1 + s)))

theorem bFG_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u : Fin 2 → 𝕄} (hu : u = bF s ∨ u = bG s) :
    (∀ i, Causal.Flat.minkQ (u i) = 1) ∧ cross (u 0) (u 1) ≠ 0 := by
  have h1 := Real.sq_sqrt (show 0 ≤ 1 + s by linarith [hs.1])
  rcases hu with rfl | rfl <;> refine ⟨fun i => ?_, fun h0 => ?_⟩
  · fin_cases i <;> rw [minkQ_coords] <;> simp [bF]
    linear_combination h1
  · have := congrArg Prod.fst h0
    have h2 := congrArg (fun w : 𝕄 => w.2 0) h0
    simp [bF, cross_apply] at this h2
    linarith
  · fin_cases i <;> rw [minkQ_coords] <;> simp [bG]
    linear_combination h1
  · have := congrArg Prod.fst h0
    have h2 := congrArg (fun w : 𝕄 => w.2 0) h0
    simp [bG, cross_apply] at this h2
    linarith

/-- The boost of rapidity `−t` sends `bF (e^{−t})` to `bG (e^{−t})`. -/
theorem boost_bF (t : ℝ) (i : Fin 2) :
    (HS.boost (d := 2) 0 (-t) : 𝕄 ≃ₗ[ℝ] 𝕄) (bF (Real.exp (-t)) i) = bG (Real.exp (-t)) i := by
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  rw [HS.boost_apply, Real.cosh_eq, Real.sinh_eq, neg_neg]
  fin_cases i
  · apply mink3_ext <;> simp [bF, bG]
  · apply mink3_ext
    · simp [bF, bG]; linear_combination (1 / 2) * he
    · simp [bF, bG]; linear_combination (-1 / 2) * he
    · simp [bF, bG]

/-- **Properness is false for boosts.** In the pairs of axes `(u, v)` with `Q(u) = Q(v) = 1`, not on one
line, there is a compact set `K` such that the `g ∈ SO₀(1,2)` for which `g K` meets `K` are not bounded. -/
theorem action_boost_unbounded : ∃ K : Set (Fin 2 → 𝕄), IsCompact K ∧
    (∀ u ∈ K, (∀ i, Causal.Flat.minkQ (u i) = 1) ∧ cross (u 0) (u 1) ≠ 0) ∧
    ¬ Bornology.IsBounded {X : 𝔼 | X ∈ LorSet ∧ ∃ u ∈ K, (fun i => X (u i)) ∈ K} := by
  refine ⟨bF '' Icc 0 1 ∪ bG '' Icc 0 1, (isCompact_Icc.image continuous_bFG.1).union
    (isCompact_Icc.image continuous_bFG.2), ?_, ?_⟩
  · rintro u (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [bFG_mem hs (Or.inl rfl), bFG_mem hs (Or.inr rfl)]
  · intro hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    have h1 : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ C := fun t ht => by
      let X : 𝔼 := LinearMap.toContinuousLinearMap
        ((HS.boost (d := 2) 0 (-t) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
      have hX : ∀ v, X v = (HS.boost (d := 2) 0 (-t) : 𝕄 ≃ₗ[ℝ] 𝕄) v := fun _ => rfl
      have hm : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
      have h2 : ‖X‖ ≤ C := hC X ⟨⟨_, hX⟩, bF (Real.exp (-t)), Or.inl ⟨_, hm, rfl⟩,
        Or.inr ⟨_, hm, (funext fun i => boost_bF t i).symm⟩⟩
      have h3 : X base = (Real.cosh t, Real.sinh (-t) • EuclideanSpace.single 0 (1 : ℝ)) := by
        rw [hX, HS.boost_apply_timeUnit, Real.cosh_neg]
      have h4 := X.le_opNorm base
      have h5 : ‖base‖ = 1 := by simp [Causal.Flat.timeUnit, Prod.norm_def]
      have h6 := norm_fst_le (X base)
      rw [h3] at h6
      rw [h5, mul_one] at h4
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t), ← h3] at h6
      exact h6.trans (h4.trans h2)
    have h10 := h1 (2 * |C|) (by positivity)
    have h11 := Real.add_one_le_exp (2 * |C|)
    have h12 := Real.exp_pos (-(2 * |C|))
    rw [Real.cosh_eq] at h10
    linarith [le_abs_self C]

/-- **Two orbits which are not separated**: for boosts the quotient is not Hausdorff. The two axes share an end at
infinity. The pairs `u = bF 0`
and `v = bG 0` of axes of boosts, not on one line, are not in one orbit of `SO₀(1,2)`, and every
neighbourhood of `u` has a point whose orbit meets a given neighbourhood of `v`. -/
theorem boost_orbits_not_separated :
    (∀ g : Causal.Flat.lorentz 2, (fun i => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (bF 0 i)) ≠ bG 0) ∧
    ∀ U ∈ 𝓝 (bF 0), ∀ V ∈ 𝓝 (bG 0), ∃ u ∈ U, ∃ g : Causal.Flat.lorentz 2,
      (∀ i, Causal.Flat.minkQ (u i) = 1) ∧ (fun i => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (u i)) ∈ V := by
  constructor
  · intro g hg
    have h0 : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 0 1) = mink3 0 0 1 := congrFun hg 0
    have h1 : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 (1 / 2) (1 / 2) 1) = mink3 (1 / 2) (-1 / 2) 1 := by
      have := congrFun hg 1
      simpa [bF, bG] using this
    have h2 := lorentz_cross g (mink3 0 0 1) (mink3 (1 / 2) (1 / 2) 1)
    rw [h0, h1] at h2
    have e1 : cross (mink3 0 0 1) (mink3 (1 / 2) (1 / 2) 1) = mink3 (1 / 2) (1 / 2) 1 - mink3 0 0 1 := by
      rw [cross_apply]; apply mink3_ext <;> simp
    rw [e1, map_sub, h0, h1] at h2
    have h3 := congrArg Prod.fst h2
    simp [cross_apply] at h3
    norm_num at h3
  · intro U hU V hV
    have ht : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := (continuous_bFG.1.tendsto 0).comp ht
    have h2 := (continuous_bFG.2.tendsto 0).comp ht
    obtain ⟨t, htU, htV, ht0⟩ := ((h1.eventually hU).and ((h2.eventually hV).and
      (eventually_ge_atTop 0))).exists
    refine ⟨_, htU, HS.boost (d := 2) 0 (-t), (bFG_mem ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩ (Or.inl rfl)).1, ?_⟩
    show (fun i => (HS.boost (d := 2) 0 (-t) : 𝕄 ≃ₗ[ℝ] 𝕄) (bF (Real.exp (-t)) i)) ∈ V
    rw [funext fun i => boost_bF t i]
    exact htV

/-! ### Coordinates on the fibre and on a slice of the action -/

/-- The axis of the antisymmetric part of an endomorphism. -/
def axisOf : 𝔼 →L[ℝ] 𝕄 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => mink3 (((X (mink3 0 1 0)).2 1 - (X (mink3 0 0 1)).2 0) / 2)
        ((-(X (mink3 1 0 0)).2 1 - (X (mink3 0 0 1)).1) / 2)
        (((X (mink3 1 0 0)).2 0 + (X (mink3 0 1 0)).1) / 2)
      map_add' := fun X Y => by
        apply mink3_ext <;> simp <;> ring
      map_smul' := fun r X => by
        apply mink3_ext <;> simp <;> ring }

theorem axisOf_apply (X : 𝔼) : axisOf X = mink3 (((X (mink3 0 1 0)).2 1 - (X (mink3 0 0 1)).2 0) / 2)
    ((-(X (mink3 1 0 0)).2 1 - (X (mink3 0 0 1)).1) / 2)
    (((X (mink3 1 0 0)).2 0 + (X (mink3 0 1 0)).1) / 2) := rfl

theorem axisOf_ad (x : 𝕄) : axisOf (ad x) = x := by
  rw [axisOf_apply]; simp only [ad_apply, cross_apply]
  apply mink3_ext <;> simp

theorem axisOf_one : axisOf 1 = 0 := by
  rw [axisOf_apply]; apply mink3_ext <;> simp

/-- **Near `1`, an isometry whose antisymmetric part is zero is `1`.** -/
theorem eq_one_of_axisOf {X : 𝔼} (hX : IsIsom X) (h : axisOf X = 0) (h1 : ‖X - 1‖ < 1) : X = 1 := by
  have h0 := congrArg Prod.fst h
  have h2 := congrArg (fun w : 𝕄 => w.2 0) h
  have h3 := congrArg (fun w : 𝕄 => w.2 1) h
  simp only [axisOf_apply, mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.fst_zero, Prod.snd_zero,
    PiLp.zero_apply] at h0 h2 h3
  have hdec : ∀ v, X v = v.1 • X (mink3 1 0 0) + v.2 0 • X (mink3 0 1 0) + v.2 1 • X (mink3 0 0 1) := by
    intro v
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    apply mink3_ext <;> simp
  have hsym : ∀ v w, minkB (X v) w = minkB v (X w) := fun v w => by
    rw [hdec v, hdec w]
    simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination (2 * (v.2 0 * w.2 1 - v.2 1 * w.2 0)) * h0 +
      (2 * (v.1 * w.2 1 - v.2 1 * w.1)) * (-h2) + (2 * (v.1 * w.2 0 - v.2 0 * w.1)) * h3
  have hinv : ∀ v, X (X v) = v := fun v => eq_of_minkB fun w => by rw [hsym, hX.1]
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 : (X - 1) ((X - 1) v) = (-2 : ℝ) • (X - 1) v := by
    have e : ∀ w, (X - 1) w = X w - w := fun _ => rfl
    rw [e ((X - 1) v), e v, map_sub, hinv]; module
  have h5 := (X - 1).le_opNorm ((X - 1) v)
  rw [h4, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num] at h5
  have h6 : ‖(X - 1) v‖ = 0 := by
    have := norm_nonneg ((X - 1) v)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

/-- The form as a continuous bilinear map. -/
def formC : 𝕄 →L[ℝ] 𝕄 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap (formL u)
      map_add' := fun u v => ContinuousLinearMap.ext fun w => by
        show minkB w (u + v) = minkB w u + minkB w v
        simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
      map_smul' := fun r u => ContinuousLinearMap.ext fun w => by
        show minkB w (r • u) = r * minkB w u
        simp only [minkB_coords, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring }

theorem formC_apply (u v : 𝕄) : formC u v = minkB v u := rfl

section Chart

variable {N : ℕ} {a b : Fin N → ℝ} {u : Fin N → 𝕄} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The equations of the fibre over `1`, and linear equations `L`. -/
def eqs (a b : Fin N → ℝ) (L : (Fin N → 𝕄) →L[ℝ] V) (u : Fin N → 𝕄) : (Fin N → ℝ) × 𝕄 × V :=
  (fun i => Causal.Flat.minkQ (u i), axisOf (mu a b u), L u)

/-- The derivative of the equations. -/
def deqs (a b : Fin N → ℝ) (L : (Fin N → 𝕄) →L[ℝ] V) (u : Fin N → 𝕄) :
    (Fin N → 𝕄) →L[ℝ] (Fin N → ℝ) × 𝕄 × V :=
  (ContinuousLinearMap.pi fun i => (2 : ℝ) • (formC (u i)).comp (ContinuousLinearMap.proj i)).prod
    ((axisOf.comp (dmu a b u)).prod L)

theorem hasStrictFDerivAt_eqs (L : (Fin N → 𝕄) →L[ℝ] V) :
    HasStrictFDerivAt (eqs a b L) (deqs a b L u) u := by
  refine HasStrictFDerivAt.prodMk ?_ ((axisOf.hasStrictFDerivAt.comp u (hasStrictFDerivAt_mu a b u)).prodMk
    L.hasStrictFDerivAt)
  rw [hasStrictFDerivAt_pi']
  intro i
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => 𝕄) i).hasStrictFDerivAt (x := u)
  have h2 := ((formC.hasStrictFDerivAt (x := u i)).comp u h1).clm_apply h1
  have e : (fun v : Fin N → 𝕄 => Causal.Flat.minkQ (v i)) = fun v => formC (v i) (v i) :=
    funext fun v => Causal.Flat.minkQ_eq_minkB _
  show HasStrictFDerivAt (fun v : Fin N → 𝕄 => Causal.Flat.minkQ (v i)) _ u
  rw [e]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
  show minkB (ξ i) (u i) + minkB (u i) (ξ i) = (2 : ℝ) * minkB (ξ i) (u i)
  rw [Causal.Flat.minkB_comm (u i)]; ring

/-- The equations are independent at a point of the fibre whose axes are not all on one line, if the
linear equations are independent on the tangent space of the orbit. -/
theorem range_deqs (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i)) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hne : ∃ i j, cross (u i) (u j) ≠ 0) (h1 : mu a b u = 1)
    {L : (Fin N → 𝕄) →L[ℝ] V} (hL : Function.Surjective fun x => L (orb u x)) :
    LinearMap.range (deqs a b L u : (Fin N → 𝕄) →ₗ[ℝ] (Fin N → ℝ) × 𝕄 × V) = ⊤ := by
  refine LinearMap.range_eq_top.2 fun ⟨r, y, z⟩ => ?_
  have hd : ∀ ξ, deqs a b L u ξ = (fun i => 2 * minkB (ξ i) (u i), axisOf (dmu a b u ξ), L ξ) := fun _ => rfl
  obtain ⟨ξ₁, h2⟩ := dQ_surjective hu ((2 : ℝ)⁻¹ • r)
  obtain ⟨ξ₂, h3, h4⟩ := (mu_submersion_iff h hb hu).2 hne (y - axisOf (dmu a b u ξ₁))
  rw [h1, mul_one] at h4
  obtain ⟨x, hx⟩ := hL (z - L ξ₁ - L ξ₂)
  refine ⟨ξ₁ + ξ₂ + orb u x, ?_⟩
  show deqs a b L u (ξ₁ + ξ₂ + orb u x) = _
  rw [map_add, map_add, hd, hd, hd]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
  · have e1 : minkB (ξ₁ i) (u i) = 2⁻¹ * r i := congrFun h2 i
    have e2 : minkB (orb u x i) (u i) = 0 := by
      show minkB (cross x (u i)) (u i) = 0
      rw [minkB_cross, vol3_eq]; ring
    show 2 * minkB (ξ₁ i) (u i) + 2 * minkB (ξ₂ i) (u i) + 2 * minkB (orb u x i) (u i) = r i
    rw [e1, e2, h3 i]; ring
  · show axisOf (dmu a b u ξ₁) + axisOf (dmu a b u ξ₂) + axisOf (dmu a b u (orb u x)) = y
    rw [h4, axisOf_ad, dmu_orb, h1, mul_one, one_mul, sub_self, map_zero]; abel
  · show L ξ₁ + L ξ₂ + L (orb u x) = z
    rw [show L (orb u x) = z - L ξ₁ - L ξ₂ from hx]; abel

/-- **Coordinates.** Near a point `u` of the fibre over `1` whose axes are not all on one line, the part of
the fibre with `L v = L u` is homeomorphic to an open set of a vector space `K` of dimension
`2N − 3 − dim V`. With `V = 0`: the fibre itself, of dimension `2N − 3`. -/
theorem exists_chart [FiniteDimensional ℝ V] (h : ∀ i, a i ^ 2 = 2 * b i + b i ^ 2 * Causal.Flat.minkQ (u i)) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hne : ∃ i j, cross (u i) (u j) ≠ 0) (h1 : mu a b u = 1)
    {L : (Fin N → 𝕄) →L[ℝ] V} (hL : Function.Surjective fun x => L (orb u x)) :
    ∃ K : Submodule ℝ (Fin N → 𝕄), Module.finrank ℝ K + 3 + Module.finrank ℝ V = 2 * N ∧
      ∃ e : OpenPartialHomeomorph (Fin N → 𝕄) (((Fin N → ℝ) × 𝕄 × V) × K), u ∈ e.source ∧
        ∀ v ∈ e.source, (e v).1 = (e u).1 ↔
          (∀ i, Causal.Flat.minkQ (v i) = Causal.Flat.minkQ (u i)) ∧ mu a b v = 1 ∧ L v = L u := by
  have hs := hasStrictFDerivAt_eqs (a := a) (b := b) (u := u) L
  have hr := range_deqs h hb hu hne h1 hL
  refine ⟨LinearMap.ker (deqs a b L u : (Fin N → 𝕄) →ₗ[ℝ] (Fin N → ℝ) × 𝕄 × V), ?_, ?_⟩
  · have h2 := LinearMap.finrank_range_add_finrank_ker
      (deqs a b L u : (Fin N → 𝕄) →ₗ[ℝ] (Fin N → ℝ) × 𝕄 × V)
    rw [hr, finrank_top, finrank_conf, Module.finrank_prod, Module.finrank_prod, finrank_mink] at h2
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
    omega
  · have hc : Continuous (mu a b) := continuous_iff_continuousAt.2 fun v =>
      (hasStrictFDerivAt_mu a b v).continuousAt
    have hopen : IsOpen {v : Fin N → 𝕄 | ‖mu a b v - 1‖ < 1} :=
      isOpen_lt (hc.sub continuous_const).norm continuous_const
    refine ⟨(hs.implicitToOpenPartialHomeomorph _ _ hr).restrOpen _ hopen, ⟨
      hs.mem_implicitToOpenPartialHomeomorph_source hr, by simp [h1]⟩, fun v hv => ?_⟩
    have hv1 : ‖mu a b v - 1‖ < 1 := hv.2
    show eqs a b L v = eqs a b L u ↔ _
    rw [eqs, eqs, Prod.mk.injEq, Prod.mk.injEq, h1, axisOf_one, funext_iff]
    refine and_congr_right fun hq => and_congr_left fun _ => ⟨fun h2 => ?_, fun h2 => by rw [h2, axisOf_one]⟩
    exact eq_one_of_axisOf (isIsom_mu fun i => by rw [hq i]; exact h i) h2 hv1

end Chart

/-! ### Turns -/

theorem axial_neg {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u) (v : 𝕄) :
    axial (-a) b u (axial a b u v) = v := by
  simp only [axial_apply, map_add, map_smul, cross_cross_cross]
  refine Eq.trans (b := v + (2 * b + b ^ 2 * Causal.Flat.minkQ u - a ^ 2) • cross u (cross u v))
    (by module) ?_
  rw [h, sub_self, zero_smul, add_zero]

theorem axialL_mul_neg (θ : ℝ) {q : 𝕄} (hq : q ∈ Hyp) :
    axialL (Real.sin θ) (1 - Real.cos θ) q * axialL (Real.sin (-θ)) (1 - Real.cos (-θ)) q = 1 := by
  have h := axial_neg (a := Real.sin (-θ)) (b := 1 - Real.cos (-θ)) (u := q) (sin_sq_eq (-θ) hq)
  rw [Real.sin_neg, Real.cos_neg, neg_neg] at h
  rw [Real.sin_neg, Real.cos_neg]
  exact ContinuousLinearMap.ext h

/-- **The product of the turns of angles `α_i` around the points `p_i`.** -/
def turnProd {N : ℕ} (α : Fin N → ℝ) (p : Fin N → 𝕄) : 𝔼 :=
  mu (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p

/-- It is the image in `SO₀(1,2)` of the product of the lifts to `G̃`. -/
theorem turnProd_eq {N : ℕ} (α : Fin N → ℝ) {p : Fin N → 𝕄} {P : Fin N → GTilde}
    (hP : ∀ i, IsTurnLift (p i) (α i) (P i)) (v : 𝕄) :
    turnProd α p v = (lor (List.ofFn P).prod : 𝕄 ≃ₗ[ℝ] 𝕄) v := by
  induction N generalizing v with
  | zero =>
    have h1 : lor 1 = 1 := by rw [lor, map_one, map_one]
    simp [turnProd, mu, h1]
  | succ N ih =>
    have e := ih (fun i => α i.succ) (p := fun i => p i.succ) (P := fun i => P i.succ) fun i => hP i.succ
    rw [turnProd, mu_succ, mul_apply_eq_comp, List.ofFn_succ, List.prod_cons, lor_mul]
    show turn (p 0) (α 0) (turnProd (fun i => α i.succ) (fun i => p i.succ) v) = _
    rw [e, ← (hP 0).lor_apply]; rfl

section Turns

variable {N : ℕ} {α : Fin N → ℝ} {p : Fin N → 𝕄}

theorem hyp_ne_zero {q : 𝕄} (hq : q ∈ Hyp) : q ≠ 0 := by rintro rfl; exact lt_irrefl _ hq.2

/-- **The theorem for turns of `ℍ²`.** `p_1, …, p_N` points of `ℍ²`, not all equal; `α_1, …, α_N` angles
which are not multiples of `2π`. Then
(1) the differential at `p` of `p ↦ R_{p₁}(α₁) ⋯ R_{p_N}(α_N)`, on `∏ T_{p_i}ℍ²`, is onto the tangent space of
`SO₀(1,2)`;
(2) the stabiliser of `p` in `SO₀(1,2)` is trivial;
(3) if the product is `1`, the tangent space of the fibre has dimension `2N − 3`, it contains the one of the
orbit, which has dimension `3`, and the quotient has dimension `2N − 6`. -/
theorem turn_submersion (hp : ∀ i, p i ∈ Hyp) (hα : ∀ i, Real.cos (α i) ≠ 1) (hne : ∃ i j, p i ≠ p j) :
    HasStrictFDerivAt (turnProd α) (dmu (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p) p ∧
    (∀ X : 𝔼, (∀ v w, minkB (X v) w + minkB v (X w) = 0) → ∃ ξ : Fin N → 𝕄, (∀ i, minkB (ξ i) (p i) = 0) ∧
      dmu (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p ξ = X * turnProd α p) ∧
    (∀ g : Causal.Flat.lorentz 2, (∀ i, (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p i) = p i) → g = 1) ∧
    (turnProd α p = 1 → OrbitTan p ≤ FibreTan (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p ∧
      Module.finrank ℝ (OrbitTan p) = 3 ∧
      Module.finrank ℝ (FibreTan (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p) + 3 = 2 * N ∧
      Module.finrank ℝ (FibreTan (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p ⧸
        (OrbitTan p).submoduleOf
          (FibreTan (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p)) + 6 = 2 * N) := by
  have h := fun i => sin_sq_eq (α i) (hp i)
  have hb : ∀ i, 1 - Real.cos (α i) ≠ 0 := fun i => sub_ne_zero.2 (hα i).symm
  have hu := fun i => hyp_ne_zero (hp i)
  have hne' : ∃ i j, cross (p i) (p j) ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hne
    exact ⟨i, j, fun h0 => hij (eq_of_cross_eq_zero (hp i) (hp j) h0).symm⟩
  refine ⟨hasStrictFDerivAt_mu _ _ p, fun X hX => mu_submersion h hb hu hne' hX, fun g hg => ?_,
    count h hb hu hne'⟩
  obtain ⟨i, j, hij⟩ := hne'
  exact eq_one_of_fixed (hg i) (hg j) hij

/-- **A slice of the action**: `p_i` is the base point, `p_j` is on the half-line from it in the
direction `x`. -/
def Slice (i j : Fin N) : Set (Fin N → 𝕄) :=
  {q | (∀ k, q k ∈ Hyp) ∧ q i = base ∧ (q j).2 1 = 0 ∧ 0 < (q j).2 0}

theorem turn_base (φ : ℝ) (v : 𝕄) : turn base φ v = mink3 v.1
    (Real.cos φ * v.2 0 - Real.sin φ * v.2 1) (Real.sin φ * v.2 0 + Real.cos φ * v.2 1) := by
  rw [base, timeUnit_eq, turn_apply]; simp only [cross_apply]
  apply mink3_ext <;> simp <;> ring

theorem slice_unique (hp : ∀ k, p k ∈ Hyp) {i j : Fin N} (hij : p i ≠ p j) {g g' : Causal.Flat.lorentz 2}
    (hg : (fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p k)) ∈ Slice i j)
    (hg' : (fun k => (g' : 𝕄 ≃ₗ[ℝ] 𝕄) (p k)) ∈ Slice i j) : g = g' := by
  obtain ⟨hH, hi, h1, h0⟩ := hg
  obtain ⟨hH', hi', h1', h0'⟩ := hg'
  simp only at hi h1 h0 hi' h1' h0'
  have hb : ∀ x : 𝕄, minkB base x = -x.1 := fun x => by rw [base, timeUnit_eq, minkB_coords]; simp
  have e0 : ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (p j)).1 = ((g' : 𝕄 ≃ₗ[ℝ] 𝕄) (p j)).1 := by
    have h2 := (minkB_lorentz g (p i) (p j)).trans (minkB_lorentz g' (p i) (p j)).symm
    rw [hi, hi', hb, hb] at h2; linarith
  have e1 : ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (p j)).2 0 = ((g' : 𝕄 ≃ₗ[ℝ] 𝕄) (p j)).2 0 := by
    have h2 := (hH j).1
    have h3 := (hH' j).1
    simp only [minkQ_coords] at h2 h3
    rw [h1, e0] at h2
    rw [h1'] at h3
    nlinarith
  have hpj : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p j) = (g' : 𝕄 ≃ₗ[ℝ] 𝕄) (p j) := mink3_ext e0 e1 (h1.trans h1'.symm)
  refine action_free (u := ![p i, p j]) ⟨0, 1, fun h => hij (eq_of_cross_eq_zero (hp i) (hp j) h).symm⟩
    fun k => ?_
  fin_cases k
  · exact hi.trans hi'.symm
  · exact hpj

/-- **The systems with `p_i ≠ p_j`, modulo `SO₀(1,2)`, are the points of the slice**: one and only one
element of the group sends such a system into the slice. -/
theorem existsUnique_slice (hp : ∀ k, p k ∈ Hyp) {i j : Fin N} (hij : p i ≠ p j) :
    ∃! g : Causal.Flat.lorentz 2, (fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p k)) ∈ Slice i j := by
  obtain ⟨h, hh⟩ := exists_lor_base (hp i)
  set q := ((lor h)⁻¹ : Causal.Flat.lorentz 2).1 (p j) with hq
  have hq1 : ((lor h)⁻¹ : Causal.Flat.lorentz 2).1 (p i) = base := by
    rw [← hh]; exact LinearEquiv.symm_apply_apply _ _
  have hqH : q ∈ Hyp := lorentz_mem_hyp (lor h)⁻¹ (hp j)
  have hqb : q ≠ base := fun h0 => hij (((lor h)⁻¹ : Causal.Flat.lorentz 2).1.injective (hq1.trans h0.symm))
  have hz : (⟨q.2 0, q.2 1⟩ : ℂ) ≠ 0 := fun h0 => hqb (by
    have h1 : q.2 0 = 0 := congrArg Complex.re h0
    have h2 : q.2 1 = 0 := congrArg Complex.im h0
    have h3 := hqH.1
    rw [minkQ_coords, h1, h2] at h3
    rw [base, timeUnit_eq]
    refine mink3_ext ?_ (by simpa using h1) (by simpa using h2)
    rw [mink3_fst]; nlinarith [hqH.2])
  set z : ℂ := ⟨q.2 0, q.2 1⟩ with hzd
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hmem : (fun k => ((lor (GTilde.rot (-Complex.arg z)) * (lor h)⁻¹ : Causal.Flat.lorentz 2) :
      𝕄 ≃ₗ[ℝ] 𝕄) (p k)) ∈ Slice i j := by
    have e : ∀ v, ((lor (GTilde.rot (-Complex.arg z)) * (lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v =
      turn base (-Complex.arg z) (((lor h)⁻¹ : Causal.Flat.lorentz 2).1 v) := fun v => lor_rot _ _
    refine ⟨fun k => lorentz_mem_hyp _ (hp k), ?_, ?_, ?_⟩
    · show ((lor (GTilde.rot (-Complex.arg z)) * (lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p i) = base
      rw [e, hq1, turn_self]
    · show (((lor (GTilde.rot (-Complex.arg z)) * (lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p j)).2 1 = 0
      rw [e, ← hq, turn_base, mink3_snd_one, Real.sin_neg, Real.cos_neg, Complex.sin_arg, Complex.cos_arg hz]
      show -(z.im / ‖z‖) * z.re + z.re / ‖z‖ * z.im = 0
      ring
    · show 0 < (((lor (GTilde.rot (-Complex.arg z)) * (lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p j)).2 0
      rw [e, ← hq, turn_base, mink3_snd_zero, Real.sin_neg, Real.cos_neg, Complex.sin_arg, Complex.cos_arg hz]
      show 0 < z.re / ‖z‖ * z.re - -(z.im / ‖z‖) * z.im
      rw [show z.re / ‖z‖ * z.re - -(z.im / ‖z‖) * z.im = (z.re ^ 2 + z.im ^ 2) / ‖z‖ by ring, hr2]
      positivity
  exact ⟨_, hmem, fun g hg => slice_unique hp hij hg hmem⟩

/-- The equations `L` of the slice. -/
def sliceL (i j : Fin N) : (Fin N → 𝕄) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.proj i)),
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.proj i)),
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.proj j))]

theorem sliceL_apply (i j : Fin N) (q : Fin N → 𝕄) :
    sliceL i j q = ![(q i).2 0, (q i).2 1, (q j).2 1] := by
  funext k; fin_cases k <;> rfl

/-- **`2N − 6` parameters, locally.** Near a system `p` of the slice whose product is `1`, the systems of the
slice whose product is `1` are homeomorphic to an open set of a vector space of dimension `2N − 6`: the chart
`e` sends them onto its points with a fixed first component. -/
theorem slice_chart (hα : ∀ i, Real.cos (α i) ≠ 1) {i j : Fin N} (hp : p ∈ Slice i j)
    (h1 : turnProd α p = 1) :
    ∃ K : Submodule ℝ (Fin N → 𝕄), Module.finrank ℝ K + 6 = 2 * N ∧
      ∃ e : OpenPartialHomeomorph (Fin N → 𝕄) (((Fin N → ℝ) × 𝕄 × (Fin 3 → ℝ)) × K), p ∈ e.source ∧
        ∀ q ∈ e.source, (e q).1 = (e p).1 ↔ q ∈ Slice i j ∧ turnProd α q = 1 := by
  obtain ⟨hH, hi, hj1, hj0⟩ := hp
  have hij : p i ≠ p j := fun h => by
    rw [← h, hi, base, timeUnit_eq, mink3_snd_zero] at hj0; exact lt_irrefl _ hj0
  have hL : Function.Surjective fun x => sliceL i j (orb p x) := fun z => by
    refine ⟨mink3 ((z 2 - z 1 * (p j).1) / (p j).2 0) (-z 1) (z 0), ?_⟩
    show sliceL i j (fun k => cross _ (p k)) = z
    rw [sliceL_apply]
    funext k
    fin_cases k
    · show (cross _ (p i)).2 0 = z 0
      rw [hi, base, timeUnit_eq, cross_apply]; simp
    · show (cross _ (p i)).2 1 = z 1
      rw [hi, base, timeUnit_eq, cross_apply]; simp
    · show (cross _ (p j)).2 1 = z 2
      rw [cross_apply]; simp; field_simp; ring
  obtain ⟨K, hK, e, he, hev⟩ := exists_chart (fun k => sin_sq_eq (α k) (hH k))
    (fun k => sub_ne_zero.2 (hα k).symm) (fun k => hyp_ne_zero (hH k))
    ⟨i, j, fun h0 => hij (eq_of_cross_eq_zero (hH i) (hH j) h0).symm⟩ h1 hL
  refine ⟨K, by simpa using hK, ?_⟩
  have hopen : IsOpen {q : Fin N → 𝕄 | (∀ k, 0 < (q k).1) ∧ 0 < (q j).2 0} := by
    have h2 : IsOpen {q : Fin N → 𝕄 | ∀ k, 0 < (q k).1} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
    have h3 : Continuous fun q : Fin N → 𝕄 => (q j).2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_snd.comp (continuous_apply j))
    exact h2.inter (isOpen_lt continuous_const h3)
  refine ⟨e.restrOpen _ hopen, ⟨he, fun k => (hH k).2, hj0⟩, fun q hq => ?_⟩
  have hq2 : (∀ k, 0 < (q k).1) ∧ 0 < (q j).2 0 := hq.2
  refine (hev q hq.1).trans ⟨fun ⟨h2, h3, h4⟩ => ?_, fun ⟨⟨h2, h3, h4, h5⟩, h6⟩ => ?_⟩
  · rw [sliceL_apply, sliceL_apply, hi, hj1, base, timeUnit_eq] at h4
    have e0 : (q i).2 0 = 0 := by simpa using congrFun h4 0
    have e1 : (q i).2 1 = 0 := by simpa using congrFun h4 1
    have e2 : (q j).2 1 = 0 := by simpa using congrFun h4 2
    have hqH : ∀ k, q k ∈ Hyp := fun k => ⟨(h2 k).trans (hH k).1, hq2.1 k⟩
    refine ⟨⟨hqH, ?_, e2, hq2.2⟩, h3⟩
    have h7 := (hqH i).1
    rw [minkQ_coords, e0, e1] at h7
    rw [base, timeUnit_eq]
    refine mink3_ext ?_ (by simpa using e0) (by simpa using e1)
    rw [mink3_fst]; nlinarith [hq2.1 i]
  · refine ⟨fun k => (h2 k).1.trans (hH k).1.symm, h6, ?_⟩
    rw [sliceL_apply, sliceL_apply, h3, hi, h4, hj1]

end Turns

/-! ### Instances -/

/-- **Two particles into two**: turns of angles `θ₁, θ₂, −θ₂, −θ₁` around `o`, `p`, `p`, `o`, where `p` is at
the distance `η > 0` of the base point `o`. All the hypotheses of `GX.Scatter.turn_submersion` and of
`GX.Scatter.slice_chart` hold, with `N = 4`, and `2N − 6 = 2` parameters are left. By hand: if the product of the
first two is a turn, they are its angle, which gives `η`, and the angle of the twist. -/
theorem two_into_two {θ₁ θ₂ η : ℝ} (h1 : Real.cos θ₁ ≠ 1) (h2 : Real.cos θ₂ ≠ 1) (hη : 0 < η) :
    let α : Fin 4 → ℝ := ![θ₁, θ₂, -θ₂, -θ₁]
    let p : Fin 4 → 𝕄 := ![base, pt η, pt η, base]
    (∀ i, p i ∈ Hyp) ∧ (∀ i, Real.cos (α i) ≠ 1) ∧ p 0 ≠ p 1 ∧ p ∈ Slice 0 1 ∧ turnProd α p = 1 ∧
    Module.finrank ℝ (FibreTan (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p ⧸
      (OrbitTan p).submoduleOf (FibreTan (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p)) = 2 := by
  intro α p
  have hH : ∀ i, p i ∈ Hyp := fun i => by
    fin_cases i
    exacts [base_mem, pt_mem η, pt_mem η, base_mem]
  have hα : ∀ i, Real.cos (α i) ≠ 1 := fun i => by
    fin_cases i
    · exact h1
    · exact h2
    · simpa [α] using h2
    · simpa [α] using h1
  have hne : p 0 ≠ p 1 := base_ne_pt hη.ne'
  have hs : p ∈ Slice 0 1 :=
    ⟨hH, rfl, by simp [p, pt], by simpa [p, pt] using Real.sinh_pos_iff.2 hη⟩
  have hprod : turnProd α p = 1 := by
    have e : turnProd α p = axialL (Real.sin θ₁) (1 - Real.cos θ₁) base *
        (axialL (Real.sin θ₂) (1 - Real.cos θ₂) (pt η) *
        (axialL (Real.sin (-θ₂)) (1 - Real.cos (-θ₂)) (pt η) *
        axialL (Real.sin (-θ₁)) (1 - Real.cos (-θ₁)) base)) := by
      simp [turnProd, mu, List.ofFn_succ, α, p]
    rw [e, ← mul_assoc (axialL _ _ (pt η)), axialL_mul_neg θ₂ (pt_mem η), one_mul,
      axialL_mul_neg θ₁ base_mem]
  refine ⟨hH, hα, hne, hs, hprod, ?_⟩
  have := ((turn_submersion hH hα ⟨0, 1, hne⟩).2.2.2 hprod).2.2.2
  omega

/-- The same with the numbers of `GX.Scatter.example_golden`: four angles of `270°` (two in, two out),
`cosh η = (1 + √5)/2`. -/
theorem example_golden_two_into_two : ∃ η : ℝ, 0 < η ∧ Real.cosh η = (1 + √5) / 2 ∧
    ![base, pt η, pt η, base] ∈ Slice (N := 4) 0 1 ∧
    turnProd ![3 * π / 2, 3 * π / 2, -(3 * π / 2), -(3 * π / 2)] ![base, pt η, pt η, base] = 1 := by
  obtain ⟨η, -, -, h0, hc, -⟩ := example_golden
  have h1 : Real.cos (3 * π / 2) ≠ 1 := by
    rw [show 3 * π / 2 = 2 * (3 * π / 4) by ring]; exact cos_two_mul_ne_one three_quarters_mem
  have h := two_into_two h1 h1 h0
  exact ⟨η, h0, hc, h.2.2.2.1, h.2.2.2.2.1⟩

end GX.Scatter
