import Lorentz.GloballyHyperbolic
import Causal.Flat.IsomCausal
import Causal.Model.Massive
import Causal.CausalIsoInvariance

/-!
# Minkowski space of the package is lean-causal's

lean-causal has a causality on `ℝ × X`, `X` a geodesic metric space, `Causal.staticCausality X`:
`x ≤_U y` if `x.1 ≤ y.1` and the graph over `[x.1, y.1]` of a 1-Lipschitz map joins `x` to `y` in
`U`, and `x ≪_U y` if `x.1 < y.1` and the map is `c`-Lipschitz for some `c < 1`. `Causal.minkowski n` is the
case `X = EuclideanSpace ℝ (Fin n)`, so `n` is the dimension of **space**. This package has the
causality of the metric `-dt² + |dx|²` on `ℝ × F`, by chains of future-directed C¹ arcs. They are
**equal**, as families of relations over all the open sets.

## What is proved

* `minkowskiTime_causality_eq_staticCausality`: for every real inner product space `F`, of any
  dimension, complete or not, `(minkowskiTime F).causality = Causal.staticCausality F`; relation by relation,
  `minkowskiTime_le_iff_staticLe`, `minkowskiTime_lt_iff_staticLt`.
* `minkowskiTime_causality_eq_minkowski`: the case `Causal.minkowski n`. After `rw`, every theorem on
  `Causal.minkowski n` is one on the package's Minkowski space.
* `minkowskiTime_isCausalIso`: a linear isometry `F ≃ F'` gives a causal isomorphism, and
  `minkowskiTime_isCausalIso_minkowski`: for `F` of finite dimension `n`, a causal isomorphism
  (`Causal.IsCausalIso`) onto `Causal.minkowski n`.
* On a convex open set both relations are the cones: `minkowskiTime_le_iff_of_convex`,
  `minkowskiTime_lt_iff_of_convex`, `staticCausality_le_iff_of_convex`,
  `staticCausality_lt_iff_of_convex`. For the metric they extend `minkowski_convex_lt_iff`
  (`Lorentz.TimeSeparation.Examples`, `F` complete) and `minkowski_convex_le_iff`
  (`Lorentz.ConvexCausality.Examples`, `F` of finite dimension), whose proofs use the exponential map;
  for `staticCausality` they extend `Causal.Flat.le_iff_of_convex` and `Causal.Flat.lt_iff_of_convex`.
* Ladder properties by transfer: `minkowskiTime_stronglyCausal`, `minkowskiTime_pushUp`, for every
  `F`; in `minkowskiTime_geometryFacts` (`Lorentz.GloballyHyperbolic`) they are for `F` of finite
  dimension.

The proof replaces no Lipschitz graph by a polygon. The two causalities agree on the convex open
sets, which form a basis, and both are absolutely minimal on every open set; two such causalities
are equal (`Causal.Causality.eq_of_agree_on_basis`).

## Hypothesis checklist

| target | here |
|---|---|
| `F = EuclideanSpace ℝ (Fin n)` | ⚠ weakened: `F` any real inner product space, for `staticCausality F` |
| `F` of finite dimension, through an isometry | ✓ `finrank ℝ F = n` |

## SCOPE (disclosed)

* No label of a paper is certified here.
* The other properties of the model are already in the package and are not restated. For every `F`:
  causally arc-connected (`TimeOrientation.causality_causallyArcConnected`), absolutely minimal
  (`TimeOrientation.causality_absolutelyMinimal`), chronal neighbours
  (`TimeOrientation.causality_chronalNeighbours`). For `F` of finite dimension: globally hyperbolic
  (`minkowskiTime_globallyHyperbolic`; false in infinite dimension,
  `minkowskiTime_globallyHyperbolic_iff`), future one-connected (`minkowskiTime_futureOneConnected`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ### The static causality of lean-causal on a convex open set -/

section Static

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens (ℝ × E)} {x y : ℝ × E}

/-- The affine map over `[x.1, y.1]` from `x.2` to `y.2`: its graph is the segment from `x` to `y`,
so it stays in a convex `U`, and its slope is its Lipschitz constant. -/
theorem exists_staticCurve_of_convex (hU : Convex ℝ (U : Set (ℝ × E))) (hx : x ∈ U) (hy : y ∈ U)
    (h : x.1 < y.1) : ∃ γ : ℝ → E, γ x.1 = x.2 ∧ γ y.1 = y.2 ∧
      Causal.StaticCurve (‖y.2 - x.2‖ / (y.1 - x.1)) (U : Set (ℝ × E)) γ x.1 y.1 := by
  have h0 : 0 < y.1 - x.1 := sub_pos.2 h
  refine ⟨fun τ ↦ x.2 + ((τ - x.1) / (y.1 - x.1)) • (y.2 - x.2), by simp,
    by simp [div_self h0.ne'], fun τ _ τ' _ ↦ le_of_eq ?_, fun τ hτ ↦ ?_⟩
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div,
      sub_sub_sub_cancel_right, abs_div, abs_of_pos h0]
    ring
  · have hs : (τ - x.1) / (y.1 - x.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hτ.1) h0.le, (div_le_one h0).2 (sub_le_sub_right hτ.2 _)⟩
    convert! hU.add_smul_sub_mem hx hy hs using 1
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    ring

/-- **On a convex open set `≤` of the static causality is the solid cone.** -/
theorem staticCausality_le_iff_of_convex (hU : Convex ℝ (U : Set (ℝ × E))) :
    (Causal.staticCausality E).le U x y ↔ x ∈ U ∧ y ∈ U ∧ ‖y.2 - x.2‖ ≤ y.1 - x.1 := by
  constructor
  · intro h
    refine ⟨(Causal.staticCausality E).le_mem_left h, (Causal.staticCausality E).le_mem_right h, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact Causal.staticLe.dist_le h
  · rintro ⟨hx, hy, h⟩
    rcases (sub_nonneg.1 ((norm_nonneg _).trans h)).eq_or_lt with h1 | h1
    · obtain rfl : x = y := by
        rw [h1, sub_self, norm_le_zero_iff, sub_eq_zero] at h
        exact Prod.ext h1 h.symm
      exact (Causal.staticCausality E).le_refl hx
    · obtain ⟨γ, h2, h3, h4⟩ := exists_staticCurve_of_convex hU hx hy h1
      exact ⟨h1.le, γ, h2, h3, h4.mono ((div_le_one (sub_pos.2 h1)).2 h)⟩

/-- **On a convex open set `≪` of the static causality is the open cone.** -/
theorem staticCausality_lt_iff_of_convex (hU : Convex ℝ (U : Set (ℝ × E))) :
    (Causal.staticCausality E).lt U x y ↔ x ∈ U ∧ y ∈ U ∧ ‖y.2 - x.2‖ < y.1 - x.1 := by
  constructor
  · intro h
    refine ⟨(Causal.staticCausality E).lt_mem_left h, (Causal.staticCausality E).lt_mem_right h, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact Causal.staticLt.dist_lt h
  · rintro ⟨hx, hy, h⟩
    have h1 : x.1 < y.1 := sub_pos.1 ((norm_nonneg _).trans_lt h)
    obtain ⟨γ, h2, h3, h4⟩ := exists_staticCurve_of_convex hU hx hy h1
    exact ⟨h1, _, (div_lt_one (sub_pos.2 h1)).2 h, γ, h2, h3, h4⟩

end Static

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : Opens (ℝ × F)}
  {x y : ℝ × F}

/-! ### The causality of the metric on a convex open set -/

/-- A segment of `U` in the open light cone gives `x ≪_U y`. -/
theorem minkowskiTime_lt_of_norm_lt (h : ‖y.2 - x.2‖ < y.1 - x.1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) : (minkowskiTime F).causality.lt U x y := by
  refine TransGen.single ⟨fun t ↦ x + t • (y - x), contMDiffOn_iff_contDiffOn.2 (by fun_prop), hU,
    fun t ht ↦ ?_, by simp, by simp⟩
  have hv := velocity_segment x y ht
  constructor
  · change minkowskiForm F (velocity (E := ℝ × F) _ t : ℝ × F)
      (velocity (E := ℝ × F) _ t : ℝ × F) < 0
    rw [hv]
    simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm]
    nlinarith [norm_nonneg (y.2 - x.2)]
  · change minkowskiForm F (1, 0) (velocity (E := ℝ × F) _ t : ℝ × F) < 0
    rw [hv]
    simpa using (norm_nonneg _).trans_lt h

/-- **On a convex open set `≤` of Minkowski's metric is the solid light cone.** -/
theorem minkowskiTime_le_iff_of_convex (hU : Convex ℝ (U : Set (ℝ × F))) :
    (minkowskiTime F).causality.le U x y ↔ x ∈ U ∧ y ∈ U ∧ ‖y.2 - x.2‖ ≤ y.1 - x.1 :=
  ⟨fun h ↦ ⟨(minkowskiTime F).causality.le_mem_left h, (minkowskiTime F).causality.le_mem_right h,
    minkowskiTime_norm_le_of_le h⟩, fun ⟨hx, hy, h⟩ ↦
    minkowskiTime_le_of_norm_le h fun _ ht ↦ hU.add_smul_sub_mem hx hy ht⟩

/-- **On a convex open set `≪` of Minkowski's metric is the open light cone.** -/
theorem minkowskiTime_lt_iff_of_convex (hU : Convex ℝ (U : Set (ℝ × F))) :
    (minkowskiTime F).causality.lt U x y ↔ x ∈ U ∧ y ∈ U ∧ ‖y.2 - x.2‖ < y.1 - x.1 :=
  ⟨fun h ↦ ⟨(minkowskiTime F).causality.lt_mem_left h, (minkowskiTime F).causality.lt_mem_right h,
    minkowskiTime_norm_lt_of_lt h⟩, fun ⟨hx, hy, h⟩ ↦
    minkowskiTime_lt_of_norm_lt h fun _ ht ↦ hU.add_smul_sub_mem hx hy ht⟩

/-! ### The two causalities are equal -/

variable (F) in
/-- **The causality of the metric `-dt² + |dx|²` on `ℝ × F` is lean-causal's static causality**, on
every open set, for every real inner product space `F`. -/
theorem minkowskiTime_causality_eq_staticCausality :
    (minkowskiTime F).causality = Causal.staticCausality F := by
  refine Causal.Causality.eq_of_agree_on_basis {O | Convex ℝ (O : Set (ℝ × F))} (fun V x hx ↦ ?_)
    (minkowskiTime F).causality.glues (Causal.staticCausality F).glues fun O hO x y ↦
      ⟨(minkowskiTime_le_iff_of_convex hO).trans (staticCausality_le_iff_of_convex hO).symm,
        (minkowskiTime_lt_iff_of_convex hO).trans (staticCausality_lt_iff_of_convex hO).symm⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 V.isOpen x hx
  exact ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, convex_ball x ε, hb, Metric.mem_ball_self hε⟩

/-- `x ≤_U y` for the metric iff `x.1 ≤ y.1` and the graph of a 1-Lipschitz map joins `x` to `y` in
`U`. -/
theorem minkowskiTime_le_iff_staticLe :
    (minkowskiTime F).causality.le U x y ↔ Causal.staticLe (U : Set (ℝ × F)) x y := by
  rw [minkowskiTime_causality_eq_staticCausality]; exact Causal.staticCausality.le_iff

/-- `x ≪_U y` for the metric iff `x.1 < y.1` and the graph of a `c`-Lipschitz map, `c < 1`, joins `x`
to `y` in `U`. -/
theorem minkowskiTime_lt_iff_staticLt :
    (minkowskiTime F).causality.lt U x y ↔ Causal.staticLt (U : Set (ℝ × F)) x y := by
  rw [minkowskiTime_causality_eq_staticCausality]; exact Causal.staticCausality.lt_iff

/-- **Minkowski space of the package is `Causal.minkowski n`**, `n` the dimension of space. -/
theorem minkowskiTime_causality_eq_minkowski (n : ℕ) :
    (minkowskiTime (EuclideanSpace ℝ (Fin n))).causality = Causal.minkowski n :=
  minkowskiTime_causality_eq_staticCausality _

/-! ### Linear isometries -/

/-- The homeomorphism `(t, v) ↦ (t, e v)` of a linear isometry `e` of the spaces. -/
def spaceIsometryHomeo {F' : Type v} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') : ℝ × F ≃ₜ ℝ × F' :=
  (Homeomorph.refl ℝ).prodCongr e.toHomeomorph

@[simp] theorem spaceIsometryHomeo_apply {F' : Type v} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (e : F ≃ₗᵢ[ℝ] F') (z : ℝ × F) :
    spaceIsometryHomeo e z = (z.1, e z.2) := rfl

/-- **A linear isometry of the spaces is a causal isomorphism of the Minkowski spaces.** -/
theorem minkowskiTime_isCausalIso {F' : Type v} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') : Causal.IsCausalIso (minkowskiTime F).causality
      (minkowskiTime F').causality (spaceIsometryHomeo e) := by
  rw [minkowskiTime_causality_eq_staticCausality, minkowskiTime_causality_eq_staticCausality]
  exact ⟨Causal.staticCausality.strongMorphism_of_isometryEquiv e.toIsometryEquiv,
    Causal.staticCausality.strongMorphism_of_isometryEquiv e.symm.toIsometryEquiv⟩

/-- **For `F` of finite dimension `n`, Minkowski space `ℝ × F` is causally isomorphic to
`Causal.minkowski n`**, by the coordinates of an orthonormal basis. -/
theorem minkowskiTime_isCausalIso_minkowski {n : ℕ} [FiniteDimensional ℝ F]
    (hn : finrank ℝ F = n) : ∃ e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Causal.IsCausalIso (minkowskiTime F).causality (Causal.minkowski n) (spaceIsometryHomeo e) :=
  ⟨((stdOrthonormalBasis ℝ F).reindex (finCongr hn)).repr,
    minkowskiTime_causality_eq_minkowski n ▸ minkowskiTime_isCausalIso _⟩

/-! ### Ladder properties by transfer -/

variable (F) in
/-- **Minkowski space `ℝ × F` is strongly causal**, `F` of any dimension. -/
theorem minkowskiTime_stronglyCausal : (minkowskiTime F).causality.StronglyCausal := by
  rw [minkowskiTime_causality_eq_staticCausality]; exact Causal.staticCausality.stronglyCausal

variable (F) in
/-- **Minkowski space `ℝ × F` has push-up in every open set**, `F` of any dimension. -/
theorem minkowskiTime_pushUp : (minkowskiTime F).causality.PushUp := by
  rw [minkowskiTime_causality_eq_staticCausality]; exact Causal.staticCausality.pushUp

end Minkowski

end Lorentz
