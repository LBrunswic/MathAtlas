import Causal.Category.Clocks
import Causal.Category.LocalProduct
import Causal.Minkowski

/-!
# The causality of a family of functions; Minkowski space and the static spaces

An example file: it uses the models `Causal.Static` and `Causal.Minkowski`. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ».
« The line » is `lightlikeLine`: `x ≤_U y` iff `x ≤ y` and `[x, y] ⊆ U`. Everything is on `≤`.

* **`forget_eq_initial_of_separating`**: if `C` has continuous non-decreasing functions `f i` which give back `≤` near each point, `C` has the `≤` of the initial causality of the `f i`.
* **`staticCausality_eq_initial`**: for `X` geodesic, the static causality of `ℝ × X` is the initial causality of the functions `t + h(x)`, `h` 1-Lipschitz. `staticCausality_eq_initial_of_separating`
  is the same for any family of 1-Lipschitz functions which gives the distance.
* **`staticCausality_eq_initial_inner`**: for a real inner product space `E ≠ 0`, of any dimension, it is the initial causality of the functions `t - ⟨u, x⟩`, `‖u‖ = 1`; **`minkowski_eq_initial_inner`** is the
  case of `ℝ^{1,n}`, `n ≥ 1`. `minkowski_zero_ne_initial_inner`: for `n = 0` it is false.
* **`minkowskiOne_isIso_prod`**: the Minkowski plane is the product of two lines, by `(t, x) ↦ (t + x, t - x)`.

## Hypothesis checklist

| the brief | here |
|---|---|
| `f i` continuous, non-decreasing for `≤` on `M`, separating in small open sets | ✓ carried |
| `n ≥ 1` | ✓ carried, needed |
| Hilbert space | ⚠ weakened: an inner product space, complete or not |
| `X` geodesic | ✓ carried (`GeodesicSpace`) |

## SCOPE (disclosed)

* The product is `Causality.prod`, of `Causal.Category.LocalProduct`: the largest causality for which the two projections are causal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation
open scoped InnerProductSpace

universe u v w

namespace Causal

/-! ## 1. The causality of a family of functions -/

section Functions

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- **The causality of a family of functions.** Let `f i : M → ℝ` be continuous and non-decreasing for the `≤` of `C` on `M`. Suppose that each point `p` of each open
set `U` has an open neighbourhood `R ⊆ U` such that, for `x, y ∈ R`, `f i x ≤ f i y` for all `i` implies `x ≤_U y`. Then `C` has the `≤` of the initial causality of the `f i`. -/
theorem forget_eq_initial_of_separating {ι : Type*} {f : ι → M → ℝ} (hf : ∀ i, Continuous (f i)) (hmono : ∀ i x y, C.le ⊤ x y → f i x ≤ f i y)
    (h : ∀ U : Opens M, ∀ p ∈ U, ∃ R : Opens M, p ∈ R ∧ R ≤ U ∧ ∀ x ∈ R, ∀ y ∈ R, (∀ i, f i x ≤ f i y) → C.le U x y) :
    C.forget = Causality.initial f fun _ => lightlikeLine := by
  refine Causality.eq_of_below C.not_forget_lt (Causality.not_initial_lt _ _)
    (Causality.below_initial _ _ fun i => ⟨hf i, (causalMap_line_iff.2 ⟨hf i, hmono i⟩).map_le⟩) fun U x y hxy => ?_
  refine (Causality.initial f fun _ => lightlikeLine).map_le_of_local (D := C.forget) (f := id) (fun p hp => ?_) hxy
  obtain ⟨R, hpR, -, hR⟩ := h U p hp
  refine ⟨R, hpR, fun a b hab => hR a ?_ b ?_ fun i => ?_⟩
  · exact (Precausality.le_mem_left _ hab).2
  · exact (Precausality.le_mem_right _ hab).2
  · exact ((Causality.causalMap_initial f hf (fun _ => lightlikeLine) i).le_of_mapsTo (V := ⊤) (fun _ _ => trivial) hab).1

end Functions

/-! ## 2. Static spaces -/

section Static

variable {X : Type u} [MetricSpace X] [GeodesicSpace X]

/-- The static causality is the initial causality of the functions `t + h i x`, for every family of 1-Lipschitz functions `h i` which gives the distance. -/
theorem staticCausality_eq_initial_of_separating {ι : Type*} {h : ι → X → ℝ} (hL : ∀ i, LipschitzWith 1 (h i))
    (hs : ∀ x y c, (∀ i, h i x - h i y ≤ c) → dist x y ≤ c) :
    (staticCausality X).forget = Causality.initial (fun i (p : ℝ × X) => p.1 + h i p.2) fun _ => lightlikeLine := by
  refine forget_eq_initial_of_separating (fun i => continuous_fst.add ((hL i).continuous.comp continuous_snd)) (fun i p q hpq => ?_) fun U p hp => ?_
  · have h1 := staticCausality.le_top_iff.1 hpq
    have h2 := (hL i).dist_le_mul p.2 q.2
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2
    have h3 := le_abs_self (h i p.2 - h i q.2)
    change p.1 + h i p.2 ≤ q.1 + h i q.2
    linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen p hp
    refine ⟨⟨Metric.ball p (ε / 3), Metric.isOpen_ball⟩, Metric.mem_ball_self (by positivity), fun z hz => hball (Metric.ball_subset_ball (by linarith) hz), fun a ha b hb hab => ?_⟩
    have hd : dist a.2 b.2 ≤ b.1 - a.1 := hs _ _ _ fun i => by have h1 : a.1 + h i a.2 ≤ b.1 + h i b.2 := hab i; linarith
    have ha' : dist a p < ε / 3 := ha
    have hb' : dist b p < ε / 3 := hb
    have h1 : dist a.1 b.1 ≤ dist a b := le_max_left _ _
    have h2 : dist a b ≤ dist a p + dist b p := dist_triangle_right _ _ _
    rw [Real.dist_eq] at h1
    have h3 := neg_abs_le (a.1 - b.1)
    refine staticLe_of_ball (ρ := ε - ε / 3) (fun z hz => hball ?_) (by linarith [dist_nonneg (x := a.2) (y := b.2)]) hd (by linarith)
    exact (dist_triangle z a p).trans_lt (by linarith)

/-- **The static causality of `ℝ × X`, `X` geodesic, is the initial causality of the functions `t + h(x)`, `h` 1-Lipschitz.** -/
theorem staticCausality_eq_initial :
    (staticCausality X).forget = Causality.initial (fun (h : {h : X → ℝ // LipschitzWith 1 h}) (p : ℝ × X) => p.1 + h.1 p.2) fun _ => lightlikeLine := by
  refine staticCausality_eq_initial_of_separating (fun h => h.2) fun x y c h => ?_
  have := h ⟨fun z => -dist x z, (LipschitzWith.dist_right x).neg⟩
  simpa using this

/-- **The static causality of `ℝ × E`, `E ≠ 0` an inner product space, is the initial causality of the functions `t - ⟨u, x⟩`, `‖u‖ = 1`.** -/
theorem staticCausality_eq_initial_inner (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    (staticCausality E).forget = Causality.initial (fun (u : {u : E // ‖u‖ = 1}) (p : ℝ × E) => p.1 - ⟪u.1, p.2⟫_ℝ) fun _ => lightlikeLine := by
  have := staticCausality_eq_initial_of_separating (X := E) (h := fun (u : {u : E // ‖u‖ = 1}) x => -⟪u.1, x⟫_ℝ) (fun u => ?_) fun x y c h => ?_
  · simpa only [sub_eq_add_neg] using this
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, neg_sub_neg, ← inner_sub_right, NNReal.coe_one, one_mul, dist_comm, dist_eq_norm]
    simpa [u.2] using abs_real_inner_le_norm u.1 (y - x)
  · rw [dist_comm, dist_eq_norm]
    by_cases hxy : y - x = 0
    · obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
      have := h ⟨v, hv⟩
      rw [neg_sub_neg, ← inner_sub_right, hxy, inner_zero_right] at this
      simpa [hxy] using this
    · have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 hxy
      have := h ⟨‖y - x‖⁻¹ • (y - x), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      rw [neg_sub_neg, ← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ hn] at this
      exact this

end Static

/-! ## 3. Minkowski space -/

/-- **Minkowski space `ℝ^{1,n}`, `n ≥ 1`, is the initial causality of the functions `t - ⟨u, x⟩`, `‖u‖ = 1`.** -/
theorem minkowski_eq_initial_inner {n : ℕ} (hn : 1 ≤ n) :
    (minkowski n).forget = Causality.initial (fun (u : {u : EuclideanSpace ℝ (Fin n) // ‖u‖ = 1}) (p : Minkowski n) => p.1 - ⟪u.1, p.2⟫_ℝ) fun _ => lightlikeLine := by
  have : NeZero n := ⟨by omega⟩
  exact staticCausality_eq_initial_inner _

/-- For `n = 0` it is false: there is no unit vector, and the initial causality of the empty family is the largest one. -/
theorem minkowski_zero_ne_initial_inner :
    (minkowski 0).forget ≠ Causality.initial (fun (u : {u : EuclideanSpace ℝ (Fin 0) // ‖u‖ = 1}) (p : Minkowski 0) => p.1 - ⟪u.1, p.2⟫_ℝ) fun _ => lightlikeLine := by
  intro h
  have h1 : (Causality.top (Minkowski 0)).Below (minkowski 0).forget := by
    rw [h]
    refine Causality.below_initial _ _ fun u => absurd u.2 ?_
    rw [Subsingleton.elim u.1 0, norm_zero]
    exact zero_ne_one
  have h2 : (Causality.top (Minkowski 0)).le ⊤ (1, 0) (0, 0) := by
    rw [Causality.top_le_iff]
    refine ⟨trivial, ?_⟩
    rw [Opens.coe_top, connectedComponentIn_univ]
    exact (isPreconnected_univ.subset_connectedComponent (mem_univ _)) (mem_univ _)
  have h3 := minkowski_le_top_iff.1 (h1 ⊤ h2)
  norm_num at h3

/-- The two functions `t + x` and `t - x` of the Minkowski plane (`true` is the first one). -/
noncomputable def nullCoordinate : Bool → Minkowski 1 → ℝ
  | true => fun p => p.1 + p.2 0
  | false => fun p => p.1 - p.2 0

/-- **The Minkowski plane is the initial causality of the two functions `t + x` and `t - x`.** -/
theorem minkowskiOne_eq_initial : (minkowski 1).forget = Causality.initial nullCoordinate fun _ => lightlikeLine := by
  have hd : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |x 0 - y 0| := fun x y => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
  have := staticCausality_eq_initial_of_separating (X := EuclideanSpace ℝ (Fin 1)) (h := fun (b : Bool) x => cond b (x 0) (-x 0)) (fun b => ?_) fun x y c h => ?_
  · refine this.trans (congrArg (fun f => Causality.initial f fun _ => lightlikeLine) ?_)
    funext b p
    cases b
    · exact (sub_eq_add_neg _ _).symm
    · rfl
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hd, NNReal.coe_one, one_mul, Real.dist_eq]
    cases b
    · simp only [cond_false]
      rw [neg_sub_neg, abs_sub_comm]
    · exact le_rfl
  · rw [hd]
    have h1 := h true
    have h2 := h false
    simp only [cond_true, cond_false] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The homeomorphism `(t, x) ↦ (t + x, t - x)` from the Minkowski plane to `ℝ × ℝ`. -/
noncomputable def nullHomeomorph : Minkowski 1 ≃ₜ ℝ × ℝ where
  toFun p := (p.1 + p.2 0, p.1 - p.2 0)
  invFun q := ((q.1 + q.2) / 2, WithLp.toLp 2 fun _ => (q.1 - q.2) / 2)
  left_inv p := by
    refine Prod.ext (by dsimp only; ring) ?_
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp
  right_inv q := by
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The Minkowski plane is the product of two lines**: the homeomorphism `(t, x) ↦ (t + x, t - x)` is an isomorphism, `p ≤_U q` in the Minkowski plane if and only if
the images are related, in the image of `U`, for the product of the line with itself. -/
theorem minkowskiOne_isIso_prod (U : Opens (Minkowski 1)) (p q : Minkowski 1) :
    (minkowski 1).le U p q ↔ (lightlikeLine.prod lightlikeLine).le (nullHomeomorph.opensCongr U) (nullHomeomorph p) (nullHomeomorph q) := by
  have hc : ∀ b, Continuous (nullCoordinate b) := fun b => by
    cases b <;> unfold nullCoordinate <;> fun_prop
  refine (isIso_iff_causalMap (C := (minkowski 1).forget) nullHomeomorph).2 ⟨?_, ?_⟩ U p q
  · rw [minkowskiOne_eq_initial]
    have h := Causality.causalMap_initial nullCoordinate hc fun _ => lightlikeLine
    exact (Causality.causalMap_prod_iff nullHomeomorph.continuous).2 ⟨h true, h false⟩
  · rw [minkowskiOne_eq_initial, Causality.causalMap_initial_iff _ hc _ nullHomeomorph.symm.continuous]
    have e : ∀ q, nullHomeomorph (nullHomeomorph.symm q) = q := nullHomeomorph.apply_symm_apply
    rintro (_ | _)
    · convert Causality.causalMap_snd (C := lightlikeLine) (D := lightlikeLine) using 1
      funext q; exact congrArg Prod.snd (e q)
    · convert Causality.causalMap_fst (C := lightlikeLine) (D := lightlikeLine) using 1
      funext q; exact congrArg Prod.fst (e q)

end Causal
