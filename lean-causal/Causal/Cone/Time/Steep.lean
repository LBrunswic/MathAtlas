import Causal.Cone.Time.Proper
import Causal.Cone.Hyperbolic
import Causal.Cone.Step.Compact
import Causal.Cone.Step.Strict

/-!
# A smooth steep function for a closed cone field with a hyperbolic enlargement

Target `T-cone-smooth-cauchy-time`, the construction. No label of ETT is certified. Compare Bernard–Suhr, arXiv 1512.08410:

> Theorem 3. The closed cone field C is hyperbolic if and only if it admits a (smooth) Lyapounov function which is steep with respect to a
> complete Riemannian metric. Then, the relations J_C and F_C are identical.

« Steep » is there `dτ(v) ≥ |v|` for `v ∈ C`, the norm being that of the metric.

* `IsSteep C ρ T`: at every point, `dT(v) > 0` and `|dρ(v)| ≤ dT(v)` for each `v` of the cone.
* **`exists_isSteep`**: `Ω` an open cone field with `C ⊆ Ω` whose closed hull is hyperbolic, `ρ` any `C¹` function: there is a steep `T`,
  of the class of the manifold.
* `IsSteep.abs_sub_le`, `.lt_of_coneLe`, `.isRegular`: along the causal order `|ρ y - ρ x| ≤ T y - T x`, `T` increases strictly.

The proof. `K_i` is a compact exhaustion with `J(K_i, K_i)` in the interior of `K_{i+1}`, `J` that of the hull of `Ω`. `T_i` is zero on `K_{i-2}`,
non-decreasing, and strict on `K_i` less the interior of `K_{i-1}` (`exists_rising_off_hull`). `T = Σ a_i T_i`, `a_i` large.

## Hypothesis checklist

| Bernard–Suhr | here |
|---|---|
| `C` hyperbolic | ⚠ strengthened: an open enlargement of `C` with a hyperbolic hull. By Corollary 1.7 (`T-cone-hyperbolic-stable`) `C` hyperbolic gives it |
| steep with respect to a complete Riemannian metric | ⚠ another form, the same by hand (SCOPE): `dT > 0` and `|dρ| ≤ dT` on the cones, `ρ` a `C¹` function chosen first, then used with `ρ` proper |
| smooth manifold, second countable | ⚠ weakened: class `C^n`, `1 ≤ n ≤ ∞` |

## SCOPE (disclosed)

* The cones of `C` may be empty at some points, or everywhere.
* « Steep for some proper `ρ` » and « steep for some complete Riemannian metric » are the same property of `T`. By hand, not in Lean. If `|v| ≤ dT(v)` on `C` for a complete metric,
  take `ρ` proper with `|dρ(v)| ≤ |v|` for every `v` (a smoothed distance to a point; add `n` on the `n`-th component). Conversely, the ratio of `|v|` to `dT(v)`, `v ∈ C`, is bounded over each compact set, so a metric `g₀` made small enough has
  `g₀(v, v) ≤ dT(v)² / 2` on `C`; then `g = g₀ + dρ² / 2` has `g(v, v) ≤ dT(v)²` on `C`, and it is complete: `ρ` is Lipschitz for `g`, so the balls of `g` are in compact sets.
* The last sentence of Theorem 3, `J_C = F_C` (`F_C` the intersection of the futures of the open enlargements), is `ClosedConeField.IsHyperbolic.stableLe_iff` (`Causal.Cone.Order.Stable`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {C : ClosedConeField E M}
  {n : ℕ∞ω}

/-- **`T` is steep for `ρ` on the cones of `C`**: `dT(v) > 0` and `|dρ(v)| ≤ dT(v)` for `v ∈ C`. -/
structure IsSteep (C : ClosedConeField E M) (ρ T : M → ℝ) : Prop where
  incAt : ∀ x, IncAt C T x
  abs_dAt_le : ∀ x, ∀ v ∈ coneAt C.carrier x, |dAt ρ ⟨x, v⟩| ≤ dAt T ⟨x, v⟩

namespace IsSteep

variable {ρ T : M → ℝ} (h : IsSteep C ρ T)

include h

/-- A field with a steep function has no full cone. -/
theorem isRegular (x : M) : IsRegularCone (coneAt C.carrier x) := by
  refine (C.full_or_regular x).resolve_left fun hf ↦ ?_
  have h1 := h.incAt x 0 (hf ▸ trivial)
  have h2 : dAt T (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M) = 0 := map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x : E →L[ℝ] ℝ)
  rw [h2] at h1
  exact lt_irrefl _ h1

theorem abs_sub_le (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) {U : Set M} {x y : M}
    (hxy : ConeLe C.withZero U x y) : |ρ y - ρ x| ≤ T y - T x :=
  abs_sub_le_of_coneLe hT hρ (fun z _ ↦ h.abs_dAt_le z) hxy

theorem lt_of_coneLe [FiniteDimensional ℝ E] [T2Space M] (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) {U : Set M} {x y : M}
    (hxy : ConeLe C.withZero U x y) (hne : x ≠ y) : T x < T y :=
  lt_of_coneLe_of_incAt hT (fun z _ ↦ h.incAt z) hxy hne

end IsSteep

variable [FiniteDimensional ℝ E]

/-- The points where the cone is not empty are a closed set. -/
theorem ClosedConeField.isClosed_setOf_nonempty (C : ClosedConeField E M) :
    IsClosed {x | (coneAt C.carrier x).Nonempty} := by
  have h1 : {x | (coneAt C.carrier x).Nonempty}ᶜ = {x | IncAt C (fun _ ↦ (0 : ℝ)) x} := by
    ext x
    refine ⟨fun h v hv ↦ absurd ⟨v, hv⟩ h, fun h ⟨v, hv⟩ ↦ ?_⟩
    have := h v hv
    rw [dAt_const] at this
    exact lt_irrefl _ this
  rw [← isOpen_compl_iff, h1]
  exact isOpen_setOf_incAt C contMDiff_const

variable [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) n M]

/-- **The steep function.** `C` is inside the open cone field `Ω`, whose closed hull is hyperbolic; `ρ` is any `C¹` function. There is `T`, of
the class of the manifold up to `C^∞`, with `dT(v) > 0` and `dT(v) ≥ |dρ(v)|` for every `v ∈ C`. -/
theorem exists_isSteep (hn1 : 1 ≤ n) (hn : n ≤ ∞) {Ω : OpenConeField E M} (hCΩ : C.carrier ⊆ Ω.carrier)
    (hΩ : (ClosedConeField.hull Ω.carrier).IsHyperbolic) {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ IsSteep C ρ T := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K, hK⟩ := hΩ.exists_exhaustion
  set Q := ConePair.ofOpen Ω with hQ
  -- the exhaustion moved by one and by two
  set K₁ := K.shiftr with hK₁
  set K₂ := K₁.shiftr with hK₂
  set L : ℕ → Set M := fun i ↦ (K i \ interior (K₁ i)) ∩ {x | (coneAt C.carrier x).Nonempty} with hL
  have hLc : ∀ i, IsCompact (L i) := fun i ↦ ((K.isCompact i).diff isOpen_interior).inter_right C.isClosed_setOf_nonempty
  have hJ : ∀ i, Q.causality.Jplus ⊤ (K₂ i) ∩ Q.causality.Jminus ⊤ (K₂ i) ⊆ interior (K₁ i) := by
    rintro (_ | _ | i)
    · rintro z ⟨⟨x, hx, -⟩, -⟩; exact hx.elim
    · rintro z ⟨⟨x, hx, -⟩, -⟩; exact hx.elim
    · exact hK i
  have hex : ∀ i, ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ (∀ z, NondecAt C T z) ∧ (∀ z ∈ K₂ i, T z = 0) ∧
      (∀ x ∈ L i, IncAt C T x) ∧ ∀ x ∈ L i, ∀ v ∈ coneAt C.carrier x, |dAt ρ ⟨x, v⟩| ≤ dAt T ⟨x, v⟩ := fun i ↦ by
    obtain ⟨T, h1, h2, h3, h4⟩ := exists_rising_off_hull (n := n) (Q := Q) hn1 hn hCΩ hΩ.isClosed_le hΩ.isCausal
      (K₂.isCompact i) (hLc i) (disjoint_left.2 fun x hx hxJ ↦ hx.1.2 (hJ i hxJ))
      (fun x hx ↦ hx.2.mono fun v hv ↦ hCΩ hv) fun x _ ↦ hΩ.regular x
    obtain ⟨a, ha, h5⟩ := exists_mul_of_incAt_compact C (h1.of_le hn1) hρ (hLc i) h4
    have hd : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T z := fun z ↦
      (h1 z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
    exact ⟨fun z ↦ a * T z, contMDiff_const.mul h1, fun z ↦ (h2 z).const_mul ha.le (hd z),
      fun z hz ↦ by simp only [h3 z hz, mul_zero], fun x hx ↦ (h4 x hx).const_mul ha (hd x), fun x hx v hv ↦ by
        rw [dAt_mul_left a (hd x)]; exact h5 a le_rfl x hx v hv⟩
  choose T h1 h2 h3 h4 h5 using hex
  have hlf : LocallyFinite fun i ↦ Function.support (T i) :=
    locallyFinite_support_of_exhaustion K (k := 2) fun i z hz ↦ h3 (i + 2) z hz
  have key : ∀ x, ∀ v ∈ coneAt C.carrier x,
      ∃ i, x ∈ L i ∧ dAt (T i) ⟨x, v⟩ ≤ dAt (fun z ↦ ∑ᶠ i, T i z) ⟨x, v⟩ := fun x v hv ↦ by
    classical
    have hxi : x ∈ L (K.find x) := by
      refine ⟨⟨K.mem_find x, fun h ↦ ?_⟩, ⟨v, hv⟩⟩
      exact (K.mem_sdiff_shiftr_find x).2 (interior_subset h)
    refine ⟨_, hxi, ?_⟩
    set i := K.find x with hi
    obtain ⟨m, hm⟩ := K.exists_mem_nhds x
    have he : (fun z ↦ ∑ᶠ i, T i z) =ᶠ[𝓝 x] fun z ↦ ∑ j ∈ Finset.range (max (m + 2) (i + 1)), T j z := by
      filter_upwards [hm] with z hz
      refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
      by_contra hc
      simp only [Finset.coe_range, mem_Iio, not_lt, max_le_iff] at hc
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      exact hj (h3 (k + 2) z (K.subset (by omega) hz))
    rw [dAt_congr he, (dAt_sum (v := v) _ fun j _ ↦ (h1 j x).mdifferentiableAt (zero_lt_one.trans_le hn1).ne').2]
    exact Finset.single_le_sum (f := fun j ↦ dAt (T j) ⟨x, v⟩) (fun j _ ↦ h2 j x v hv)
      (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self i)))
  refine ⟨fun z ↦ ∑ᶠ i, T i z, contMDiff_finsum h1 hlf, fun x v hv ↦ ?_, fun x v hv ↦ ?_⟩
  · obtain ⟨i, hi, hle⟩ := key x v hv
    exact (h4 i x hi v hv).trans_le hle
  · obtain ⟨i, hi, hle⟩ := key x v hv
    exact (h5 i x hi v hv).trans hle

end Causal
