import Lorentz.ConeSplitting.Flow
import Lorentz.Hypersurface

/-!
# The product structure given by a complete flow and a function that grows along it at unit speed

Programme target T-cone-smooth-splitting (`programme/roadmap.toml`; DEC-343), part 3. **No label is marked**: the source is not ledgered. Source: Bernard–Suhr, arXiv 1512.08410, proof of Corollary 1.8 (p. 8).

> Setting N = τ⁻¹(0), the map φ : (t, x) ⟼ φ_t(x) is a diffeomorphism from ℝ × N into M. For each point x ∈ M, we have φ_{−τ(x)}(x) ∈ N, hence x ∈ φ_{τ(x)}(N).

* `RegularLevel.contMDiff_of_val`: a map to a regular level is smooth if it is smooth as a map to `M`. (The level as a smooth manifold is `Lorentz.RegularLevel`; the pinned mathlib has no regular value theorem.)
* `zeroLevel`: `T⁻¹(0)` for a smooth `T` without critical point.
* **`exists_diffeomorph_of_flow`**: `M` is diffeomorphic to `ℝ × T⁻¹(0)` by `x ↦ (T(x), Φ_{-T(x)}(x))`.
  `Causal.SmoothSplit.exists_diffeomorph` (lean-causal) is the same step for a manifold modelled on `ℝ × F`, with the level as a subset and the factors in the other order; here the model is any `E` and the level a `RegularLevel`, so
  neither is a case of the other.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **A map to a regular level is of class C^m if it is so as a map to `M`.** -/
theorem RegularLevel.contMDiff_of_val {m : ℕ∞ω} [IsManifold 𝓘(ℝ, E) m M] (R : RegularLevel E M K m) {F H X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace X] [ChartedSpace H X] {f : X → R.Carrier} (hf : ContMDiff J 𝓘(ℝ, E) m fun x ↦ R.val (f x)) : ContMDiff J 𝓘(ℝ, K) m f := fun x ↦ by
  have hc : Continuous f := R.isEmbedding_val.continuous_iff.2 hf.continuous
  refine contMDiffAt_iff_target.2 ⟨hc.continuousAt, ?_⟩
  have h1 := R.straight_spec (f x)
  have h2 : ContMDiffAt J 𝓘(ℝ, ℝ × K) m (fun y ↦ R.straight (f x) (R.val (f y))) x := (h1.2.2.2.1.contMDiffAt ((R.straight (f x)).open_source.mem_nhds h1.1)).comp x (hf x)
  exact contDiff_snd.contMDiff.contMDiffAt.comp x h2

/-- **The level `T⁻¹(0)`** of a smooth function without critical point, a smooth hypersurface. -/
def zeroLevel [IsManifold 𝓘(ℝ, E) ∞ M] (hK : finrank ℝ K + 1 = finrank ℝ E) {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T) (hd : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0) : RegularLevel E M K ∞ where
  U := ⊤
  f := T
  c := 0
  ne_zero := by simp
  finrank_add_one := hK
  contMDiffOn := hT.contMDiffOn
  mfderiv_ne_zero x _ _ := hd x

variable [IsManifold 𝓘(ℝ, E) ∞ M] {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M}

/-- **The product structure of a complete flow.** -/
theorem exists_diffeomorph_of_flow (h : IsMaximalFlow V I Φ) (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M))) (h0 : ∀ x, V x ≠ 0) (hI : ∀ p, I p = univ)
    {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T) (h1 : ∀ x, Causal.dAt T ⟨x, V x⟩ = 1) (hK : finrank ℝ K + 1 = finrank ℝ E) (hd : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0) :
    ∃ ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × (zeroLevel hK hT hd).Carrier), (∀ x, (ψ x).1 = T x) ∧ ∀ t n, ψ.symm (t, n) = Φ t ((zeroLevel hK hT hd).val n) := by
  set R := zeroLevel hK hT hd with hR
  have hI' : ∀ p t, t ∈ I p := fun p t ↦ by rw [hI]; trivial
  have htime : ∀ p t, T (Φ t p) = T p + t := fun p t ↦ h.time_eq (hT.of_le (by simp)) h1 (hI' p t)
  have hadd : ∀ p s t, Φ t (Φ s p) = Φ (s + t) p := fun p s t ↦ (h.add (hI' p s) (hI' p _)).2
  have hval : ∀ n : R.Carrier, T (R.val n) = 0 := fun n ↦ R.f_val n
  let pr : M → R.Carrier := fun x ↦ ⟨Φ (-T x) x, trivial, by change T _ = 0; rw [htime, add_neg_cancel]⟩
  have hpr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, K) ∞ pr := R.contMDiff_of_val fun x ↦
    (h.contMDiffAt hV h0 (q := fun x ↦ x) (t := fun x ↦ -T x) contMDiffAt_id (hT x).neg (hI' _ _)).2
  have hinv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)) 𝓘(ℝ, E) ∞ fun z : ℝ × R.Carrier ↦ Φ z.1 (R.val z.2) := by
    have e1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × R.Carrier ↦ z.1 := _root_.contMDiff_fst
    have e2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)) 𝓘(ℝ, E) ∞ fun z : ℝ × R.Carrier ↦ R.val z.2 := R.contMDiff_val.comp _root_.contMDiff_snd
    rw [← modelWithCornersSelf_prod] at e1 e2 ⊢
    letI : ChartedSpace (ℝ × K) (ℝ × R.Carrier) := prodChartedSpace ℝ ℝ K R.Carrier
    exact fun z ↦ (h.contMDiffAt hV h0 (e2 z) (e1 z) (hI' _ _)).2
  refine ⟨⟨⟨fun x ↦ (T x, pr x), fun z ↦ Φ z.1 (R.val z.2), fun x ↦ ?_, fun z ↦ ?_⟩, hT.prodMk hpr, hinv⟩, fun x ↦ rfl, fun t n ↦ rfl⟩
  · change Φ (T x) (Φ (-T x) x) = x
    rw [hadd, neg_add_cancel, h.zero]
  · have e1 : T (Φ z.1 (R.val z.2)) = z.1 := by rw [htime, hval, zero_add]
    refine Prod.ext e1 (R.injective_val ?_)
    change Φ (-T (Φ z.1 (R.val z.2))) (Φ z.1 (R.val z.2)) = R.val z.2
    rw [e1, hadd, add_neg_cancel, h.zero]

end Lorentz
