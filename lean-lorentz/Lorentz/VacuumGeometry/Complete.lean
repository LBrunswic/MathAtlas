import Lorentz.VacuumGeometry.Maximal

/-!
# A geodesically complete development is the maximal one

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `Metric.IsIsometricMap.surjective_of_expDomain_eq_univ`: a C² isometric map from a non-empty geodesically complete
  manifold with a C¹ metric to a connected Hausdorff one of the same dimension with a C² metric is onto. So a complete
  spacetime has no proper extension of class C².
* `LorentzStructure.IsGeodesicallyComplete`: every geodesic is defined on `[0, 1]`, hence on `ℝ` by homogeneity.
* `classDev_isUniversal_of_isGeodesicallyComplete`: **a geodesically complete development of `M₀` is its maximal globally
  hyperbolic development.** It identifies the maximal development in examples (`VacuumGeometry/Flat`).

The proof of the first: the image is open. If `q` is in its closure, a convex normal neighbourhood of `q` contains a point
`ι x`, and `q = exp_{ι x}(w)`. Since `dι` is onto, `w = dι v`, and `q = ι (exp_x v)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| (added, not in the paper) `D` geodesically complete | needed for this argument only; a maximal development is not complete in general |
| those of `classDev_exists_isUniversal` | carried |

## SCOPE (disclosed)

* Not a statement of the paper. The converse is false: the singularity theorems give incomplete maximal developments (not
  in the package).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v v' w

section Complete

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {gN : Metric E N} {gM : Metric E M} {ι : N → M}

/-- **An isometric map from a geodesically complete manifold is onto** a connected Hausdorff manifold of the same
dimension. It need not be injective. -/
theorem Metric.IsIsometricMap.surjective_of_expDomain_eq_univ [IsManifold 𝓘(ℝ, E) 2 N] [IsManifold 𝓘(ℝ, E) 3 M]
    [T2Space M] [PreconnectedSpace M] [Nonempty N] (h : gN.IsIsometricMap gM ι) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 ι)
    (hgN : gN.IsCkMetric 1) (hgM : gM.IsCkMetric 2) (hN : gN.expDomain = univ) : Surjective ι := by
  have hs := h.mfderiv_surjective rfl
  have hopen : IsOpen (range ι) := (h.isLocalHomeomorph rfl).isOpenMap.isOpen_range
  have hclosed : IsClosed (range ι) := by
    refine isClosed_of_closure_subset fun q hq ↦ ?_
    obtain ⟨V, -, hqV, -, w, hV⟩ := Metric.exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
      (by norm_num) (by norm_num) hgM (Filter.univ_mem : univ ∈ 𝓝 q)
    obtain ⟨_, hxV, x, rfl⟩ := mem_closure_iff.1 hq V hV.isOpen hqV
    obtain ⟨v, hv⟩ := hs x (w (ι x) q)
    have h1 := (h.exp_tangentMap hι hs hgN hgM (p := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) N)) (hN ▸ mem_univ _)).2
    have h2 := (hV.exp_eq _ hxV _ hqV).2
    refine ⟨gN.exp ⟨x, v⟩, h1.symm.trans ?_⟩
    rw [← hv] at h2
    exact h2
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty ι))

/-- **Geodesically complete**: the exponential map is defined on the whole tangent bundle. -/
def LorentzStructure.IsGeodesicallyComplete {k n : ℕ∞ω} {M : Type v} [TopologicalSpace M]
    (s : LorentzStructure E k n M) : Prop :=
  letI := s.cs; haveI := s.man1; s.g.expDomain = univ

end Complete

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **A geodesically complete development is the maximal one**: every development of `M₀` embeds in it, by a unique map. -/
theorem classDev_isUniversal_of_isGeodesicallyComplete (hloc : IsLocalClass.{u, u} ∞ ∞ P)
    (hopen : PassesToOpens.{u, u} ∞ ∞ P) (huniq : LocalUniqueness.{u, u, w} E K P)
    (hK : finrank ℝ K + 1 = finrank ℝ E) {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀]
    {s₀ : (classPreGeometry P).Str M₀} (D : Causal.CBG.Dev (classPreGeometry P) s₀)
    (hD : D.str.1.IsGeodesicallyComplete) : D.IsUniversal := by
  let 𝔊 := classGeometry hloc hopen huniq hK
  obtain ⟨S, hS, -⟩ := D.isCauchyEmbedding.exists_cauchy
  obtain ⟨Q, hQ, -⟩ := classDev_exists_isUniversal hloc hopen huniq hK
    D.isCauchyEmbedding.globallyHyperbolic_source hS
  obtain ⟨f, hf, -⟩ := hQ D
  have hinj := (classDev_isMorphism_isOpenEmbedding hf).injective
  have hsurj : Surjective f := by
    letI := D.str.1.cs; haveI := D.str.1.man1; haveI := D.str.1.man
    letI := Q.str.1.cs; haveI := Q.str.1.man1; haveI := Q.str.1.man
    haveI : IsManifold 𝓘(ℝ, E) 2 D.carrier := .of_le (n := ∞) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    haveI : IsManifold 𝓘(ℝ, E) 3 Q.carrier := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    have hf' : D.str.1.τ.IsMorOn Q.str.1.τ ∞ ⊤ f := hf.1
    have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := contMDiffOn_univ.1 hf'.contMDiffOn
    have h2 : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
    exact Metric.IsIsometricMap.surjective_of_expDomain_eq_univ (gN := D.str.1.g) (gM := Q.str.1.g)
      ⟨hc.of_le (by simp), fun x ↦ hf'.val_mfderiv x trivial⟩ (hc.of_le h2) (D.str.1.isCk.of_le (by simp))
      (Q.str.1.isCk.of_le h2) hD
  -- the inverse of `f`
  let r : Q.carrier → D.carrier := invFunOn f ((⊤ : Opens D.carrier) : Set D.carrier)
  have hrf : LeftInverse r f := fun x ↦ hinj.injOn.leftInvOn_invFunOn (show x ∈ ((⊤ : Opens D.carrier) : Set _) from trivial)
  have hr : (classPreGeometry P).IsMor Q.str D.str ⊤ r := by
    have h1 := 𝔊.isMor_inv hf.1 hinj.injOn
    refine 𝔊.isMor_mono h1 fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, trivial, rfl⟩
  intro N
  obtain ⟨g, hg, -⟩ := hQ N
  refine ⟨r ∘ g, ⟨𝔊.isMor_comp hr hg.1 fun _ _ ↦ trivial, ?_⟩, fun k hk ↦ ?_⟩
  · rw [comp_assoc, hg.2, ← hf.2]
    exact funext fun x ↦ hrf (D.emb x)
  · have h1 : f ∘ k = g := (hQ N).unique
      ⟨𝔊.isMor_comp hf.1 hk.1 fun _ _ ↦ trivial, by rw [comp_assoc, hk.2, hf.2]⟩ hg
    rw [← h1]
    exact funext fun x ↦ (hrf (k x)).symm

end Lorentz
