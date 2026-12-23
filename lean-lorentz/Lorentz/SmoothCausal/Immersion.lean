import Lorentz.SmoothCausal.TimelikeSlabs

/-!
# Isometric immersions that embed a Cauchy surface: Sbierski's Lemma 3.3

**`mghdlem:IsoDiffeo`** — Lemma 3.3, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:463–468`:
`Lorentz.TimeOrientation.sbierski_lemma_3_3`.

> Say $(M,g)$ and $(M',g')$ are two globally hyperbolic spacetimes with Cauchy surfaces $\Sigma$ and $\Sigma'$,
> respectively. Let $\psi : M \to M'$ be an isometric immersion such that $\psi|_\Sigma : \Sigma \to \Sigma'$ is a
> diffeomorphism.
>
> Then $\psi$ is an isometric embedding.

« Isometric embedding »: an isometric immersion that is a diffeomorphism onto its image (footnote, l. 371).

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`).

* `TimeOrientation.sbierski_lemma_3_3`: **Lemma 3.3**: `ψ` is an open embedding with a smooth inverse on its image.
* `TimeOrientation.injective_of_mapsTo_isTimelikeCauchyOn`: the injectivity in finite regularity, for a map that
  preserves the time orientation.

The proof is the paper's: if `ψ p = ψ q`, the maximal timelike geodesics from `q` and from `p` with the same image meet
`Σ` at the same time, `Σ'` being met once, hence at the same point with the same velocity, so they are equal.

## Hypothesis checklist

| paper | here |
|---|---|
| Cauchy surfaces | ✓ for the inextendible piecewise smooth **timelike** curves; ETT's imply it |
| `M` globally hyperbolic | ⚠ weakened: not used |
| `M'` globally hyperbolic | ✓ carried; only « causal » is used |
| `M` connected | ✓ carried; `M'` connected is not used |
| `ψ` a smooth isometric immersion | ✓ carried; it is not asked to preserve the time orientation, which the paper does not say either |
| `ψ|_Σ : Σ → Σ'` a diffeomorphism | ⚠ weakened: `ψ(Σ) ⊆ Σ'` and `ψ` injective on `Σ` |
| the same dimension (l. 343) | ✓ carried |
| Hausdorff | ✓ carried; second countable is not used |

## SCOPE (disclosed)

* `Σ` and `Σ'` are sets: that they are smooth hypersurfaces is not used.
* The paper gives no definition of a Cauchy surface; its proofs count inextendible timelike curves (l. 473, 502, 699,
  767). They are **piecewise** smooth here, as in Cor 3.2 and Lemma 3.8. If only curves without corners were counted,
  the hypothesis would ask less; that the two notions agree is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']

namespace TimeOrientation

variable {g : Metric E M} {g' : Metric E' M'} {τ : TimeOrientation g} {τ' : TimeOrientation g'}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [T2Space M']
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E') k M'] (hg : g.IsCkMetric n) (hg' : g'.IsCkMetric n)
  {l : ℕ∞ω} (hl : 2 ≤ l) {ψ : M → M'} {S : Set M} {S' : Set M'}
include hdim hm hmn hk hg hg' hl

/-- **Sbierski, Lemma 3.3, for a map that preserves the time orientation, in finite regularity**: a
C² isometric immersion between spacetimes with Cauchy surfaces `S` and `S'`, injective on `S` and mapping `S`
into `S'`, is injective. Of the target one uses that it is causal. -/
theorem injective_of_mapsTo_isTimelikeCauchyOn (hψ : τ.IsMorOn τ' l ⊤ ψ)
    (hcaus : τ'.causality.IsCausal) (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hS' : τ'.IsTimelikeCauchyOn m ⊤ S') (hmaps : MapsTo ψ S S') (hinj : InjOn ψ S) :
    Injective ψ := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E') 3 M' := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M' := .of_le (n := 3) (by norm_num)
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  have hg2' := hg'.of_le (two_le_of_succ_le hm hmn)
  intro p q hpq
  -- `v` at `q`, `w` at `p`, with the same image
  set v : TangentSpace 𝓘(ℝ, E) q := τ.field q with hv
  have hdf : ∀ x : M, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x) := fun x ↦
    hψ.1.mfderiv_injective (x := x) trivial
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace 𝓘(ℝ, E) p, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p w : E') =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ q v := by
    let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (A : E →ₗ[ℝ] E')) hdim).1
      (hdf p) _
  have hvf : τ.IsFutureTimelike v := τ.isFutureTimelike_field q
  have huf := (hψ.isFutureTimelike_iff hl0 (x := q) trivial).2 hvf
  have hwf : τ.IsFutureTimelike w := by
    refine (hψ.isFutureTimelike_iff hl0 (x := p) trivial).1 ?_
    have key : ∀ (a b : M') (x y : E'), a = b → x = y → τ'.IsFutureTimelike (x := b) y →
        τ'.IsFutureTimelike (x := a) x := by rintro a _ x _ rfl rfl h; exact h
    exact key _ _ _ _ hpq hw huf
  -- the three maximal geodesics
  set u : TangentSpace 𝓘(ℝ, E') (ψ q) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ q v with hu
  have hγ := isInextendibleTimelike_geodesic (m := m) hm hmn hk hg hvf
  have hσ := isInextendibleTimelike_geodesic (m := m) hm hmn hk hg hwf
  have hδ := isInextendibleTimelike_geodesic (m := m) hm hmn hk hg' huf
  have hγδ : ∀ t ∈ g.geodesicTimes q v, t ∈ g'.geodesicTimes (ψ q) u ∧
      g'.exp ⟨ψ q, t • u⟩ = ψ (g.exp ⟨q, t • v⟩) := fun t ht ↦ by
    have h1 := hψ.1.exp_mfderiv hdim hl hg2 hg2' (v := t • v) ht fun _ _ ↦ trivial
    rw [map_smul] at h1
    exact h1
  have hσδ : ∀ t ∈ g.geodesicTimes p w, t ∈ g'.geodesicTimes (ψ q) u ∧
      g'.exp ⟨ψ q, t • u⟩ = ψ (g.exp ⟨p, t • w⟩) := fun t ht ↦ by
    have h1 := hψ.1.exp_mfderiv hdim hl hg2 hg2' (v := t • w) ht fun _ _ ↦ trivial
    rw [map_smul] at h1
    have h2 : (⟨ψ p, t • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p w⟩ : TangentBundle 𝓘(ℝ, E') M') = ⟨ψ q, t • u⟩ :=
      tangentBundle_mk_eq hpq (congrArg (fun a : E' ↦ t • a) hw)
    rw [h2] at h1
    exact h1
  -- both meet `S`, at the same time
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS _ _ hγ
  obtain ⟨_, ⟨⟨s', hs', rfl⟩, hsS'⟩, -⟩ := hS _ _ hσ
  obtain ⟨z, -, hz⟩ := hS' _ _ hδ
  have hss : s' = s := by
    have h1 : g'.exp ⟨ψ q, s • u⟩ = g'.exp ⟨ψ q, s' • u⟩ :=
      (hz _ ⟨⟨s, (hγδ s hs).1, rfl⟩, mem_of_eq_of_mem (hγδ s hs).2 (hmaps hsS)⟩).trans
        (hz _ ⟨⟨s', (hσδ s' hs').1, rfl⟩, mem_of_eq_of_mem (hσδ s' hs').2 (hmaps hsS')⟩).symm
    rcases lt_trichotomy s s' with h2 | h2 | h2
    · have h3 := hδ.lt_of_lt hm0 hδ.mapsTo (hγδ s hs).1 (hσδ s' hs').1 h2
      rw [h1] at h3
      exact absurd h3 (not_lt_self_of_isCausal hcaus _)
    · exact h2.symm
    · have h3 := hδ.lt_of_lt hm0 hδ.mapsTo (hσδ s' hs').1 (hγδ s hs).1 h2
      rw [h1] at h3
      exact absurd h3 (not_lt_self_of_isCausal hcaus _)
  subst hss
  have hpos : g.exp ⟨q, s' • v⟩ = g.exp ⟨p, s' • w⟩ :=
    hinj hsS hsS' ((hγδ s' hs).2.symm.trans (hσδ s' hs').2)
  -- the two geodesics on their common times
  obtain ⟨hDv, hcv, -⟩ := Metric.isGeodesicOn_geodesicTimes hg2 (x := q) (v := v)
  obtain ⟨hDw, hcw, -⟩ := Metric.isGeodesicOn_geodesicTimes hg2 (x := p) (v := w)
  set J := g.geodesicTimes q v ∩ g.geodesicTimes p w with hJ
  have hJo : J.OrdConnected := hDv.inter hDw
  have hJu : UniqueDiffOn ℝ J := ((Metric.isOpen_geodesicTimes hg2).inter
    (Metric.isOpen_geodesicTimes hg2)).uniqueDiffOn
  have hsJ : s' ∈ J := ⟨hs, hs'⟩
  have h0J : (0 : ℝ) ∈ J := ⟨Metric.zero_mem_geodesicTimes hg2, Metric.zero_mem_geodesicTimes hg2⟩
  have h1 := hcv.mono (J' := J) inter_subset_left
  have h2 := hcw.mono (J' := J) inter_subset_right
  have h3 := h1.velocityOn_comp_of_mdifferentiableAt hJu hsJ (hψ.1.mdifferentiableAt hl0 (x := g.exp ⟨q, s' • v⟩) trivial)
  have h4 := h2.velocityOn_comp_of_mdifferentiableAt hJu hsJ (hψ.1.mdifferentiableAt hl0 (x := g.exp ⟨p, s' • w⟩) trivial)
  have h5 : (Metric.velocityOn (E := E') (fun t ↦ ψ (g.exp ⟨q, t • v⟩)) J s' : E') =
      Metric.velocityOn (E := E') (fun t ↦ ψ (g.exp ⟨p, t • w⟩)) J s' :=
    Metric.velocityOn_congr (fun t ht ↦ (hγδ t ht.1).2.symm.trans (hσδ t ht.2).2) hsJ
  rw [h3, h4] at h5
  have key : ∀ (a b : M) (x y : E), a = b → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ a x : E') =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ b y → x = y := by rintro a _ x y rfl h; exact hdf a h
  have h6 := h1.eqOn hg2 h2 hJo hsJ (tangentBundle_mk_eq hpos (key _ _ _ _ hpos h5)) h0J
  simp only [zero_smul] at h6
  rw [(Metric.exp_zero hg2 q).2, (Metric.exp_zero hg2 p).2] at h6
  exact h6.symm

omit hm hmn hk hg hg' hl [T2Space M] [T2Space M'] [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E') k M'] in
/-- An injective morphism of class C^l is an open embedding, and its inverse is of class C^l on the image. -/
theorem IsMorOn.isOpenEmbedding_and_contMDiffOn [Nonempty M] [IsManifold 𝓘(ℝ, E) l M]
    [IsManifold 𝓘(ℝ, E') l M'] (hl0 : l ≠ 0) (hψ : τ.IsMorOn τ' l ⊤ ψ) (hinj : Injective ψ) :
    IsOpenEmbedding ψ ∧ ∃ φ : M' → M, LeftInverse φ ψ ∧ ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) l φ (range ψ) := by
  have h1 : g.IsIsometricMap g' ψ :=
    ⟨(contMDiffOn_univ.1 hψ.contMDiffOn).of_le (ENat.one_le_iff_ne_zero_withTop.2 hl0),
      fun x ↦ hψ.val_mfderiv x trivial⟩
  have h2 := (hψ.inv hdim hl0 hinj.injOn).contMDiffOn
  rw [Causal.IsEMorphismOn.coe_imageOpens, Opens.coe_top, image_univ] at h2
  exact ⟨h1.isOpenEmbedding hdim hinj, _, fun x ↦ hinj.injOn.leftInvOn_invFunOn (mem_univ x), h2⟩

omit hm hmn hk hg hg' hl [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E') k M'] in
/-- **Sbierski 1309.7591, Lemma 3.3** (`Maximal_GHD2.tex:463–469`). `M` and `M'` are smooth spacetimes with
Cauchy surfaces `S` and `S'`, `M` connected, `M'` globally hyperbolic; `ψ : M → M'` is a smooth isometric
immersion that maps `S` into `S'` and is injective on `S`, in particular if `ψ|_S : S → S'` is a
diffeomorphism. Then **`ψ` is an isometric embedding**: an open embedding, with a smooth inverse on its image.

`ψ` is not asked to preserve the time orientation: on a connected `M` it preserves it or reverses it. -/
theorem sbierski_lemma_3_3 [ConnectedSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ M']
    (hg : g.IsCkMetric ∞) (hg' : g'.IsCkMetric ∞) (hG' : τ'.causality.GloballyHyperbolic)
    (hS : τ.IsTimelikeCauchyOn ∞ ⊤ S) (hS' : τ'.IsTimelikeCauchyOn ∞ ⊤ S')
    (hψ : g.IsIsometricMap g' ψ) (hψs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ψ) (hmaps : MapsTo ψ S S')
    (hinj : InjOn ψ S) :
    IsOpenEmbedding ψ ∧ ∃ φ : M' → M, LeftInverse φ ψ ∧ ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ (range ψ) := by
  have key : ∀ σ : TimeOrientation g', σ.causality.IsCausal → σ.IsTimelikeCauchyOn ∞ ⊤ S' →
      τ.PreservesTimeOrientation σ ψ → IsOpenEmbedding ψ ∧ ∃ φ : M' → M, LeftInverse φ ψ ∧
        ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ (range ψ) := by
    intro σ hσ hσS ho
    have h1 : τ.IsMorOn σ ∞ ⊤ ψ :=
      ⟨Metric.IsIsometricOn.of_isIsometricMap hψ hψs ⊤, fun x _ ↦ ho x⟩
    exact h1.isOpenEmbedding_and_contMDiffOn hdim (by simp)
      (injective_of_mapsTo_isTimelikeCauchyOn (m := ⊤) hdim (by simp) (n := ∞) (k := ∞) (by simp)
        (by simp) hg hg' (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) h1 hσ hS hσS hmaps hinj)
  rcases hψ.preserves_or_reverses τ τ' with ho | ho
  · exact key τ' hG'.1 hS' ho
  · refine key τ'.reverse ?_ (hS'.reverse (by simp)) ho
    rw [reverse_causality]; exact Causal.Causality.dual_isCausal.2 hG'.1

end TimeOrientation

end Lorentz
