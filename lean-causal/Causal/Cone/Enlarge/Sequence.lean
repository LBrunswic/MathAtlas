import Causal.Cone.Enlarge.Between
import Causal.Cone.Pullback

/-!
# Open cone fields decreasing to a closed one

Target `T-cone-enlargements`. No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, Lemma 2.9.

> There exists a sequence E_n of open cone fields which is strictly decreasing to C, which means that Ê_{n+1} ⊂ E_n for
> each n and that C = ∩ E_n. Such a sequence has the property that, for each open enlargement E of C and each compact set
> K ⊂ M, there exists n such that E_n(x) ⊂ E(x) for each x ∈ K.

* `IsEnlarging C Ω`: `C ⊆ Ω n`, `hull (Ω (n+1)) ⊆ Ω n` and `⋂ Ω n ⊆ C`. These are the hypotheses of
  `IsLipCurve.of_tendsto_timelike` (`Causal.Cone.Limit`).
* **`ClosedConeField.exists_isEnlarging`**: such a sequence exists, with `hull (Ω 0)` in any given open field around `C`; if no
  cone of `C` is full, no cone of the hulls is. `M` is Hausdorff and σ-compact.
* `eventually_subset_of_antitone`, **`IsEnlarging.eventually_hull_subset`**: on a compact set, `hull (Ω n)` enters any given open field
  around `C`, for all large `n`. No hypothesis on `M`.
* `IsEnlarging.comp`, `.reverse`, `.pullback`, `.onOpen`: subsequences, time reversal, local diffeomorphisms, open subsets.

## Points where the cone of `C` is empty

They are allowed throughout, and cost nothing here. The enlargements then may have empty cones there too: `Ω n ⊇ C` gives a
non-empty cone only where that of `C` is non-empty.

## Hypothesis checklist

| Bernard–Suhr, Lemma 2.9 | here |
|---|---|
| `M` with a complete Riemannian metric | ⚠ no metric: Hausdorff, σ-compact, `C¹`, finite dimension. A manifold with a Riemannian metric is so if it has countably many components, which the proof of the paper uses too (a countable cover of `TM` less `C`) |
| singular and degenerate points of `C` allowed | ✓ |
| `E_n(x) ⊂ E(x)` on `K` for some `n` | ✓ for the hulls, and for every larger `n` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Open cone fields decreasing to `C`** (Bernard–Suhr, Lemma 2.9): each contains `C` and the hull of the next, and their
intersection is in `C`. -/
structure IsEnlarging (C : ClosedConeField E M) (Ω : ℕ → OpenConeField E M) : Prop where
  subset : ∀ n, C.carrier ⊆ (Ω n).carrier
  hull_succ : ∀ n, (ClosedConeField.hull (Ω (n + 1)).carrier).carrier ⊆ (Ω n).carrier
  iInter_subset : ⋂ n, (Ω n).carrier ⊆ C.carrier

namespace IsEnlarging

variable {C : ClosedConeField E M} {Ω : ℕ → OpenConeField E M}

theorem antitone (h : IsEnlarging C Ω) {m n : ℕ} (hmn : m ≤ n) : (Ω n).carrier ⊆ (Ω m).carrier := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ((ClosedConeField.subset_hull _).trans (h.hull_succ _)).trans ih

theorem hull_antitone (h : IsEnlarging C Ω) {m n : ℕ} (hmn : m ≤ n) :
    (ClosedConeField.hull (Ω n).carrier).carrier ⊆ (ClosedConeField.hull (Ω m).carrier).carrier :=
  ClosedConeField.hull_mono (h.antitone hmn)

theorem hull_subset_of_lt (h : IsEnlarging C Ω) {m n : ℕ} (hmn : m < n) :
    (ClosedConeField.hull (Ω n).carrier).carrier ⊆ (Ω m).carrier := (h.hull_antitone hmn).trans (h.hull_succ m)

theorem subset_hull (h : IsEnlarging C Ω) (n : ℕ) : C.carrier ⊆ (ClosedConeField.hull (Ω n).carrier).carrier :=
  (h.subset n).trans (ClosedConeField.subset_hull _)

/-- The hulls decrease to `C`: they can be used as the closed fields of `IsLipCurve.of_tendsto`. -/
theorem iInter_hull (h : IsEnlarging C Ω) : ⋂ n, (ClosedConeField.hull (Ω n).carrier).carrier = C.carrier :=
  Subset.antisymm (fun _ hp ↦ h.iInter_subset (mem_iInter.2 fun n ↦ h.hull_succ n (mem_iInter.1 hp (n + 1))))
    (subset_iInter h.subset_hull)

/-- A subsequence decreases to `C`. -/
theorem comp (h : IsEnlarging C Ω) {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsEnlarging C (Ω ∘ φ) where
  subset _ := h.subset _
  hull_succ n := h.hull_subset_of_lt (hφ n.lt_succ_self)
  iInter_subset := fun _ hp ↦ h.iInter_subset (mem_iInter.2 fun n ↦ h.antitone (hφ.id_le n) (mem_iInter.1 hp n))

end IsEnlarging

/-! ### Reversal and restriction -/

/-- The hull of the reversed vectors is the reversed hull. -/
theorem ClosedConeField.hull_reverse (S : Set (TangentBundle 𝓘(ℝ, E) M)) :
    (ClosedConeField.hull (negVec ⁻¹' S)).carrier = (ClosedConeField.hull S).reverse.carrier := by
  refine Subset.antisymm (ClosedConeField.hull_subset (preimage_mono (ClosedConeField.subset_hull S))) fun p hp ↦ ?_
  have h1 : (ClosedConeField.hull S).carrier ⊆ (ClosedConeField.hull (negVec ⁻¹' S)).reverse.carrier :=
    ClosedConeField.hull_subset fun q hq ↦ ClosedConeField.subset_hull (negVec ⁻¹' S) (by
      rw [mem_preimage, negVec_negVec]; exact hq)
  have h2 : negVec (negVec p) ∈ (ClosedConeField.hull (negVec ⁻¹' S)).carrier := h1 hp
  rwa [negVec_negVec] at h2

/-- **Time reversal.** -/
theorem IsEnlarging.reverse {C : ClosedConeField E M} {Ω : ℕ → OpenConeField E M} (h : IsEnlarging C Ω) :
    IsEnlarging C.reverse fun n ↦ (Ω n).reverse where
  subset n := preimage_mono (h.subset n)
  hull_succ n := by
    change (ClosedConeField.hull (negVec ⁻¹' (Ω (n + 1)).carrier)).carrier ⊆ _
    rw [ClosedConeField.hull_reverse]
    exact preimage_mono (h.hull_succ n)
  iInter_subset := fun _ hp ↦ h.iInter_subset (mem_iInter.2 fun n ↦ mem_iInter.1 hp n)

section Pullback

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type w} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] {φ : N → M}

/-- **Pullback along a `C¹` immersion.** -/
theorem IsEnlarging.pullback {C : ClosedConeField E M} {Ω : ℕ → OpenConeField E M} (h : IsEnlarging C Ω)
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ x)) :
    IsEnlarging (C.pullback hf hi) fun n ↦ (Ω n).pullback hf where
  subset n := preimage_mono (h.subset n)
  hull_succ n := (ClosedConeField.hull_subset (C := (ClosedConeField.hull (Ω (n + 1)).carrier).pullback hf hi)
    (preimage_mono (ClosedConeField.subset_hull _))).trans (preimage_mono (h.hull_succ n))
  iInter_subset := fun _ hp ↦ h.iInter_subset (mem_iInter.2 fun n ↦ mem_iInter.1 hp n)

/-- **Restriction to an open subset `W`.** -/
theorem IsEnlarging.onOpen {C : ClosedConeField E M} {Ω : ℕ → OpenConeField E M} (h : IsEnlarging C Ω) (W : Opens M) :
    IsEnlarging (C.pullback (isLocalDiffeomorph_subtype_val W).contMDiff
      (injective_mfderiv (isLocalDiffeomorph_subtype_val W)))
      fun n ↦ (Ω n).pullback (isLocalDiffeomorph_subtype_val W).contMDiff := h.pullback _ _

end Pullback

/-! ### On a compact set the sequence enters any enlargement -/

variable [FiniteDimensional ℝ E]

/-- **On a compact set, closed cone fields decreasing into an open one are in it from some rank on.** No hypothesis on `M`. -/
theorem eventually_subset_of_antitone {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (Ω : OpenConeField E M) (hDΩ : ⋂ n, (D n).carrier ⊆ Ω.carrier)
    {K : Set M} (hK : IsCompact K) :
    ∃ n₀, ∀ n ≥ n₀, ∀ p ∈ (D n).carrier, p.1 ∈ K → p ∈ Ω.carrier := by
  -- a vector is in `Ω`, or off some `D m`
  have hor : ∀ p : TangentBundle 𝓘(ℝ, E) M, p ∈ Ω.carrier ∨ ∃ m, p ∉ (D m).carrier := fun p ↦ by
    by_cases h : ∃ m, p ∉ (D m).carrier
    · exact Or.inr h
    · push Not at h; exact Or.inl (hDΩ (mem_iInter.2 h))
  -- near each point
  have hloc : ∀ y : M, ∃ n₀, ∀ᶠ z in 𝓝 y, ∀ n ≥ n₀, ∀ p ∈ (D n).carrier, p.1 = z → p ∈ Ω.carrier := by
    intro y
    set e := chartAt E y with he
    have hy : y ∈ e.source := mem_chart_source E y
    have hq₀ : e y ∈ e.target := e.map_source hy
    have hopen : IsOpen (e.target ×ˢ (univ : Set E)) := e.open_target.prod isOpen_univ
    have key : ∃ n₀, ∀ᶠ q in 𝓝 (e y), ∀ w ∈ Metric.sphere (0 : E) 1, ∀ n ≥ n₀,
        chartVec y (q, w) ∈ (D n).carrier → chartVec y (q, w) ∈ Ω.carrier := by
      refine (isCompact_sphere (0 : E) 1).induction_on (p := fun s ↦ ∃ n₀, ∀ᶠ q in 𝓝 (e y), ∀ w ∈ s, ∀ n ≥ n₀,
        chartVec y (q, w) ∈ (D n).carrier → chartVec y (q, w) ∈ Ω.carrier) ⟨0, by simp⟩ ?_ ?_ ?_
      · rintro s t hst ⟨n₀, h⟩
        exact ⟨n₀, h.mono fun q h w hw ↦ h w (hst hw)⟩
      · rintro s t ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
        refine ⟨max n₁ n₂, (h₁.and h₂).mono fun q h w hw n hn ↦ ?_⟩
        rcases hw with hw | hw
        exacts [h.1 w hw n ((le_max_left _ _).trans hn), h.2 w hw n ((le_max_right _ _).trans hn)]
      · intro w₀ hw₀
        have hw0 : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀
        have hcont := (continuousOn_chartVec (E := E) y).continuousAt (hopen.mem_nhds ⟨hq₀, trivial⟩ :
          e.target ×ˢ (univ : Set E) ∈ 𝓝 (e y, w₀))
        have hev : ∃ m, ∀ᶠ z : E × E in 𝓝 (e y, w₀), chartVec y z ∈ (D m).carrier → chartVec y z ∈ Ω.carrier := by
          rcases hor (chartVec y (e y, w₀)) with h | ⟨m, hm⟩
          · exact ⟨0, (hcont.eventually (Ω.isOpen.mem_nhds h)).mono fun _ h _ ↦ h⟩
          · have hm' : chartVec y (e y, w₀) ∉ (D m).withZero := by
              rw [(D m).mem_withZero_iff_inChart hq₀]
              rintro (h | h)
              exacts [hm h, hw0 h]
            exact ⟨m, (hcont.eventually ((D m).isClosed.isOpen_compl.mem_nhds hm')).mono fun _ h h' ↦
              absurd (Or.inl h') h⟩
        obtain ⟨m, hm⟩ := hev
        obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := e y) (y := w₀) ▸ hm)
        exact ⟨{w | Q w}, mem_nhdsWithin_of_mem_nhds hQ, m, hP.mono fun q hq w hw n hn h ↦ hPQ hq hw (hD m n hn h)⟩
    obtain ⟨n₀, h⟩ := key
    obtain ⟨m, hm⟩ : ∃ m, (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ (D m).carrier →
        (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier := by
      rcases hor ⟨y, 0⟩ with h | ⟨m, hm⟩
      exacts [⟨0, fun _ ↦ h⟩, ⟨m, fun h ↦ absurd h hm⟩]
    refine ⟨max n₀ m, ?_⟩
    filter_upwards [(e.continuousAt hy).eventually h, e.open_source.mem_nhds hy] with z hz hzs n hn p hp hpz
    subst hpz
    have hn₀ : n ≥ n₀ := (le_max_left _ _).trans hn
    -- the unit vectors at `p.1`
    have hunit : ∀ v : TangentSpace 𝓘(ℝ, E) p.1, v ≠ 0 → (⟨p.1, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ (D n).carrier →
        (⟨p.1, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier := by
      intro v hv hvD
      have hc0 : chartCoord y ⟨p.1, v⟩ ≠ 0 := fun h ↦ hv ((chartCoord_eq_zero (p := ⟨p.1, v⟩) hzs).1 h)
      set k := ‖chartCoord y (⟨p.1, v⟩ : TangentBundle 𝓘(ℝ, E) M)‖ with hk
      have hk0 : 0 < k := norm_pos_iff.2 hc0
      have h1 : chartVec y (e p.1, k⁻¹ • chartCoord y ⟨p.1, v⟩) = (⟨p.1, k⁻¹ • v⟩ : TangentBundle 𝓘(ℝ, E) M) := by
        rw [← chartCoord_smul]; exact chartVec_chartCoord (p := ⟨p.1, k⁻¹ • v⟩) hzs
      have h2 := hz (k⁻¹ • chartCoord y ⟨p.1, v⟩) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hk0.le, ← hk, inv_mul_cancel₀ hk0.ne']) n hn₀
      rw [h1] at h2
      have h3 := (Ω.isCone p.1).smul hk0 (show k⁻¹ • v ∈ coneAt Ω.carrier p.1 from
        h2 (((D n).isCone p.1).smul (inv_pos.2 hk0) hvD))
      rwa [smul_inv_smul₀ hk0.ne'] at h3
    by_cases hp0 : p.2 = 0
    · -- the zero vector: the cone of `D n` is full
      have hp' : (⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p := TotalSpace.ext rfl (heq_of_eq hp0.symm)
      have hfull : coneAt (D n).carrier p.1 = univ := ((D n).full_or_regular p.1).resolve_right fun hr ↦
        hr.zero_notMem (show (⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ (D n).carrier from hp' ▸ hp)
      rcases subsingleton_or_nontrivial E with hE | hE
      · have hpy : p.1 = y := e.injOn hzs hy (Subsingleton.elim _ _)
        have hpy' : (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p := by rw [← hp']; exact hpy ▸ rfl
        rw [← hpy']
        exact hm (hD m n ((le_max_right _ _).trans hn) (hpy' ▸ hp))
      · obtain ⟨w, hw⟩ := exists_ne (0 : E)
        have h1 := hunit (w : E) hw (eq_univ_iff_forall.1 hfull _)
        have h2 := hunit (-w : E) (neg_ne_zero.2 hw) (eq_univ_iff_forall.1 hfull _)
        have h3 := (Ω.isCone p.1).add h1 h2
        rw [← hp']
        have h4 : (w : TangentSpace 𝓘(ℝ, E) p.1) + (-w : E) = 0 := add_neg_cancel (w : E)
        exact (congrArg (fun u : TangentSpace 𝓘(ℝ, E) p.1 ↦ (⟨p.1, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier) h4).mp h3
    · exact hunit p.2 hp0 hp
  obtain ⟨n₀, h⟩ := hK.induction_on (p := fun s ↦ ∃ n₀, ∀ z ∈ s, ∀ n ≥ n₀, ∀ p ∈ (D n).carrier, p.1 = z → p ∈ Ω.carrier)
    ⟨0, fun _ h ↦ h.elim⟩ (fun s t hst ⟨n₀, h⟩ ↦ ⟨n₀, fun z hz ↦ h z (hst hz)⟩)
    (fun s t ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨max n₁ n₂, fun z hz n hn ↦ hz.elim
      (fun hz ↦ h₁ z hz n ((le_max_left _ _).trans hn)) fun hz ↦ h₂ z hz n ((le_max_right _ _).trans hn)⟩)
    fun y _ ↦ by
      obtain ⟨n₀, h⟩ := hloc y
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, n₀, fun z hz ↦ hz⟩
  exact ⟨n₀, fun n hn p hp hpK ↦ h p.1 hpK n hn p hp rfl⟩

/-- **On a compact set, the hulls of a decreasing sequence enter any open cone field around `C`** (Bernard–Suhr, Lemma 2.9, second
part). -/
theorem IsEnlarging.eventually_hull_subset {C : ClosedConeField E M} {Ω : ℕ → OpenConeField E M} (h : IsEnlarging C Ω)
    (Ω' : OpenConeField E M) (hC : C.carrier ⊆ Ω'.carrier) {K : Set M} (hK : IsCompact K) :
    ∃ n₀, ∀ n ≥ n₀, ∀ p ∈ (ClosedConeField.hull (Ω n).carrier).carrier, p.1 ∈ K → p ∈ Ω'.carrier :=
  eventually_subset_of_antitone (D := fun n ↦ .hull (Ω n).carrier) (fun _ _ hmn ↦ h.hull_antitone hmn) Ω'
    (h.iInter_hull.subset.trans hC) hK

/-! ### Existence -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The tangent bundle of a second countable manifold is second countable. -/
theorem secondCountable_tangentBundle [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ E] [SecondCountableTopology M] :
    SecondCountableTopology (TangentBundle 𝓘(ℝ, E) M) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : SecondCountableTopology (ModelProd E E) := inferInstanceAs (SecondCountableTopology (E × E))
  obtain ⟨s, hs, hsc⟩ := TopologicalSpace.countable_cover_nhds fun x : M ↦ chart_source_mem_nhds E x
  refine ChartedSpace.secondCountable_of_countable_cover (ModelProd E E)
    (s := (fun x : M ↦ (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) '' s) (eq_univ_of_forall fun p ↦ ?_) (hs.image _)
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (eq_univ_iff_forall.1 hsc p.1)
  exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hx, by rw [TangentBundle.mem_chart_source_iff]; exact hpx⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- Countably many open cone fields around `C` have intersection `C`. -/
theorem ClosedConeField.exists_countable_open (C : ClosedConeField E M) :
    ∃ F : ℕ → OpenConeField E M, (∀ n, C.carrier ⊆ (F n).carrier) ∧ ⋂ n, (F n).carrier ⊆ C.carrier := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  haveI : SecondCountableTopology (TangentBundle 𝓘(ℝ, E) M) := secondCountable_tangentBundle
  -- the field of one form near one point
  have hform : ∀ (y : M) (l : E →L[ℝ] ℝ), (∀ w ∈ C.inChart y (chartAt E y y), 0 < l w) →
      ∃ (G : OpenConeField E M) (B : Set M), B ∈ 𝓝 y ∧ B ⊆ (chartAt E y).source ∧ C.carrier ⊆ G.carrier ∧
        ∀ p ∈ G.carrier, p.1 ∈ B → 0 < l (chartCoord y p) := by
    intro y l hl
    obtain ⟨N, hN, hNs, hNp⟩ := C.exists_nhds_form_pos hl
    obtain ⟨B, hB, hBc, hBN⟩ := exists_mem_nhds_isClosed_subset hN
    refine ⟨.piece y (finite_singleton l) hBc (hBN.trans hNs), B, hB, hBN.trans hNs, fun p hp hpB m hm ↦ ?_,
      fun p hp hpB ↦ hp hpB l rfl⟩
    rw [mem_singleton_iff.1 hm]
    exact hNp p hp (hBN hpB)
  -- off `C`, non-zero vectors
  set s₁ : Set (TangentBundle 𝓘(ℝ, E) M) := {p | p ∉ C.carrier ∧ p.2 ≠ 0} with hs₁
  have h1 : ∀ p : TangentBundle 𝓘(ℝ, E) M, ∃ (G : OpenConeField E M) (A : Set (TangentBundle 𝓘(ℝ, E) M)),
      p ∈ s₁ → A ∈ 𝓝 p ∧ C.carrier ⊆ G.carrier ∧ ∀ q ∈ A, q ∉ G.carrier := by
    intro p
    by_cases hp : p ∈ s₁
    · have hps : p.1 ∈ (chartAt E p.1).source := mem_chart_source E p.1
      have hv : chartCoord p.1 p ∉ C.inChart p.1 (chartAt E p.1 p.1) ∪ {0} := by
        rw [← C.mem_withZero_iff_inChart ((chartAt E p.1).map_source hps), chartVec_chartCoord hps]
        rintro (h | h)
        exacts [hp.1 h, hp.2 h]
      obtain ⟨l, hl1, hl2⟩ := exists_form_neg (C.inChart_isCone _ _)
        (C.isClosed_inChart ((chartAt E p.1).map_source hps)) (C.inChart_full_or_regular _ _) hv
      obtain ⟨G, B, hB, hBs, hCG, hG⟩ := hform p.1 l hl1
      refine ⟨G, TotalSpace.proj ⁻¹' B ∩ {q | q.1 ∈ (chartAt E p.1).source ∧ chartCoord p.1 q ∈ {w | l w < 0}}, fun _ ↦
        ⟨inter_mem ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt hB)
          ((isOpen_chartCoord_preimage p.1 (isOpen_lt l.continuous continuous_const)).mem_nhds ⟨hps, hl2⟩), hCG,
          fun q hq hqG ↦ ?_⟩⟩
      exact lt_asymm (hG q hqG hq.1) hq.2.2
    · exact ⟨.full E M, univ, fun h ↦ absurd h hp⟩
  choose G₁ A hG₁ using h1
  obtain ⟨t₁, ht₁s, ht₁, ht₁c⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := A) (s := s₁)
    fun p hp ↦ mem_nhdsWithin_of_mem_nhds (hG₁ p hp).1
  -- off `C`, zero vectors
  set s₂ : Set M := {y | IsRegularCone (coneAt C.carrier y)} with hs₂
  have h2 : ∀ y : M, ∃ (G : OpenConeField E M) (B : Set M), y ∈ s₂ → B ∈ 𝓝 y ∧ C.carrier ⊆ G.carrier ∧
      ∀ z ∈ B, (⟨z, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∉ G.carrier := by
    intro y
    by_cases hy : y ∈ s₂
    · obtain ⟨l, hl⟩ := ClosedConeField.inChart_isRegular hy
      obtain ⟨G, B, hB, hBs, hCG, hG⟩ := hform y l hl
      refine ⟨G, B, fun _ ↦ ⟨hB, hCG, fun z hz hzG ↦ ?_⟩⟩
      have h3 := hG _ hzG hz
      rw [(chartCoord_eq_zero (p := (⟨z, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) (hBs hz)).2 rfl, map_zero] at h3
      exact lt_irrefl _ h3
    · exact ⟨.full E M, univ, fun h ↦ absurd h hy⟩
  choose G₂ B hG₂ using h2
  obtain ⟨t₂, ht₂s, ht₂, ht₂c⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := B) (s := s₂)
    fun y hy ↦ mem_nhdsWithin_of_mem_nhds (hG₂ y hy).1
  -- all together
  obtain ⟨F, hF⟩ := (((ht₁.image G₁).union (ht₂.image G₂)).insert (OpenConeField.full E M)).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨F, fun n ↦ ?_, fun p hp ↦ ?_⟩
  · have hn : F n ∈ range F := mem_range_self n
    rw [← hF] at hn
    rcases hn with h | ⟨q, hq, h⟩ | ⟨y, hy, h⟩
    · rw [h]; exact subset_univ _
    · rw [← h]; exact (hG₁ q (ht₁s hq)).2.1
    · rw [← h]; exact (hG₂ y (ht₂s hy)).2.1
  · by_contra hpC
    have hall : ∀ G ∈ insert (OpenConeField.full E M) (G₁ '' t₁ ∪ G₂ '' t₂), p ∈ G.carrier := by
      rw [hF]; rintro _ ⟨n, rfl⟩; exact mem_iInter.1 hp n
    by_cases hp0 : p.2 = 0
    · have hp' : (⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p := TotalSpace.ext rfl (heq_of_eq hp0.symm)
      have hreg : p.1 ∈ s₂ := (C.full_or_regular p.1).resolve_left fun h ↦
        hpC (hp' ▸ (eq_univ_iff_forall.1 h 0 : (⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.carrier))
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (ht₂c hreg)
      exact (hG₂ y (ht₂s hy)).2.2 _ hpy (hp'.symm ▸ hall _ (Or.inr (Or.inr ⟨y, hy, rfl⟩)))
    · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht₁c ⟨hpC, hp0⟩)
      exact (hG₁ q (ht₁s hq)).2.2 _ hpq (hall _ (Or.inr (Or.inl ⟨q, hq, rfl⟩)))

/-- **Bernard–Suhr, Lemma 2.9**: there are open cone fields decreasing to `C`, the hull of the first in a given open cone field
`Ω₀` around `C`. If no cone of `C` is full, no cone of the hulls is. -/
theorem ClosedConeField.exists_isEnlarging (C : ClosedConeField E M) (Ω₀ : OpenConeField E M)
    (hC : C.carrier ⊆ Ω₀.carrier) : ∃ Ω : ℕ → OpenConeField E M, IsEnlarging C Ω ∧
      (ClosedConeField.hull (Ω 0).carrier).carrier ⊆ Ω₀.carrier ∧
      ((∀ x, IsRegularCone (coneAt C.carrier x)) →
        ∀ n x, IsRegularCone (coneAt (ClosedConeField.hull (Ω n).carrier).carrier x)) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨F, hF1, hF2⟩ := C.exists_countable_open
  choose next hn1 hn2 hn3 using fun G : {G : OpenConeField E M // C.carrier ⊆ G.carrier} ↦ C.exists_open_between G.1 G.2
  let step : ℕ → {G : OpenConeField E M // C.carrier ⊆ G.carrier} → {G : OpenConeField E M // C.carrier ⊆ G.carrier} :=
    fun n G ↦ ⟨next ⟨G.1.inf (F n), subset_inter G.2 (hF1 n)⟩, hn1 _⟩
  let Φ : ℕ → {G : OpenConeField E M // C.carrier ⊆ G.carrier} := fun n ↦ Nat.rec (step 0 ⟨Ω₀, hC⟩) (fun k G ↦ step (k + 1) G) n
  have h0 : (ClosedConeField.hull (Φ 0).1.carrier).carrier ⊆ Ω₀.carrier ∩ (F 0).carrier := hn2 _
  have hs : ∀ n, (ClosedConeField.hull (Φ (n + 1)).1.carrier).carrier ⊆ (Φ n).1.carrier ∩ (F (n + 1)).carrier :=
    fun n ↦ hn2 _
  refine ⟨fun n ↦ (Φ n).1, ⟨fun n ↦ (Φ n).2, fun n ↦ (hs n).trans inter_subset_left, fun p hp ↦ ?_⟩,
    h0.trans inter_subset_left, fun hreg n ↦ ?_⟩
  · refine hF2 (mem_iInter.2 fun n ↦ ?_)
    have hp' := ClosedConeField.subset_hull _ (mem_iInter.1 hp n)
    cases n with
    | zero => exact (h0 hp').2
    | succ n => exact (hs n hp').2
  · cases n with
    | zero => exact hn3 _ hreg
    | succ n => exact hn3 _ hreg

end Causal
