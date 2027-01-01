import GX.Lorentz.SlicePushOffNoncompact
import GX.Lorentz.CylindricalCaps

/-!
# BBS § 7.2, research: the cylindrical neighbourhoods of a point of a slice form a fundamental family, for every Cauchy surface with countably many components, compact or not

Targets `T-bbs-s7-slice-pushoff-noncompact` and `T-bbs-s7-cylindrical-caps` (`roadmap/roadmap.toml`,
kind `research`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N68 § 4; DEC-292), put together. No
ledger label is marked: this is the first bullet only of `bbsrem:itemize_spacelike_slice_through`
(`colI_v1.tex` l.3035–3036). **0 `sorry`**, standard axioms only.

> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family of
> neighborhoods. (`colI_v1.tex` l.3035–3036)

## Main declarations

* **`GX.CylindricalBasis.nhds_hasBasis_isCylindrical_of_countable_components`**: `S₀` a Cauchy
  surface of record with countably many components, homeomorphic to `T`, `p ∈ S₀`, regular or on a
  particle: `(𝓝 p).HasBasis (A.IsCylindrical C T p) id`.
* **`GX.CylindricalBasis.exists_isCylindrical_slab`**, the same with its data: in any
  neighbourhood `N` of `p` and any open `O ⊇ S₀`, a cylindrical `U ⊆ N` whose slices `S₋`, `S₊` bound an
  open slab `M′ ∋ p`, `M′ ≃ₜ S₀ × ℝ`, of closure in `O`. It is the slab of the second bullet; the
  retraction of `M` is in `GX/Lorentz/CylindricalRetract.lean`.
* `isSlicePair_of_isPushOffSeq`: the push-offs `GX.SlicePushOffSeq.IsPushOffSeq` are slices for
  `GX.CylindricalCaps.IsSlicePair`.
* Instance: `nhds_hasBasis_isCylindrical_of_countable_components_instance`, `ℝ × HypPlaneCone θ`, the
  level `{t = 0}`, not compact, a point on the particle.

## Hypothesis checklist

| the paper, in the statement of record DEC-292 | here |
|---|---|
| `M` a singular spacetime | ⚠ strengthened: a Hausdorff particle structure at κ = −1 (N68 § 7 (c)), the class of DEC-389 (c) |
| `M` homeomorphic to `S × ℝ` | ⚠ read: `S₀ ≃ₜ T`, `T` being the printed `S`; see SCOPE (b) |
| a space-like slice through `p` | ✓ `IsCauchySurfaceFor C S₀`, `p ∈ S₀` (DEC-292) |
| (not printed) | `Countable (ConnectedComponents S₀)`: true when `S` is second countable; `S₀` compact is not asked |
| « form a fundamental family of neighborhoods » | ✓ `(𝓝 p).HasBasis (A.IsCylindrical C T p) id` |

## SCOPE (disclosed)

* **(a) The second bullet** (l.3037–3038) is not proved here: the slab is, not the retraction
  of `M`, for which see `GX.CylindricalRetract.itemize_spacelike_slice_through`.
* **(b) `S₀ ≃ₜ T` is a hypothesis.** It does not follow from `M ≃ₜ T × ℝ` in general: the
  products with `ℝ` of a pair of pants and of a torus less a point are homeomorphic (by hand, not
  compiled).
* **(c) `S₋` and `S₊`** are space-like surfaces of record, as `IsCylindrical` asks; that they are Cauchy
  surfaces is not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.CylindricalBasis

open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.SlicePushOffSeq GX.CylindricalCaps

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {p : M}

/-- **The push-offs of `S`, not assumed compact, are slices** in the sense of the caps. -/
theorem isSlicePair_of_isPushOffSeq [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {S O : Set M} (hT : Nonempty (S ≃ₜ T))
    {b : ℕ → PushBox A O} {r r' : ℕ → ℝ} {φ : M → ℝ} {H H' : M ≃ₜ M}
    (h : IsPushOffSeq A C S b r r' φ H H') {X : Type} [MetricSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {f : X → ℝ} {ρ ε : ℝ}
    (hgr : ∀ q ∈ ball (e p) ρ, (e.symm q ∈ H '' S ↔ q.1 = f q.2 + ε) ∧
      (e.symm q ∈ H' '' S ↔ q.1 = f q.2 - ε)) :
    IsSlicePair A C T e p f ρ ε (H' '' S) (H '' S) := by
  obtain ⟨t⟩ := hT
  refine ⟨h.isSpacelikeSurface_bot, h.isSpacelikeSurface_top, ⟨(H'.image S).symm.trans t⟩,
    ⟨(H.image S).symm.trans t⟩, h.disjoint.2.2, ?_, ⟨_, _, (h.sided_bot hA hC).1⟩,
    ⟨_, _, (h.sided_top hA hC).1⟩, fun q hq => (hgr q hq).2, fun q hq => (hgr q hq).1⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, ⟨z, hz, rfl⟩, C.lt_trans (h.bot_lt hz) (h.lt_top hz)⟩

/-- **A small cylindrical neighbourhood with its slab.** `M` Hausdorff, `A` a particle structure at
κ = −1, `C` its Causality, `S₀` a Cauchy surface of record with countably many components,
homeomorphic to `T`, `p ∈ S₀`, regular or on a particle; `O` open, `S₀ ⊆ O`, and `N` a neighbourhood of
`p`. There are a cylindrical `U ⊆ N` and slices `S₋`, `S₊` with the clauses of the definition of record:
space-like surfaces of record homeomorphic to `T`, disjoint, `S₋ ⊆ I⁻(S₊)`, `I^±(p) ∩ S± = ∂U ∩ I^±(p)`;
each is sided by its past and future (`IsSided`), which with it fill the same open set as those of `S₀`;
and the slab `I⁺(S₋) ∩ I⁻(S₊)` is open, contains `S₀`, has its closure in `O` and frontier `S₋ ∪ S₊`, and
is homeomorphic to `S₀ × ℝ`, `S₀` being the level `0` and the lines `{z} × ℝ` chronological. -/
theorem exists_isCylindrical_slab [T2Space M] (hA : A.IsParticleStructure) {S₀ : Set M}
    (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)]
    (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) {O N : Set M} (hO : IsOpen O) (hSO : S₀ ⊆ O)
    (hN : N ∈ 𝓝 p) :
    ∃ U Sm Sp : Set M, U ⊆ N ∧ A.IsCylindrical C T p U ∧
      (A.IsSpacelikeSurface Sm ∧ A.IsSpacelikeSurface Sp ∧ Disjoint Sm Sp ∧ Nonempty (Sm ≃ₜ T) ∧
        Nonempty (Sp ≃ₜ T) ∧ Sm ⊆ C.Iminus ⊤ Sp ∧
        C.Iplus ⊤ {p} ∩ Sp = frontier U ∩ C.Iplus ⊤ {p} ∧
        C.Iminus ⊤ {p} ∩ Sm = frontier U ∩ C.Iminus ⊤ {p}) ∧
      (IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm) ∧ IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp) ∧
        C.Iminus ⊤ Sm ∪ Sm ∪ C.Iplus ⊤ Sm = C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀ ∧
        C.Iminus ⊤ Sp ∪ Sp ∪ C.Iplus ⊤ Sp = C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) ∧
      IsOpen (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ∧ S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧
      closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧
      frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp ∧
      ∃ Ψ : S₀ × ℝ ≃ₜ (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp : Set M), ∀ z : S₀, (Ψ (z, 0) : M) = z ∧
        ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s')) := by
  haveI := secondCountableTopology_of_isCauchySurfaceFor hA hS
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S₀ ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hSs hp (hO'o.mem_nhds (hSO' hp))
  obtain ⟨b, φ, f, ρ, ε₀, -, -, hε₀, -, hg, hall⟩ := exists_isPushOffSeq hA hC hSs hac hach hO'o
    hSO' inter_subset_right b₀ hp hpV hSK
  have H := b₀.isPushBox
  have hpe := H.core_subset (H.nhd_subset hpV).1
  haveI := hpol.locallyCompactSpace
  obtain ⟨r, -, ε₁, hε₁, hsize⟩ := exists_chartTube_subset hpe hp hg hN
  obtain ⟨hsz, hsub⟩ := hsize _ (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨s, s', J, J', -, -, -, hP, hgr⟩ := hall _ (lt_min hε₀ hε₁) (min_le_left _ _) (fun _ => 1)
    fun _ => one_pos
  have hSS : IsSlicePair A C T b₀.e p f ρ (min ε₀ ε₁) (J' '' S₀) (J '' S₀) :=
    isSlicePair_of_isPushOffSeq hA hC hT hP hgr
  obtain ⟨h1, h2, h3⟩ := isCylindrical_chartTube (causallyArcConnected hC)
    (H.isStaticChart.iso C hC) hpe hpol hp hs hg hSS hsz
  obtain ⟨hΨ, -, hfr⟩ := hP.slab hA hC
  obtain ⟨t1, t2, t3⟩ := hP.sided_top hA hC
  obtain ⟨u1, u2, u3⟩ := hP.sided_bot hA hC
  have t4 := hP.future.image_union
  have u4 := hP.past.image_union
  rw [t2, t3] at t4
  rw [u2, u3] at u4
  exact ⟨_, _, _, hsub, h1, ⟨hSS.spacelike_past, hSS.spacelike_future, hSS.disjoint, hSS.homeo_past,
    hSS.homeo_future, hSS.past_subset, h2.1.trans h2.2.symm, h3.1.trans h3.2.symm⟩,
    ⟨u1, t1, by
      ext z; have := Set.ext_iff.1 u4 z; simp only [mem_union] at this ⊢; tauto, t4⟩,
    C.isOpen_Iplus.inter C.isOpen_Iminus,
    fun z hz => ⟨hP.subset_Iplus_bot hz, hP.subset_Iminus_top hz⟩,
    (hP.closure_slab_subset hA hC hSO').trans inter_subset_left, hfr, hΨ⟩

/-- **Cylindrical neighbourhoods form a fundamental family** at every point `p`, regular or on a
particle, of a Cauchy surface of record `S₀ ≃ₜ T` with countably many components of a Hausdorff
particle structure at κ = −1 (BBS § 7.2, `bbsrem:itemize_spacelike_slice_through`, first bullet). For
`S₀` compact this is `GX.CylindricalCaps.nhds_hasBasis_isCylindrical`. -/
theorem nhds_hasBasis_isCylindrical_of_countable_components [T2Space M] (hA : A.IsParticleStructure)
    {S₀ : Set M} (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)]
    (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) : (𝓝 p).HasBasis (A.IsCylindrical C T p) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨U, hU, hUN⟩ => mem_of_superset hU.mem_nhds hUN⟩⟩
  obtain ⟨U, -, -, h1, h2, -⟩ :=
    exists_isCylindrical_slab hA hS hT hp isOpen_univ (subset_univ _) hN
  exact ⟨U, h2, h1⟩

/-- **Instance, not compact**: `ℝ × HypPlaneCone θ`, any `θ > 0`, its Cauchy surface `{t = 0}` and the
point `(0, apex)` of the particle; the hypotheses are those of
`GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components_instance`. -/
theorem nhds_hasBasis_isCylindrical_of_countable_components_instance (θ : ℝ) [Fact (0 < θ)] :
    (𝓝 ((0 : ℝ), (HypPlaneCone.apex : HypPlaneCone θ))).HasBasis
      ((HypPlaneCone.selfConeStructure θ).fuchsK.IsCylindrical
        (Causal.staticCausality (HypPlaneCone θ)) {x : ℝ × HypPlaneCone θ | x.1 = 0}
        (0, HypPlaneCone.apex)) id := by
  obtain ⟨h1, h2, h3, -, h4, -, h5, -⟩ := exists_slicePushOff_of_countable_components_instance θ
  haveI := h1
  haveI := h4
  exact nhds_hasBasis_isCylindrical_of_countable_components h2 h3 ⟨Homeomorph.refl _⟩ h5

end GX.CylindricalBasis
