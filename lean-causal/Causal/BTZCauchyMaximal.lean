import Causal.BTZCauchyMaximal.Descent
import Causal.CExtConnexeCauchy.SubArc
import Causal.CurveComponents
import Causal.ErsUnions

/-!
# Cauchy extension, BTZ-extension, Cauchy extension: a causal criterion for the last one to be BTZ-maximal

Programme target `T-abs-btz-cauchy-maximal` (layer 1; ETT-layer imports only: no model, no metric). **No label is marked, and the
conjecture below is not proved here.** What is proved is the causal topology that a conjecture of the author's arXiv 1605.05530
(`BTZ_HAL_1.tex:1455`) needs:

> Let `M₀` be a globally hyperbolic singular manifold, `M₁` its maximal Cauchy-extension, `M₂` the maximal BTZ-extension of
> `M₁`, `M₃` the maximal Cauchy-extension of `M₂`. Then `M₃` is both Cauchy-maximal and BTZ-maximal.

`M₃` is Cauchy-maximal by its definition. It is BTZ-maximal if every BTZ-extension `N` of `M₃` is `M₃`. So take one `N`, any: it is
globally hyperbolic, and `N ∖ M₃ ⊆ C.noPast`, the points without chronological past. All is in
`N`: `M₁ ≤ M₂ ≤ M₃` are open, `M₂ ∖ M₁ ⊆ C.noPast`, `S₁` is a Cauchy surface of `M₁`, `S₂` one of `M₂` and of `M₃` (`BTZTower`).

* **`BTZTower.exists_cauchy_enlargement`**: `Ω = M₁ ∪ (J⁻(S₂) ∖ C.noPast)` is open, causally convex, globally hyperbolic, inside
  `M₃`, with the Cauchy surface `S₁`.
* **`BTZTower.exists_btz_enlargement`**: if `Ω = M₁`, then `W = M₂ ∪ J⁻(S₂)` is open, causally convex, globally hyperbolic,
  `W ∖ M₂ ⊆ C.noPast`, and `N ∖ M₃ ⊆ W`.
* **`BTZTower.enlarges`**: if `M₃ ≠ N`, then `M₁` has a strictly larger Cauchy development in `M₃`, or `M₂` a strictly larger
  BTZ-extension in `N`. **`BTZTower.eq_top_of_maximal`**: if neither exists, `M₃ = N`.
* Both enlargements are preconnected if `M₁`, or `M₂`, is.

## The argument

1. `M₁` is a future set in `M₂`, and `M₃` in `N` (the descent, `mem_of_le_of_isCauchySurfaceOn`). `M₂` is causally convex in
   `M₃`, `S₂` being a Cauchy surface of both.
2. A point `p` outside `M₃` is chronologically below `S₂` (`exists_lt`): a chronal curve from `p` is in `M₃` after `p`.
3. `J⁺(S₂)` is closed (`isClosed_Jplus`). No point has to have a chronological past.
4. A point of `J⁻(S₂) ∖ C.noPast` is below a point of `S₂` outside `C.noPast`, so in `M₁`. An inextensible curve of `Ω` that
   does not meet `M₁` could be extended to such a point.
5. If `J⁻(S₂) ∖ C.noPast ⊆ M₁`, then near a point of `J⁻(S₂) ∖ S₂` all points are in `J⁻(S₂)`: `W` is open. `N ∖ M₃ ⊆ W`, by 2.

## Hypothesis checklist

| the conjecture | here |
|---|---|
| singular flat manifolds | ⚠ weakened: a causality on a Hausdorff, second countable space, causally arc-connected, with push-up, `I⁺(x) ≠ ∅` for every `x` |
| BTZ point | ⚠ reading: `I⁻(x) = ∅` (`C.noPast`); the equivalence is a fact of the model |
| BTZ-extension: the complement of the image is « a union (possibly empty) of BTZ lines » (l.1254) | ⚠ reading: a set of points of `C.noPast`. It is the definition of the published version, « only contains singular points of type `E_0` » (arXiv 2108.12631, `BTZ_1.tex:325`), and the use of l.1275 and l.1318 |
| `N` globally hyperbolic | ✓ carried: closed diamonds in step 3, and the global hyperbolicity of `Ω`, `W` |
| `M₁`, `M₂`, `M₃` globally hyperbolic | ⚠ weakened: not asked; it follows, `M₃` and `M₁` being causally convex |
| the descent of BTZ points (l.1275) | ✓ derived, not a hypothesis |
| `M₁` Cauchy-maximal, `M₂` BTZ-maximal | ⚠ weakened: among open sets of `N` |

## SCOPE (disclosed)

* **The conjecture is not claimed here.** The extensions are open sets of one `N`, not embeddings of manifolds, and the
  maximalities are asked among the open sets of `N`. For singular flat spacetimes there remain: the BTZ-embeddings, the
  identification of `C.noPast` with the BTZ points, that `Ω` and `W` are extensions of `M₁` and `M₂` in the sense of the paper
  (globally hyperbolic means there: with a Cauchy surface). That is the matter of `Causal.Remarks.SingularBTZMaximal`.
* If « a union of BTZ lines » meant whole lines, `W` would not do, as it may add a half line. By hand, `M₂ ∪ (N ∖ M₃)` serves instead for
  singular flat spacetimes, and the conclusion is the same.
* `M₃` Cauchy-maximal is part of its definition.
* `Causal.Remarks.BTZCauchyMaximal`, in `E₀`: the example of the paper, `M₁ < M₂ < M₃ = N` with both maximalities; and
  each maximality alone with `M₃ ≠ N`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {M₁ M₂ M₃ : Opens M} {S₁ S₂ : Set M} {x y z p : M}

/-- **Cauchy, BTZ, Cauchy**, inside one spacetime: `M₁ ≤ M₂` misses only points without chronological past, `M₂ ≤ M₃` have the
Cauchy surface `S₂` in common, and the points outside `M₃` have no chronological past. -/
structure BTZTower (C : Causality M) (M₁ M₂ M₃ : Opens M) (S₁ S₂ : Set M) : Prop where
  le₁₂ : M₁ ≤ M₂
  le₂₃ : M₂ ≤ M₃
  miss₁ : ∀ x ∈ M₂, x ∉ M₁ → x ∈ C.noPast
  miss₃ : ∀ x, x ∉ M₃ → x ∈ C.noPast
  sub₁ : S₁ ⊆ M₁
  cauchy₁ : C.IsCauchySurfaceOn M₁ S₁
  sub₂ : S₂ ⊆ M₂
  cauchy₂ : C.IsCauchySurfaceOn M₂ S₂
  cauchy₃ : C.IsCauchySurfaceOn M₃ S₂

/-- Points joined to a preconnected set by preconnected sets. -/
theorem isPreconnected_of_joined {A E : Set M} (hA : IsPreconnected A) (hAE : A ⊆ E)
    (h : ∀ x ∈ E, ∃ T ⊆ E, IsPreconnected T ∧ x ∈ T ∧ (T ∩ A).Nonempty) : IsPreconnected E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  obtain ⟨-, -, -, -, a, -, ha⟩ := h x hx
  refine isPreconnected_of_forall a fun y hy => ?_
  obtain ⟨T, hTE, hT, hyT, b, hbT, hbA⟩ := h y hy
  exact ⟨T ∪ A, union_subset hTE hAE, Or.inr ha, Or.inl hyT, hT.union b hbT hbA hA⟩

/-- The points between `x` and `y` contain a preconnected set that joins them. -/
theorem exists_joining (hC : C.CausallyArcConnected) (h : C.le ⊤ x y) :
    ∃ T : Set M, IsPreconnected T ∧ x ∈ T ∧ y ∈ T ∧ ∀ w ∈ T, C.le ⊤ x w ∧ C.le ⊤ w y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl x y).1.1 h
  refine ⟨c '' Icc 0 1, isPreconnected_Icc.image c (CurveOn.continuousOn C.isRelFamily_le hc),
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl⟩

namespace BTZTower

variable [T2Space M] [SecondCountableTopology M] (h : C.BTZTower M₁ M₂ M₃ S₁ S₂) (hC : C.CausallyArcConnected) (hP : C.PushUp)
  (hI : ∀ x, (C.Iplus ⊤ {x}).Nonempty)

include h hC

/-! ### The order in the tower -/

include hP hI in
/-- `M₃` is a future set. -/
theorem mem₃_of_le (hcaus : C.IsCausal) (hx : x ∈ M₃) (hxy : C.le ⊤ x y) : y ∈ M₃ :=
  mem_of_le_of_isCauchySurfaceOn hC hP hI hcaus le_top (fun x _ => h.miss₃ x) h.cauchy₃ hx hxy

include hP hI in
theorem le₃_of_le (hcaus : C.IsCausal) (hx : x ∈ M₃) (hxy : C.le ⊤ x y) : C.le M₃ x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl x y).1.1 hxy
  exact (show C.CausalCurveOn M₃ c 0 1 from CurveOn.restrict hc le_rfl le_rfl le_top fun t ht =>
    h.mem₃_of_le hC hP hI hcaus hx (hc.le_of_le le_rfl ht.1 ht.2)).le_of_le le_rfl zero_le_one le_rfl

include hP hI in
/-- `M₂` is causally convex. -/
theorem mem₂_of_le (hcaus : C.IsCausal) (hx : x ∈ M₂) (hy : y ∈ M₂) (hxz : C.le ⊤ x z) (hzy : C.le ⊤ z y) : z ∈ M₂ := by
  have hz := h.mem₃_of_le hC hP hI hcaus (h.le₂₃ hx) hxz
  exact (causallyConvexIn_of_isCauchySurfaceOn (fun _ _ h1 h2 => hcaus (C.le_mono le_top h1) (C.le_mono le_top h2))
    (hC.mono le_top) (curvesExtendOn_of_t1_secondCountable C M₃) h.le₂₃ h.sub₂ h.cauchy₂ h.cauchy₃).2 _ hx _ hy
    (mem_diamond.2 ⟨h.le₃_of_le hC hP hI hcaus (h.le₂₃ hx) hxz, h.le₃_of_le hC hP hI hcaus hz hzy⟩)

include hP hI in
/-- `M₁` is a future set in `M₂`. -/
theorem mem₁_of_le (hcaus : C.IsCausal) (hx : x ∈ M₁) (hy : y ∈ M₂) (hxy : C.le ⊤ x y) : y ∈ M₁ := by
  refine mem_of_le_of_isCauchySurfaceOn hC hP hI hcaus h.le₁₂ h.miss₁ h.cauchy₁ hx (B := M₂) ?_
  obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl x y).1.1 hxy
  exact (show C.CausalCurveOn M₂ c 0 1 from CurveOn.restrict hc le_rfl le_rfl le_top fun t ht =>
    h.mem₂_of_le hC hP hI hcaus (h.le₁₂ hx) hy (hc.le_of_le le_rfl ht.1 ht.2) (hc.le_of_le ht.1 ht.2 le_rfl)).le_of_le
      le_rfl zero_le_one le_rfl

include hP hI in
/-- `M₁` is causally convex. -/
theorem mem₁_of_between (hcaus : C.IsCausal) (hx : x ∈ M₁) (hy : y ∈ M₁) (hxz : C.le ⊤ x z) (hzy : C.le ⊤ z y) : z ∈ M₁ :=
  h.mem₁_of_le hC hP hI hcaus hx (h.mem₂_of_le hC hP hI hcaus (h.le₁₂ hx) (h.le₁₂ hy) hxz hzy) hxz

include hP hI in
/-- `S₂` is acausal. -/
theorem eq_of_le (hcaus : C.IsCausal) (hx : x ∈ S₂) (hy : y ∈ S₂) (hxy : C.le ⊤ x y) : x = y :=
  h.cauchy₃.eq_of_le_of_t1_secondCountable (hC.mono le_top) hx hy
    (h.le₃_of_le hC hP hI hcaus (h.le₂₃ (h.sub₂ hx)) hxy)

include hP hI in
/-- **A point outside `M₃` is chronologically below `S₂`.** -/
theorem exists_lt (hcaus : C.IsCausal) (hp : p ∉ M₃) : ∃ s ∈ S₂, C.lt ⊤ p s := by
  obtain ⟨c, b, hb, hc, rfl, hcA⟩ := exists_chronal_curve (B := ⊤) (z := p) hC hI (fun x _ => h.miss₃ x) trivial
  obtain ⟨s, hs, t, ht, hts⟩ := exists_mem_of_leave hC
    (fun _ _ h1 h2 => hcaus (C.le_mono le_top h1) (C.le_mono le_top h2)) h.cauchy₃ hb hc.causalCurveOn hcA hp
  exact ⟨s, hs, (pushUp_iff.1 hP ⊤).1 (hc.lt_of_lt le_rfl ht.1 ht.2) (C.le_mono le_top hts)⟩

include hP hI in
/-- Every point is above or below `S₂`. -/
theorem mem_Jplus_of_notMem (hcaus : C.IsCausal) (hx : x ∉ C.Jminus ⊤ S₂) : x ∈ M₃ ∧ x ∈ C.Jplus ⊤ S₂ := by
  have hx₃ : x ∈ M₃ := by
    by_contra hn
    obtain ⟨s, hs, hxs⟩ := h.exists_lt hC hP hI hcaus hn
    exact hx ⟨s, hs, C.le_of_lt hxs⟩
  refine ⟨hx₃, ?_⟩
  rcases h.cauchy₃.mem_Jplus_union_Jminus hx₃ with ⟨s, hs, hsx⟩ | ⟨s, hs, hxs⟩
  · exact ⟨s, hs, C.le_mono le_top hsx⟩
  · exact absurd ⟨s, hs, C.le_mono le_top hxs⟩ hx

include hP hI in
/-- **`J⁺(S₂)` is closed.** -/
theorem isClosed_Jplus (hG : C.GloballyHyperbolic) : IsClosed (C.Jplus ⊤ S₂) := by
  have hcaus := hG.1
  refine isClosed_of_closure_subset fun p hp => ?_
  by_contra hpJ
  -- a chronal curve from `p` whose points are on one side of some `z ∈ S₂`
  obtain ⟨c, z, hc, hc0, hz, hcz⟩ : ∃ (c : ℝ → M) (z : M), C.ChronalCurveOn ⊤ c 0 1 ∧ c 0 = p ∧ z ∈ S₂ ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ¬ C.le ⊤ z (c t) → C.le ⊤ (c t) z := by
    by_cases hp₃ : p ∈ M₃
    · obtain ⟨r, hr⟩ := hI p
      obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl p r).2.1 (Precausality.mem_Iplus_singleton.1 hr)
      have hc₃ : C.CausalCurveOn M₃ c 0 1 := CurveOn.restrict hc.causalCurveOn le_rfl le_rfl le_top fun t ht =>
        h.mem₃_of_le hC hP hI hcaus hp₃ (hc.causalCurveOn.le_of_le le_rfl ht.1 ht.2)
      obtain ⟨I, c', hc', hsub⟩ := curvesExtendOn_of_t1_secondCountable C M₃ c 0 1 zero_le_one hc₃
      obtain ⟨_, ⟨⟨u, hu, rfl⟩, hzS⟩, -⟩ := h.cauchy₃ I c' hc'
      refine ⟨c, c' u, hc, rfl, hzS, fun t ht hzt => ?_⟩
      obtain ⟨v, hv, hvt⟩ := hsub (mem_image_of_mem c (Ioc_subset_Icc_self ht))
      rw [← hvt] at hzt ⊢
      rcases le_total v u with h' | h'
      · exact C.le_mono le_top (hc'.1.le_of_le hv hu h')
      · exact absurd (C.le_mono le_top (hc'.1.le_of_le hu hv h')) hzt
    · obtain ⟨s, hs, hps⟩ := h.exists_lt hC hP hI hcaus hp₃
      obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl p s).2.1 hps
      exact ⟨c, c 1, hc, rfl, hs, fun t ht _ => hc.causalCurveOn.le_of_le ht.1.le ht.2 le_rfl⟩
  -- not all of them are above `z`
  obtain ⟨t, ht, hzt⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, ¬ C.le ⊤ z (c t) := by
    by_contra hall
    push Not at hall
    have hmem : ∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ C.diamond ⊤ z (c 1) := fun t ht =>
      mem_diamond.2 ⟨hall t ht, hc.causalCurveOn.le_of_le ht.1.le ht.2 le_rfl⟩
    have hlim : Tendsto c (𝓝[Ioc 0 1] 0) (𝓝 (c 0)) :=
      ((CurveOn.continuousOn C.isRelFamily_lt hc) 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    haveI : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
    have h0 := (hG.2 z (c 1)).isClosed.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall hmem)
    exact hpJ ⟨z, hz, hc0 ▸ (mem_diamond.1 h0).1⟩
  have hpt : C.lt ⊤ p (c t) := hc0 ▸ hc.lt_of_lt le_rfl ht.1 ht.2
  obtain ⟨q, hq, s, hs, hsq⟩ := mem_closure_iff_nhds.1 hp _ ((C.isOpen_lt_left ⊤ (c t)).mem_nhds hpt)
  have hst : C.le ⊤ s (c t) := C.le_trans hsq (C.le_of_lt hq)
  exact hzt (h.eq_of_le hC hP hI hcaus hs hz (C.le_trans hst (hcz t ht hzt)) ▸ hst)

include hP hI in
/-- Near a point of `J⁻(S₂) ∖ S₂` every point is in `J⁻(S₂)`. -/
theorem Jminus_mem_nhds (hG : C.GloballyHyperbolic) (hx : x ∈ C.Jminus ⊤ S₂) (hxS : x ∉ S₂) : C.Jminus ⊤ S₂ ∈ 𝓝 x := by
  have hn : x ∉ C.Jplus ⊤ S₂ := by
    rintro ⟨s, hs, hsx⟩
    obtain ⟨s', hs', hxs'⟩ := hx
    obtain rfl := h.eq_of_le hC hP hI hG.1 hs hs' (C.le_trans hsx hxs')
    exact hxS (hG.1 hsx hxs' ▸ hs)
  filter_upwards [(h.isClosed_Jplus hC hP hI hG).isOpen_compl.mem_nhds hn] with y hy
  by_contra hy'
  exact hy (h.mem_Jplus_of_notMem hC hP hI hG.1 hy').2

/-! ### The Cauchy enlargement of `M₁` -/

omit [T2Space M] [SecondCountableTopology M] hC in
/-- A point of `S₂` with a chronological past is in `M₁`. -/
theorem mem₁_of_mem (hx : x ∈ S₂) (hxP : x ∉ C.noPast) : x ∈ M₁ := by
  by_contra hn
  exact hxP (h.miss₁ x (h.sub₂ hx) hn)

include hP hI in
/-- **`Ω = M₁ ∪ (J⁻(S₂) ∖ C.noPast)` is a Cauchy development of `M₁`**: open, causally convex, globally hyperbolic, inside `M₃`,
with the Cauchy surface `S₁`. -/
theorem exists_cauchy_enlargement (hG : C.GloballyHyperbolic) :
    ∃ Ω : Opens M, (Ω : Set M) = (M₁ : Set M) ∪ (C.Jminus ⊤ S₂ \ C.noPast) ∧ M₁ ≤ Ω ∧ Ω ≤ M₃ ∧
      C.CausallyConvexIn (Ω : Set M) ⊤ ∧ C.GloballyHyperbolicOn Ω ∧ C.IsCauchySurfaceOn Ω S₁ ∧
      (IsPreconnected (M₁ : Set M) → IsPreconnected (Ω : Set M)) := by
  have hcaus := hG.1
  have hopen : IsOpen ((M₁ : Set M) ∪ (C.Jminus ⊤ S₂ \ C.noPast)) := by
    rw [isOpen_iff_mem_nhds]
    rintro x (hx | ⟨hx, hxP⟩)
    · exact mem_of_superset (M₁.isOpen.mem_nhds hx) subset_union_left
    · by_cases hxS : x ∈ S₂
      · exact mem_of_superset (M₁.isOpen.mem_nhds (h.mem₁_of_mem hxS hxP)) subset_union_left
      · filter_upwards [h.Jminus_mem_nhds hC hP hI hG hx hxS, isClosed_noPast.isOpen_compl.mem_nhds hxP] with y hy hyP
        exact Or.inr ⟨hy, hyP⟩
  set Ω : Opens M := ⟨_, hopen⟩
  have hΩ : ∀ {y}, y ∈ Ω ↔ y ∈ M₁ ∨ y ∈ C.Jminus ⊤ S₂ ∧ y ∉ C.noPast := Iff.rfl
  have h1Ω : M₁ ≤ Ω := fun x hx => Or.inl hx
  have hΩ3 : Ω ≤ M₃ := by
    rintro x (hx | ⟨-, hxP⟩)
    · exact h.le₂₃ (h.le₁₂ hx)
    · by_contra hn
      exact hxP (h.miss₃ x hn)
  have hconv : C.CausallyConvexIn (Ω : Set M) ⊤ := by
    refine ⟨fun _ _ => trivial, fun a ha b hb z hz => ?_⟩
    obtain ⟨haz, hzb⟩ := mem_diamond.1 hz
    have ha₁ : z ∈ C.noPast → a ∈ M₁ := fun hzP => ha.resolve_right fun h' => h'.2 (mem_noPast_of_le hP haz hzP)
    by_cases hzJ : z ∈ C.Jminus ⊤ S₂
    · by_cases hzP : z ∈ C.noPast
      · obtain ⟨s, hs, hzs⟩ := hzJ
        have ha' := ha₁ hzP
        exact Or.inl (h.mem₁_of_le hC hP hI hcaus ha'
          (h.mem₂_of_le hC hP hI hcaus (h.le₁₂ ha') (h.sub₂ hs) haz hzs) haz)
      · exact Or.inr ⟨hzJ, hzP⟩
    · obtain ⟨-, s, hs, hsz⟩ := h.mem_Jplus_of_notMem hC hP hI hcaus hzJ
      have hb' : b ∈ M₁ := hb.resolve_right fun ⟨⟨s', hs', hbs'⟩, _⟩ => hzJ ⟨s', hs', C.le_trans hzb hbs'⟩
      have hz₂ := h.mem₂_of_le hC hP hI hcaus (h.sub₂ hs) (h.le₁₂ hb') hsz hzb
      by_cases hzP : z ∈ C.noPast
      · exact Or.inl (h.mem₁_of_le hC hP hI hcaus (ha₁ hzP) hz₂ haz)
      · refine Or.inl ?_
        by_contra hn
        exact hzP (h.miss₁ z hz₂ hn)
  have hanti : ∀ ⦃x y : M⦄, C.le Ω x y → C.le Ω y x → x = y := fun _ _ h1 h2 =>
    hcaus (C.le_mono le_top h1) (C.le_mono le_top h2)
  -- an inextensible curve of `Ω` meets `M₁`
  have hmeet : ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible Ω I c → ∃ t ∈ I, c t ∈ M₁ := by
    intro I c hc
    by_contra hno
    push Not at hno
    have hc' : ∀ t ∈ I, c t ∈ C.Jminus ⊤ S₂ ∧ c t ∉ C.noPast := fun t ht =>
      (hΩ.1 (hc.1.mem ht)).resolve_left (hno t ht)
    obtain ⟨I₀, hI₀I, ρ, hne, ho, htf, hρm, hρmono, hρid, hρc, -⟩ :=
      exists_tailFree_retraction hc.1.nonempty hc.1.ordConnected
        (fun a ha b hb => CurveOn.continuousOn C.isRelFamily_le (hc.1.curve a ha b hb))
    have hc₀ : C.Inextensible Ω I₀ c := hc.of_retraction hI₀I hne ho hρm hρmono hρid hρc
    obtain ⟨J, γ, ψ, hγ, -, hψ, -, hmaps, hoc, heq⟩ := exists_subArc_of_tailFree (hc₀.1.mono_opens hΩ3) htf
    obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := h.cauchy₃ J γ hγ
    have hγle : ∀ {v w}, v ∈ J → w ∈ J → v ≤ w → C.le ⊤ (γ v) (γ w) := fun hv hw hvw =>
      C.le_mono le_top (hγ.1.le_of_le hv hw hvw)
    -- the curve is before `S₂`
    have hlt : ∀ t ∈ I₀, ψ t ≤ u := fun t ht => by
      by_contra hut
      obtain ⟨⟨s, hs, hts⟩, htP⟩ := hc' t (hI₀I ht)
      have h1 : C.le ⊤ (γ u) (c t) := heq t ht ▸ hγle hu (hmaps ht) (not_le.1 hut).le
      obtain rfl := h.eq_of_le hC hP hI hcaus huS hs (C.le_trans h1 hts)
      have h2 : γ u = c t := hcaus h1 hts
      exact hno t (hI₀I ht) (h.mem₁_of_mem (h2 ▸ huS) htP)
    obtain ⟨t₀, ht₀⟩ := hne
    have hu₁ : γ u ∈ M₁ := h.mem₁_of_mem huS fun hP' => (hc' t₀ (hI₀I ht₀)).2
      (mem_noPast_of_le hP (heq t₀ ht₀ ▸ hγle (hmaps ht₀) hu (hlt t₀ ht₀)) hP')
    have hK : ∀ v, (∃ t ∈ I₀, v ∈ Icc (ψ t) u) → v ∈ J ∧ γ v ∈ Ω := by
      rintro v ⟨t, ht, hv⟩
      have hvJ : v ∈ J := hγ.1.ordConnected.out (hmaps ht) hu hv
      exact ⟨hvJ, hconv.2 (c t) (hc₀.1.mem ht) (γ u) (h1Ω hu₁) (mem_diamond.2
        ⟨heq t ht ▸ hγle (hmaps ht) hvJ hv.1, hγle hvJ hu hv.2⟩)⟩
    have hKo : OrdConnected {v | ∃ t ∈ I₀, v ∈ Icc (ψ t) u} := by
      refine ⟨?_⟩
      rintro v ⟨t, ht, hv⟩ w ⟨_, _, hw⟩ r hr
      exact ⟨t, ht, hv.1.trans hr.1, hr.2.trans hw.2⟩
    refine hc₀.2 ⟨{v | ∃ t ∈ I₀, v ∈ Icc (ψ t) u}, γ, ⟨⟨u, t₀, ht₀, hlt t₀ ht₀, le_rfl⟩, hKo, fun a ha b hb => ?_⟩,
      ⟨ψ, hψ, fun t ht => ⟨t, ht, le_rfl, hlt t ht⟩, hoc, heq⟩,
      ⟨u, ⟨t₀, ht₀, hlt t₀ ht₀, le_rfl⟩, fun t ht he => hno t (hI₀I ht) (he ▸ hu₁)⟩⟩
    exact CurveOn.restrict (hγ.1.curve a (hK a ha).1 b (hK b hb).1) le_rfl le_rfl hΩ3
      fun v hv => (hK v (hKo.out ha hb hv)).2
  refine ⟨Ω, rfl, h1Ω, hΩ3, hconv, GloballyHyperbolicOn.of_causallyConvexIn hC hG hconv, ?_, fun hcon => ?_⟩
  · refine isCauchySurfaceOn_of_meets_of_isAcausalOn (fun I c hc => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨t₀, ht₀, hc₁⟩ := hmeet I c hc
      obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hτS⟩, -⟩ :=
        h.cauchy₁ _ c (inextensible_ordConnectedComponent_of_le hanti h1Ω hc ht₀ hc₁)
      exact ⟨c τ, ⟨τ, (ordConnectedComponent_subset hτ).1, rfl⟩, hτS⟩
    · refine h.cauchy₁.eq_of_le_of_t1_secondCountable (hC.mono le_top) hx hy
        (le_of_causallyConvexIn_of_le hC (V := (M₁ : Set M)) ⟨fun _ _ => trivial, fun a ha b hb z hz => ?_⟩ subset_rfl le_top
          (h.sub₁ hx) (h.sub₁ hy) (C.le_mono le_top hxy))
      exact h.mem₁_of_between hC hP hI hcaus ha hb (mem_diamond.1 hz).1 (mem_diamond.1 hz).2
  · refine isPreconnected_of_joined hcon h1Ω fun x hx => ?_
    rcases hx with hx | ⟨⟨s, hs, hxs⟩, hxP⟩
    · exact ⟨{x}, singleton_subset_iff.2 (h1Ω hx), isPreconnected_singleton, rfl, x, rfl, hx⟩
    · obtain ⟨T, hT, hxT, hsT, hbet⟩ := exists_joining hC hxs
      exact ⟨T, fun w hw => Or.inr ⟨⟨s, hs, (hbet w hw).2⟩, fun hwP => hxP (mem_noPast_of_le hP (hbet w hw).1 hwP)⟩, hT, hxT,
        s, hsT, h.mem₁_of_mem hs fun hsP => hxP (mem_noPast_of_le hP hxs hsP)⟩

/-! ### The BTZ enlargement of `M₂` -/

include hP hI in
/-- **`W = M₂ ∪ J⁻(S₂)` is a BTZ-extension of `M₂`**, if `J⁻(S₂) ∖ C.noPast ⊆ M₁`: open, causally convex, globally hyperbolic,
`W ∖ M₂` in `C.noPast`. It contains every point outside `M₃`. -/
theorem exists_btz_enlargement (hG : C.GloballyHyperbolic) (hmax : C.Jminus ⊤ S₂ \ C.noPast ⊆ M₁) :
    ∃ W : Opens M, (W : Set M) = (M₂ : Set M) ∪ C.Jminus ⊤ S₂ ∧ M₂ ≤ W ∧ (M₃ : Set M)ᶜ ⊆ W ∧
      C.CausallyConvexIn (W : Set M) ⊤ ∧ C.GloballyHyperbolicOn W ∧ (∀ x ∈ W, x ∉ M₂ → x ∈ C.noPast) ∧
      (IsPreconnected (M₂ : Set M) → IsPreconnected (W : Set M)) := by
  have hcaus := hG.1
  have hopen : IsOpen ((M₂ : Set M) ∪ C.Jminus ⊤ S₂) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hx₂ : x ∈ M₂
    · exact mem_of_superset (M₂.isOpen.mem_nhds hx₂) subset_union_left
    · exact mem_of_superset (h.Jminus_mem_nhds hC hP hI hG (hx.resolve_left hx₂) fun hxS => hx₂ (h.sub₂ hxS))
        subset_union_right
  set W : Opens M := ⟨_, hopen⟩
  have h2W : M₂ ≤ W := fun x hx => Or.inl hx
  have hconv : C.CausallyConvexIn (W : Set M) ⊤ := by
    refine ⟨fun _ _ => trivial, fun a _ b hb z hz => ?_⟩
    have hzb := (mem_diamond.1 hz).2
    by_cases hzJ : z ∈ C.Jminus ⊤ S₂
    · exact Or.inr hzJ
    · obtain ⟨-, s, hs, hsz⟩ := h.mem_Jplus_of_notMem hC hP hI hcaus hzJ
      have hb' : b ∈ M₂ := hb.resolve_right fun ⟨s', hs', hbs'⟩ => hzJ ⟨s', hs', C.le_trans hzb hbs'⟩
      exact Or.inl (h.mem₂_of_le hC hP hI hcaus (h.sub₂ hs) hb' hsz hzb)
  refine ⟨W, rfl, h2W, fun x hx => ?_, hconv, GloballyHyperbolicOn.of_causallyConvexIn hC hG hconv, fun x hx hx₂ => ?_,
    fun hcon => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := h.exists_lt hC hP hI hcaus hx
    exact Or.inr ⟨s, hs, C.le_of_lt hxs⟩
  · by_contra hxP
    exact hx₂ (h.le₁₂ (hmax ⟨hx.resolve_left hx₂, hxP⟩))
  · refine isPreconnected_of_joined hcon h2W fun x hx => ?_
    rcases hx with hx | ⟨s, hs, hxs⟩
    · exact ⟨{x}, singleton_subset_iff.2 (h2W hx), isPreconnected_singleton, rfl, x, rfl, hx⟩
    · obtain ⟨T, hT, hxT, hsT, hbet⟩ := exists_joining hC hxs
      exact ⟨T, fun w hw => Or.inr ⟨s, hs, (hbet w hw).2⟩, hT, hxT, s, hsT, h.sub₂ hs⟩

/-! ### The dichotomy, in one spacetime -/

include hP hI in
/-- **If `M₃` is not everything, `M₁` or `M₂` was not maximal**: `M₁` has a strictly larger Cauchy development in `M₃`, or `M₂` a
strictly larger, causally convex, globally hyperbolic extension by points without chronological past. -/
theorem enlarges (hG : C.GloballyHyperbolic) (hne : M₃ ≠ ⊤) :
    (∃ Ω : Opens M, M₁ < Ω ∧ Ω ≤ M₃ ∧ C.CausallyConvexIn (Ω : Set M) ⊤ ∧ C.GloballyHyperbolicOn Ω ∧
      C.IsCauchySurfaceOn Ω S₁ ∧ (IsPreconnected (M₁ : Set M) → IsPreconnected (Ω : Set M))) ∨
    ∃ W : Opens M, M₂ < W ∧ C.CausallyConvexIn (W : Set M) ⊤ ∧ C.GloballyHyperbolicOn W ∧
      (∀ x ∈ W, x ∉ M₂ → x ∈ C.noPast) ∧ (IsPreconnected (M₂ : Set M) → IsPreconnected (W : Set M)) := by
  obtain ⟨Ω, hΩ, h1, h2, h3, h4, h5, h6⟩ := h.exists_cauchy_enlargement hC hP hI hG
  by_cases hmax : C.Jminus ⊤ S₂ \ C.noPast ⊆ M₁
  · obtain ⟨W, -, k1, k2, k3, k4, k5, k6⟩ := h.exists_btz_enlargement hC hP hI hG hmax
    refine Or.inr ⟨W, lt_of_le_of_ne k1 fun he => hne ?_, k3, k4, k5, k6⟩
    refine eq_top_iff.2 fun x _ => ?_
    by_contra hx
    have hxW : x ∈ W := k2 hx
    rw [← he] at hxW
    exact hx (h.le₂₃ hxW)
  · refine Or.inl ⟨Ω, lt_of_le_of_ne h1 fun he => hmax fun x hx => ?_, h2, h3, h4, h5, h6⟩
    have : x ∈ (Ω : Set M) := hΩ ▸ Or.inr hx
    rwa [← he] at this

include hP hI in
/-- **The causal part of the conjecture of arXiv 1605.05530**, inside one spacetime `N`; it is not the conjecture (SCOPE). `M₁` has
no strictly larger Cauchy development in `M₃`, and `M₂` no strictly larger globally hyperbolic extension in `N` by points without
chronological past. Then `M₃ = N`. The two maximalities are asked only for the open sets that are preconnected when `M₁`, or
`M₂`, is. -/
theorem eq_top_of_maximal (hG : C.GloballyHyperbolic)
    (hmax₁ : ∀ Ω : Opens M, M₁ ≤ Ω → Ω ≤ M₃ → C.GloballyHyperbolicOn Ω → C.IsCauchySurfaceOn Ω S₁ →
      (IsPreconnected (M₁ : Set M) → IsPreconnected (Ω : Set M)) → Ω = M₁)
    (hmax₂ : ∀ W : Opens M, M₂ ≤ W → C.GloballyHyperbolicOn W → (∀ x ∈ W, x ∉ M₂ → x ∈ C.noPast) →
      (IsPreconnected (M₂ : Set M) → IsPreconnected (W : Set M)) → W = M₂) : M₃ = ⊤ := by
  by_contra hne
  rcases h.enlarges hC hP hI hG hne with ⟨Ω, k1, k2, -, k4, k5, k6⟩ | ⟨W, k1, -, k3, k4, k5⟩
  · exact k1.ne' (hmax₁ Ω k1.le k2 k4 k5 k6)
  · exact k1.ne' (hmax₂ W k1.le k3 k4 k5)

end BTZTower

end Causality

end Causal
