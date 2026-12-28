import Causal.Remarks.SingularBTZMaximal
import Causal.Remarks.SingularBTZMaximal.Rays
import Causal.CompactJ
import Causal.Remarks.SingularRowsLocal

/-!
# A point of a BTZ-extension is given by its chronological future in the base

Programme target `T-loc-singular-btz-extension-exists` (layer 3). No label is marked.

`E` is a BTZ-extension of `M₀`. Every point with a chronological past is in `M₀`, so `I⁺(x) ⊆ M₀` for each point `x` of `E`:
`E.fut x = {m : x ≪ m}`, an open subset of `M₀`.

* `le_iff_of_btz`, `lt_iff_of_btz`: a BTZ-embedding keeps and reflects `≤` and `≪`; `mem_range_of_le`: its image is a future set;
  `globallyHyperbolicOn_range`. The target is not asked second countable, nor globally hyperbolic.
* `fut_subset_iff`, **`fut_injective`**: `E.fut` is injective, and `x ≤ y` is `E.fut y ⊆ E.fut x`.
* **`fut_eq_interior`**: `E.fut` of a limit, by the formula for `I⁺` of a limit. So if `uₙ → x` in `E₁`, `vₙ → y` in `E₂` and
  `E₁.fut uₙ = E₂.fut vₙ`, then `E₁.fut x = E₂.fut y` (`fut_eq_of_tendsto`).
* **`exists_fut_eq_of_le`**: if `x` has a counterpart in `E₂`, so has each `x' ≥ x`; `tendsto_of_fut_eq`: the counterpart is continuous on
  `J⁺(x)`.

## SCOPE (disclosed)

* `E₁` and `E₂` are globally hyperbolic (`BTZExtension`): the order and the limits of `E.fut` use it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w

/-! ### The order of a BTZ-embedding -/

section Embedding

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {φ : M → N}
  {C : Causality M} {D : Causality N}

/-- An injective a.e. morphism keeps and reflects the relations of its image. -/
theorem rel_range_iff (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0)) (hC : C = atlasCausality hM) (hD : D = atlasCausality hN)
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hφi : Injective φ) {V : Opens N} (hV : (V : Set N) = range φ) (a b : M) :
    (D.le V (φ a) (φ b) ↔ C.le ⊤ a b) ∧ (D.lt V (φ a) (φ b) ↔ C.lt ⊤ a b) := by
  haveI : Nonempty M := ⟨a⟩
  have hE := isEMorphism_of_injective hM hN hC hD hφ hφi
  have hmaps : MapsTo φ (⊤ : Opens M) V := fun x _ ↦ by show φ x ∈ (V : Set N); rw [hV]; exact ⟨x, rfl⟩
  have hinv : IsMorOn (Flat.isom 2) (Minkowski 2) V (invFunOn φ (⊤ : Opens M)) :=
    (isMorOn_top_of_injective hM hN hφ hφi).inv hφi.injOn (by rw [hV, Opens.coe_top, image_univ])
  have hE' : IsEMorphismOn D C V (invFunOn φ (⊤ : Opens M)) :=
    hinv.isEMorphismOn (massCovered_Ici.1 hM) ((eq_atlasCausality_iff hN).1 hD) ((eq_atlasCausality_iff hM).1 hC)
  have hl : ∀ x, invFunOn φ (⊤ : Opens M) (φ x) = x := fun x ↦ hφi.injOn.leftInvOn_invFunOn (mem_univ x)
  refine ⟨⟨fun h ↦ ?_, fun h ↦ hE.map_le ⊤ V le_rfl hmaps h⟩, fun h ↦ ?_, fun h ↦ hE.map_lt ⊤ V le_rfl hmaps h⟩
  · have := hE'.map_le V ⊤ le_rfl (fun _ _ ↦ trivial) h
    rwa [hl, hl] at this
  · have := hE'.map_lt V ⊤ le_rfl (fun _ _ ↦ trivial) h
    rwa [hl, hl] at this

/-- The image of a globally hyperbolic spacetime is globally hyperbolic. -/
theorem globallyHyperbolicOn_range (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0)) (hC : C = atlasCausality hM)
    (hD : D = atlasCausality hN) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hφi : Injective φ) (hG : C.GloballyHyperbolic)
    {V : Opens N} (hV : (V : Set N) = range φ) : D.GloballyHyperbolicOn V := by
  have hrel := rel_range_iff hM hN hC hD hφ hφi hV
  have hr : ∀ {x}, x ∈ V → ∃ a, φ a = x := fun {x} hx ↦ by
    have : x ∈ (V : Set N) := hx
    rwa [hV] at this
  refine ⟨fun x y hxy hyx ↦ ?_, fun p q ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hr (D.le_mem_left hxy)
    obtain ⟨b, rfl⟩ := hr (D.le_mem_right hxy)
    exact congrArg φ (hG.1 ((hrel a b).1.1 hxy) ((hrel b a).1.1 hyx))
  · by_cases hp : p ∈ V
    · by_cases hq : q ∈ V
      · obtain ⟨a, rfl⟩ := hr hp
        obtain ⟨b, rfl⟩ := hr hq
        have h1 : D.diamond V (φ a) (φ b) = φ '' C.diamond ⊤ a b := by
          ext z
          constructor
          · intro hz
            obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hz
            obtain ⟨c, rfl⟩ := hr (D.le_mem_right h1)
            exact ⟨c, Causality.mem_diamond.2 ⟨(hrel a c).1.1 h1, (hrel c b).1.1 h2⟩, rfl⟩
          · rintro ⟨c, hc, rfl⟩
            obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hc
            exact Causality.mem_diamond.2 ⟨(hrel a c).1.2 h1, (hrel c b).1.2 h2⟩
        rw [h1]
        exact (hG.2 a b).image (IsAEMorphismOf.continuous hφ)
      · convert isCompact_empty (X := N)
        exact eq_empty_of_forall_notMem fun z hz ↦ hq (D.le_mem_right (Causality.mem_diamond.1 hz).2)
    · convert isCompact_empty (X := N)
      exact eq_empty_of_forall_notMem fun z hz ↦ hp (D.le_mem_left (Causality.mem_diamond.1 hz).1)

variable [T2Space N] (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0)) (hC : C = atlasCausality hM)
  (hD : D = atlasCausality hN) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hφi : Injective φ) (hG : C.GloballyHyperbolic)
  (hmiss : (range φ)ᶜ ⊆ SFALocal.sing N 0)

include hM hN hC hD hφ hφi hG hmiss

/-- **The image is a future set**: the descent. -/
theorem mem_range_of_le {a : M} {y : N} (h : D.le ⊤ (φ a) y) : y ∈ range φ := by
  have hiso := (eq_atlasCausality_iff_isoChartsCover hN).1 hD
  let V : Opens N := ⟨range φ, (isOpenEmbedding_of_injective hM hN hφ hφi).isOpen_range⟩
  exact Causality.mem_of_le_of_globallyHyperbolicOn (A := V) (B := ⊤) (SFALocal.causallyArcConnected D.absolutelyMinimal hiso)
    (SFALocal.pushUp D.absolutelyMinimal hiso) (fun x ↦ by obtain ⟨y, hy, -⟩ := SFALocal.mem_Zplus hiso x univ univ_mem; exact ⟨y, hy⟩) le_top
    (fun x _ hx ↦ (SingularRowsGeroch.Iminus_eq_empty_iff D.absolutelyMinimal hiso x).2 (hmiss hx))
    (globallyHyperbolicOn_range hM hN hC hD hφ hφi hG rfl) ⟨a, rfl⟩ h

theorem rel_iff_of_btz (a b : M) : (D.le ⊤ (φ a) (φ b) ↔ C.le ⊤ a b) ∧ (D.lt ⊤ (φ a) (φ b) ↔ C.lt ⊤ a b) := by
  have hiso := (eq_atlasCausality_iff_isoChartsCover hN).1 hD
  have hac := SFALocal.causallyArcConnected D.absolutelyMinimal hiso
  let V : Opens N := ⟨range φ, (isOpenEmbedding_of_injective hM hN hφ hφi).isOpen_range⟩
  have hrel := rel_range_iff hM hN hC hD hφ hφi (V := V) rfl a b
  have hmem : ∀ {c : ℝ → N}, D.CausalCurveOn ⊤ c 0 1 → c 0 = φ a → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ V := fun {c} hc h0 t ht ↦
    mem_range_of_le hM hN hC hD hφ hφi hG hmiss (h0 ▸ hc.le_of_le le_rfl ht.1 ht.2)
  refine ⟨⟨fun h ↦ hrel.1.1 ?_, fun h ↦ D.le_mono le_top (hrel.1.2 h)⟩, fun h ↦ hrel.2.1 ?_, fun h ↦ D.lt_mono le_top (hrel.2.2 h)⟩
  · obtain ⟨c, hc, h0, h1⟩ := (hac ⊤ le_rfl _ _).1.1 h
    exact (hac V le_top _ _).1.2 ⟨c, CurveOn.restrict hc le_rfl le_rfl le_top (hmem hc h0), h0, h1⟩
  · obtain ⟨c, hc, h0, h1⟩ := (hac ⊤ le_rfl _ _).2.1 h
    exact (hac V le_top _ _).2.2 ⟨c, CurveOn.restrict hc le_rfl le_rfl le_top (hmem hc.causalCurveOn h0), h0, h1⟩

end Embedding

/-! ### The chronological future in the base -/

namespace BTZExtension

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-- The chronological future of `x`, read in `M₀`. -/
def fut (E : BTZExtension.{u, v} C₀) (x : E.carrier) : Set M₀ := {m | E.causality.lt ⊤ x (E.emb m)}

variable (E : BTZExtension.{u, v} C₀)

theorem axioms : E.causality.SingularFlatAxioms (SFALocal.sing E.carrier) :=
  SFAManifolds.singularFlatAxioms E.causality.absolutelyMinimal E.isoChartsCover

theorem isClosed_le : IsClosed {z : E.carrier × E.carrier | E.causality.le ⊤ z.1 z.2} :=
  Causality.CausallyCompact.isClosed_le E.axioms.tarentin E.isBTZ.2.2

theorem mem_range_of_lt {x y : E.carrier} (h : E.causality.lt ⊤ x y) : y ∈ range E.emb := by
  by_contra hy
  have h1 := (SingularRowsGeroch.Iminus_eq_empty_iff E.causality.absolutelyMinimal E.isoChartsCover y).2 (E.isBTZ.5 hy)
  exact (h1 ▸ Precausality.mem_Iminus_singleton.2 h : x ∈ (∅ : Set E.carrier))

/-- A decreasing sequence of `M₀` in `I⁺(x)`, with the limit `x`. -/
theorem exists_descending (x : E.carrier) : ∃ m : ℕ → M₀, (∀ n, m n ∈ E.fut x) ∧ Tendsto (E.emb ∘ m) atTop (𝓝 x) ∧
    ∀ i j, i ≤ j → E.causality.le ⊤ (E.emb (m j)) (E.emb (m i)) := by
  obtain ⟨q, hq, -⟩ := E.axioms.mem_Zplus x univ univ_mem
  obtain ⟨u, -, hu, hxu, hlim⟩ := Causality.exists_seq_lt_tendsto_of_mem_Zplus (E.axioms.mem_Zplus x) (Precausality.mem_Iplus_singleton.1 hq)
  choose m hm using fun n ↦ E.mem_range_of_lt (hxu n)
  have hanti : ∀ i j, i ≤ j → E.causality.le ⊤ (u j) (u i) := fun i j hij ↦ by
    induction j, hij using Nat.le_induction with
    | base => exact E.causality.le_refl trivial
    | succ n _ ih => exact E.causality.le_trans (E.causality.le_of_lt (hu n)) ih
  refine ⟨m, fun n ↦ ?_, hlim.congr fun n ↦ (hm n).symm, fun i j hij ↦ by rw [hm, hm]; exact hanti i j hij⟩
  show E.causality.lt ⊤ x (E.emb (m n))
  rw [hm]; exact hxu n

/-- **`E.fut` is the order.** -/
theorem fut_subset_iff {x y : E.carrier} : E.fut y ⊆ E.fut x ↔ E.causality.le ⊤ x y := by
  constructor
  · intro h
    obtain ⟨m, hm, hlim, -⟩ := E.exists_descending y
    exact (E.isClosed_le.preimage (Continuous.prodMk_right x)).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ E.causality.le_of_lt (h (hm n)))
  · intro h m hm
    exact (Causality.pushUp_iff.1 E.axioms.pushUp ⊤).2 h hm

theorem fut_injective : Injective E.fut := fun _ _ h ↦
  E.isBTZ.2.1 (E.fut_subset_iff.1 h.ge) (E.fut_subset_iff.1 h.le)

/-- `E.fut` of a limit. -/
theorem fut_eq_interior (h₀ : MassCovered M₀ (Ici 0)) {x : E.carrier} {a : ℕ → E.carrier} (ha : Tendsto a atTop (𝓝 x)) :
    E.fut x = interior (⋃ N : ℕ, ⋂ n ≥ N, E.fut (a n)) := by
  have h1 := (SingularRowsLocal.cup_cap_sing E.causality.absolutelyMinimal E.isoChartsCover E.isBTZ.2 ha).2
  have ho := E.isOpenEmbedding h₀
  have h2 : ∀ y, E.fut y = E.emb ⁻¹' E.causality.Iplus ⊤ {y} := fun y ↦ ext fun m ↦ Precausality.mem_Iplus_singleton.symm
  rw [h2, h1, ho.isOpenMap.preimage_interior_eq_interior_preimage ho.continuous]
  simp only [preimage_iUnion, preimage_iInter, h2]

/-- `E.fut` of a point of `M₀`. -/
theorem fut_emb (h₀ : IsMassSpacetime (Ici 0) C₀) (m : M₀) : E.fut (E.emb m) = {m' | C₀.lt ⊤ m m'} := ext fun m' ↦
  (rel_iff_of_btz h₀.covered E.covered h₀.causality_eq E.causality_eq E.isBTZ.3 E.isBTZ.4 E.isBTZ.1 E.isBTZ.5 m m').2

theorem le_emb_iff (h₀ : IsMassSpacetime (Ici 0) C₀) (m m' : M₀) : E.causality.le ⊤ (E.emb m) (E.emb m') ↔ C₀.le ⊤ m m' :=
  (rel_iff_of_btz h₀.covered E.covered h₀.causality_eq E.causality_eq E.isBTZ.3 E.isBTZ.4 E.isBTZ.1 E.isBTZ.5 m m').1

/-! ### Two extensions -/

variable {E} {E₁ : BTZExtension.{u, v} C₀} {E₂ : BTZExtension.{u, w} C₀}

/-- **Counterparts pass to the limit.** -/
theorem fut_eq_of_tendsto (h₀ : MassCovered M₀ (Ici 0)) {a : ℕ → E₁.carrier} {b : ℕ → E₂.carrier} {x : E₁.carrier} {y : E₂.carrier}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) (hab : ∀ᶠ n in atTop, E₁.fut (a n) = E₂.fut (b n)) : E₁.fut x = E₂.fut y := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hab
  rw [E₁.fut_eq_interior h₀ (ha.comp (tendsto_add_atTop_nat k)), E₂.fut_eq_interior h₀ (hb.comp (tendsto_add_atTop_nat k))]
  have h1 : ∀ n, E₁.fut ((a ∘ fun n ↦ n + k) n) = E₂.fut ((b ∘ fun n ↦ n + k) n) := fun n ↦ hk _ (Nat.le_add_left k n)
  simp only [h1]

/-- **If `x` has a counterpart in `E₂`, so has each point after `x`.** -/
theorem exists_fut_eq_of_le (h₀ : IsMassSpacetime (Ici 0) C₀) {x x' : E₁.carrier} {y : E₂.carrier} (hxy : E₁.fut x = E₂.fut y)
    (hx : E₁.causality.le ⊤ x x') : ∃ y', E₁.fut x' = E₂.fut y' := by
  obtain ⟨m, hm, hlim, hanti⟩ := E₁.exists_descending x'
  have h1 : ∀ n, E₂.causality.lt ⊤ y (E₂.emb (m n)) := fun n ↦ by
    have : m n ∈ E₁.fut x := E₁.fut_subset_iff.2 hx (hm n)
    rwa [hxy] at this
  have h2 : ∀ i j, i ≤ j → E₂.causality.le ⊤ (E₂.emb (m j)) (E₂.emb (m i)) := fun i j hij ↦
    (E₂.le_emb_iff h₀ _ _).2 ((E₁.le_emb_iff h₀ _ _).1 (hanti i j hij))
  obtain ⟨y', hy', -⟩ := SingularBTZExample.exists_tendsto_atTop_dual E₂.isBTZ.2.1 E₂.isClosed_le (E₂.isBTZ.2.2 y (E₂.emb (m 0)))
    (x := fun n ↦ E₂.emb (m n)) (Eventually.of_forall fun n ↦ Causality.mem_diamond.2 ⟨E₂.causality.le_of_lt (h1 n), h2 0 n n.zero_le⟩) h2
  exact ⟨y', fut_eq_of_tendsto h₀.covered hlim hy'
    (Eventually.of_forall fun n ↦ by rw [comp_apply, E₁.fut_emb h₀, E₂.fut_emb h₀])⟩

/-- **The counterpart is continuous on `J⁺(x)`.** -/
theorem tendsto_of_fut_eq (h₀ : IsMassSpacetime (Ici 0) C₀) {x x' : E₁.carrier} {y y' : E₂.carrier} (hxy : E₁.fut x = E₂.fut y)
    (hxy' : E₁.fut x' = E₂.fut y') {a : ℕ → E₁.carrier} {b : ℕ → E₂.carrier} (hxa : ∀ᶠ n in atTop, E₁.causality.le ⊤ x (a n))
    (ha : Tendsto a atTop (𝓝 x')) (hab : ∀ᶠ n in atTop, E₁.fut (a n) = E₂.fut (b n)) : Tendsto b atTop (𝓝 y') := by
  obtain ⟨m, hm, -, -⟩ := E₁.exists_descending x'
  -- the sequence is in a compact diamond
  have h1 : ∀ᶠ n in atTop, b n ∈ E₂.causality.diamond ⊤ y (E₂.emb (m 0)) := by
    filter_upwards [ha.eventually ((E₁.causality.isOpen_lt_left ⊤ (E₁.emb (m 0))).mem_nhds (hm 0)), hxa, hab] with n hn hxn habn
    refine Causality.mem_diamond.2 ⟨E₂.fut_subset_iff.1 ?_, E₂.causality.le_of_lt ?_⟩
    · rw [← habn, ← hxy]; exact E₁.fut_subset_iff.2 hxn
    · have h2 : m 0 ∈ E₁.fut (a n) := hn
      rwa [habn] at h2
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y₁, -, ψ, hψ, hlim⟩ := (E₂.isBTZ.2.2 y (E₂.emb (m 0))).tendsto_subseq' (hns.eventually h1).frequently
  refine ⟨ψ, ?_⟩
  have h2 : E₁.fut x' = E₂.fut y₁ := fut_eq_of_tendsto h₀.covered (ha.comp (hns.comp hψ.tendsto_atTop)) hlim
    ((hns.comp hψ.tendsto_atTop).eventually hab)
  rwa [E₂.fut_injective (h2.symm.trans hxy')] at hlim

end BTZExtension

end SingularCBG

end Causal
