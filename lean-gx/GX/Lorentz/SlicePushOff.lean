import GX.Lorentz.PushBox
import GX.Lorentz.ParticleCausalLocal
import GX.Lorentz.HypTriangleDoubleCone

/-!
# BBS § 7.2, research: the two push-offs of a compact slice of a particle structure at κ = −1, their sides, and the slab between them

Target `T-bbs-s7-slice-pushoff` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N68 § 4, corrected by the audit of T-bbs-s7-slice-push; DEC-269, DEC-292),
**case (A), `S₀` compact, only**. No ledger label is marked: this is a link toward
`bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex` l.3031–3040),
`bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042) and
`bbsrem:defined_cauchy_surfaces_smooth` (l.2469–2474). **0 `sorry`**, standard axioms only.

> *The push-off.* `S₀` is covered by the interiors of boxes […] Composing the pushes with amplitudes
> `r_i` chosen one after the other, small, gives a homeomorphism `h` with `h(S₀)` a space-like surface
> of record, in any given neighbourhood of `S₀`, `S₀ ⊆ I⁻(h(S₀))`, disjoint from it. […] what is above
> it is `h` of what is above `S₀`; a causal curve crosses a space-like graph upwards only. (N68 § 4)

## Main declarations

* **`GX.SlicePushOff.exists_slicePushOff`**, the case (A): every clause in one statement.
* **`GX.SlicePushOff.exists_isPushOff`**, the same with its data: the boxes `b 0, …, b (n − 1)`, `b 0`
  a given box at `p`, all fixed first; for every small `ε` and every `δ > 0` amplitudes `r k`, `r' k`,
  the first one `ε`, the others `≤ δ`, with `GX.SlicePushOff.IsPushOff A C S n b r r'`.
* `GX.SlicePushOff.IsSided C S P F`: `P` is the past side of `S` and `F` its future side. From it:
  `S` acausal and achronal, `a ≤ b` with `a` on or above `S` puts `b` on or above
  (`IsSided.le_mem`; along a curve of record `IsSided.mem_of_isCurve`), and in every static chart the
  sides are what is above and below the graph (`IsSided.graph_iff`).
  `GX.SlicePushOff.isSided_of_isAcausal`: `I^±(S)` for an acausal, achronal space-like surface.
* `GX.SlicePushOff.isSided_push`: the pushed surface is sided by the images of the sides.
* `GX.SlicePushOff.IsPushStep`, `IsPushChain`: one push and `n` pushes, for any Causality on a
  space, without charts. Points (3), (4): `IsPushChain.lt_stack`, `sided_stack`, `future_anti`,
  `past_mono`, `image_eq_Iplus`, `image_eq_Iminus`, `mem_region_of_le`, `isCompact_region`.
* Point (5): `GX.SlicePushOff.IsPushChain.exists_tracks` (the region between `S` and the last surface
  is `{(z, s) | 0 ≤ s ≤ L z}` by accumulated displacement, `S` not assumed compact),
  `exists_slabMap` (both sides, `S × [−1, 1]`), `slab_homeomorph` (`S` compact).
* `GX.SlicePushOff.isPushStep_box`, `isPushStep_box_dual`: a box gives a push step to the future, and
  one to the past, that is for `C.dual`.
* Instance: `GX.SlicePushOff.exists_slicePushOff_instance`, the Fuchsian spacetime of the hyperbolic
  cone sphere with three cone points of angle `π/2`, a level, a point on a particle.

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓ `T2Space M`, `A.IsParticleStructure`; `M` not assumed second countable |
| `C` its Causality of record | ✓ any `C` with `C.toPrecausality = A.precausality`, a clause of `IsCauchySurfaceFor` |
| `S₀` a Cauchy surface of record | ✓ `IsCauchySurfaceFor`; ⚠ weakened in `exists_isPushOff`: space-like of record, acausal and achronal for `C`; there `O ⊆ I⁻(S) ∪ S ∪ I⁺(S)`, which a smaller `O` always satisfies (`IsSided.isOpen_union`) |
| (A) `S₀` compact | ✓ `IsCompact S₀` |
| (B) countably many components | not here: `GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components` (`GX/Lorentz/SlicePushOffNoncompact.lean`) |
| `O` an open neighbourhood, `p ∈ S₀` | ✓ |
| `S₋, S₊ ⊆ O` space-like of record, homeomorphic to `S₀`, pairwise disjoint | ✓ |
| `S₋ ⊆ I⁻(S₀)`, `S₀ ⊆ I⁻(S₊)` | ✓ |
| near `p` the graphs of `f ± ε` in one static chart | ✓ on one ball about `e p`, fixed before `ε`, for every `0 < ε ≤ ε₀`; `S₋`, `S₊` depend on `ε` |
| `M′ ⊆ O` open, frontier `S₋ ∪ S₊`, `S₀ ⊆ M′`, `M′ ≃ₜ S₀ × ℝ` | ✓ `M′ = I⁺(S₋) ∩ I⁻(S₊)`, `S₀` the level `0`, compact closure in `O` |
| a causal curve from `S₀` to `S₊` stays in the closed slab | ✓ in the closed region between `S₀` and `S₊`, `IsCurve (KLe (−1))` on `[0, 1]`; relationally `mem_region_of_le` |

## SCOPE (disclosed)

* **(a) Case (A) only.** (B), the locally finite case, is in `GX/Lorentz/SlicePushOffNoncompact.lean`.
  `IsSided`, `IsPushStep`, `isSided_push`, `exists_tracks` do not use the compactness of `S`; the chains are finite.
* **(b) Not claimed**: that `S₋` and `S₊` are Cauchy surfaces of record. They are space-like of
  record, acausal and achronal; that every inextensible causal curve meets them, if they are close to
  `S₀`, is in `GX/Lorentz/CauchyTrap.lean`.
  `GX.SingularChartStructure.IsCylindrical` asks of its slices `S₋`, `S₊` that they be space-like
  surfaces of record, not Cauchy ones.
* **(c) `M = I⁻(S₀) ∪ S₀ ∪ I⁺(S₀)`** is neither proved nor used: the union is open
  (`IsSided.isOpen_union`) and contains the supports of the pushes, which is enough.
* **(d) The slab** is not the family `h_r(S₀)` with all amplitudes multiplied by `r`: its levels
  `S₀ × {s}`, `s ≠ 0`, are not claimed space-like. The lines `{z} × ℝ` are strictly chronological.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.SlicePushOff

/-! ## 1. The two sides of a surface, for any Causality -/

section Sided

variable {M : Type*} [TopologicalSpace M]

/-- **`S` has the past side `P` and the future side `F`** for the Causality `C`. -/
structure IsSided (C : Causal.Causality M) (S P F : Set M) : Prop where
  isOpen_past : IsOpen P
  isOpen_future : IsOpen F
  isOpen_union : IsOpen (P ∪ S ∪ F)
  disjoint_past : Disjoint P S
  disjoint_future : Disjoint S F
  disjoint : Disjoint P F
  subset_closure_past : S ⊆ closure P
  subset_closure_future : S ⊆ closure F
  future : ∀ a b, C.le ⊤ a b → a ∈ S ∪ F → b = a ∨ b ∈ F
  past : ∀ a b, C.le ⊤ a b → b ∈ S ∪ P → a = b ∨ a ∈ P

namespace IsSided

variable {C : Causal.Causality M} {S P F : Set M}

theorem dual (h : IsSided C S P F) : IsSided C.dual S F P where
  isOpen_past := h.isOpen_future
  isOpen_future := h.isOpen_past
  isOpen_union := by
    have : F ∪ S ∪ P = P ∪ S ∪ F := by ext; simp only [mem_union]; tauto
    rw [this]; exact h.isOpen_union
  disjoint_past := h.disjoint_future.symm
  disjoint_future := h.disjoint_past.symm
  disjoint := h.disjoint.symm
  subset_closure_past := h.subset_closure_future
  subset_closure_future := h.subset_closure_past
  future a b hab ha := (h.past b a hab ha).imp_left id
  past a b hab hb := (h.future b a hab hb).imp_left id

theorem isAcausal (h : IsSided C S P F) : C.IsAcausal S := fun a ha b hb hab =>
  ((h.future a b hab (Or.inl ha)).resolve_right fun hF =>
    disjoint_left.1 h.disjoint_future hb hF).symm

theorem isAchronal (h : IsSided C S P F) : C.IsAchronal S := by
  intro a ha b hb hab
  obtain rfl := h.isAcausal a ha b hb (C.le_of_lt hab)
  obtain ⟨c, hc, hcP⟩ := mem_closure_iff.1 (h.subset_closure_past ha) _ (C.isOpen_lt_right ⊤ a) hab
  rcases h.future a c (C.le_of_lt hc) (Or.inl ha) with rfl | hF
  · exact disjoint_left.1 h.disjoint_past hcP ha
  · exact disjoint_left.1 h.disjoint hcP hF

theorem mem_future_of_lt (h : IsSided C S P F) {a b : M} (hab : C.lt ⊤ a b) (ha : a ∈ S ∪ F) :
    b ∈ F := by
  rcases h.future a b (C.le_of_lt hab) ha with rfl | hF
  · exact ha.resolve_left fun hS => h.isAchronal b hS b hS hab
  · exact hF

theorem mem_past_of_lt (h : IsSided C S P F) {a b : M} (hab : C.lt ⊤ a b) (hb : b ∈ S ∪ P) :
    a ∈ P := h.dual.mem_future_of_lt hab hb

theorem le_mem (h : IsSided C S P F) {a b : M} (hab : C.le ⊤ a b) (ha : a ∈ S ∪ F) :
    b ∈ S ∪ F := (h.future a b hab ha).elim (fun e => e ▸ ha) Or.inr

theorem le_mem_past (h : IsSided C S P F) {a b : M} (hab : C.le ⊤ a b) (hb : b ∈ S ∪ P) :
    a ∈ S ∪ P := h.dual.le_mem hab hb

/-- On the union of the two sides and `S`, « not strictly below » is « on or above ». -/
theorem mem_iff_notMem_past (h : IsSided C S P F) {z : M} (hz : z ∈ P ∪ S ∪ F) :
    z ∈ S ∪ F ↔ z ∉ P := by
  refine ⟨fun hF hP => hF.elim (disjoint_left.1 h.disjoint_past hP) (disjoint_left.1 h.disjoint hP),
    fun hn => ?_⟩
  rcases hz with (hz | hz) | hz
  · exact absurd hz hn
  · exact Or.inl hz
  · exact Or.inr hz

theorem mem_iff_notMem_future (h : IsSided C S P F) {z : M} (hz : z ∈ P ∪ S ∪ F) :
    z ∈ S ∪ P ↔ z ∉ F :=
  h.dual.mem_iff_notMem_past (by simp only [mem_union] at hz ⊢; tauto)

theorem mem_inter (h : IsSided C S P F) {z : M} (h1 : z ∈ S ∪ F) (h2 : z ∈ S ∪ P) : z ∈ S := by
  rcases h2 with h2 | h2
  · exact h2
  · exact h1.resolve_right fun hF => disjoint_left.1 h.disjoint h2 hF

/-- **A time-like relation from a point on or below `S` to a point of `F` crosses `S`**, when what
is between them stays in the union of `S` and its sides. -/
theorem exists_crossing (h : IsSided C S P F) (hC : C.CausallyArcConnected) {a b : M}
    (hab : C.lt ⊤ a b) (ha : a ∈ S ∪ P) (hb : b ∈ F)
    (hW : ∀ c, C.le ⊤ a c → C.le ⊤ c b → c ∈ P ∪ S ∪ F) :
    ∃ c ∈ S, (c = a ∨ C.lt ⊤ a c) ∧ C.lt ⊤ c b := by
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl a b).2.1 hab
  have hcc : ContinuousOn c (Icc 0 1) :=
    Causal.CurveOn.continuousOn C.isRelFamily_lt hc
  have key : ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ S := by
    rcases ha with ha | ha
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0 ▸ ha⟩
    by_contra hno
    push Not at hno
    have hpre := isPreconnected_Icc.image c hcc
    obtain ⟨_, -, hP, hF⟩ := hpre P F h.isOpen_past h.isOpen_future
      (by
        rintro _ ⟨t, ht, rfl⟩
        have hle := hc.causalCurveOn
        have := hW (c t) (h0 ▸ hle.le_of_le le_rfl ht.1 ht.2) (h1 ▸ hle.le_of_le ht.1 ht.2 le_rfl)
        rcases this with (h | h) | h
        · exact Or.inl h
        · exact absurd h (hno t ht)
        · exact Or.inr h)
      ⟨a, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, ha⟩ ⟨b, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, hb⟩
    exact disjoint_left.1 h.disjoint hP hF
  obtain ⟨t, ht, htS⟩ := key
  refine ⟨c t, htS, ?_, ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h'
    · exact Or.inl h0
    · exact Or.inr (h0 ▸ hc.lt_of_lt le_rfl h' ht.2)
  · have : t < 1 := ht.2.lt_of_ne fun e => disjoint_left.1 h.disjoint_future htS (by rw [e, h1]; exact hb)
    exact h1 ▸ hc.lt_of_lt ht.1 this le_rfl

end IsSided

/-- The future clause of `IsSided` for an acausal, achronal `S` whose future, past and itself fill
a neighbourhood of it. -/
theorem future_clause [T1Space M] {C : Causal.Causality M} (hC : C.CausallyArcConnected)
    (hP : C.PushUp) {S : Set M} (hac : C.IsAcausal S) (hach : C.IsAchronal S)
    (hW : IsOpen (C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S)) {a b : M} (hab : C.le ⊤ a b)
    (ha : a ∈ S ∪ C.Iplus ⊤ S) : b = a ∨ b ∈ C.Iplus ⊤ S := by
  rcases ha with ha | ⟨s, hs, hsa⟩
  swap
  · exact Or.inr ⟨s, hs, hP.lt_of_lt_of_le hsa hab⟩
  by_cases hne : b = a
  · exact Or.inl hne
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl a b).1.1 hab
  have hcc : ContinuousOn c (Icc 0 1) :=
    Causal.CurveOn.continuousOn C.isRelFamily_le hc
  obtain ⟨_, ⟨t, ht, rfl⟩, htW, hta⟩ := (isPreconnected_Icc.image c hcc) _ {a}ᶜ hW
    isOpen_compl_singleton (fun x _ => by
      by_cases hx : x = a
      · exact Or.inl (Or.inl (Or.inr (hx ▸ ha)))
      · exact Or.inr hx)
    ⟨a, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, Or.inl (Or.inr ha)⟩
    ⟨b, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, hne⟩
  have hat : C.le ⊤ a (c t) := h0 ▸ hc.le_of_le le_rfl ht.1 ht.2
  have htb : C.le ⊤ (c t) b := h1 ▸ hc.le_of_le ht.1 ht.2 le_rfl
  rcases htW with (⟨s, hs, hts⟩ | hS) | ⟨s, hs, hst⟩
  · exact absurd (hP.lt_of_le_of_lt hat hts) (hach a ha s hs)
  · exact absurd (hac a ha _ hS hat).symm hta
  · exact Or.inr ⟨s, hs, hP.lt_of_lt_of_le hst htb⟩

/-! ## 2. One push, abstractly -/

/-- A homeomorphism that is the identity off `K` keeps every set that contains `K`. -/
theorem image_eq_of_eq_self (φ : M ≃ₜ M) {K W : Set M} (hK : K ⊆ W) (h : ∀ z ∉ K, φ z = z) :
    φ '' W = W := by
  have hKK : ∀ z ∈ K, φ z ∈ K := fun z hz => by
    by_contra hn
    rw [φ.injective (h _ hn)] at hn
    exact hn hz
  have key : ∀ z, φ z ∈ W ↔ z ∈ W := fun z => by
    by_cases hz : z ∈ K
    · exact ⟨fun _ => hK hz, fun _ => hK (hKK z hz)⟩
    · rw [h z hz]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (key z).2 hz
  · intro hw
    exact ⟨φ.symm w, (key _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply w⟩

/-- **A push step** of amplitude `r > 0` with support `K`, from the sided surface `(S, P, F)` to its
image by `g r`. -/
structure IsPushStep (C : Causal.Causality M) (S P F K : Set M) (r : ℝ) (g : ℝ → M ≃ₜ M)
    (ℓ : M → ℝ) : Prop where
  pos : 0 < r
  isCompact : IsCompact K
  subset : K ⊆ P ∪ S ∪ F
  sided : IsSided C S P F
  sided_push : IsSided C (g r '' S) (g r '' P) (g r '' F)
  zero : ∀ z, g 0 z = z
  continuous : Continuous fun p : ℝ × M => g p.1 p.2
  eq_self : ∀ u, ∀ z ∉ K, g u z = z
  eq_or_lt : ∀ z u₁ u₂, 0 ≤ u₁ → u₁ < u₂ → u₂ ≤ r → g u₁ z = g u₂ z ∨ C.lt ⊤ (g u₁ z) (g u₂ z)
  track : ∀ a ∈ S, ∀ a' ∈ S, ∀ u ∈ Icc 0 r, ∀ u' ∈ Icc 0 r, g u a = g u' a' →
    a = a' ∧ (u = u' ∨ ℓ a = 0)
  speed_nonneg : ∀ z, 0 ≤ ℓ z
  continuousOn_speed : ContinuousOn ℓ S
  speed_zero : ∀ a ∈ S, ℓ a = 0 → ∀ u ∈ Icc 0 r, g u a = a

namespace IsPushStep

variable {C : Causal.Causality M} {S P F K : Set M} {r : ℝ} {g : ℝ → M ≃ₜ M} {ℓ : M → ℝ}

theorem image_union (h : IsPushStep C S P F K r g ℓ) (u : ℝ) : g u '' (P ∪ S ∪ F) = P ∪ S ∪ F :=
  image_eq_of_eq_self _ h.subset (h.eq_self u)

theorem image_union' (h : IsPushStep C S P F K r g ℓ) (u : ℝ) :
    g u '' P ∪ g u '' S ∪ g u '' F = P ∪ S ∪ F := by
  rw [← Set.image_union, ← Set.image_union, h.image_union]

theorem eq_or_lt_push (h : IsPushStep C S P F K r g ℓ) (z : M) {u : ℝ} (hu : u ∈ Icc 0 r) :
    g u z = z ∨ C.lt ⊤ z (g u z) := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · exact Or.inl (h.zero z)
  · rcases h.eq_or_lt z 0 u le_rfl hu0 hu.2 with e | e
    · rw [h.zero] at e; exact Or.inl e.symm
    · rw [h.zero] at e; exact Or.inr e

theorem le_push (h : IsPushStep C S P F K r g ℓ) (z : M) {u : ℝ} (hu : u ∈ Icc 0 r) :
    C.le ⊤ z (g u z) := by
  rcases h.eq_or_lt_push z hu with e | e
  · rw [e]; exact C.le_refl trivial
  · exact C.le_of_lt e

/-- **The push moves the points of positive speed** strictly to the future. -/
theorem lt_push (h : IsPushStep C S P F K r g ℓ) {a : M} (ha : a ∈ S) (hℓ : ℓ a ≠ 0) {u : ℝ}
    (hu : u ∈ Icc 0 r) (hu0 : u ≠ 0) : C.lt ⊤ a (g u a) := by
  refine (h.eq_or_lt_push a hu).resolve_left fun e => ?_
  have := h.track a ha a ha u hu 0 ⟨le_rfl, h.pos.le⟩ (by rw [e, h.zero])
  exact this.2.elim hu0 hℓ

/-- What is above the pushed surface is above the first one. -/
theorem image_future_subset (h : IsPushStep C S P F K r g ℓ) : g r '' F ⊆ F := by
  rintro _ ⟨z, hz, rfl⟩
  rcases h.sided.future z _ (h.le_push z ⟨h.pos.le, le_rfl⟩) (Or.inr hz) with e | e
  · rw [e]; exact hz
  · exact e

theorem image_surface_subset (h : IsPushStep C S P F K r g ℓ) : g r '' S ⊆ S ∪ F := by
  rintro _ ⟨z, hz, rfl⟩
  exact h.sided.le_mem (h.le_push z ⟨h.pos.le, le_rfl⟩) (Or.inl hz)

/-- What is below the first surface is below the pushed one. -/
theorem past_subset_image (h : IsPushStep C S P F K r g ℓ) : P ⊆ g r '' P := by
  intro w hw
  have hw' : w ∈ g r '' P ∪ g r '' S ∪ g r '' F := by
    rw [h.image_union']; exact Or.inl (Or.inl hw)
  rcases hw' with (h' | h') | h'
  · exact h'
  · exact absurd hw fun hP => (h.image_surface_subset h').elim
      (disjoint_left.1 h.sided.disjoint_past hP) (disjoint_left.1 h.sided.disjoint hP)
  · exact absurd (h.image_future_subset h') (disjoint_left.1 h.sided.disjoint hw)

theorem surface_subset_image (h : IsPushStep C S P F K r g ℓ) : S ⊆ g r '' S ∪ g r '' P := by
  intro w hw
  have hw' : w ∈ g r '' P ∪ g r '' S ∪ g r '' F := by
    rw [h.image_union']; exact Or.inl (Or.inr hw)
  rcases hw' with (h' | h') | h'
  · exact Or.inr h'
  · exact Or.inl h'
  · exact absurd (h.image_future_subset h') (disjoint_left.1 h.sided.disjoint_future hw)

/-- **The points between the two surfaces are on the tracks of the points of `S`.** -/
theorem exists_track [T2Space M] (h : IsPushStep C S P F K r g ℓ) {w : M} (h1 : w ∈ S ∪ F)
    (h2 : w ∈ g r '' S ∪ g r '' P) : ∃ a ∈ S, ∃ u ∈ Icc 0 r, g u a = w := by
  have hr : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, h.pos.le⟩
  have hr' : r ∈ Icc 0 r := ⟨h.pos.le, le_rfl⟩
  by_cases hwK : w ∈ K
  swap
  · refine ⟨w, h.sided.mem_inter h1 ?_, 0, hr, h.zero w⟩
    rcases h2 with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ <;>
    · have : z = w := (g r).injective (by rw [e, h.eq_self r w hwK])
      subst this
      first | exact Or.inl hz | exact Or.inr hz
  have hKW : ∀ u z, g u z = w → z ∈ K := fun u z hz => by
    by_contra hn
    rw [h.eq_self u z hn] at hz
    exact hn (hz ▸ hwK)
  have hcl : ∀ T : Set M, IsOpen T → IsClosed {u | u ∈ Icc 0 r ∧ ∃ z ∈ K ∩ Tᶜ, g u z = w} := by
    intro T hT
    have hc : IsCompact ((Icc 0 r ×ˢ (K ∩ Tᶜ)) ∩ {p : ℝ × M | g p.1 p.2 = w}) :=
      (isCompact_Icc.prod (h.isCompact.inter_right hT.isClosed_compl)).inter_right
        (isClosed_eq h.continuous continuous_const)
    convert (hc.image continuous_fst).isClosed using 1
    ext u
    constructor
    · rintro ⟨hu, z, hz, e⟩; exact ⟨(u, z), ⟨⟨hu, hz⟩, e⟩, rfl⟩
    · rintro ⟨⟨u', z⟩, ⟨⟨hu, hz⟩, e⟩, rfl⟩; exact ⟨hu, z, hz, e⟩
  have hex : ∀ u, ∃ z ∈ K, g u z = w := fun u =>
    ⟨(g u).symm w, hKW u _ ((g u).apply_symm_apply w), (g u).apply_symm_apply w⟩
  obtain ⟨u, hu, ⟨-, z, hz, e⟩, -, z', hz', e'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Icc (a := (0 : ℝ)) (b := r)) _ _
    (hcl P h.sided.isOpen_past) (hcl F h.sided.isOpen_future)
    (fun u hu => by
      obtain ⟨z, hz, e⟩ := hex u
      by_cases hP : z ∈ P
      · exact Or.inr ⟨hu, z, ⟨hz, disjoint_left.1 h.sided.disjoint hP⟩, e⟩
      · exact Or.inl ⟨hu, z, ⟨hz, hP⟩, e⟩)
    ⟨0, hr, hr, w, ⟨hwK, (h.sided.mem_iff_notMem_past (h.subset hwK)).1 h1⟩, h.zero w⟩
    ⟨r, hr', hr', by
      obtain ⟨z, hz, e⟩ := hex r
      refine ⟨z, ⟨hz, (h.sided.mem_iff_notMem_future (h.subset hz)).1 ?_⟩, e⟩
      rcases h2 with ⟨y, hy, e2⟩ | ⟨y, hy, e2⟩ <;>
      · have : y = z := (g r).injective (by rw [e, e2])
        subst this
        first | exact Or.inl hy | exact Or.inr hy⟩
  obtain rfl : z = z' := (g u).injective (e.trans e'.symm)
  have hzW := h.subset hz.1
  exact ⟨z, h.sided.mem_inter ((h.sided.mem_iff_notMem_past hzW).2 hz.2)
    ((h.sided.mem_iff_notMem_future hzW).2 hz'.2), u, hu, e⟩

/-- **The sides stay the chronological future and past.** -/
theorem image_eq_Iplus (h : IsPushStep C S P F K r g ℓ) (hC : C.CausallyArcConnected)
    (hF : F = C.Iplus ⊤ S) : g r '' F = C.Iplus ⊤ (g r '' S) := by
  apply Subset.antisymm
  · intro b hb
    obtain ⟨a, ha, hab⟩ : b ∈ C.Iplus ⊤ S := hF ▸ h.image_future_subset hb
    obtain ⟨c, hc, -, hcb⟩ := h.sided_push.exists_crossing hC hab (h.surface_subset_image ha) hb
      fun c hac _ => by
        rw [h.image_union']
        exact (h.sided.le_mem hac (Or.inl ha)).elim (fun h => Or.inl (Or.inr h)) Or.inr
    exact ⟨c, hc, hcb⟩
  · rintro b ⟨a, ha, hab⟩
    exact h.sided_push.mem_future_of_lt hab (Or.inl ha)

theorem image_eq_Iminus [T2Space M] (h : IsPushStep C S P F K r g ℓ)
    (hP : P = C.Iminus ⊤ S) : g r '' P = C.Iminus ⊤ (g r '' S) := by
  apply Subset.antisymm
  · intro b hb
    have hbW : b ∈ P ∪ S ∪ F := by rw [← h.image_union']; exact Or.inl (Or.inl hb)
    by_cases hbP : b ∈ P
    · obtain ⟨a, ha, hba⟩ : b ∈ C.Iminus ⊤ S := hP ▸ hbP
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      rcases h.eq_or_lt_push a ⟨h.pos.le, le_rfl⟩ with e | e
      · rwa [e]
      · exact C.lt_trans hba e
    · obtain ⟨a, ha, u, hu, rfl⟩ := h.exists_track ((h.sided.mem_iff_notMem_past hbW).2 hbP) (Or.inr hb)
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      have hne : g u a ≠ g r a := fun e =>
        disjoint_left.1 h.sided_push.disjoint_past hb (e ▸ ⟨a, ha, rfl⟩)
      have hur : u < r := hu.2.lt_of_ne fun e => hne (by rw [e])
      exact (h.eq_or_lt a u r hu.1 hur le_rfl).resolve_left hne
  · rintro b ⟨a, ha, hab⟩
    exact h.sided_push.mem_past_of_lt hab (Or.inl ha)

/-- **The track of the points of `S`, by displacement**: `(a, s) ↦ g (s / ℓ a) a`, so that the time `u`
is the displacement `u ℓ(a)`; at speed `0` it is the point itself. -/
def trackMap (g : ℝ → M ≃ₜ M) (ℓ : M → ℝ) (p : M × ℝ) : M := g (p.2 / ℓ p.1) p.1

/-- The domain of `trackMap`. -/
def trackDom (S : Set M) (L : M → ℝ) : Set (M × ℝ) := {p | p.1 ∈ S ∧ 0 ≤ p.2 ∧ p.2 ≤ L p.1}

theorem trackMap_mul (h : IsPushStep C S P F K r g ℓ) {a : M} (ha : a ∈ S) {u : ℝ}
    (hu : u ∈ Icc 0 r) : trackMap g ℓ (a, u * ℓ a) = g u a := by
  by_cases hℓ : ℓ a = 0
  · rw [trackMap, h.speed_zero a ha hℓ u hu]
    simp only [hℓ, mul_zero, div_zero, h.zero]
  · simp only [trackMap, mul_div_cancel_right₀ _ hℓ]

theorem exists_time (h : IsPushStep C S P F K r g ℓ) {p : M × ℝ}
    (hp : p ∈ trackDom S fun a => r * ℓ a) : ∃ u ∈ Icc 0 r, p.2 = u * ℓ p.1 := by
  obtain ⟨-, h0, h1⟩ := hp
  rcases (h.speed_nonneg p.1).eq_or_lt with e | e
  · exact ⟨0, ⟨le_rfl, h.pos.le⟩, by simp only [← e, mul_zero] at h1 ⊢; exact le_antisymm h1 h0⟩
  · exact ⟨p.2 / ℓ p.1, ⟨div_nonneg h0 e.le, (div_le_iff₀ e).2 h1⟩, (div_mul_cancel₀ _ e.ne').symm⟩

theorem continuousOn_trackMap (h : IsPushStep C S P F K r g ℓ) :
    ContinuousOn (trackMap g ℓ) (trackDom S fun a => r * ℓ a) := by
  rintro ⟨a, s⟩ hp
  have hℓ : ContinuousWithinAt (fun p : M × ℝ => ℓ p.1) (trackDom S fun a => r * ℓ a) (a, s) :=
    ContinuousWithinAt.comp (t := S) (h.continuousOn_speed a hp.1) continuous_fst.continuousWithinAt
      fun p hp => hp.1
  by_cases h0 : ℓ a = 0
  · have hs : trackMap g ℓ (a, s) = a := by simp only [trackMap, h0, div_zero, h.zero]
    rw [ContinuousWithinAt, hs, _root_.tendsto_nhds]
    intro O hO haO
    have hev : ∀ᶠ b in 𝓝 a, ∀ u ∈ Icc 0 r, g u b ∈ O := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      refine (h.continuous.comp continuous_swap).continuousAt.eventually_mem (hO.mem_nhds ?_)
      show g u a ∈ O
      rwa [h.speed_zero a hp.1 h0 u hu]
    have hev' := (continuous_fst.tendsto (a, s)).eventually hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev', self_mem_nhdsWithin] with q hq hqD
    obtain ⟨u, hu, e⟩ := h.exists_time hqD
    show trackMap g ℓ q ∈ O
    rw [show q = (q.1, u * ℓ q.1) from Prod.ext rfl e, h.trackMap_mul hqD.1 hu]
    exact hq u hu
  · exact h.continuous.continuousAt.comp_continuousWithinAt
      ((continuous_snd.continuousWithinAt.div hℓ h0).prodMk continuous_fst.continuousWithinAt)

theorem injOn_trackMap (h : IsPushStep C S P F K r g ℓ) :
    InjOn (trackMap g ℓ) (trackDom S fun a => r * ℓ a) := by
  rintro ⟨a, s⟩ hp ⟨a', s'⟩ hp' he
  obtain ⟨u, hu, e⟩ := h.exists_time hp
  obtain ⟨u', hu', e'⟩ := h.exists_time hp'
  simp only at e e'
  subst e e'
  rw [h.trackMap_mul hp.1 hu, h.trackMap_mul hp'.1 hu'] at he
  obtain ⟨rfl, h1⟩ := h.track a hp.1 a' hp'.1 u hu u' hu' he
  rcases h1 with rfl | h1
  · rfl
  · simp only [h1, mul_zero]

theorem image_trackMap [T2Space M] (h : IsPushStep C S P F K r g ℓ) :
    trackMap g ℓ '' (trackDom S fun a => r * ℓ a) = (S ∪ F) ∩ (g r '' S ∪ g r '' P) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨a, s⟩, hp, rfl⟩
    obtain ⟨u, hu, e⟩ := h.exists_time hp
    simp only at e
    subst e
    rw [h.trackMap_mul hp.1 hu]
    refine ⟨h.sided.le_mem (h.le_push a hu) (Or.inl hp.1), ?_⟩
    refine h.sided_push.le_mem_past (b := g r a) ?_ (Or.inl ⟨a, hp.1, rfl⟩)
    rcases hu.2.eq_or_lt with rfl | hlt
    · exact C.le_refl trivial
    · rcases h.eq_or_lt a u r hu.1 hlt le_rfl with e | e
      · rw [e]; exact C.le_refl trivial
      · exact C.le_of_lt e
  · rintro w ⟨h1, h2⟩
    obtain ⟨a, ha, u, hu, rfl⟩ := h.exists_track h1 h2
    exact ⟨(a, u * ℓ a), ⟨ha, mul_nonneg hu.1 (h.speed_nonneg a),
      mul_le_mul_of_nonneg_right hu.2 (h.speed_nonneg a)⟩, h.trackMap_mul ha hu⟩

/-- Along a track the points are strictly ordered by the displacement. -/
theorem trackMap_lt (h : IsPushStep C S P F K r g ℓ) {a : M} {s s' : ℝ}
    (hs : (a, s) ∈ trackDom S fun a => r * ℓ a) (hs' : (a, s') ∈ trackDom S fun a => r * ℓ a)
    (hlt : s < s') : C.lt ⊤ (trackMap g ℓ (a, s)) (trackMap g ℓ (a, s')) := by
  obtain ⟨u, hu, e⟩ := h.exists_time hs
  obtain ⟨u', hu', e'⟩ := h.exists_time hs'
  simp only at e e'
  subst e e'
  have hu1 : u < u' := lt_of_mul_lt_mul_right hlt (h.speed_nonneg a)
  have := h.eq_or_lt a u u' hu.1 hu1 hu'.2
  rw [← h.trackMap_mul hs.1 hu, ← h.trackMap_mul hs.1 hu'] at this
  exact this.resolve_left fun e => hlt.ne (congrArg Prod.snd (h.injOn_trackMap hs hs' e))

end IsPushStep

/-! ## 3. A finite sequence of pushes, abstractly -/

/-- **The composition of the first `k` pushes** `g 0 (s 0)`, …, `g (k−1) (s (k−1))`, in this order. -/
def stack (g : ℕ → ℝ → M ≃ₜ M) (s : ℕ → ℝ) : ℕ → M ≃ₜ M
  | 0 => Homeomorph.refl M
  | k + 1 => (stack g s k).trans (g k (s k))

theorem stack_zero (g : ℕ → ℝ → M ≃ₜ M) (s : ℕ → ℝ) (z : M) : stack g s 0 z = z := rfl

theorem stack_succ (g : ℕ → ℝ → M ≃ₜ M) (s : ℕ → ℝ) (k : ℕ) (z : M) :
    stack g s (k + 1) z = g k (s k) (stack g s k z) := rfl

theorem image_stack_zero (g : ℕ → ℝ → M ≃ₜ M) (s : ℕ → ℝ) (T : Set M) : stack g s 0 '' T = T :=
  image_id T

theorem image_stack_succ (g : ℕ → ℝ → M ≃ₜ M) (s : ℕ → ℝ) (k : ℕ) (T : Set M) :
    stack g s (k + 1) '' T = g k (s k) '' (stack g s k '' T) := by
  rw [image_image]; rfl

theorem stack_congr {g : ℕ → ℝ → M ≃ₜ M} {s s' : ℕ → ℝ} {k : ℕ} (h : ∀ j < k, s j = s' j) :
    stack g s k = stack g s' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih fun j hj => h j (hj.trans k.lt_succ_self)
    simp only [stack, this, h k k.lt_succ_self]

/-- A point off the supports of the pushes `1, …, k` is reached by the composition of the pushes
`0, …, k` exactly from where the push `0` reaches it. -/
theorem stack_eq_iff_of_notMem {g : ℕ → ℝ → M ≃ₜ M} {s : ℕ → ℝ} {K : ℕ → Set M} {x : M} {k : ℕ}
    (h0 : ∀ j, 0 < j → j < k + 1 → ∀ u, ∀ z ∉ K j, g j u z = z)
    (hx : ∀ j, 0 < j → j < k + 1 → x ∉ K j) (z : M) :
    stack g s (k + 1) z = x ↔ g 0 (s 0) z = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (fun j h1 h2 => h0 j h1 (h2.trans (Nat.lt_succ_self _)))
      fun j h1 h2 => hx j h1 (h2.trans (Nat.lt_succ_self _)), stack_succ]
    have e := h0 (k + 1) (Nat.succ_pos _) (Nat.lt_succ_self _) (s (k + 1)) x
      (hx (k + 1) (Nat.succ_pos _) (Nat.lt_succ_self _))
    conv_lhs => rw [← e]
    exact (g (k + 1) (s (k + 1))).injective.eq_iff

/-- **A chain of `n` pushes** from the sided surface `(S, P, F)`: the push `k` is a push step from the
surface already pushed `k` times, with its sides pushed as well. -/
structure IsPushChain (C : Causal.Causality M) (S P F : Set M) (n : ℕ) (K : ℕ → Set M) (r : ℕ → ℝ)
    (g : ℕ → ℝ → M ≃ₜ M) (ℓ : ℕ → M → ℝ) : Prop where
  sided : IsSided C S P F
  step : ∀ k < n, IsPushStep C (stack g r k '' S) (stack g r k '' P) (stack g r k '' F) (K k) (r k)
    (g k) (ℓ k)

namespace IsPushChain

open IsPushStep (trackDom trackMap)

variable {C : Causal.Causality M} {S P F : Set M} {n : ℕ} {K : ℕ → Set M} {r : ℕ → ℝ}
  {g : ℕ → ℝ → M ≃ₜ M} {ℓ : ℕ → M → ℝ}

theorem mono (h : IsPushChain C S P F n K r g ℓ) {m : ℕ} (hm : m ≤ n) :
    IsPushChain C S P F m K r g ℓ := ⟨h.sided, fun k hk => h.step k (hk.trans_le hm)⟩

/-- **The sides of the `k`-th surface**: what is above it is the image of what is above `S`. -/
theorem sided_stack (h : IsPushChain C S P F n K r g ℓ) {k : ℕ} (hk : k ≤ n) :
    IsSided C (stack g r k '' S) (stack g r k '' P) (stack g r k '' F) := by
  cases k with
  | zero => simp only [image_stack_zero]; exact h.sided
  | succ k => simp only [image_stack_succ]; exact (h.step k hk).sided_push

/-- The union of a surface and its sides does not change. -/
theorem stack_union (h : IsPushChain C S P F n K r g ℓ) {k : ℕ} (hk : k ≤ n) :
    stack g r k '' P ∪ stack g r k '' S ∪ stack g r k '' F = P ∪ S ∪ F := by
  induction k with
  | zero => simp only [image_stack_zero]
  | succ k ih =>
    simp only [image_stack_succ]
    rw [(h.step k hk).image_union', ih (Nat.le_of_succ_le hk)]

/-- **What is above a later surface is above an earlier one.** -/
theorem future_anti (h : IsPushChain C S P F n K r g ℓ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    stack g r k '' F ⊆ stack g r j '' F := by
  induction k, hjk using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih =>
    rw [image_stack_succ]
    exact (h.step k hk).image_future_subset.trans (ih (Nat.le_of_succ_le hk))

/-- **What is below an earlier surface is below a later one.** -/
theorem past_mono (h : IsPushChain C S P F n K r g ℓ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    stack g r j '' P ⊆ stack g r k '' P := by
  induction k, hjk using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih =>
    rw [image_stack_succ]
    exact (ih (Nat.le_of_succ_le hk)).trans (h.step k hk).past_subset_image

/-- **A point goes to its chronological future or does not move**, from one stage to a later one. -/
theorem eq_or_lt_stack (h : IsPushChain C S P F n K r g ℓ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n)
    (z : M) : stack g r k z = stack g r j z ∨ C.lt ⊤ (stack g r j z) (stack g r k z) := by
  induction k, hjk using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ k _ ih =>
    have hs := h.step k hk
    rw [stack_succ]
    rcases hs.eq_or_lt_push (stack g r k z) ⟨hs.pos.le, le_rfl⟩ with e | e
    · rw [e]; exact ih (Nat.le_of_succ_le hk)
    · rcases ih (Nat.le_of_succ_le hk) with e' | e'
      · exact Or.inr (e' ▸ e)
      · exact Or.inr (C.lt_trans e' e)

theorem le_stack (h : IsPushChain C S P F n K r g ℓ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) (z : M) :
    C.le ⊤ (stack g r j z) (stack g r k z) := by
  rcases h.eq_or_lt_stack hjk hk z with e | e
  · rw [e]; exact C.le_refl trivial
  · exact C.le_of_lt e

theorem surface_subset (h : IsPushChain C S P F n K r g ℓ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    stack g r k '' S ⊆ stack g r j '' S ∪ stack g r j '' F := by
  rintro _ ⟨z, hz, rfl⟩
  exact (h.sided_stack (hjk.trans hk)).le_mem (h.le_stack hjk hk z) (Or.inl ⟨z, hz, rfl⟩)

theorem surface_subset' (h : IsPushChain C S P F n K r g ℓ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    stack g r j '' S ⊆ stack g r k '' S ∪ stack g r k '' P := by
  rintro _ ⟨z, hz, rfl⟩
  exact (h.sided_stack hk).le_mem_past (h.le_stack hjk hk z) (Or.inl ⟨z, hz, rfl⟩)

/-- **A point of `S` with a non-zero speed at some step moves**: the first such step moves it. -/
theorem lt_stack (h : IsPushChain C S P F n K r g ℓ) {z : M} (hz : z ∈ S) {k : ℕ} (hk : k < n)
    (hℓ : ℓ k z ≠ 0) : C.lt ⊤ z (stack g r n z) := by
  have hs := h.step k hk
  have h1 : C.lt ⊤ z (stack g r (k + 1) z) := by
    rcases h.eq_or_lt_stack (Nat.zero_le k) hk.le z with e | e
    · rw [stack_zero] at e
      rw [stack_succ, e]
      exact hs.lt_push ⟨z, hz, e⟩ hℓ ⟨hs.pos.le, le_rfl⟩ hs.pos.ne'
    · rcases h.eq_or_lt_stack k.le_succ hk z with e' | e'
      · rw [e']; exact e
      · exact C.lt_trans e e'
  rcases h.eq_or_lt_stack hk le_rfl z with e | e
  · rw [e]; exact h1
  · exact C.lt_trans h1 e

/-- **The sides are the chronological future and past of each surface.** -/
theorem image_eq_Iplus (h : IsPushChain C S P F n K r g ℓ) (hC : C.CausallyArcConnected)
    (hF : F = C.Iplus ⊤ S) {k : ℕ} (hk : k ≤ n) :
    stack g r k '' F = C.Iplus ⊤ (stack g r k '' S) := by
  induction k with
  | zero => simpa only [image_stack_zero] using hF
  | succ k ih =>
    simp only [image_stack_succ]
    exact (h.step k hk).image_eq_Iplus hC (ih (Nat.le_of_succ_le hk))

theorem image_eq_Iminus [T2Space M] (h : IsPushChain C S P F n K r g ℓ)
    (hP : P = C.Iminus ⊤ S) {k : ℕ} (hk : k ≤ n) :
    stack g r k '' P = C.Iminus ⊤ (stack g r k '' S) := by
  induction k with
  | zero => simpa only [image_stack_zero] using hP
  | succ k ih =>
    simp only [image_stack_succ]
    exact (h.step k hk).image_eq_Iminus (ih (Nat.le_of_succ_le hk))

/-- Off the supports nothing moves. -/
theorem stack_eq_self (h : IsPushChain C S P F n K r g ℓ) {k : ℕ} (hk : k ≤ n) {z : M}
    (hz : ∀ j < n, z ∉ K j) : stack g r k z = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stack_succ, ih (Nat.le_of_succ_le hk), (h.step k hk).eq_self _ z (hz k hk)]

/-- **The closed region between `S` and the `n`-th surface.** -/
def region (S P F : Set M) (H : M ≃ₜ M) : Set M := (S ∪ F) ∩ (H '' S ∪ H '' P)

theorem subset_region (h : IsPushChain C S P F n K r g ℓ) : S ⊆ region S P F (stack g r n) :=
  fun z hz => ⟨Or.inl hz, by
    have := h.surface_subset' (Nat.zero_le n) le_rfl
    rw [image_stack_zero] at this
    exact this hz⟩

theorem image_subset_region (h : IsPushChain C S P F n K r g ℓ) :
    stack g r n '' S ⊆ region S P F (stack g r n) :=
  fun z hz => ⟨by
    have := h.surface_subset (Nat.zero_le n) le_rfl
    simp only [image_stack_zero] at this
    exact this hz, Or.inl hz⟩

/-- The region lies in `S` and the supports. -/
theorem region_subset (h : IsPushChain C S P F n K r g ℓ) :
    region S P F (stack g r n) ⊆ S ∪ ⋃ k < n, K k := by
  rintro w ⟨h1, h2⟩
  by_cases hw : ∃ k < n, w ∈ K k
  · obtain ⟨k, hk, hw⟩ := hw
    exact Or.inr (mem_iUnion₂.2 ⟨k, hk, hw⟩)
  push Not at hw
  have e := h.stack_eq_self le_rfl hw
  refine Or.inl (h.sided.mem_inter h1 ?_)
  rcases h2 with ⟨z, hz, e'⟩ | ⟨z, hz, e'⟩ <;>
  · obtain rfl : z = w := (stack g r n).injective (e'.trans e.symm)
    first | exact Or.inl hz | exact Or.inr hz

/-- **The region is compact when `S` is.** -/
theorem isCompact_region [T2Space M] (h : IsPushChain C S P F n K r g ℓ) (hS : IsCompact S) :
    IsCompact (region S P F (stack g r n)) := by
  set Q : Set M := ⋃ k < n, K k with hQ
  have hQc : IsCompact Q := (finite_lt_nat n).isCompact_biUnion fun k hk => (h.step k hk).isCompact
  have hQW : Q ⊆ P ∪ S ∪ F := iUnion₂_subset fun k hk => by
    rw [← h.stack_union hk.le]; exact (h.step k hk).subset
  have hsn := h.sided_stack le_rfl
  have e : region S P F (stack g r n) = S ∪ Q ∩ (P ∪ stack g r n '' F)ᶜ := by
    apply Subset.antisymm
    · intro w hw
      refine (h.region_subset hw).imp_right fun hwQ => ⟨hwQ, ?_⟩
      have hwW := hQW hwQ
      rintro (h' | h')
      · exact (h.sided.mem_iff_notMem_past hwW).1 hw.1 h'
      · exact (hsn.mem_iff_notMem_future (by rw [h.stack_union le_rfl]; exact hwW)).1 hw.2 h'
    · rintro w (hw | ⟨hwQ, hw⟩)
      · exact h.subset_region hw
      · have hwW := hQW hwQ
        exact ⟨(h.sided.mem_iff_notMem_past hwW).2 fun h' => hw (Or.inl h'),
          (hsn.mem_iff_notMem_future (by rw [h.stack_union le_rfl]; exact hwW)).2
            fun h' => hw (Or.inr h')⟩
  rw [e]
  exact hS.union (hQc.inter_right (h.sided.isOpen_past.union hsn.isOpen_future).isClosed_compl)

/-- **What is causally between a point of `S` and a point of the `n`-th surface is in the region.** -/
theorem mem_region_of_le (h : IsPushChain C S P F n K r g ℓ) {a w b : M} (ha : a ∈ S)
    (hb : b ∈ stack g r n '' S) (haw : C.le ⊤ a w) (hwb : C.le ⊤ w b) :
    w ∈ region S P F (stack g r n) :=
  ⟨h.sided.le_mem haw (Or.inl ha), (h.sided_stack le_rfl).le_mem_past hwb (Or.inl hb)⟩

/-- **The region by accumulated displacement**: there is a length `L ≥ 0`, continuous on `S`, and
`Φ`, continuous on `{(z, s) | z ∈ S, 0 ≤ s ≤ L z}`, injective, onto the region, with `Φ(z, 0) = z`,
`Φ(z, L z)` the image of `z`, strictly chronological in `s`; `L z > 0` as soon as `z` moves. No
compactness of `S`. -/
theorem exists_tracks [T2Space M] (h : IsPushChain C S P F n K r g ℓ) :
    ∃ (L : M → ℝ) (Φ : M × ℝ → M), ContinuousOn L S ∧ (∀ z ∈ S, 0 ≤ L z) ∧
      ContinuousOn Φ (trackDom S L) ∧ InjOn Φ (trackDom S L) ∧
      Φ '' trackDom S L = region S P F (stack g r n) ∧ (∀ z ∈ S, Φ (z, 0) = z) ∧
      (∀ z ∈ S, Φ (z, L z) = stack g r n z) ∧
      ∀ z ∈ S, ∀ s s', 0 ≤ s → s < s' → s' ≤ L z → C.lt ⊤ (Φ (z, s)) (Φ (z, s')) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, Prod.fst, continuousOn_const, fun _ _ => le_rfl, continuous_fst.continuousOn,
      ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun z _ s s' h1 h2 h3 => absurd h3 (by linarith)⟩
    · rintro ⟨z, s⟩ ⟨-, h1, h2⟩ ⟨z', s'⟩ ⟨-, h1', h2'⟩ e
      exact Prod.ext e (by simp only at h1 h2 h1' h2' ⊢; linarith)
    · simp only [region, image_stack_zero]
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩; exact ⟨Or.inl hp.1, Or.inl hp.1⟩
      · rintro w ⟨h1, h2⟩
        exact ⟨(w, 0), ⟨h.sided.mem_inter h1 h2, le_rfl, le_rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨L, Φ, hL, hL0, hΦ, hinj, himg, h0, h1, hlt⟩ := ih (h.mono n.le_succ)
    have hs := h.step n n.lt_succ_self
    set H := stack g r n with hH
    set ψ := trackMap (g n) (ℓ n) with hψ
    have hHS : ∀ z ∈ S, H z ∈ H '' S := fun z hz => ⟨z, hz, rfl⟩
    have hsp : ∀ z, 0 ≤ r n * ℓ n (H z) := fun z => mul_nonneg hs.pos.le (hs.speed_nonneg _)
    have hψ0 : ∀ z ∈ S, ψ (H z, 0) = H z := fun z hz => by
      have := hs.trackMap_mul (hHS z hz) ⟨le_rfl, hs.pos.le⟩
      rwa [zero_mul, hs.zero] at this
    have hψ1 : ∀ z ∈ S, ψ (H z, r n * ℓ n (H z)) = g n (r n) (H z) := fun z hz =>
      hs.trackMap_mul (hHS z hz) ⟨hs.pos.le, le_rfl⟩
    set L' : M → ℝ := fun z => L z + r n * ℓ n (H z) with hL'
    set Φ' : M × ℝ → M := fun p => if p.2 ≤ L p.1 then Φ p else ψ (H p.1, p.2 - L p.1) with hΦ'
    have hlow : ∀ p : M × ℝ, p.2 ≤ L p.1 → Φ' p = Φ p := fun p hp => if_pos hp
    have hhigh : ∀ p : M × ℝ, p.1 ∈ S → L p.1 ≤ p.2 → Φ' p = ψ (H p.1, p.2 - L p.1) := by
      intro p hpS hp
      by_cases hp' : p.2 ≤ L p.1
      · have e : p.2 = L p.1 := le_antisymm hp' hp
        rw [hlow p hp', e, sub_self, hψ0 _ hpS, ← h1 _ hpS, ← e]
      · exact if_neg hp'
    have hstepD : ∀ p : M × ℝ, p ∈ trackDom S L' → L p.1 ≤ p.2 →
        (H p.1, p.2 - L p.1) ∈ trackDom (H '' S) fun a => r n * ℓ n a := by
      rintro p ⟨hpS, -, hp⟩ hp'
      exact ⟨hHS _ hpS, by simp only; linarith, by simp only [hL'] at hp ⊢; linarith⟩
    have hL'c : ContinuousOn L' S := hL.add (continuousOn_const.mul
      (hs.continuousOn_speed.comp H.continuous.continuousOn fun z hz => hHS z hz))
    refine ⟨L', Φ', hL'c, fun z hz => add_nonneg (hL0 z hz) (hsp z), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- continuity
      rw [continuousOn_iff_continuous_restrict]
      have hLr : Continuous fun p : trackDom S L' => L p.1.1 :=
        hL.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p => p.2.1
      have hsr : Continuous fun p : trackDom S L' => p.1.2 := continuous_snd.comp continuous_subtype_val
      have hfr : Continuous fun p : trackDom S L' => p.1.1 := continuous_fst.comp continuous_subtype_val
      have c1 : Continuous fun p : trackDom S L' => Φ (p.1.1, min p.1.2 (L p.1.1)) :=
        hΦ.comp_continuous (hfr.prodMk (hsr.min hLr)) fun p =>
          ⟨p.2.1, le_min p.2.2.1 (hL0 _ p.2.1), min_le_right _ _⟩
      have c2 : Continuous fun p : trackDom S L' => ψ (H p.1.1, max p.1.2 (L p.1.1) - L p.1.1) :=
        hs.continuousOn_trackMap.comp_continuous
          ((H.continuous.comp hfr).prodMk ((hsr.max hLr).sub hLr)) fun p =>
            ⟨hHS _ p.2.1, sub_nonneg.2 (le_max_right _ _), by
              have := p.2.2.2
              simp only [hL'] at this ⊢
              have := hsp p.1.1
              rw [sub_le_iff_le_add]
              exact max_le (by linarith) (by linarith)⟩
      have := c1.if_le c2 hsr hLr fun p hp => by
        rw [hp, min_self, max_self, sub_self, hψ0 _ p.2.1, h1 _ p.2.1]
      refine this.congr fun p => ?_
      simp only [restrict_apply, hΦ']
      by_cases hp : p.1.2 ≤ L p.1.1
      · rw [if_pos hp, if_pos hp, min_eq_left hp]
      · rw [if_neg hp, if_neg hp, max_eq_left (not_le.1 hp).le]
    · -- injectivity
      have hmix : ∀ p ∈ trackDom S L', ∀ p' ∈ trackDom S L', p.2 ≤ L p.1 → L p'.1 < p'.2 →
          Φ' p ≠ Φ' p' := by
        intro p hp p' hp' hle hgt he
        rw [hlow p hle, hhigh p' hp'.1 hgt.le] at he
        have m1 : Φ p ∈ region S P F H := himg ▸ ⟨p, ⟨hp.1, hp.2.1, hle⟩, rfl⟩
        have m2 := hstepD p' hp' hgt.le
        have m3 : ψ (H p'.1, p'.2 - L p'.1) ∈ H '' S ∪ H '' F := (hs.image_trackMap ▸
          mem_image_of_mem _ m2 : _ ∈ (H '' S ∪ H '' F) ∩ _).1
        have m4 : Φ p ∈ H '' S := hs.sided.mem_inter (he ▸ m3) m1.2
        have m5 : C.lt ⊤ (H p'.1) (Φ p) := by
          have := hs.trackMap_lt (a := H p'.1) (s := 0) (s' := p'.2 - L p'.1)
            ⟨hHS _ hp'.1, le_rfl, hsp _⟩ m2 (sub_pos.2 hgt)
          rw [he]
          rwa [← hψ, hψ0 _ hp'.1] at this
        exact hs.sided.isAchronal _ (hHS _ hp'.1) _ m4 m5
      intro p hp p' hp' he
      rcases le_or_gt p.2 (L p.1) with hle | hgt <;> rcases le_or_gt p'.2 (L p'.1) with hle' | hgt'
      · rw [hlow p hle, hlow p' hle'] at he
        exact hinj ⟨hp.1, hp.2.1, hle⟩ ⟨hp'.1, hp'.2.1, hle'⟩ he
      · exact absurd he (hmix p hp p' hp' hle hgt')
      · exact absurd he.symm (hmix p' hp' p hp hle' hgt)
      · rw [hhigh p hp.1 hgt.le, hhigh p' hp'.1 hgt'.le] at he
        have e := hs.injOn_trackMap (hstepD p hp hgt.le) (hstepD p' hp' hgt'.le) he
        have e1 : p.1 = p'.1 := H.injective (congrArg Prod.fst e)
        have e2 := congrArg Prod.snd e
        simp only [e1] at e2
        exact Prod.ext e1 (by linarith)
    · -- the image
      have hr1 : region S P F H ⊆ region S P F (stack g r (n + 1)) := fun w hw =>
        ⟨hw.1, by
          rcases hw.2 with h' | h'
          · exact h.surface_subset' n.le_succ le_rfl h'
          · exact Or.inr (h.past_mono n.le_succ le_rfl h')⟩
      have hr2 : (H '' S ∪ H '' F) ∩ (g n (r n) '' (H '' S) ∪ g n (r n) '' (H '' P)) ⊆
          region S P F (stack g r (n + 1)) := by
        rintro w ⟨hw, hw'⟩
        refine ⟨?_, by simpa only [image_stack_succ] using hw'⟩
        have a1 := h.surface_subset (Nat.zero_le n) n.le_succ
        have a2 := h.future_anti (Nat.zero_le n) n.le_succ
        simp only [image_stack_zero] at a1 a2
        exact hw.elim (fun h => a1 h) fun h => Or.inr (a2 h)
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        rcases le_total p.2 (L p.1) with hle | hge
        · rw [hlow p hle]
          exact hr1 (himg ▸ ⟨p, ⟨hp.1, hp.2.1, hle⟩, rfl⟩)
        · rw [hhigh p hp.1 hge]
          exact hr2 (hs.image_trackMap ▸ mem_image_of_mem _ (hstepD p hp hge))
      · intro w hw
        have hwW : w ∈ H '' P ∪ H '' S ∪ H '' F := by
          rw [h.stack_union n.le_succ]
          exact hw.1.elim (fun h => Or.inl (Or.inr h)) Or.inr
        by_cases hwF : w ∈ H '' F
        · have : w ∈ ψ '' trackDom (H '' S) fun a => r n * ℓ n a := by
            rw [hψ, hs.image_trackMap]
            exact ⟨Or.inr hwF, by simpa only [image_stack_succ] using hw.2⟩
          obtain ⟨⟨_, s⟩, ⟨⟨z, hz, rfl⟩, hs0, hs1⟩, rfl⟩ := this
          simp only at hs0 hs1
          refine ⟨(z, L z + s), ⟨hz, add_nonneg (hL0 z hz) hs0, by simp only [hL']; linarith⟩, ?_⟩
          rw [hhigh _ hz (by simp only; linarith)]
          simp only [add_sub_cancel_left]
        · have : w ∈ region S P F H := ⟨hw.1, (hs.sided.mem_iff_notMem_future hwW).2 hwF⟩
          rw [← himg] at this
          obtain ⟨p, hp, rfl⟩ := this
          exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans (by simp only [hL']; linarith [hsp p.1])⟩, hlow p hp.2.2⟩
    · intro z hz
      rw [hlow (z, 0) (hL0 z hz), h0 z hz]
    · intro z hz
      rw [hhigh (z, L' z) hz (by simp only [hL']; linarith [hsp z])]
      simp only [hL', add_sub_cancel_left]
      rw [hψ1 z hz]; rfl
    · intro z hz s s' hs0 hss hs'
      have hd : ∀ t, L z ≤ t → t ≤ L' z → (H z, t - L z) ∈ trackDom (H '' S) fun a => r n * ℓ n a :=
        fun t ht ht' => hstepD (z, t) ⟨hz, (hL0 z hz).trans ht, ht'⟩ ht
      have hup : ∀ t t', L z ≤ t → t < t' → t' ≤ L' z → C.lt ⊤ (Φ' (z, t)) (Φ' (z, t')) := by
        intro t t' h1 h2 h3
        rw [hhigh (z, t) hz h1, hhigh (z, t') hz (h1.trans h2.le)]
        exact hs.trackMap_lt (hd t h1 (h2.le.trans h3)) (hd t' (h1.trans h2.le) h3)
          (sub_lt_sub_right h2 _)
      have hdn : ∀ t t', 0 ≤ t → t < t' → t' ≤ L z → C.lt ⊤ (Φ' (z, t)) (Φ' (z, t')) := by
        intro t t' h1 h2 h3
        rw [hlow (z, t) (h2.le.trans h3), hlow (z, t') h3]
        exact hlt z hz t t' h1 h2 h3
      rcases le_or_gt s' (L z) with h2 | h2
      · exact hdn s s' hs0 hss h2
      · rcases lt_or_ge s (L z) with h3 | h3
        · exact C.lt_trans (hdn s (L z) hs0 h3 le_rfl) (hup (L z) s' le_rfl h2 hs')
        · exact hup s s' h3 hss hs'

/-! ## 4. The slab between a chain to the future and a chain to the past -/

variable {n' : ℕ} {K' : ℕ → Set M} {r' : ℕ → ℝ} {g' : ℕ → ℝ → M ≃ₜ M} {ℓ' : ℕ → M → ℝ}

/-- **The open slab** between the last surfaces of a chain `h` to the future and of a chain `h'` to the
past: what is above the one and below the other. -/
def slab (P F : Set M) (H H' : M ≃ₜ M) : Set M := H' '' F ∩ H '' P

/-- **Coordinates on the closed slab**: `Θ` continuous on `S × [−1, 1]`, injective, onto the closed
regions, `S × ]−1, 1[` onto the open slab, `Θ(z, 0) = z`, `Θ(z, ±1)` the two images of `z`, strictly
chronological along `[−1, 1]`. Every point of `S` is moved by both chains. -/
theorem exists_slabMap [T2Space M] (h : IsPushChain C S P F n K r g ℓ)
    (h' : IsPushChain C.dual S F P n' K' r' g' ℓ') (hm : ∀ z ∈ S, ∃ k < n, ℓ k z ≠ 0)
    (hm' : ∀ z ∈ S, ∃ k < n', ℓ' k z ≠ 0) :
    ∃ Θ : M × ℝ → M, ContinuousOn Θ (S ×ˢ Icc (-1) 1) ∧ InjOn Θ (S ×ˢ Icc (-1) 1) ∧
      Θ '' (S ×ˢ Icc (-1) 1) = region S P F (stack g r n) ∪ region S F P (stack g' r' n') ∧
      Θ '' (S ×ˢ Ioo (-1) 1) = slab P F (stack g r n) (stack g' r' n') ∧
      (∀ z ∈ S, Θ (z, 0) = z) ∧ (∀ z ∈ S, Θ (z, 1) = stack g r n z) ∧
      (∀ z ∈ S, Θ (z, -1) = stack g' r' n' z) ∧
      ∀ z ∈ S, ∀ s s', -1 ≤ s → s < s' → s' ≤ 1 → C.lt ⊤ (Θ (z, s)) (Θ (z, s')) := by
  obtain ⟨L, Φ, hL, hL0, hΦ, hinj, himg, h0, h1, hlt⟩ := h.exists_tracks
  obtain ⟨L', Φ', hL', hL0', hΦ', hinj', himg', h0', h1', hlt'⟩ := h'.exists_tracks
  have hpos : ∀ z ∈ S, 0 < L z := fun z hz => (hL0 z hz).lt_of_ne fun e => by
    obtain ⟨k, hk, hℓ⟩ := hm z hz
    have a := h.lt_stack hz hk hℓ
    rw [← h1 z hz, ← e, h0 z hz] at a
    exact h.sided.isAchronal z hz z hz a
  have hpos' : ∀ z ∈ S, 0 < L' z := fun z hz => (hL0' z hz).lt_of_ne fun e => by
    obtain ⟨k, hk, hℓ⟩ := hm' z hz
    have a := h'.lt_stack hz hk hℓ
    rw [← h1' z hz, ← e, h0' z hz] at a
    exact h'.sided.isAchronal z hz z hz a
  set Θ : M × ℝ → M := fun p => if 0 ≤ p.2 then Φ (p.1, p.2 * L p.1) else Φ' (p.1, -p.2 * L' p.1)
    with hΘ
  have hup : ∀ p : M × ℝ, 0 ≤ p.2 → Θ p = Φ (p.1, p.2 * L p.1) := fun p hp => if_pos hp
  have hdn : ∀ p : M × ℝ, p.1 ∈ S → p.2 ≤ 0 → Θ p = Φ' (p.1, -p.2 * L' p.1) := by
    intro p hpS hp
    by_cases hp' : 0 ≤ p.2
    · have e : p.2 = 0 := le_antisymm hp hp'
      rw [hup p hp', e, neg_zero, zero_mul, zero_mul, h0 _ hpS, h0' _ hpS]
    · exact if_neg hp'
  have dup : ∀ p : M × ℝ, p.1 ∈ S → 0 ≤ p.2 → p.2 ≤ 1 → (p.1, p.2 * L p.1) ∈ trackDom S L :=
    fun p hp a b => ⟨hp, mul_nonneg a (hL0 _ hp), mul_le_of_le_one_left (hL0 _ hp) b⟩
  have ddn : ∀ p : M × ℝ, p.1 ∈ S → p.2 ≤ 0 → -1 ≤ p.2 → (p.1, -p.2 * L' p.1) ∈ trackDom S L' :=
    fun p hp a b => ⟨hp, mul_nonneg (by linarith) (hL0' _ hp),
      mul_le_of_le_one_left (hL0' _ hp) (by linarith)⟩
  have mup : ∀ p : M × ℝ, p.1 ∈ S → 0 ≤ p.2 → p.2 ≤ 1 → Θ p ∈ region S P F (stack g r n) :=
    fun p hp a b => by rw [hup p a, ← himg]; exact mem_image_of_mem _ (dup p hp a b)
  have mdn : ∀ p : M × ℝ, p.1 ∈ S → p.2 ≤ 0 → -1 ≤ p.2 → Θ p ∈ region S F P (stack g' r' n') :=
    fun p hp a b => by rw [hdn p hp a, ← himg']; exact mem_image_of_mem _ (ddn p hp a b)
  have e0 : ∀ z ∈ S, Θ (z, 0) = z := fun z hz => by rw [hup _ le_rfl, zero_mul, h0 z hz]
  have e1 : ∀ z ∈ S, Θ (z, 1) = stack g r n z := fun z hz => by
    rw [hup _ zero_le_one, one_mul, h1 z hz]
  have e2 : ∀ z ∈ S, Θ (z, -1) = stack g' r' n' z := fun z hz => by
    rw [hdn _ hz (by norm_num), neg_neg, one_mul, h1' z hz]
  have hmono : ∀ z ∈ S, ∀ s s', -1 ≤ s → s < s' → s' ≤ 1 → C.lt ⊤ (Θ (z, s)) (Θ (z, s')) := by
    intro z hz
    have a1 : ∀ s s', 0 ≤ s → s < s' → s' ≤ 1 → C.lt ⊤ (Θ (z, s)) (Θ (z, s')) := by
      intro s s' q1 q2 q3
      rw [hup _ q1, hup _ (q1.trans q2.le)]
      exact hlt z hz _ _ (mul_nonneg q1 (hL0 z hz)) (mul_lt_mul_of_pos_right q2 (hpos z hz))
        (mul_le_of_le_one_left (hL0 z hz) q3)
    have a2 : ∀ s s', -1 ≤ s → s < s' → s' ≤ 0 → C.lt ⊤ (Θ (z, s)) (Θ (z, s')) := by
      intro s s' q1 q2 q3
      rw [hdn _ hz (q2.le.trans q3), hdn _ hz q3]
      exact hlt' z hz _ _ (mul_nonneg (by simp only; linarith) (hL0' z hz))
        (mul_lt_mul_of_pos_right (by simp only; linarith) (hpos' z hz))
        (mul_le_of_le_one_left (hL0' z hz) (by simp only; linarith))
    intro s s' q1 q2 q3
    rcases le_or_gt 0 s with q | q
    · exact a1 s s' q q2 q3
    · rcases le_or_gt s' 0 with q' | q'
      · exact a2 s s' q1 q2 q'
      · exact C.lt_trans (a2 s 0 q1 q le_rfl) (a1 0 s' le_rfl q' q3)
  have hsn := h.sided_stack le_rfl
  have hsn' := h'.sided_stack le_rfl
  refine ⟨Θ, ?_, ?_, ?_, ?_, e0, e1, e2, hmono⟩
  · -- continuity
    rw [continuousOn_iff_continuous_restrict]
    set D : Set (M × ℝ) := S ×ˢ Icc (-1) 1 with hD
    have hsr : Continuous fun p : D => p.1.2 := continuous_snd.comp continuous_subtype_val
    have hfr : Continuous fun p : D => p.1.1 := continuous_fst.comp continuous_subtype_val
    have hLr : Continuous fun p : D => L p.1.1 := hL.comp_continuous hfr fun p => p.2.1
    have hLr' : Continuous fun p : D => L' p.1.1 := hL'.comp_continuous hfr fun p => p.2.1
    have c1 : Continuous fun p : D => Φ (p.1.1, max 0 p.1.2 * L p.1.1) :=
      hΦ.comp_continuous (hfr.prodMk ((continuous_const.max hsr).mul hLr)) fun p =>
        dup (p.1.1, max 0 p.1.2) p.2.1 (le_max_left _ _) (max_le zero_le_one p.2.2.2)
    have c2 : Continuous fun p : D => Φ' (p.1.1, -min 0 p.1.2 * L' p.1.1) :=
      hΦ'.comp_continuous (hfr.prodMk ((continuous_const.min hsr).neg.mul hLr')) fun p =>
        ddn (p.1.1, min 0 p.1.2) p.2.1 (min_le_left _ _) (le_min (by norm_num) p.2.2.1)
    have := c1.if_le c2 continuous_const hsr fun p hp => by
      rw [← hp, max_self, min_self, neg_zero, zero_mul, zero_mul, h0 _ p.2.1, h0' _ p.2.1]
    refine this.congr fun p => ?_
    simp only [restrict_apply, hΘ]
    by_cases hp : 0 ≤ p.1.2
    · rw [if_pos hp, if_pos hp, max_eq_right hp]
    · rw [if_neg hp, if_neg hp, min_eq_right (not_le.1 hp).le]
  · -- injectivity
    have hmix : ∀ p ∈ S ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ S ×ˢ Icc (-1 : ℝ) 1, 0 ≤ p.2 → p'.2 < 0 →
        Θ p ≠ Θ p' := by
      intro p hp p' hp' q q' he
      have m1 := mup p hp.1 q hp.2.2
      have m2 := mdn p' hp'.1 q'.le hp'.2.1
      have m3 : Θ p ∈ S := h.sided.mem_inter m1.1 (he ▸ m2.1)
      have m4 := hmono p'.1 hp'.1 p'.2 0 hp'.2.1 q' zero_le_one
      rw [e0 _ hp'.1, ← he] at m4
      exact h.sided.isAchronal _ m3 _ hp'.1 m4
    intro p hp p' hp' he
    rcases le_or_gt 0 p.2 with q | q <;> rcases le_or_gt 0 p'.2 with q' | q'
    · rw [hup p q, hup p' q'] at he
      have e := hinj (dup p hp.1 q hp.2.2) (dup p' hp'.1 q' hp'.2.2) he
      have e3 : p.1 = p'.1 := (Prod.mk.injEq .. ▸ e : _ ∧ _).1
      have e4 := congrArg Prod.snd e
      simp only [e3] at e4
      exact Prod.ext e3 (mul_right_cancel₀ (hpos _ hp'.1).ne' e4)
    · exact absurd he (hmix p hp p' hp' q q')
    · exact absurd he.symm (hmix p' hp' p hp q' q)
    · rw [hdn p hp.1 q.le, hdn p' hp'.1 q'.le] at he
      have e := hinj' (ddn p hp.1 q.le hp.2.1) (ddn p' hp'.1 q'.le hp'.2.1) he
      have e3 : p.1 = p'.1 := (Prod.mk.injEq .. ▸ e : _ ∧ _).1
      have e4 := congrArg Prod.snd e
      simp only [e3] at e4
      exact Prod.ext e3 (neg_injective (mul_right_cancel₀ (hpos' _ hp'.1).ne' e4))
  · -- the closed image
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rcases le_total 0 p.2 with q | q
      · exact Or.inl (mup p hp.1 q hp.2.2)
      · exact Or.inr (mdn p hp.1 q hp.2.1)
    · rintro w (hw | hw)
      · rw [← himg] at hw
        obtain ⟨⟨z, s⟩, ⟨hz, q1, q2⟩, rfl⟩ := hw
        simp only at hz q1 q2
        have q3 : 0 ≤ s / L z := div_nonneg q1 (hL0 z hz)
        refine ⟨(z, s / L z), ⟨hz, by linarith, (div_le_one (hpos z hz)).2 q2⟩, ?_⟩
        rw [hup _ q3]
        simp only [div_mul_cancel₀ _ (hpos z hz).ne']
      · rw [← himg'] at hw
        obtain ⟨⟨z, s⟩, ⟨hz, q1, q2⟩, rfl⟩ := hw
        simp only at hz q1 q2
        have q3 : 0 ≤ s / L' z := div_nonneg q1 (hL0' z hz)
        have q4 : s / L' z ≤ 1 := (div_le_one (hpos' z hz)).2 q2
        refine ⟨(z, -(s / L' z)), ⟨hz, by simp only; linarith, by simp only; linarith⟩, ?_⟩
        rw [hdn _ hz (by simp only; linarith)]
        simp only [neg_neg, div_mul_cancel₀ _ (hpos' z hz).ne']
  · -- the open image
    have key : ∀ z ∈ S, ∀ s ∈ Ioo (-1 : ℝ) 1, Θ (z, s) ∈ slab P F (stack g r n) (stack g' r' n') := by
      intro z hz s hs
      constructor
      · have := hmono z hz (-1) s le_rfl hs.1 hs.2.le
        rw [e2 z hz] at this
        exact hsn'.dual.mem_future_of_lt (C := C) this (Or.inl ⟨z, hz, rfl⟩)
      · have := hmono z hz s 1 hs.1.le hs.2 le_rfl
        rw [e1 z hz] at this
        exact hsn.mem_past_of_lt this (Or.inl ⟨z, hz, rfl⟩)
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact key p.1 hp.1 p.2 hp.2
    · rintro w ⟨hw', hw⟩
      have hwW : w ∈ P ∪ S ∪ F := by rw [← h.stack_union le_rfl]; exact Or.inl (Or.inl hw)
      have hwR : w ∈ Θ '' (S ×ˢ Icc (-1) 1) := by
        by_cases hwP : w ∈ P
        · have m : w ∈ region S F P (stack g' r' n') := ⟨Or.inr hwP, Or.inr hw'⟩
          rw [← himg'] at m
          obtain ⟨⟨z, s⟩, ⟨hz, q1, q2⟩, rfl⟩ := m
          simp only at hz q1 q2
          have q3 : 0 ≤ s / L' z := div_nonneg q1 (hL0' z hz)
          have q4 : s / L' z ≤ 1 := (div_le_one (hpos' z hz)).2 q2
          refine ⟨(z, -(s / L' z)), ⟨hz, by simp only; linarith, by simp only; linarith⟩, ?_⟩
          rw [hdn _ hz (by simp only; linarith)]
          simp only [neg_neg, div_mul_cancel₀ _ (hpos' z hz).ne']
        · have m : w ∈ region S P F (stack g r n) := ⟨(h.sided.mem_iff_notMem_past hwW).2 hwP, Or.inr hw⟩
          rw [← himg] at m
          obtain ⟨⟨z, s⟩, ⟨hz, q1, q2⟩, rfl⟩ := m
          simp only at hz q1 q2
          have q3 : 0 ≤ s / L z := div_nonneg q1 (hL0 z hz)
          refine ⟨(z, s / L z), ⟨hz, by linarith, (div_le_one (hpos z hz)).2 q2⟩, ?_⟩
          rw [hup _ q3]
          simp only [div_mul_cancel₀ _ (hpos z hz).ne']
      obtain ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩ := hwR
      refine ⟨(z, s), ⟨hz, hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, rfl⟩
      · rintro rfl
        rw [e2 z hz] at hw'
        exact disjoint_left.1 hsn'.disjoint_past hw' ⟨z, hz, rfl⟩
      · intro e
        simp only at e
        subst e
        rw [e1 z hz] at hw
        exact disjoint_left.1 hsn.disjoint_past hw ⟨z, hz, rfl⟩

/-- **The open slab is `S × ℝ`, and its frontier is the two surfaces**, for `S` compact. -/
theorem slab_homeomorph [T2Space M] (h : IsPushChain C S P F n K r g ℓ)
    (h' : IsPushChain C.dual S F P n' K' r' g' ℓ') (hS : IsCompact S)
    (hm : ∀ z ∈ S, ∃ k < n, ℓ k z ≠ 0) (hm' : ∀ z ∈ S, ∃ k < n', ℓ' k z ≠ 0) :
    (∃ Ψ : S × ℝ ≃ₜ slab P F (stack g r n) (stack g' r' n'), ∀ z : S, (Ψ (z, 0) : M) = z ∧
        ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
      closure (slab P F (stack g r n) (stack g' r' n')) =
        region S P F (stack g r n) ∪ region S F P (stack g' r' n') ∧
      frontier (slab P F (stack g r n) (stack g' r' n')) =
        stack g' r' n' '' S ∪ stack g r n '' S := by
  obtain ⟨Θ, hc, hinj, hI, hO, e0, e1, e2, hmono⟩ := h.exists_slabMap h' hm hm'
  have hsn := h.sided_stack le_rfl
  have hsn' := h'.sided_stack le_rfl
  have hopen : IsOpen (slab P F (stack g r n) (stack g' r' n')) :=
    hsn'.isOpen_past.inter hsn.isOpen_past
  have hsub : S ×ˢ Ioo (-1 : ℝ) 1 ⊆ S ×ˢ Icc (-1) 1 := prod_mono subset_rfl Ioo_subset_Icc_self
  have hcl : closure (slab P F (stack g r n) (stack g' r' n')) = Θ '' (S ×ˢ Icc (-1) 1) := by
    apply Subset.antisymm
    · refine closure_minimal ?_ ((hS.prod isCompact_Icc).image_of_continuousOn hc).isClosed
      rw [← hO]; exact image_mono hsub
    · rintro _ ⟨p, hp, rfl⟩
      rw [← hO]
      refine ((hc p hp).mono hsub).mem_closure_image ?_
      rw [closure_prod_eq, closure_Ioo (by norm_num)]
      exact ⟨subset_closure hp.1, hp.2⟩
  refine ⟨?_, hcl.trans hI, ?_⟩
  · haveI : CompactSpace S := isCompact_iff_compactSpace.1 hS
    have hb : ∀ x : ball (0 : ℝ) 1, -1 < (x : ℝ) ∧ (x : ℝ) < 1 := fun x => by
      have := x.2
      rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at this
    let j₀ : ball (0 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun x => ⟨x, (hb x).1.le, (hb x).2.le⟩
    let j : S × ball (0 : ℝ) 1 → S × Icc (-1 : ℝ) 1 := Prod.map id j₀
    let i : S × Icc (-1 : ℝ) 1 → M := fun p => Θ (p.1, p.2)
    have hi : IsClosedEmbedding i := by
      refine Continuous.isClosedEmbedding (hc.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩) ?_
      intro p p' he
      have := @hinj ((p.1 : M), (p.2 : ℝ)) ⟨p.1.2, p.2.2⟩ ((p'.1 : M), (p'.2 : ℝ))
        ⟨p'.1.2, p'.2.2⟩ he
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
    have hj₀ : IsEmbedding j₀ :=
      IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        IsEmbedding.subtypeVal
    have hj : IsEmbedding j := IsEmbedding.id.prodMap hj₀
    have hrange : range (i ∘ j) = slab P F (stack g r n) (stack g' r' n') := by
      rw [← hO]
      ext w
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨((p.1 : M), (p.2 : ℝ)), ⟨p.1.2, hb p.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, by
          rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact hp.2⟩), rfl⟩
    let Ψ : S × ℝ ≃ₜ slab P F (stack g r n) (stack g' r' n') :=
      ((Homeomorph.refl S).prodCongr Homeomorph.unitBall).trans
        ((hi.isEmbedding.comp hj).toHomeomorph.trans (Homeomorph.setCongr hrange))
    have hΨ : ∀ p : S × ℝ, (Ψ p : M) = Θ (p.1, (Homeomorph.unitBall p.2 : ℝ)) := fun _ => rfl
    have hmon : StrictMono fun s : ℝ => (Homeomorph.unitBall s : ℝ) := by
      have hcu : Continuous fun s : ℝ => (Homeomorph.unitBall s : ℝ) :=
        continuous_subtype_val.comp Homeomorph.unitBall.continuous
      refine (hcu.strictMono_of_inj (Subtype.val_injective.comp
        Homeomorph.unitBall.injective)).resolve_right fun ha => ?_
      have := ha (zero_lt_one' ℝ)
      have e1 : (Homeomorph.unitBall (1 : ℝ) : ℝ) = (√(1 + ‖(1 : ℝ)‖ ^ 2))⁻¹ • (1 : ℝ) := rfl
      simp only [Homeomorph.coe_unitBall_apply_zero, e1, smul_eq_mul, mul_one] at this
      exact absurd this (not_lt.2 (by positivity))
    refine ⟨Ψ, fun z => ⟨?_, fun s s' hs => ?_⟩⟩
    · rw [hΨ]
      have : (Homeomorph.unitBall (0 : ℝ) : ℝ) = 0 := by simp
      simp only [this]; exact e0 z z.2
    · rw [hΨ, hΨ]
      exact hmono z z.2 _ _ (hb _).1.le (hmon hs) (hb _).2.le
  · rw [frontier, hopen.interior_eq, hcl]
    apply Subset.antisymm
    · rintro _ ⟨⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩, hn⟩
      by_cases q : s = 1
      · subst q; exact Or.inr ⟨z, hz, (e1 z hz).symm⟩
      by_cases q' : s = -1
      · subst q'; exact Or.inl ⟨z, hz, (e2 z hz).symm⟩
      refine absurd ?_ hn
      rw [← hO]
      exact ⟨(z, s), ⟨hz, hs.1.lt_of_ne (Ne.symm q'), hs.2.lt_of_ne q⟩, rfl⟩
    · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨⟨(z, -1), ⟨hz, by norm_num⟩, e2 z hz⟩, fun hw =>
          disjoint_left.1 hsn'.disjoint_past hw.1 ⟨z, hz, rfl⟩⟩
      · exact ⟨⟨(z, 1), ⟨hz, by norm_num⟩, e1 z hz⟩, fun hw =>
          disjoint_left.1 hsn.disjoint_past hw.2 ⟨z, hz, rfl⟩⟩

end IsPushChain

end Sided

/-! ## 5. The sides in a static chart -/

section Chart

open GX.SingularChartStructure GX.SlicePush GX.SlicePush

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a : X} {ν : X → ℝ} {w₀ : EuclideanSpace ℝ (Fin 2)}

/-- **A vertical segment of a static chart goes to the chronological future.** -/
theorem lt_of_vertical (hchart : IsStaticChart A e a ν w₀) (hC : C.toPrecausality = A.precausality)
    (y : X) {t₀ t₁ : ℝ} (h : t₀ < t₁) (hs : ∀ τ ∈ Icc t₀ t₁, (τ, y) ∈ e.target) :
    C.lt ⊤ (e.symm (t₀, y)) (e.symm (t₁, y)) := by
  refine (lt_iff_of_toPrecausality hC _ _ _).2 (Relation.TransGen.single
    ⟨_, hchart.vert y t₀ t₁ h hs, fun _ _ => trivial, ?_, ?_⟩)
  · simp only [mul_zero, add_zero]
  · simp only [mul_one, add_sub_cancel]

omit [Causal.GeodesicSpace X] in
/-- The graph stays in the ball. -/
theorem graph_mem_ball {S : Set M} {x : M} {f : X → ℝ} {ρ : ℝ} (hg : IsGraphAt e S x f ρ)
    (hxe : x ∈ e.source) (hxS : x ∈ S) {y : X} (hy : y ∈ ball (e x).2 ρ) :
    (f y, y) ∈ ball (e x) ρ := by
  obtain ⟨hρ, -, hgr, hst⟩ := hg
  have hfa : (e x).1 = f (e x).2 := (hgr _ (mem_ball_self hρ)).1 (by rwa [e.left_inv hxe])
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, hfa]
  refine max_lt ?_ hy
  by_cases h : y = (e x).2
  · rw [h, sub_self, abs_zero]; exact hρ
  · exact (hst y hy _ (mem_ball_self hρ) h).trans hy

omit [Causal.GeodesicSpace X] in
theorem mem_ball_of_between {c : ℝ × X} {ρ : ℝ} {y : X} {t₀ t₁ τ : ℝ} (h₀ : (t₀, y) ∈ ball c ρ)
    (h₁ : (t₁, y) ∈ ball c ρ) (hτ : τ ∈ Icc t₀ t₁) : (τ, y) ∈ ball c ρ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at h₀ h₁ ⊢
  exact ⟨⟨by linarith [h₀.1.1, hτ.1], by linarith [h₁.1.2, hτ.2]⟩, h₀.2⟩

/-- **Above the graph is chronologically above `S`, below it is below.** -/
theorem lt_graph (hchart : IsStaticChart A e a ν w₀) (hC : C.toPrecausality = A.precausality)
    {S : Set M} {x : M} {f : X → ℝ} {ρ : ℝ} (hg : IsGraphAt e S x f ρ)
    (hxe : x ∈ e.source) (hxS : x ∈ S) {p : ℝ × X} (hp : p ∈ ball (e x) ρ) :
    e.symm (f p.2, p.2) ∈ S ∧ (f p.2 < p.1 → C.lt ⊤ (e.symm (f p.2, p.2)) (e.symm p)) ∧
      (p.1 < f p.2 → C.lt ⊤ (e.symm p) (e.symm (f p.2, p.2))) := by
  have hy : p.2 ∈ ball (e x).2 ρ := (le_max_right (dist p.1 (e x).1) _).trans_lt hp
  have hb := graph_mem_ball hg hxe hxS hy
  refine ⟨(hg.2.2.1 _ hb).2 rfl, fun h => ?_, fun h => ?_⟩
  · exact lt_of_vertical hchart hC p.2 h fun τ hτ => hg.2.1 (mem_ball_of_between hb hp hτ)
  · exact lt_of_vertical hchart hC p.2 h fun τ hτ => hg.2.1 (mem_ball_of_between hp hb hτ)

/-- **The global sides agree with the local ones in every static chart**: where `S` is the graph of
`f`, `F` is what is above the graph and `P` what is below. -/
theorem IsSided.graph_iff {S P F : Set M} (hs : IsSided C S P F)
    (hchart : IsStaticChart A e a ν w₀) (hC : C.toPrecausality = A.precausality)
    {x : M} {f : X → ℝ} {ρ : ℝ} (hg : IsGraphAt e S x f ρ)
    (hxe : x ∈ e.source) (hxS : x ∈ S) {p : ℝ × X} (hp : p ∈ ball (e x) ρ) :
    (e.symm p ∈ S ↔ p.1 = f p.2) ∧ (e.symm p ∈ F ↔ f p.2 < p.1) ∧
      (e.symm p ∈ P ↔ p.1 < f p.2) := by
  obtain ⟨h0, h1, h2⟩ := lt_graph hchart hC hg hxe hxS hp
  have k0 := hg.2.2.1 p hp
  have k1 : f p.2 < p.1 → e.symm p ∈ F := fun h => hs.mem_future_of_lt (h1 h) (Or.inl h0)
  have k2 : p.1 < f p.2 → e.symm p ∈ P := fun h => hs.mem_past_of_lt (h2 h) (Or.inl h0)
  refine ⟨k0, ⟨fun h => ?_, k1⟩, ⟨fun h => ?_, k2⟩⟩
  · rcases lt_trichotomy p.1 (f p.2) with h' | h' | h'
    · exact absurd h (disjoint_left.1 hs.disjoint (k2 h'))
    · exact absurd h (disjoint_left.1 hs.disjoint_future (k0.2 h'))
    · exact h'
  · rcases lt_trichotomy p.1 (f p.2) with h' | h' | h'
    · exact h'
    · exact absurd (k0.2 h') (disjoint_left.1 hs.disjoint_past h)
    · exact absurd (k1 h') (disjoint_left.1 hs.disjoint h)

/-- **An acausal, achronal space-like surface of record has its chronological past and future as
sides**: `IsSided C S I⁻(S) I⁺(S)`. A Cauchy surface of record is one; the surface need not be
Cauchy, and it is not claimed that `I⁻(S) ∪ S ∪ I⁺(S)` is `M`. -/
theorem isSided_of_isAcausal [T1Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {S : Set M} (hS : A.IsSpacelikeSurface S)
    (hac : C.IsAcausal S) (hach : C.IsAchronal S) :
    IsSided C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) := by
  have harc := causallyArcConnected hC
  have hpu := pushUp_particle hA hC
  have hloc : ∀ x ∈ S, C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S ∈ 𝓝 x ∧ x ∈ closure (C.Iminus ⊤ S) ∧
      x ∈ closure (C.Iplus ⊤ S) := by
    intro x hxS
    obtain ⟨X, _, _, _, e, ν, w₀, f, ρ, hxe, hchart, hg, -⟩ := exists_isGraphAt hA hS hxS
    have hρ := hg.1
    refine ⟨?_, ?_⟩
    · filter_upwards [(e.isOpen_inter_preimage (isOpen_ball (x := e x) (ε := ρ))).mem_nhds
        ⟨hxe, mem_ball_self hρ⟩] with z hz
      obtain ⟨h0, h1, h2⟩ := lt_graph hchart hC hg hxe hxS hz.2
      rw [e.left_inv hz.1] at h1 h2
      rcases lt_trichotomy (e z).1 (f (e z).2) with h' | h' | h'
      · exact Or.inl (Or.inl ⟨_, h0, h2 h'⟩)
      · exact Or.inl (Or.inr (by rw [← e.left_inv hz.1]; exact (hg.2.2.1 _ hz.2).2 h'))
      · exact Or.inr ⟨_, h0, h1 h'⟩
    have hfa : (e x).1 = f (e x).2 := (hg.2.2.1 _ (mem_ball_self hρ)).1 (by rwa [e.left_inv hxe])
    have key : ∀ σ : ℝ, Tendsto (fun s : ℝ => e.symm ((e x).1 + σ * s, (e x).2)) (𝓝[>] 0) (𝓝 x) := by
      intro σ
      have h1 : Tendsto (fun s : ℝ => ((e x).1 + σ * s, (e x).2)) (𝓝[>] 0) (𝓝 (e x)) := by
        have : Continuous fun s : ℝ => ((e x).1 + σ * s, (e x).2) := by fun_prop
        have := this.tendsto 0
        simp only [mul_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := e.continuousAt_symm (e.map_source hxe)
      rw [ContinuousAt, e.left_inv hxe] at h2
      exact h2.comp h1
    have hball : ∀ σ : ℝ, |σ| = 1 → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧
        ((e x).1 + σ * s, (e x).2) ∈ ball (e x) ρ := by
      intro σ hσ
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with s h1 h2
      refine ⟨h1, ?_⟩
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul, hσ, one_mul,
        abs_of_pos h1]
      exact max_lt h2 hρ
    constructor
    · refine mem_closure_of_tendsto (key (-1)) ?_
      filter_upwards [hball (-1) (by simp)] with s hs
      obtain ⟨h0, -, h2⟩ := lt_graph hchart hC hg hxe hxS hs.2
      exact ⟨_, h0, h2 (by simp only [← hfa]; linarith [hs.1])⟩
    · refine mem_closure_of_tendsto (key 1) ?_
      filter_upwards [hball 1 (by simp)] with s hs
      obtain ⟨h0, h1, -⟩ := lt_graph hchart hC hg hxe hxS hs.2
      exact ⟨_, h0, h1 (by simp only [← hfa]; linarith [hs.1])⟩
  have hW : IsOpen (C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ((hx | hx) | hx)
    · exact mem_of_superset (C.isOpen_Iminus.mem_nhds hx) fun _ h => Or.inl (Or.inl h)
    · exact (hloc x hx).1
    · exact mem_of_superset (C.isOpen_Iplus.mem_nhds hx) fun _ h => Or.inr h
  have hW' : IsOpen (C.dual.Iminus ⊤ S ∪ S ∪ C.dual.Iplus ⊤ S) := by
    convert hW using 1
    ext z
    simp only [mem_union]
    show (z ∈ C.Iplus ⊤ S ∨ z ∈ S) ∨ z ∈ C.Iminus ⊤ S ↔ _
    tauto
  refine ⟨C.isOpen_Iminus, C.isOpen_Iplus, hW, ?_, ?_, ?_, fun x hx => (hloc x hx).2.1,
    fun x hx => (hloc x hx).2.2, fun a b hab ha => future_clause harc hpu hac hach hW hab ha,
    fun a b hab hb => ?_⟩
  · exact disjoint_left.2 fun z ⟨s, hs, hzs⟩ hz => hach z hz s hs hzs
  · exact disjoint_left.2 fun z hz ⟨s, hs, hsz⟩ => hach s hs z hz hsz
  · exact disjoint_left.2 fun z ⟨s, hs, hzs⟩ ⟨s', hs', hsz⟩ => hach s' hs' s hs (C.lt_trans hsz hzs)
  · exact future_clause (C := C.dual) (Causal.Causality.dual_causallyArcConnectedOn.2 harc)
      (Causal.Causality.dual_pushUp.2 hpu) (fun x hx y hy h => (hac y hy x hx h).symm)
      (fun x hx y hy h => hach y hy x hx h) hW' hab hb

omit [TopologicalSpace M] in
/-- A chain of steps each of which goes from « on or above » to itself or strictly above does the
same. -/
theorem future_of_transGen {S F : Set M} {R : M → M → Prop}
    (h : ∀ a b, R a b → a ∈ S ∪ F → b = a ∨ b ∈ F) {a b : M} (hab : Relation.TransGen R a b)
    (ha : a ∈ S ∪ F) : b = a ∨ b ∈ F := by
  induction hab with
  | single hab => exact h _ _ hab ha
  | tail _ hbc ih =>
    rcases ih with rfl | hF
    · exact h _ _ hbc ha
    · rcases h _ _ hbc (Or.inr hF) with rfl | h'
      · exact Or.inr hF
      · exact Or.inr h'

variable {O : Set M}

/-- **The sides of the pushed surface** (the step (4) of the route): if `(S, P, F)` is sided and the
push `h r` of a box that meets `S` in its core only gives a space-like surface of record, then
`h r (S)` is sided by `h r (P)` and `h r (F)`. For `|r| ≤ δ₀`, of either sign. By the gluing of the
causal relation it is enough to look near each point; near a pushed point the global sides are read
in the chart of the box (`IsSided.graph_iff`). -/
theorem isSided_push [T2Space M] (b : PushBox A O) (hC : C.toPrecausality = A.precausality)
    {S P F : Set M} (hs : IsSided C S P F) (hS : A.IsSpacelikeSurface S) (hKW : b.K ⊆ P ∪ S ∪ F)
    (hSG : S ∩ b.K ⊆ b.G) {r : ℝ} (hr : |r| ≤ b.δ₀) (hS' : A.IsSpacelikeSurface (b.h r '' S)) :
    IsSided C (b.h r '' S) (b.h r '' P) (b.h r '' F) := by
  have hb := b.isPushBox
  have hglue := Causal.Causality.CausallyArcConnectedOn.absolutelyMinimalOn (causallyArcConnected hC)
  set φ := b.h r with hφ
  have hoff : ∀ z ∉ b.K, φ z = z := hb.eq_self r
  have hmem : ∀ T : Set M, ∀ z ∉ b.K, z ∈ φ '' T ↔ z ∈ T := fun T z hz => by
    conv_lhs => rw [← hoff z hz]
    exact φ.injective.mem_set_image
  have hWim : φ '' P ∪ φ '' S ∪ φ '' F = P ∪ S ∪ F := by
    rw [← Set.image_union, ← Set.image_union, image_eq_of_eq_self φ hKW hoff]
  have hKo : IsOpen b.Kᶜ := hb.isCompact.isClosed.isOpen_compl
  have d1 : Disjoint (φ '' P) (φ '' S) := (disjoint_image_iff φ.injective).2 hs.disjoint_past
  have d2 : Disjoint (φ '' S) (φ '' F) := (disjoint_image_iff φ.injective).2 hs.disjoint_future
  have d3 : Disjoint (φ '' P) (φ '' F) := (disjoint_image_iff φ.injective).2 hs.disjoint
  have hPo : IsOpen (φ '' P) := φ.isOpenMap _ hs.isOpen_past
  have hFo : IsOpen (φ '' F) := φ.isOpenMap _ hs.isOpen_future
  let 𝒪 : Set (TopologicalSpace.Opens M) := {U | ∀ a b, C.le U a b →
    (a ∈ φ '' S ∪ φ '' F → b = a ∨ b ∈ φ '' F) ∧ (b ∈ φ '' S ∪ φ '' P → a = b ∨ a ∈ φ '' P)}
  have hcov : ∀ x : M, ∃ U ∈ 𝒪, x ∈ U := by
    intro x
    by_cases hxK : x ∈ b.K
    swap
    · refine ⟨⟨b.Kᶜ, hKo⟩, fun a c hac => ?_, hxK⟩
      have ha : a ∉ b.K := C.le_mem_left hac
      have hc : c ∉ b.K := C.le_mem_right hac
      have hac' := C.le_mono (le_top) hac
      constructor
      · rintro h
        have : a ∈ S ∪ F := h.imp (hmem S a ha).1 (hmem F a ha).1
        exact (hs.future a c hac' this).imp_right (hmem F c hc).2
      · rintro h
        have : c ∈ S ∪ P := h.imp (hmem S c hc).1 (hmem P c hc).1
        exact (hs.past a c hac' this).imp_right (hmem P a ha).2
    have hxW : x ∈ φ '' P ∪ φ '' S ∪ φ '' F := by rw [hWim]; exact hKW hxK
    rcases hxW with (hx | hx) | hx
    · refine ⟨⟨_, hPo⟩, fun a c hac => ⟨fun h => ?_, fun _ => Or.inr (C.le_mem_left hac)⟩, hx⟩
      have ha : a ∈ φ '' P := C.le_mem_left hac
      exact (h.elim (disjoint_left.1 d1 ha) (disjoint_left.1 d3 ha)).elim
    swap
    · refine ⟨⟨_, hFo⟩, fun a c hac => ⟨fun _ => Or.inr (C.le_mem_right hac), fun h => ?_⟩, hx⟩
      have hc : c ∈ φ '' F := C.le_mem_right hac
      exact (h.elim (fun h => disjoint_left.1 d2 h hc) (fun h => disjoint_left.1 d3 h hc)).elim
    -- the chart
    obtain ⟨z, hz, rfl⟩ := hx
    have hzK : z ∈ b.K := by
      by_contra hn
      rw [hoff z hn] at hxK
      exact hn hxK
    have hzG := hSG ⟨hz, hzK⟩
    have hze := hb.core_subset hzG
    obtain ⟨k1, k2⟩ := hb.core r hr z hzG
    obtain ⟨f, ρ, hg⟩ := hb.graph S hS z hz hze
    obtain ⟨f', ρ', hg'⟩ := hb.graph _ hS' _ (mem_image_of_mem φ hz) k1
    set g : b.X → ℝ := fun y => f y + r * b.β y with hgdef
    set N : Set M := b.G ∩ (b.e.source ∩ b.e ⁻¹' ball (b.e z) ρ) with hN
    have hNo : IsOpen N := hb.isOpen_core.inter (b.e.isOpen_inter_preimage isOpen_ball)
    have hzN : z ∈ N := ⟨hzG, hze, mem_ball_self hg.1⟩
    have hside : ∀ w ∈ φ '' N, w ∈ b.e.source ∧ (w ∈ φ '' S ↔ (b.e w).1 = g (b.e w).2) ∧
        (w ∈ φ '' F ↔ g (b.e w).2 < (b.e w).1) ∧ (w ∈ φ '' P ↔ (b.e w).1 < g (b.e w).2) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨l1, l2⟩ := hb.core r hr y hy.1
      obtain ⟨m1, m2, m3⟩ := hs.graph_iff hb.isStaticChart hC hg hze hz hy.2.2
      rw [b.e.left_inv hy.2.1] at m1 m2 m3
      refine ⟨l1, ?_, ?_, ?_⟩ <;> rw [φ.injective.mem_set_image, hφ, l2]
      · rw [m1]; simp only [hgdef, add_left_inj]
      · rw [m2]; simp only [hgdef, add_lt_add_iff_right]
      · rw [m3]; simp only [hgdef, add_lt_add_iff_right]
    -- a ball on which `f' = g`
    have hQ : b.e.target ∩ b.e.symm ⁻¹' (φ '' N) ∈ 𝓝 (b.e (φ z)) := by
      refine inter_mem (b.e.open_target.mem_nhds (b.e.map_source k1)) ?_
      have := b.e.continuousAt_symm (b.e.map_source k1)
      rw [ContinuousAt, b.e.left_inv k1] at this
      exact this ((φ.isOpenMap _ hNo).mem_nhds (mem_image_of_mem φ hzN))
    obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.mem_nhds_iff.1 (inter_mem hQ (ball_mem_nhds _ hg'.1))
    set ρ₂ := min ρ₁ ρ' with hρ₂
    have hρ₂0 : 0 < ρ₂ := lt_min hρ₁ hg'.1
    have hg₂ : IsGraphAt b.e (φ '' S) (φ z) f' ρ₂ :=
      ⟨hρ₂0, (ball_subset_ball (min_le_right _ _)).trans hg'.2.1,
        fun p hp => hg'.2.2.1 p (ball_subset_ball (min_le_right _ _) hp),
        fun y hy y' hy' => hg'.2.2.2 y (ball_subset_ball (min_le_right _ _) hy) y'
          (ball_subset_ball (min_le_right _ _) hy')⟩
    have hfg : ∀ y ∈ ball (b.e (φ z)).2 ρ₂, f' y = g y := by
      intro y hy
      have h1 := graph_mem_ball hg₂ k1 (mem_image_of_mem φ hz) hy
      have h2 := (hb₁ (ball_subset_ball (min_le_left _ _) h1)).1
      have h3 := ((hside _ h2.2).2.1).1 ((hg₂.2.2.1 _ h1).2 rfl)
      rw [b.e.right_inv h2.1] at h3
      exact h3
    have hUo : IsOpen (φ '' N ∩ (b.e.source ∩ b.e ⁻¹' ball (b.e (φ z)) ρ₂)) :=
      (φ.isOpenMap _ hNo).inter (b.e.isOpen_inter_preimage isOpen_ball)
    refine ⟨⟨_, hUo⟩, fun a c hac => ?_, mem_image_of_mem φ hzN, k1, mem_ball_self hρ₂0⟩
    have ha : a ∈ φ '' N ∩ (b.e.source ∩ b.e ⁻¹' ball (b.e (φ z)) ρ₂) := C.le_mem_left hac
    have hc : c ∈ φ '' N ∩ (b.e.source ∩ b.e ⁻¹' ball (b.e (φ z)) ρ₂) := C.le_mem_right hac
    have hd : dist (b.e a).2 (b.e c).2 ≤ (b.e c).1 - (b.e a).1 := by
      have hle : C.le (Causal.chartSource b.e) a c := C.le_mono (fun w (hw : w ∈ φ '' N ∩ _) => hw.2.1) hac
      exact Causal.staticLe.dist_le
        ((hb.isStaticChart.iso C hC _ le_rfl a ha.2.1 c hc.2.1).1.1 hle)
    have ha2 : (b.e a).2 ∈ ball (b.e (φ z)).2 ρ₂ :=
      (le_max_right (dist (b.e a).1 (b.e (φ z)).1) _).trans_lt ha.2.2
    have hc2 : (b.e c).2 ∈ ball (b.e (φ z)).2 ρ₂ :=
      (le_max_right (dist (b.e c).1 (b.e (φ z)).1) _).trans_lt hc.2.2
    have hkey : c = a ∨ (b.e a).1 - g (b.e a).2 < (b.e c).1 - g (b.e c).2 := by
      by_cases hy : (b.e a).2 = (b.e c).2
      · rw [hy, dist_self] at hd
        rcases hd.eq_or_lt with h' | h'
        · exact Or.inl (b.e.injOn hc.2.1 ha.2.1 (Prod.ext (by linarith) hy.symm))
        · rw [hy]; right; linarith
      · have := hg₂.2.2.2 _ ha2 _ hc2 hy
        rw [hfg _ ha2, hfg _ hc2] at this
        right; linarith [neg_abs_le (g (b.e a).2 - g (b.e c).2)]
    obtain ⟨-, a1, a2, a3⟩ := hside a ha.1
    obtain ⟨-, c1, c2, c3⟩ := hside c hc.1
    constructor
    · intro h
      refine hkey.imp_right fun hk => c2.2 ?_
      rcases h with h | h
      · linarith [a1.1 h]
      · linarith [a2.1 h]
    · intro h
      refine (hkey.imp_left Eq.symm).imp_right fun hk => a3.2 ?_
      rcases h with h | h
      · linarith [c1.1 h]
      · linarith [c3.1 h]
  refine ⟨hPo, hFo, by rw [hWim]; exact hs.isOpen_union, d1, d2, d3, ?_, ?_, ?_, ?_⟩
  · rw [← φ.image_closure]; exact image_mono hs.subset_closure_past
  · rw [← φ.image_closure]; exact image_mono hs.subset_closure_future
  · intro a c hac ha
    have hch := (hglue 𝒪 (fun x _ => hcov x) ⊤ le_rfl a c).1 hac
    exact future_of_transGen (fun a b ⟨U, hU, h⟩ =>
      (hU a b (C.le_mono inf_le_right h)).1) hch ha
  · intro a c hac hc
    have hch := (hglue 𝒪 (fun x _ => hcov x) ⊤ le_rfl a c).1 hac
    exact future_of_transGen (R := Function.swap _) (fun a b ⟨U, hU, h⟩ =>
      (hU b a (C.le_mono inf_le_right h)).2) (Relation.transGen_swap.2 hch) hc

/-! ## 6. The push of a box as a push step, to the future and to the past -/

open Classical in
/-- **The speed of the push of a box** at a point: `β` in the core, `0` off it. -/
def speed (b : PushBox A O) (z : M) : ℝ := if z ∈ b.G then b.β (b.e z).2 else 0

theorem speed_nonneg (b : PushBox A O) (z : M) : 0 ≤ speed b z := by
  unfold speed; split_ifs
  · exact b.isPushBox.bump_nonneg _
  · exact le_rfl

theorem speed_eq_one (b : PushBox A O) {z : M} (hz : z ∈ b.V) : speed b z = 1 := by
  rw [speed, if_pos (b.isPushBox.nhd_subset hz).1, b.isPushBox.bump_eq_one z hz]

/-- The speed vanishes off the support. -/
theorem speed_eq_zero (b : PushBox A O) {z : M} (hz : z ∉ b.K) : speed b z = 0 := by
  unfold speed; split_ifs with hG
  · have hδ := b.isPushBox.pos
    have := (b.isPushBox.core b.δ₀ (abs_of_pos hδ).le z hG).2
    rw [b.isPushBox.eq_self _ z hz] at this
    have := congrArg Prod.fst this
    simp only at this
    have h0 : b.δ₀ * b.β (b.e z).2 = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left hδ.ne'
  · rfl

theorem continuousOn_speed [T2Space M] (b : PushBox A O) {S : Set M} (hSG : S ∩ b.K ⊆ b.G) :
    ContinuousOn (speed b) S := by
  intro z hz
  by_cases hG : z ∈ b.G
  · have h1 : ContinuousAt (fun w => b.β (b.e w).2) z :=
      (b.isPushBox.continuous_bump.comp continuous_snd).continuousAt.comp
        (b.e.continuousAt (b.isPushBox.core_subset hG))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [b.isPushBox.isOpen_core.mem_nhds hG] with w hw
    rw [speed, if_pos hw]
  · have hK : z ∉ b.K := fun h => hG (hSG ⟨hz, h⟩)
    refine (continuousAt_const (y := (0 : ℝ)).congr ?_).continuousWithinAt
    filter_upwards [b.isPushBox.isCompact.isClosed.isOpen_compl.mem_nhds hK] with w hw
    exact (speed_eq_zero b hw).symm

/-- **The push of a box goes to the future**: `h v₁ z = h v₂ z` or `h v₁ z ≪ h v₂ z`, for
`−δ₀ ≤ v₁ < v₂ ≤ δ₀`. -/
theorem eq_or_lt_box (b : PushBox A O) (hC : C.toPrecausality = A.precausality) {v₁ v₂ : ℝ}
    (h₁ : -b.δ₀ ≤ v₁) (h₁₂ : v₁ < v₂) (h₂ : v₂ ≤ b.δ₀) (z : M) :
    b.h v₁ z = b.h v₂ z ∨ C.lt ⊤ (b.h v₁ z) (b.h v₂ z) := by
  rcases b.isPushBox.timelike z with hz | hz
  · exact Or.inl ((hz v₁).trans (hz v₂).symm)
  · refine Or.inr ((lt_iff_of_toPrecausality hC _ _ _).2 (Relation.TransGen.single
      ⟨_, hz v₁ v₂ h₁ h₁₂ h₂, fun _ _ => trivial, ?_, ?_⟩))
    · simp only [mul_zero, add_zero]
    · simp only [mul_one, add_sub_cancel]

/-- Two points of an achronal set, one on the track of the other, are equal. -/
theorem eq_of_track (b : PushBox A O) (hC : C.toPrecausality = A.precausality) {S : Set M}
    (hach : C.IsAchronal S) {a a' : M} (ha : a ∈ S) (ha' : a' ∈ S) {v : ℝ} (hv : |v| ≤ b.δ₀)
    (h : b.h v a' = a) : a = a' := by
  have h0 := b.isPushBox.zero a'
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
  · rcases eq_or_lt_box b hC h1 hv0 b.isPushBox.pos.le a' with e | e
    · rw [← h, e, h0]
    · rw [h, h0] at e; exact absurd e (hach a ha a' ha')
  · rw [← h, hv0, h0]
  · rcases eq_or_lt_box b hC (neg_nonpos.2 b.isPushBox.pos.le) hv0 h2 a' with e | e
    · rw [← h, ← e, h0]
    · rw [h, h0] at e; exact absurd e (hach a' ha' a ha)

/-- **The tracks of two points of an achronal set that meets the support in the core are
disjoint.** -/
theorem track_box (b : PushBox A O) (hC : C.toPrecausality = A.precausality) {S : Set M}
    (hach : C.IsAchronal S) (hSG : S ∩ b.K ⊆ b.G) {a a' : M} (ha : a ∈ S) (ha' : a' ∈ S) {v v' : ℝ}
    (hv : |v| ≤ b.δ₀) (hv' : |v'| ≤ b.δ₀) (hvv : |v' - v| ≤ b.δ₀) (h : b.h v a = b.h v' a') :
    a = a' ∧ (v = v' ∨ speed b a = 0) := by
  by_cases haK : a ∈ b.K
  swap
  · rw [b.isPushBox.eq_self v a haK] at h
    exact ⟨eq_of_track b hC hach ha ha' hv' h.symm, Or.inr (speed_eq_zero b haK)⟩
  by_cases haK' : a' ∈ b.K
  swap
  · rw [b.isPushBox.eq_self v' a' haK'] at h
    obtain rfl := eq_of_track b hC hach ha' ha hv h
    exact absurd haK haK'
  have hG := hSG ⟨ha, haK⟩
  have hG' := hSG ⟨ha', haK'⟩
  obtain ⟨-, k⟩ := b.isPushBox.core v hv a hG
  obtain ⟨-, k'⟩ := b.isPushBox.core v' hv' a' hG'
  rw [h, k'] at k
  have k1 := congrArg Prod.fst k
  have k2 := (Prod.ext_iff.1 k).2
  simp only at k1 k2
  obtain ⟨m1, m2⟩ := b.isPushBox.core (v' - v) hvv a' hG'
  have e : b.h (v' - v) a' = a := by
    refine b.e.injOn m1 (b.isPushBox.core_subset hG) (m2.trans (Prod.ext ?_ k2))
    rw [k2] at k1 ⊢
    simp only; linarith
  obtain rfl := eq_of_track b hC hach ha ha' hvv e
  refine ⟨rfl, ?_⟩
  have : (v' - v) * b.β (b.e a).2 = 0 := by linarith
  rcases mul_eq_zero.1 this with q | q
  · exact Or.inl (by linarith)
  · right; rw [speed, if_pos hG, q]

/-- The push of a box fixes the points of the surface of speed `0`. -/
theorem eq_self_of_speed (b : PushBox A O) {S : Set M} (hSG : S ∩ b.K ⊆ b.G) {a : M} (ha : a ∈ S)
    (h : speed b a = 0) {v : ℝ} (hv : |v| ≤ b.δ₀) : b.h v a = a := by
  by_cases haK : a ∈ b.K
  · have hG := hSG ⟨ha, haK⟩
    rw [speed, if_pos hG] at h
    obtain ⟨m1, m2⟩ := b.isPushBox.core v hv a hG
    refine b.e.injOn m1 (b.isPushBox.core_subset hG) (m2.trans ?_)
    rw [h, mul_zero, add_zero]
  · exact b.isPushBox.eq_self v a haK

/-- **A push of a box to the future is a push step.** -/
theorem isPushStep_box [T2Space M] (b : PushBox A O) (hC : C.toPrecausality = A.precausality)
    {S P F : Set M} (hs : IsSided C S P F) (hS : A.IsSpacelikeSurface S) (hKW : b.K ⊆ P ∪ S ∪ F)
    (hSG : S ∩ b.K ⊆ b.G) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ b.δ₀)
    (hS' : A.IsSpacelikeSurface (b.h r '' S)) :
    IsPushStep C S P F b.K r (fun u => b.h u) (speed b) where
  pos := hr0
  isCompact := b.isPushBox.isCompact
  subset := hKW
  sided := hs
  sided_push := isSided_push b hC hs hS hKW hSG (by rwa [abs_of_pos hr0]) hS'
  zero := b.isPushBox.zero
  continuous := b.isPushBox.continuous
  eq_self := b.isPushBox.eq_self
  eq_or_lt z u₁ u₂ h0 h1 h2 := eq_or_lt_box b hC (by linarith) h1 (h2.trans hr) z
  track a ha a' ha' u hu u' hu' h := track_box b hC hs.isAchronal hSG ha ha'
    (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (abs_le.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
    (abs_le.2 ⟨by linarith [hu.2, hu'.1], by linarith [hu'.2, hu.1]⟩) h
  speed_nonneg := speed_nonneg b
  continuousOn_speed := continuousOn_speed b hSG
  speed_zero a ha h u hu := eq_self_of_speed b hSG ha h
    (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- **A push of a box to the past is a push step for the reversed Causality.** -/
theorem isPushStep_box_dual [T2Space M] (b : PushBox A O) (hC : C.toPrecausality = A.precausality)
    {S P F : Set M} (hs : IsSided C S P F) (hS : A.IsSpacelikeSurface S) (hKW : b.K ⊆ P ∪ S ∪ F)
    (hSG : S ∩ b.K ⊆ b.G) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ b.δ₀)
    (hS' : A.IsSpacelikeSurface (b.h (-r) '' S)) :
    IsPushStep C.dual S F P b.K r (fun u => b.h (-u)) (speed b) where
  pos := hr0
  isCompact := b.isPushBox.isCompact
  subset := fun z hz => by have := hKW hz; simp only [mem_union] at this ⊢; tauto
  sided := hs.dual
  sided_push := (isSided_push b hC hs hS hKW hSG (by rwa [abs_neg, abs_of_pos hr0]) hS').dual
  zero z := by rw [neg_zero]; exact b.isPushBox.zero z
  continuous := b.isPushBox.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  eq_self u := b.isPushBox.eq_self (-u)
  eq_or_lt z u₁ u₂ h0 h1 h2 := (eq_or_lt_box b hC (v₁ := -u₂) (v₂ := -u₁) (by linarith)
    (by linarith) (by linarith [b.isPushBox.pos]) z).imp_left Eq.symm
  track a ha a' ha' u hu u' hu' h := by
    have := track_box b hC hs.isAchronal hSG ha ha' (v := -u) (v' := -u')
      (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1, b.isPushBox.pos]⟩)
      (abs_le.2 ⟨by linarith [hu'.2], by linarith [hu'.1, b.isPushBox.pos]⟩)
      (abs_le.2 ⟨by linarith [hu.1, hu'.2], by linarith [hu'.1, hu.2]⟩) h
    exact this.imp_right (Or.imp_left neg_injective.eq_iff.1)
  speed_nonneg := speed_nonneg b
  continuousOn_speed := continuousOn_speed b hSG
  speed_zero a ha h u hu := eq_self_of_speed b hSG ha h
    (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1, b.isPushBox.pos]⟩)

/-! ## 7. The amplitudes, one after the other -/

/-- **`S` is admissible for the first `n` boxes**: a space-like surface of record that meets each
support in the core. -/
def Admissible (A : SingularKStructure (-1) M) (b : ℕ → PushBox A O) (n : ℕ) (S : Set M) : Prop :=
  A.IsSpacelikeSurface S ∧ ∀ i < n, S ∩ (b i).K ⊆ (b i).G

/-- **One amplitude**: for `S` admissible and `j < n`, all small pushes of the box `j`, to the future
or to the past, keep `S` admissible for all the `n` boxes. -/
theorem Admissible.exists_amplitude [T2Space M] {b : ℕ → PushBox A O} {n : ℕ} {S : Set M}
    (h : Admissible A b n S) {j : ℕ} (hj : j < n) :
    ∃ ε₀ > 0, ε₀ ≤ (b j).δ₀ ∧ ∀ v, |v| ≤ ε₀ → Admissible A b n ((b j).h v '' S) := by
  obtain ⟨r₀, hr₀, hr₀δ, hamp⟩ := (b j).isPushBox.amplitude S h.1 (h.2 j hj)
  set Z : Set M := ⋃ i < n, (b i).K \ (b i).G with hZ
  have hZc : IsCompact Z := (finite_lt_nat n).isCompact_biUnion fun i _ =>
    (b i).isPushBox.isCompact.diff (b i).isPushBox.isOpen_core
  have hSZ : ∀ z ∈ S, z ∉ Z := fun z hz hzZ => by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzZ
    exact hzi.2 (h.2 i hi ⟨hz, hzi.1⟩)
  have hev : ∀ᶠ v : ℝ in 𝓝 0, ∀ z ∈ (b j).K ∩ S, (b j).h v z ∉ Z := by
    refine ((b j).isPushBox.isCompact.inter_right h.1.1).eventually_forall_of_forall_eventually
      fun z hz => ?_
    refine (b j).isPushBox.continuous.continuousAt.eventually_mem
      (hZc.isClosed.isOpen_compl.mem_nhds ?_)
    show (b j).h 0 z ∉ Z
    rw [(b j).isPushBox.zero]; exact hSZ z hz.2
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min r₀ (r₁ / 2), lt_min hr₀ (by linarith), (min_le_left _ _).trans hr₀δ, fun v hv => ?_⟩
  refine ⟨hamp v (hv.trans (min_le_left _ _)), fun i hi => ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
  by_contra hG
  have hin : (b j).h v z ∈ Z := mem_iUnion₂.2 ⟨i, hi, hzK, hG⟩
  by_cases hzj : z ∈ (b j).K
  · refine hb₁ (y := v) ?_ z ⟨hzj, hz⟩ hin
    rw [Real.dist_eq, sub_zero]
    exact (hv.trans (min_le_right _ _)).trans_lt (by linarith)
  · rw [(b j).isPushBox.eq_self v z hzj] at hin
    exact hSZ z hz hin

/-- The pushes of the boxes, to the future for `σ = 1`, to the past for `σ = −1`. -/
def pushes (b : ℕ → PushBox A O) (σ : ℝ) (k : ℕ) (u : ℝ) : M ≃ₜ M := (b k).h (σ * u)

/-- **Amplitudes for all the boxes**: once a first amplitude `ε` keeps `S` admissible, there are
amplitudes for the others, each chosen after the preceding ones and below any given `δ > 0`. -/
theorem exists_amplitudes [T2Space M] {b : ℕ → PushBox A O} {n : ℕ} {S : Set M}
    (h : Admissible A b n S) {σ : ℝ} (hσ : |σ| = 1) {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ (b 0).δ₀)
    (hS₁ : Admissible A b n ((b 0).h (σ * ε) '' S)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ → ℝ, r 0 = ε ∧ (∀ k < n, 0 < r k ∧ r k ≤ (b k).δ₀ ∧ (0 < k → r k ≤ δ)) ∧
      ∀ k ≤ n, Admissible A b n (stack (pushes b σ) r k '' S) := by
  have key : ∀ m, m + 1 ≤ n → ∃ r : ℕ → ℝ, r 0 = ε ∧
      (∀ k < m + 1, 0 < r k ∧ r k ≤ (b k).δ₀ ∧ (0 < k → r k ≤ δ)) ∧
      ∀ k ≤ m + 1, Admissible A b n (stack (pushes b σ) r k '' S) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ε, rfl, fun k hk => ?_, fun k hk => ?_⟩
      · obtain rfl : k = 0 := by omega
        exact ⟨hε, hεδ, fun h => absurd h (lt_irrefl _)⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
        · rw [image_stack_zero]; exact h
        · rw [image_stack_succ, image_stack_zero]; exact hS₁
    | succ m ih =>
      intro hm
      obtain ⟨r, h0, h1, h2⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨ε₀, hε₀, hε₀δ, h3⟩ := (h2 (m + 1) le_rfl).exists_amplitude (j := m + 1) hm
      set v := min ε₀ δ with hv
      have hv0 : 0 < v := lt_min hε₀ hδ
      set r' : ℕ → ℝ := Function.update r (m + 1) v with hr'
      have hlt : ∀ k, k < m + 1 → r' k = r k := fun k hk => Function.update_of_ne hk.ne _ _
      have hat : r' (m + 1) = v := Function.update_self _ _ _
      have hst : ∀ k, k ≤ m + 1 → stack (pushes b σ) r' k = stack (pushes b σ) r k := fun k hk =>
        stack_congr fun j hj => hlt j (hj.trans_le hk)
      refine ⟨r', by rw [hlt 0 (Nat.succ_pos _), h0], fun k hk => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · rw [hlt k hk]; exact h1 k hk
        · rw [hat]; exact ⟨hv0, (min_le_left _ _).trans hε₀δ, fun _ => min_le_right _ _⟩
      · rcases Nat.le_succ_iff.1 hk with hk | rfl
        · rw [hst k hk]; exact h2 k hk
        · rw [image_stack_succ, hst _ le_rfl, hat]
          refine h3 _ ?_
          rw [abs_mul, hσ, one_mul, abs_of_pos hv0]
          exact min_le_left _ _
  cases n with
  | zero => exact ⟨fun _ => ε, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => by
      obtain rfl : k = 0 := by omega
      rw [image_stack_zero]; exact h⟩
  | succ n => exact key n le_rfl

/-- **The pushes to the future form a push chain.** -/
theorem isPushChain_future [T2Space M] (hC : C.toPrecausality = A.precausality) {S P F : Set M}
    (hs : IsSided C S P F) {b : ℕ → PushBox A O} {n : ℕ} (hKW : ∀ k < n, (b k).K ⊆ P ∪ S ∪ F)
    {r : ℕ → ℝ} (hr : ∀ k < n, 0 < r k ∧ r k ≤ (b k).δ₀)
    (hadm : ∀ k ≤ n, Admissible A b n (stack (pushes b 1) r k '' S)) :
    IsPushChain C S P F n (fun k => (b k).K) r (pushes b 1) fun k => speed (b k) := by
  have hstep : ∀ k < n, IsPushChain C S P F k (fun k => (b k).K) r (pushes b 1)
      (fun k => speed (b k)) → IsPushStep C (stack (pushes b 1) r k '' S)
        (stack (pushes b 1) r k '' P) (stack (pushes b 1) r k '' F) (b k).K (r k) (pushes b 1 k)
        (speed (b k)) := by
    intro k hk hch
    have e : pushes b 1 k = fun u => (b k).h u := by funext u; simp only [pushes, one_mul]
    have h1 := hadm (k + 1) hk
    rw [image_stack_succ, e] at h1
    rw [e]
    exact isPushStep_box (b k) hC (hch.sided_stack le_rfl) (hadm k hk.le).1
      (by rw [hch.stack_union le_rfl]; exact hKW k hk) ((hadm k hk.le).2 k hk) (hr k hk).1 (hr k hk).2
      h1.1
  have key : ∀ m ≤ n, IsPushChain C S P F m (fun k => (b k).K) r (pushes b 1)
      fun k => speed (b k) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨hs, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ m ih =>
      intro hm
      have hch := ih (Nat.le_of_succ_le hm)
      refine ⟨hs, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hch.step k hk
      · exact hstep k hm hch
  exact key n le_rfl

/-- **The pushes to the past form a push chain for the reversed Causality.** -/
theorem isPushChain_past [T2Space M] (hC : C.toPrecausality = A.precausality) {S P F : Set M}
    (hs : IsSided C S P F) {b : ℕ → PushBox A O} {n : ℕ} (hKW : ∀ k < n, (b k).K ⊆ P ∪ S ∪ F)
    {r : ℕ → ℝ} (hr : ∀ k < n, 0 < r k ∧ r k ≤ (b k).δ₀)
    (hadm : ∀ k ≤ n, Admissible A b n (stack (pushes b (-1)) r k '' S)) :
    IsPushChain C.dual S F P n (fun k => (b k).K) r (pushes b (-1)) fun k => speed (b k) := by
  have hKW' : ∀ k < n, (b k).K ⊆ F ∪ S ∪ P := fun k hk z hz => by
    have := hKW k hk hz; simp only [mem_union] at this ⊢; tauto
  have hstep : ∀ k < n, IsPushChain C.dual S F P k (fun k => (b k).K) r (pushes b (-1))
      (fun k => speed (b k)) → IsPushStep C.dual (stack (pushes b (-1)) r k '' S)
        (stack (pushes b (-1)) r k '' F) (stack (pushes b (-1)) r k '' P) (b k).K (r k)
        (pushes b (-1) k) (speed (b k)) := by
    intro k hk hch
    have e : pushes b (-1) k = fun u => (b k).h (-u) := by
      funext u; simp only [pushes, neg_mul, one_mul]
    have h1 := hadm (k + 1) hk
    rw [image_stack_succ, e] at h1
    rw [e]
    refine isPushStep_box_dual (b k) hC (hch.sided_stack le_rfl).dual (hadm k hk.le).1
      (fun z hz => ?_) ((hadm k hk.le).2 k hk) (hr k hk).1 (hr k hk).2 h1.1
    have := hKW' k hk hz
    rw [← hch.stack_union le_rfl] at this
    simp only [mem_union] at this ⊢; tauto
  have key : ∀ m ≤ n, IsPushChain C.dual S F P m (fun k => (b k).K) r (pushes b (-1))
      fun k => speed (b k) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨hs.dual, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ m ih =>
      intro hm
      have hch := ih (Nat.le_of_succ_le hm)
      refine ⟨hs.dual, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hch.step k hk
      · exact hstep k hm hch
  exact key n le_rfl

end Chart

/-! ## 8. The push-offs of a compact slice -/

section PushOff

open GX.SingularChartStructure GX.SlicePush GX.SlicePush
open IsPushChain (region)

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {O : Set M}

/-- **The boxes, all fixed before any amplitude** (the step (1) of the route): `S` compact, `p ∈ S`, a
box `b₀` of `S` with `p` in its nucleus. Finitely many boxes in `O`, the first one `b₀`, whose nuclei
cover `S`, each meeting `S` in its core, and an open `N ∋ p` in the nucleus of `b₀` that the supports
of the other boxes avoid. -/
theorem exists_boxes [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsSpacelikeSurface S) (hK : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (b₀ : PushBox A O) {p : M} (hp : p ∈ b₀.V) (h₀ : S ∩ b₀.K ⊆ b₀.G) :
    ∃ (n : ℕ) (b : ℕ → PushBox A O) (N : Set M), b 0 = b₀ ∧
      (∀ i < n + 1, S ∩ (b i).K ⊆ (b i).G) ∧ (∀ z ∈ S, ∃ k < n + 1, z ∈ (b k).V) ∧
      IsOpen N ∧ p ∈ N ∧ N ⊆ b₀.V ∧ ∀ j, 0 < j → j < n + 1 → Disjoint (b j).K N := by
  have hT : IsCompact (S \ b₀.V) := hK.diff b₀.isPushBox.isOpen_nhd
  have hbox : ∀ x ∈ S \ b₀.V, ∃ (b : PushBox A O) (W : Set M), x ∈ b.V ∧ S ∩ b.K ⊆ b.G ∧
      IsOpen W ∧ p ∈ W ∧ Disjoint b.K W := by
    rintro x ⟨hx, hxV⟩
    obtain ⟨U, W, hU, hW, hxU, hpW, hd⟩ := t2_separation (show x ≠ p from fun e => hxV (e ▸ hp))
    obtain ⟨b, hxb, hSb⟩ := exists_pushBox hA hS hx ((hO.inter hU).mem_nhds ⟨hSO hx, hxU⟩)
    exact ⟨b.mono inter_subset_left, W, hxb, hSb, hW, hpW,
      hd.mono_left (b.isPushBox.subset.trans inter_subset_right)⟩
  haveI : Nonempty (PushBox A O) := ⟨b₀⟩
  choose! B W hBV hBG hWo hpW hBW using hbox
  obtain ⟨t, htS, htc⟩ := hT.elim_nhds_subcover (fun x => (B x).V) fun x hx =>
    (B x).isPushBox.isOpen_nhd.mem_nhds (hBV x hx)
  let b : ℕ → PushBox A O := fun k => match k with
    | 0 => b₀
    | k + 1 => if h : k < t.card then B (t.equivFin.symm ⟨k, h⟩) else b₀
  have hb : ∀ k, ∀ h : k < t.card, b (k + 1) = B (t.equivFin.symm ⟨k, h⟩) := fun k h => dif_pos h
  refine ⟨t.card, b, b₀.V ∩ ⋂ x ∈ t, W x, rfl, ?_, ?_, ?_, ⟨hp, ?_⟩, inter_subset_left, ?_⟩
  · intro i hi
    cases i with
    | zero => exact h₀
    | succ k =>
      rw [hb k (by omega)]
      exact hBG _ (htS _ (t.equivFin.symm _).2)
  · intro z hz
    by_cases hzV : z ∈ b₀.V
    · exact ⟨0, Nat.succ_pos _, hzV⟩
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (htc ⟨hz, hzV⟩)
      refine ⟨t.equivFin ⟨x, hx⟩ + 1, by have := (t.equivFin ⟨x, hx⟩).2; omega, ?_⟩
      rw [hb _ (t.equivFin ⟨x, hx⟩).2]
      simpa using hzx
  · exact b₀.isPushBox.isOpen_nhd.inter (isOpen_biInter_finset fun x hx => hWo x (htS x hx))
  · exact mem_iInter₂.2 fun x hx => hpW x (htS x hx)
  · intro j hj0 hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [hb k (by omega)]
    have hx := (t.equivFin.symm ⟨k, by omega⟩).2
    exact (hBW _ (htS _ hx)).mono_right (inter_subset_right.trans (iInter₂_subset _ hx))

/-- **The two push-offs of `S` by `n` boxes**, with all their data: the boxes `b k`, the amplitudes
`r k > 0` to the future and `r' k > 0` to the past, the pushes `u ↦ (b k).h (±u)`, composed by `stack`
in the order `0, 1, …`; both sequences are push chains (`IsPushChain`) from `S` with its
chronological sides, the one to the past for the reversed Causality; every intermediate surface is a
space-like surface of record that meets the supports in the cores; every point of `S` is in the
nucleus of some box. -/
structure IsPushOff (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M) (n : ℕ)
    (b : ℕ → PushBox A O) (r r' : ℕ → ℝ) : Prop where
  future : IsPushChain C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) n (fun k => (b k).K) r (pushes b 1)
    fun k => speed (b k)
  past : IsPushChain C.dual S (C.Iplus ⊤ S) (C.Iminus ⊤ S) n (fun k => (b k).K) r' (pushes b (-1))
    fun k => speed (b k)
  admissible : ∀ k ≤ n, Admissible A b n (stack (pushes b 1) r k '' S)
  admissible' : ∀ k ≤ n, Admissible A b n (stack (pushes b (-1)) r' k '' S)
  cover : ∀ z ∈ S, ∃ k < n, z ∈ (b k).V

namespace IsPushOff

variable {S : Set M} {n : ℕ} {b : ℕ → PushBox A O} {r r' : ℕ → ℝ}

/-- **The push-off to the future** `S₊`. -/
def top (S : Set M) (n : ℕ) (b : ℕ → PushBox A O) (r : ℕ → ℝ) : Set M :=
  stack (pushes b 1) r n '' S

/-- **The push-off to the past** `S₋`. -/
def bot (S : Set M) (n : ℕ) (b : ℕ → PushBox A O) (r' : ℕ → ℝ) : Set M :=
  stack (pushes b (-1)) r' n '' S

theorem speed_ne_zero (h : IsPushOff A C S n b r r') : ∀ z ∈ S, ∃ k < n, speed (b k) z ≠ 0 :=
  fun z hz => by
    obtain ⟨k, hk, hzk⟩ := h.cover z hz
    exact ⟨k, hk, by rw [speed_eq_one _ hzk]; exact one_ne_zero⟩

/-- **Every point of `S` is chronologically below its image in `S₊`.** -/
theorem lt_top (h : IsPushOff A C S n b r r') {z : M} (hz : z ∈ S) :
    C.lt ⊤ z (stack (pushes b 1) r n z) := by
  obtain ⟨k, hk, hℓ⟩ := h.speed_ne_zero z hz
  exact h.future.lt_stack hz hk hℓ

/-- **Every point of `S` is chronologically above its image in `S₋`.** -/
theorem bot_lt (h : IsPushOff A C S n b r r') {z : M} (hz : z ∈ S) :
    C.lt ⊤ (stack (pushes b (-1)) r' n z) z := by
  obtain ⟨k, hk, hℓ⟩ := h.speed_ne_zero z hz
  exact h.past.lt_stack hz hk hℓ

theorem isSpacelikeSurface_top (h : IsPushOff A C S n b r r') :
    A.IsSpacelikeSurface (top S n b r) := (h.admissible n le_rfl).1

theorem isSpacelikeSurface_bot (h : IsPushOff A C S n b r r') :
    A.IsSpacelikeSurface (bot S n b r') := (h.admissible' n le_rfl).1

theorem region_top_subset (h : IsPushOff A C S n b r r') (hSO : S ⊆ O) :
    region S (C.Iminus ⊤ S) (C.Iplus ⊤ S) (stack (pushes b 1) r n) ⊆ O :=
  h.future.region_subset.trans (union_subset hSO
    (iUnion₂_subset fun k _ => (b k).isPushBox.subset))

theorem region_bot_subset (h : IsPushOff A C S n b r r') (hSO : S ⊆ O) :
    region S (C.Iplus ⊤ S) (C.Iminus ⊤ S) (stack (pushes b (-1)) r' n) ⊆ O :=
  h.past.region_subset.trans (union_subset hSO
    (iUnion₂_subset fun k _ => (b k).isPushBox.subset))

theorem top_subset (h : IsPushOff A C S n b r r') (hSO : S ⊆ O) : top S n b r ⊆ O :=
  h.future.image_subset_region.trans (h.region_top_subset hSO)

theorem bot_subset (h : IsPushOff A C S n b r r') (hSO : S ⊆ O) : bot S n b r' ⊆ O :=
  h.past.image_subset_region.trans (h.region_bot_subset hSO)

theorem subset_Iminus_top (h : IsPushOff A C S n b r r') : S ⊆ C.Iminus ⊤ (top S n b r) :=
  fun _ hz => ⟨_, ⟨_, hz, rfl⟩, h.lt_top hz⟩

theorem top_subset_Iplus (h : IsPushOff A C S n b r r') : top S n b r ⊆ C.Iplus ⊤ S := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, h.lt_top hz⟩

theorem subset_Iplus_bot (h : IsPushOff A C S n b r r') : S ⊆ C.Iplus ⊤ (bot S n b r') :=
  fun _ hz => ⟨_, ⟨_, hz, rfl⟩, h.bot_lt hz⟩

theorem bot_subset_Iminus (h : IsPushOff A C S n b r r') : bot S n b r' ⊆ C.Iminus ⊤ S := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, h.bot_lt hz⟩

/-- **The three surfaces are pairwise disjoint.** -/
theorem disjoint (h : IsPushOff A C S n b r r') : Disjoint S (top S n b r) ∧
    Disjoint (bot S n b r') S ∧ Disjoint (bot S n b r') (top S n b r) :=
  ⟨h.future.sided.disjoint_future.mono_right h.top_subset_Iplus,
    h.future.sided.disjoint_past.mono_left h.bot_subset_Iminus,
    h.future.sided.disjoint.mono h.bot_subset_Iminus h.top_subset_Iplus⟩

/-- **The sides of `S₊`** (the step (4) of the route): its chronological past and future, which are the
images of those of `S`. So `S₊` is acausal and achronal, and a causal relation from a point on or
above it leads on or above it (`IsSided.le_mem`). -/
theorem sided_top [T2Space M] (h : IsPushOff A C S n b r r')
    (hC : C.toPrecausality = A.precausality) :
    IsSided C (top S n b r) (C.Iminus ⊤ (top S n b r)) (C.Iplus ⊤ (top S n b r)) ∧
      stack (pushes b 1) r n '' C.Iminus ⊤ S = C.Iminus ⊤ (top S n b r) ∧
      stack (pushes b 1) r n '' C.Iplus ⊤ S = C.Iplus ⊤ (top S n b r) := by
  have e1 := h.future.image_eq_Iminus rfl le_rfl
  have e2 := h.future.image_eq_Iplus (causallyArcConnected hC) rfl le_rfl
  have := h.future.sided_stack le_rfl
  rw [e1, e2] at this
  exact ⟨this, e1, e2⟩

/-- **The sides of `S₋`.** -/
theorem sided_bot [T2Space M] (h : IsPushOff A C S n b r r')
    (hC : C.toPrecausality = A.precausality) :
    IsSided C (bot S n b r') (C.Iminus ⊤ (bot S n b r')) (C.Iplus ⊤ (bot S n b r')) ∧
      stack (pushes b (-1)) r' n '' C.Iminus ⊤ S = C.Iminus ⊤ (bot S n b r') ∧
      stack (pushes b (-1)) r' n '' C.Iplus ⊤ S = C.Iplus ⊤ (bot S n b r') := by
  have e1 := h.past.image_eq_Iminus rfl le_rfl
  have e2 := h.past.image_eq_Iplus
    (Causal.Causality.dual_causallyArcConnectedOn.2 (causallyArcConnected hC)) rfl le_rfl
  have := (h.past.sided_stack le_rfl).dual
  rw [e1, e2] at this
  exact ⟨this, e2, e1⟩

/-- **The slab** `I⁺(S₋) ∩ I⁻(S₊)` (the step (5) of the route), `S` compact: it is open, in `O` with its
compact closure, homeomorphic to `S × ℝ` with `S` as the level `0` and the lines `{z} × ℝ` strictly
chronological, and its frontier is `S₋ ∪ S₊`. Its closure is the union of the two closed regions,
between `S` and `S₊` and between `S₋` and `S`. -/
theorem slab [T2Space M] (h : IsPushOff A C S n b r r') (hC : C.toPrecausality = A.precausality)
    (hS : IsCompact S) :
    (∃ Ψ : S × ℝ ≃ₜ (C.Iplus ⊤ (bot S n b r') ∩ C.Iminus ⊤ (top S n b r) : Set M),
      ∀ z : S, (Ψ (z, 0) : M) = z ∧ ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
      closure (C.Iplus ⊤ (bot S n b r') ∩ C.Iminus ⊤ (top S n b r)) =
        (S ∪ C.Iplus ⊤ S) ∩ (top S n b r ∪ C.Iminus ⊤ (top S n b r)) ∪
        (S ∪ C.Iminus ⊤ S) ∩ (bot S n b r' ∪ C.Iplus ⊤ (bot S n b r')) ∧
      IsCompact (closure (C.Iplus ⊤ (bot S n b r') ∩ C.Iminus ⊤ (top S n b r))) ∧
      frontier (C.Iplus ⊤ (bot S n b r') ∩ C.Iminus ⊤ (top S n b r)) =
        bot S n b r' ∪ top S n b r := by
  have hsl := h.future.slab_homeomorph h.past hS h.speed_ne_zero h.speed_ne_zero
  have hc := (h.future.isCompact_region hS).union (h.past.isCompact_region hS)
  obtain ⟨-, e1, -⟩ := h.sided_top hC
  obtain ⟨-, -, e2⟩ := h.sided_bot hC
  have e : IsPushChain.slab (C.Iminus ⊤ S) (C.Iplus ⊤ S) (stack (pushes b 1) r n)
      (stack (pushes b (-1)) r' n) = C.Iplus ⊤ (bot S n b r') ∩ C.Iminus ⊤ (top S n b r) := by
    rw [IsPushChain.slab, e1, e2]
  rw [← hsl.2.1] at hc
  rw [e] at hsl hc
  simp only [region, e1, e2] at hsl
  exact ⟨hsl.1, hsl.2.1, hc, hsl.2.2⟩

end IsPushOff

/-- **The push-offs from a given box at `p`.** `M` Hausdorff, `A` a particle structure at κ = −1, `C`
its Causality of record, `S` a compact space-like surface of record, acausal and achronal for `C`, `O`
open with `S ⊆ O ⊆ I⁻(S) ∪ S ∪ I⁺(S)`, `b₀` a push box of `S` in `O` with `p ∈ S` in its nucleus.
There are boxes `b k`, `b 0 = b₀`, and a ball of radius `ρ` about `p` in the chart of `b₀` where `S` is
the graph of `f`, all fixed first, and `ε₀ > 0`, such that for every `0 < ε ≤ ε₀` and every `δ > 0`
there are amplitudes, `ε` for the first push to the future and to the past and `≤ δ` for the others,
giving two push-offs (`IsPushOff`), the graphs of `f + ε` and `f − ε` in that ball. -/
theorem exists_isPushOff [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {S : Set M} (hS : A.IsSpacelikeSurface S)
    (hac : C.IsAcausal S) (hach : C.IsAchronal S) (hK : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (hOW : O ⊆ C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) (b₀ : PushBox A O) {p : M} (hpS : p ∈ S)
    (hp : p ∈ b₀.V) (h₀ : S ∩ b₀.K ⊆ b₀.G) :
    ∃ (n : ℕ) (b : ℕ → PushBox A O) (f : b₀.X → ℝ) (ρ ε₀ : ℝ), 0 < n ∧ b 0 = b₀ ∧ 0 < ε₀ ∧ ε₀ < ρ ∧
      IsGraphAt b₀.e S p f ρ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ δ > 0, ∃ r r' : ℕ → ℝ, r 0 = ε ∧ r' 0 = ε ∧
        (∀ k, 0 < k → k < n → r k ≤ δ ∧ r' k ≤ δ) ∧ IsPushOff A C S n b r r' ∧
        ∀ q ∈ ball (b₀.e p) ρ,
          (b₀.e.symm q ∈ IsPushOff.top S n b r ↔ q.1 = f q.2 + ε) ∧
          (b₀.e.symm q ∈ IsPushOff.bot S n b r' ↔ q.1 = f q.2 - ε) := by
  have hs := isSided_of_isAcausal hA hC hS hac hach
  obtain ⟨m, b, N, hb0, hcore, hcov, hNo, hpN, hNV, hdis⟩ := exists_boxes hA hS hK hO hSO b₀ hp h₀
  have hpe : p ∈ b₀.e.source := b₀.isPushBox.core_subset (b₀.isPushBox.nhd_subset hp).1
  obtain ⟨f, ρ₀, hg⟩ := b₀.isPushBox.graph S hS p hpS hpe
  have hadm : Admissible A b (m + 1) S := ⟨hS, hcore⟩
  obtain ⟨ε₁, hε₁, hε₁δ, hamp⟩ := hadm.exists_amplitude (Nat.succ_pos m)
  rw [hb0] at hε₁δ hamp
  -- the window
  have hQ : b₀.e.target ∩ b₀.e.symm ⁻¹' N ∈ 𝓝 (b₀.e p) := by
    refine inter_mem (b₀.e.open_target.mem_nhds (b₀.e.map_source hpe)) ?_
    have := b₀.e.continuousAt_symm (b₀.e.map_source hpe)
    rw [ContinuousAt, b₀.e.left_inv hpe] at this
    exact this (hNo.mem_nhds hpN)
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.mem_nhds_iff.1 (inter_mem hQ (ball_mem_nhds _ hg.1))
  set ρ := ρ₁ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have h2ρ : 2 * ρ = ρ₁ := by rw [hρ]; ring
  have hin : ∀ q ∈ ball (b₀.e p) (2 * ρ), q ∈ b₀.e.target ∧ b₀.e.symm q ∈ N ∧
      (b₀.e.symm q ∈ S ↔ q.1 = f q.2) := fun q hq => by
    rw [h2ρ] at hq
    exact ⟨(hb₁ hq).1.1, (hb₁ hq).1.2, hg.2.2.1 q (hb₁ hq).2⟩
  have hsub : ball (b₀.e p) ρ ⊆ ball (b₀.e p) (2 * ρ) := ball_subset_ball (by linarith)
  have hg' : IsGraphAt b₀.e S p f ρ := by
    have hρρ : ball (b₀.e p) ρ ⊆ ball (b₀.e p) ρ₀ := fun q hq => (hb₁ (by
      rw [← h2ρ]; exact hsub hq)).2
    refine ⟨hρ0, fun q hq => (hin q (hsub hq)).1, fun q hq => (hin q (hsub hq)).2.2, ?_⟩
    have hy : ∀ y ∈ ball (b₀.e p).2 ρ, y ∈ ball (b₀.e p).2 ρ₀ := fun y hy => by
      have : ((b₀.e p).1, y) ∈ ball (b₀.e p) ρ := by
        rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt hρ0 hy
      exact (le_max_right (dist (b₀.e p).1 (b₀.e p).1) _).trans_lt (hρρ this)
    exact fun y h1 y' h2 => hg.2.2.2 y (hy y h1) y' (hy y' h2)
  refine ⟨m + 1, b, f, ρ, min ε₁ (ρ / 2), Nat.succ_pos m, hb0, lt_min hε₁ (by linarith),
    (min_le_right _ _).trans_lt (by linarith), hg', fun ε hε hεle δ hδ => ?_⟩
  have hε1 : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hε2 : ε < ρ := (hεle.trans (min_le_right _ _)).trans_lt (by linarith)
  have hεb : ε ≤ b₀.δ₀ := hε1.trans hε₁δ
  obtain ⟨r, hr0, hr1, hr2⟩ := exists_amplitudes hadm (σ := 1) (by simp) hε (by rw [hb0]; exact hεb)
    (by rw [hb0]; exact hamp _ (by rw [one_mul, abs_of_pos hε]; exact hε1)) hδ
  obtain ⟨r', hr0', hr1', hr2'⟩ := exists_amplitudes hadm (σ := -1) (by simp) hε
    (by rw [hb0]; exact hεb)
    (by rw [hb0]; exact hamp _ (by rw [neg_one_mul, abs_neg, abs_of_pos hε]; exact hε1)) hδ
  have hKW : ∀ k < m + 1, (b k).K ⊆ C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S := fun k _ =>
    (b k).isPushBox.subset.trans hOW
  refine ⟨r, r', hr0, hr0', fun k h1 h2 => ⟨(hr1 k h2).2.2 h1, (hr1' k h2).2.2 h1⟩,
    ⟨isPushChain_future hC hs hKW (fun k hk => ⟨(hr1 k hk).1, (hr1 k hk).2.1⟩) hr2,
      isPushChain_past hC hs hKW (fun k hk => ⟨(hr1' k hk).1, (hr1' k hk).2.1⟩) hr2', hr2, hr2',
      hcov⟩, ?_⟩
  -- the graphs near `p`
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ s : ℕ → ℝ, s 0 = ε → ∀ q ∈ ball (b₀.e p) ρ,
      (b₀.e.symm q ∈ stack (pushes b σ) s (m + 1) '' S ↔ q.1 = f q.2 + σ * ε) := by
    intro σ hσ s hs0 q hq
    have hσε : |σ * ε| = ε := by rw [abs_mul, hσ, one_mul, abs_of_pos hε]
    set q' : ℝ × b₀.X := (q.1 - σ * ε, q.2) with hq'
    have hq'b : q' ∈ ball (b₀.e p) (2 * ρ) := by
      have hqq : dist q' q < ρ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        refine max_lt ?_ hρ0
        rw [hq']
        simp only [sub_sub_cancel_left, abs_neg]
        rw [hσε]; exact hε2
      have := dist_triangle q' q (b₀.e p)
      rw [mem_ball] at hq ⊢
      linarith
    obtain ⟨-, hqN, -⟩ := hin q (hsub hq)
    obtain ⟨hqt', hqN', hqS'⟩ := hin q' hq'b
    have hmove : b₀.h (σ * ε) (b₀.e.symm q') = b₀.e.symm q := by
      have hV := hNV hqN'
      obtain ⟨k1, k2⟩ := b₀.isPushBox.core (σ * ε) (by rw [hσε]; exact hεb) _
        (b₀.isPushBox.nhd_subset hV).1
      rw [b₀.isPushBox.bump_eq_one _ hV, b₀.e.right_inv hqt', mul_one] at k2
      rw [← b₀.e.left_inv k1, k2]
      congr 1
      exact Prod.ext (by simp only [hq']; ring) rfl
    have hiff : ∀ z, stack (pushes b σ) s (m + 1) z = b₀.e.symm q ↔ z = b₀.e.symm q' := by
      intro z
      rw [stack_eq_iff_of_notMem (g := pushes b σ) (K := fun k => (b k).K)
        (fun j _ _ u z hz => (b j).isPushBox.eq_self _ z hz)
        (fun j h1 h2 => fun h => disjoint_left.1 (hdis j h1 h2) h hqN)]
      rw [hs0, pushes, hb0, ← hmove]
      exact (b₀.h (σ * ε)).injective.eq_iff
    have : b₀.e.symm q ∈ stack (pushes b σ) s (m + 1) '' S ↔ b₀.e.symm q' ∈ S := by
      constructor
      · rintro ⟨z, hz, h⟩; exact (hiff z).1 h ▸ hz
      · exact fun h => ⟨_, h, (hiff _).2 rfl⟩
    rw [this, hqS']
    simp only [hq']
    constructor <;> intro h <;> linarith
  intro q hq
  refine ⟨?_, ?_⟩
  · have := key 1 (by simp) r hr0 q hq
    rwa [one_mul] at this
  · have := key (-1) (by simp) r' hr0' q hq
    rwa [neg_one_mul, ← sub_eq_add_neg] at this

/-- **The points of a causal curve of record are in causal order.** -/
theorem le_of_isCurve (hC : C.toPrecausality = A.precausality) {γ : ℝ → M}
    (hγ : A.IsCurve (KLe (-1)) γ) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' ≤ 1) :
    C.le ⊤ (γ s) (γ s') := by
  rcases hss.eq_or_lt with rfl | hlt
  · exact C.le_refl trivial
  · exact (le_iff_of_toPrecausality hC _ _ _).2 (Relation.TransGen.single
      ⟨fun u => γ (s + (s' - s) * u), hγ.comp_affine hs hlt hs', fun _ _ => trivial, by simp,
        by simp⟩)

/-- **A causal curve of record crosses a sided surface upwards only**: once on or above, it stays on or
above. -/
theorem IsSided.mem_of_isCurve {S P F : Set M} (h : IsSided C S P F)
    (hC : C.toPrecausality = A.precausality) {γ : ℝ → M} (hγ : A.IsCurve (KLe (-1)) γ) {s s' : ℝ}
    (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' ≤ 1) (h0 : γ s ∈ S ∪ F) : γ s' ∈ S ∪ F :=
  h.le_mem (le_of_isCurve hC hγ hs hss hs') h0

/-- **A sided surface is acausal for the causal curves of record**: no non-trivial one joins two of its
points. -/
theorem IsSided.isAcausal_record {S P F : Set M} (h : IsSided C S P F)
    (hC : C.toPrecausality = A.precausality) : A.IsAcausal S := by
  rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
  rcases h.future _ _ (le_of_isCurve hC hγ le_rfl hs.1 hs.2) (Or.inl h0) with e | hF
  · exact hne e
  · rcases h.future _ _ (le_of_isCurve hC hγ hs.1 hs.2 le_rfl) (Or.inr hF) with e | hF'
    · exact disjoint_left.1 h.disjoint_future (e ▸ h1) hF
    · exact disjoint_left.1 h.disjoint_future h1 hF'

/-- **The two push-offs of a compact slice** (BBS § 7.2; T-bbs-s7-slice-pushoff, case (A)). `M`
Hausdorff, `A` a particle structure at κ = −1, `C` its Causality, `S₀` a compact Cauchy surface of
record, `O` open with `S₀ ⊆ O`, `p ∈ S₀`. There are a static chart `e` at `p`, centred at `(e p).2`, a
ball of radius `ρ` about `e p` where `S₀` is the graph of `f`, and `ε₀ > 0` such that for every
`0 < ε ≤ ε₀` there are sets `S₋`, `S₊` with:
* `S₋`, `S₊` are space-like surfaces of record in `O`, homeomorphic to `S₀`, disjoint from `S₀` and
  from each other, `S₋ ⊆ I⁻(S₀)`, `S₀ ⊆ I⁻(S₊)`; in the ball they are the graphs of `f − ε`, `f + ε`;
* each of the three surfaces is sided by its chronological past and future (`IsSided`);
* the slab `I⁺(S₋) ∩ I⁻(S₊)` is open, contains `S₀`, has compact closure in `O` and frontier
  `S₋ ∪ S₊`, and is homeomorphic to `S₀ × ℝ`, `S₀` being the level `0`;
* a causal curve of record from a point of `S₀` to a point of `S₊` stays in the closed region between
  them, and so in the closure of the slab. -/
theorem exists_slicePushOff [T2Space M] (hA : A.IsParticleStructure) {S₀ : Set M}
    (hS : A.IsCauchySurfaceFor C S₀) (hK : IsCompact S₀) (hO : IsOpen O) (hSO : S₀ ⊆ O) {p : M}
    (hp : p ∈ S₀) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2))
      (f : X → ℝ) (ρ ε₀ : ℝ), p ∈ e.source ∧ IsStaticChart A e (e p).2 ν w₀ ∧
      (p ∈ A.sing → ∀ y ∈ e.source, (e y).2 = (e p).2 ↔ y ∈ A.sing) ∧
      (∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e p).2 R ≃ₜ ℂ)) ∧
      IsGraphAt e S₀ p f ρ ∧ 0 < ε₀ ∧ ε₀ < ρ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Sm Sp : Set M,
        (A.IsSpacelikeSurface Sm ∧ A.IsSpacelikeSurface Sp ∧ Sm ⊆ O ∧ Sp ⊆ O ∧
          Nonempty (S₀ ≃ₜ Sm) ∧ Nonempty (S₀ ≃ₜ Sp) ∧
          Disjoint S₀ Sp ∧ Disjoint Sm S₀ ∧ Disjoint Sm Sp ∧
          Sm ⊆ C.Iminus ⊤ S₀ ∧ S₀ ⊆ C.Iminus ⊤ Sp) ∧
        (∀ q ∈ ball (e p) ρ, (e.symm q ∈ Sp ↔ q.1 = f q.2 + ε) ∧
          (e.symm q ∈ Sm ↔ q.1 = f q.2 - ε)) ∧
        (IsSided C S₀ (C.Iminus ⊤ S₀) (C.Iplus ⊤ S₀) ∧ IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm) ∧
          IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp)) ∧
        (IsOpen (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ∧ S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧
          closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧
          IsCompact (closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp)) ∧
          frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp ∧
          ∃ Ψ : S₀ × ℝ ≃ₜ (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp : Set M), ∀ z : S₀, (Ψ (z, 0) : M) = z ∧
            ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
        ∀ γ, A.IsCurve (KLe (-1)) γ → γ 0 ∈ S₀ → γ 1 ∈ Sp → ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (S₀ ∪ C.Iplus ⊤ S₀) ∩ (Sp ∪ C.Iminus ⊤ Sp) ∧
            γ s ∈ closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := by
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S₀ ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨X, i1, i2, i3, e, ν, w₀, β, K, G, V, δ₀, h, H, hpV, hSK, hsing, hdisc⟩ :=
    exists_isPushBox hA hSs hp (hO'o.mem_nhds (hSO' hp))
  let b₀ : PushBox A O' := ⟨X, e, _, ν, w₀, β, K, G, V, δ₀, h, H⟩
  obtain ⟨n, b, f, ρ, ε₀, -, -, hε₀, hε₀ρ, hg, hall⟩ := exists_isPushOff hA hC hSs hac hach hK hO'o
    hSO' inter_subset_right b₀ hp hpV hSK
  refine ⟨X, i1, i2, i3, e, ν, w₀, f, ρ, ε₀, H.core_subset (H.nhd_subset hpV).1, H.isStaticChart,
    hsing, hdisc, hg, hε₀, hε₀ρ, fun ε hε hεle => ?_⟩
  obtain ⟨r, r', -, -, -, hP, hgr⟩ := hall ε hε hεle 1 one_pos
  obtain ⟨d1, d2, d3⟩ := hP.disjoint
  obtain ⟨hΨ, hcl, hcpt, hfr⟩ := hP.slab hC hK
  have hclO : closure (C.Iplus ⊤ (IsPushOff.bot S₀ n b r') ∩ C.Iminus ⊤ (IsPushOff.top S₀ n b r)) ⊆
      O := by
    have t1 := hP.region_top_subset hSO'
    have t2 := hP.region_bot_subset hSO'
    rw [region, (hP.sided_top hC).2.1] at t1
    rw [region, (hP.sided_bot hC).2.2] at t2
    rw [hcl]
    exact (union_subset t1 t2).trans inter_subset_left
  refine ⟨IsPushOff.bot S₀ n b r', IsPushOff.top S₀ n b r,
    ⟨hP.isSpacelikeSurface_bot, hP.isSpacelikeSurface_top,
      (hP.bot_subset hSO').trans inter_subset_left, (hP.top_subset hSO').trans inter_subset_left,
      ⟨(stack (pushes b (-1)) r' n).image S₀⟩, ⟨(stack (pushes b 1) r n).image S₀⟩, d1, d2, d3,
      hP.bot_subset_Iminus, hP.subset_Iminus_top⟩, hgr,
    ⟨hs, (hP.sided_bot hC).1, (hP.sided_top hC).1⟩,
    ⟨C.isOpen_Iplus.inter C.isOpen_Iminus, fun z hz => ⟨hP.subset_Iplus_bot hz,
      hP.subset_Iminus_top hz⟩, hclO, hcpt, hfr, hΨ⟩, fun γ hγ h0 h1 s hs' => ?_⟩
  have hin : γ s ∈ (S₀ ∪ C.Iplus ⊤ S₀) ∩ (IsPushOff.top S₀ n b r ∪
      C.Iminus ⊤ (IsPushOff.top S₀ n b r)) :=
    ⟨hs.le_mem (le_of_isCurve hC hγ le_rfl hs'.1 hs'.2) (Or.inl h0),
      (hP.sided_top hC).1.le_mem_past (le_of_isCurve hC hγ hs'.1 hs'.2 le_rfl) (Or.inl h1)⟩
  exact ⟨hin, by rw [hcl]; exact Or.inl hin⟩

/-! ## 9. An instance -/

/-- **Instance**: the Fuchsian spacetime `M(S) = ℝ × S` of the hyperbolic cone sphere with three cone
points of angle `π/2`, its Cauchy surface `{0} × S`, compact, and a point `p` of it on a particle:
all the hypotheses of `exists_slicePushOff` at once, with `O = ℝ × S`. -/
theorem exists_slicePushOff_instance :
    ∃ (S : Type) (_ : TopologicalSpace S) (A : SingularKStructure (-1) (ℝ × S))
      (C : Causal.Causality (ℝ × S)) (S₀ : Set (ℝ × S)) (p : ℝ × S),
      T2Space (ℝ × S) ∧ A.IsParticleStructure ∧ A.IsCauchySurfaceFor C S₀ ∧ IsCompact S₀ ∧
        p ∈ S₀ ∧ p ∈ A.sing := by
  obtain ⟨t, -⟩ := exists_hypTriangle (fun _ => Real.pi / 4) (fun _ => by positivity)
    (by linarith [Real.pi_pos])
  obtain ⟨-, -, -, hsing, -, -, -, hC⟩ := t.fuchsK_cauchyClass
  have hrec := t.coneStructure.toPrecausality_staticCausality t.isConeMetric
  refine ⟨t.HypDouble, inferInstance, t.coneStructure.fuchsK, Causal.staticCausality t.HypDouble,
    {x | x.1 = 0}, (0, t.vertex 0), inferInstance, t.fuchsK_isParticleStructure,
    ((hC _ hrec).2.2.2.1 0).1, t.isCompact_level 0, rfl, ?_⟩
  rw [hsing]
  exact ⟨trivial, 0, rfl⟩

end PushOff

end GX.SlicePushOff
