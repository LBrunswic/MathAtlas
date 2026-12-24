import GX.Lorentz.SlicePushOff
import GX.Lorentz.CountableCofinality
import GX.Lorentz.HypConeBall
import GX.Lorentz.FuchsianLevels
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# BBS § 7.2, research: the two push-offs of a slice that is not assumed compact, and the slab between them

Target `T-bbs-s7-slice-pushoff-noncompact` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; case
(B) of `papers/bbs/NOTES-3+1.md` N68 § 4; DEC-269, DEC-292). No ledger label is marked: this is a link
toward `bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex` l.3031–3040) and
`bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042). **0 `sorry`**, standard axioms only.

> For compact `S₀` the composition is finite. In general the displacements are bounded by `2^{−i}` times
> a distance, so that near each point only finitely many pushes act (N68 § 4)

How it is done. The boxes, a locally finite sequence, are fixed first; then one function `φ`,
continuous, with compact sublevel sets and `k ≤ φ` on the support of the box `k` (a partition of
unity). The push `k` is asked to change `φ` by at most `2^(−k−1)`. So a point `z` never leaves
`{φ < φ z + 1}` and meets no support after the step `φ z + 1`: near each point the infinite
composition is a finite one, and what `GX/Lorentz/SlicePushOff.lean` proves of finite chains passes to it.

## Main declarations

* **`GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components`**: the target, every
  clause in one statement.
* **`GX.SlicePushOffSeq.exists_isPushOffSeq`**: the same with its data, from a given box `b₀`
  at `p`, hence in a chart of one's choice; the boxes, `φ`, `f` and the ball are fixed before `ε`; for
  every small `ε` and any `δ k > 0`, amplitudes `ε` for the first box and `≤ δ k` for the others.
* `IsPushOffSeq A C S b r r' φ H H'`: the data. `S₊ = H(S)`, `S₋ = H'(S)`. From it: `lt_top`, `bot_lt`,
  `isSpacelikeSurface_top`, `isSpacelikeSurface_bot`, `top_subset`, `bot_subset`, `disjoint`,
  `sided_top`, `sided_bot`, `slab`, `closure_slab_subset`, `mem_region_of_isCurve`.
* For any Causality, without charts: `IsPushRoom` (an infinite sequence of push steps with `φ`),
  `IsPushSeq` (with its composition `H`), `IsPushRoom.exists_limit` (`H` exists and is a
  homeomorphism), `IsPushSeq.sided`, `image_eq_Iplus`, `image_eq_Iminus`, `IsPushSeq.hasTracks` (the
  closed region between `S` and `H(S)`, by accumulated displacement).
* `slab_homeomorph`: the slab between two homeomorphisms with tracks, `S` closed, not compact.
* `exists_boxes_seq`, `exists_exhaustion`, `exists_amplitudes_seq`: boxes, `φ`, amplitudes.
* **`secondCountableTopology_of_countable_components`**: a space-like surface of record with countably
  many components is second countable; `secondCountableTopology_of_isCauchySurfaceFor`: then so is `M`,
  if the surface is Cauchy. `countable_of_punctures` is the topological step.
* Instance: `exists_slicePushOff_of_countable_components_instance`, `ℝ × HypPlaneCone θ`, the level
  `{t = 0}`, not compact, a point on the particle.

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓ `T2Space M`, `A.IsParticleStructure` |
| `C` its Causality of record, `S₀` a Cauchy surface of record | ✓ `IsCauchySurfaceFor`; ⚠ weakened in `exists_isPushOffSeq`: space-like of record, acausal and achronal for `C`; there `O ⊆ I⁻(S) ∪ S ∪ I⁺(S)`, which a smaller `O` always satisfies (`IsSided.isOpen_union`), and `M` σ-compact, which is a theorem for `S₀` (`secondCountableTopology_of_isCauchySurfaceFor`) |
| `S₀` with countably many components | ✓ `Countable (ConnectedComponents S₀)`; second countability of `S₀` and of `M` is proved from it, not assumed |
| `O` an open neighbourhood, `p ∈ S₀` | ✓ |
| `S₋, S₊ ⊆ O` space-like of record, homeomorphic to `S₀`, pairwise disjoint | ✓ |
| `S₋ ⊆ I⁻(S₀)`, `S₀ ⊆ I⁻(S₊)` | ✓ |
| near `p` the graphs of `f ± ε` in one static chart | ✓ on one ball about `e p`, chart, `f` and ball fixed before `ε`, for every `0 < ε ≤ ε₀` |
| `M′ ⊆ O` open, frontier `S₋ ∪ S₊`, `S₀ ⊆ M′`, `M′ ≃ₜ S₀ × ℝ` | ✓ `M′ = I⁺(S₋) ∩ I⁻(S₊)`, `S₀` the level `0` |
| the closure of `M′` in `O`, not said compact | ✓ |
| a causal curve from `S₀` to `S₊` stays in the closed slab | ✓ `IsCurve (KLe (−1))` on `[0, 1]` |

## SCOPE (disclosed)

* **(a) Not claimed**: that `S₋` and `S₊` are Cauchy surfaces of record. They are space-like of record,
  acausal and achronal. That they can be taken Cauchy: `GX.CauchyTrap.exists_slicePushOff_isCauchySurfaceFor`.
* **(b) `H` and `H'` depend on `ε`**, and so do `S₊` and `S₋`; the boxes and `φ` do not.
* **(c) The slab** is not a family of pushed surfaces: its levels `S₀ × {s}`, `s ≠ 0`, are not claimed
  space-like. The lines `{z} × ℝ` are strictly chronological.
* **(d) `tracks_chain` and `exists_slabMap`** repeat the proofs of `IsPushChain.exists_tracks` and
  `IsPushChain.exists_slabMap`: the first with explicit formulas, needed to compare the tracks of
  chains of different lengths, the second for two homeomorphisms instead of two finite chains.
* **(e) The instance** has one component. No instance with infinitely many is given.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric
open GX.SlicePushOff

namespace GX.SlicePushOffSeq

open IsPushStep (trackDom trackMap)
open IsPushChain (region slab)

/-! ## 1. An infinite sequence of pushes that moves no point far -/

section Seq

variable {M : Type*} [TopologicalSpace M]

/-- **An infinite sequence of pushes with room**: every finite part is a push chain from the sided
surface `(S, P, F)`, and there is an exhaustion function `φ` (continuous, with compact sublevel sets)
such that the support `K k` lies in `{k ≤ φ}` and the push `k` changes `φ` by at most `2^(−k−1)`. So
a point `z` meets no support after the step `φ z + 1`. -/
structure IsPushRoom (C : Causal.Causality M) (S P F : Set M) (K : ℕ → Set M) (r : ℕ → ℝ)
    (g : ℕ → ℝ → M ≃ₜ M) (ℓ : ℕ → M → ℝ) (φ : M → ℝ) : Prop where
  chain : ∀ n, IsPushChain C S P F n K r g ℓ
  continuous_exh : Continuous φ
  isCompact_exh : ∀ c, IsCompact {z | φ z ≤ c}
  le_exh : ∀ k, ∀ z ∈ K k, (k : ℝ) ≤ φ z
  room : ∀ k z, ∀ u ∈ Icc 0 (r k), |φ (g k u z) - φ z| ≤ (1 / 2) ^ (k + 1)

/-- **The infinite composition** `H` of a sequence of pushes with room: on `{φ + 1 ≤ n}` it is the
composition of the first `n` pushes, and so is its inverse. -/
structure IsPushSeq (C : Causal.Causality M) (S P F : Set M) (K : ℕ → Set M) (r : ℕ → ℝ)
    (g : ℕ → ℝ → M ≃ₜ M) (ℓ : ℕ → M → ℝ) (φ : M → ℝ) (H : M ≃ₜ M) : Prop extends
    IsPushRoom C S P F K r g ℓ φ where
  limit : ∀ (n : ℕ) z, φ z + 1 ≤ n → H z = stack g r n z
  limit_symm : ∀ (n : ℕ) z, φ z + 1 ≤ n → H.symm z = (stack g r n).symm z

variable {C : Causal.Causality M} {S P F : Set M} {K : ℕ → Set M} {r : ℕ → ℝ}
  {g : ℕ → ℝ → M ≃ₜ M} {ℓ : ℕ → M → ℝ} {φ : M → ℝ} {H : M ≃ₜ M}

omit [TopologicalSpace M] in
/-- An index after which `z` does not move. -/
theorem exists_index (φ : M → ℝ) (z w : M) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ φ z + 2 ≤ n ∧ φ w + 2 ≤ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (φ z + 2) (φ w + 2))
  refine ⟨max m n, le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left _ _).trans (hn.trans (by exact_mod_cast le_max_right m n))
  · exact (le_max_right _ _).trans (hn.trans (by exact_mod_cast le_max_right m n))

namespace IsPushRoom

theorem step (h : IsPushRoom C S P F K r g ℓ φ) (k : ℕ) :
    IsPushStep C (stack g r k '' S) (stack g r k '' P) (stack g r k '' F) (K k) (r k) (g k) (ℓ k) :=
  (h.chain (k + 1)).step k k.lt_succ_self

theorem mem_time (h : IsPushRoom C S P F K r g ℓ φ) (k : ℕ) : r k ∈ Icc 0 (r k) :=
  ⟨(h.step k).pos.le, le_rfl⟩

/-- **No point goes far**: the first `n` pushes change `φ` by at most `1 − 2^(−n)`. -/
theorem abs_stack (h : IsPushRoom C S P F K r g ℓ φ) (n : ℕ) (z : M) :
    |φ (stack g r n z) - φ z| ≤ 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp [stack_zero]
  | succ n ih =>
    have h1 := h.room n (stack g r n z) (r n) (h.mem_time n)
    rw [stack_succ]
    have h2 := abs_sub_le (φ (g n (r n) (stack g r n z))) (φ (stack g r n z)) (φ z)
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    rw [h3] at h1 ⊢
    linarith

theorem abs_stack_lt (h : IsPushRoom C S P F K r g ℓ φ) (n : ℕ) (z : M) :
    |φ (stack g r n z) - φ z| < 1 :=
  (h.abs_stack n z).trans_lt (by have : (0 : ℝ) < (1 / 2) ^ n := by positivity
                                 linarith)

/-- After the step `φ z + 1` the point `z` is off the supports. -/
theorem stack_notMem (h : IsPushRoom C S P F K r g ℓ φ) {n : ℕ} {z : M} (hn : φ z + 1 ≤ n) :
    stack g r n z ∉ K n := fun hK => by
  have h1 := h.le_exh n _ hK
  have h2 := (abs_lt.1 (h.abs_stack_lt n z)).2
  linarith

theorem stack_eq (h : IsPushRoom C S P F K r g ℓ φ) {n m : ℕ} {z : M} (hn : φ z + 1 ≤ n)
    (hnm : n ≤ m) : stack g r m z = stack g r n z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [stack_succ, (h.step m).eq_self _ _ (h.stack_notMem (hn.trans (by exact_mod_cast hm))), ih]

theorem stack_symm_eq (h : IsPushRoom C S P F K r g ℓ φ) {n m : ℕ} {z : M} (hn : φ z + 1 ≤ n)
    (hnm : n ≤ m) : (stack g r m).symm z = (stack g r n).symm z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hz : z ∉ K m := fun hK => by
      have h1 := h.le_exh m _ hK
      have h2 : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [← ih, Homeomorph.symm_apply_eq, stack_succ, Homeomorph.apply_symm_apply,
      (h.step m).eq_self _ _ hz]

/-- **The infinite composition is a homeomorphism.** -/
theorem exists_limit (h : IsPushRoom C S P F K r g ℓ φ) : ∃ H : M ≃ₜ M,
    IsPushSeq C S P F K r g ℓ φ H := by
  let N : M → ℕ := fun z => ⌈φ z⌉₊ + 1
  have hN : ∀ z, φ z + 1 ≤ N z := fun z => by
    have := Nat.le_ceil (φ z)
    simp only [N]; push_cast; linarith
  have e1 : ∀ (n : ℕ) z, φ z + 1 ≤ n → stack g r (N z) z = stack g r n z := fun n z hn => by
    rcases le_total n (N z) with q | q
    · exact h.stack_eq hn q
    · exact (h.stack_eq (hN z) q).symm
  have e2 : ∀ (n : ℕ) z, φ z + 1 ≤ n → (stack g r (N z)).symm z = (stack g r n).symm z :=
    fun n z hn => by
      rcases le_total n (N z) with q | q
      · exact h.stack_symm_eq hn q
      · exact (h.stack_symm_eq (hN z) q).symm
  have hev : ∀ z, ∃ n : ℕ, ∀ᶠ w in 𝓝 z, φ w + 1 ≤ n := fun z => by
    obtain ⟨n, -, hn, -⟩ := exists_index φ z z 0
    refine ⟨n, ?_⟩
    filter_upwards [h.continuous_exh.continuousAt.eventually (gt_mem_nhds (lt_add_one (φ z)))] with w hw
    linarith
  let H : M ≃ₜ M :=
    { toFun := fun z => stack g r (N z) z
      invFun := fun z => (stack g r (N z)).symm z
      left_inv := fun z => by
        obtain ⟨n, -, h1, h2⟩ := exists_index φ z (stack g r (N z) z) 0
        show (stack g r (N (stack g r (N z) z))).symm (stack g r (N z) z) = z
        rw [e2 n _ (by linarith), e1 n z (by linarith), Homeomorph.symm_apply_apply]
      right_inv := fun z => by
        obtain ⟨n, -, h1, h2⟩ := exists_index φ z ((stack g r (N z)).symm z) 0
        show stack g r (N ((stack g r (N z)).symm z)) ((stack g r (N z)).symm z) = z
        rw [e1 n _ (by linarith), e2 n z (by linarith), Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_iff_continuousAt.2 fun z => by
        obtain ⟨n, hn⟩ := hev z
        refine (stack g r n).continuous.continuousAt.congr ?_
        filter_upwards [hn] with w hw using (e1 n w hw).symm
      continuous_invFun := continuous_iff_continuousAt.2 fun z => by
        obtain ⟨n, hn⟩ := hev z
        refine (stack g r n).symm.continuous.continuousAt.congr ?_
        filter_upwards [hn] with w hw using (e2 n w hw).symm }
  exact ⟨H, h, fun n z hn => e1 n z hn, fun n z hn => e2 n z hn⟩

/-- A point of `S` has speed `0` at every step after `φ z + 1`. -/
theorem speed_eq_zero (h : IsPushRoom C S P F K r g ℓ φ) {n : ℕ} {z : M} (hz : z ∈ S)
    (hn : φ z + 1 ≤ n) : ℓ n (stack g r n z) = 0 := by
  by_contra hℓ
  have hs := h.step n
  have h1 := hs.lt_push ⟨z, hz, rfl⟩ hℓ (h.mem_time n) hs.pos.ne'
  rw [hs.eq_self _ _ (h.stack_notMem hn)] at h1
  exact hs.sided.isAchronal _ ⟨z, hz, rfl⟩ _ ⟨z, hz, rfl⟩ h1

end IsPushRoom

namespace IsPushSeq

/-- **Near each point the last surface and its sides are those of a finite chain.** -/
theorem mem_image_iff (h : IsPushSeq C S P F K r g ℓ φ H) (T : Set M) {n : ℕ} {w : M}
    (hn : φ w + 1 ≤ n) : w ∈ H '' T ↔ w ∈ stack g r n '' T := by
  rw [← H.preimage_symm, ← (stack g r n).preimage_symm, mem_preimage, mem_preimage,
    h.limit_symm n w hn]

theorem image_union (h : IsPushSeq C S P F K r g ℓ φ H) :
    H '' P ∪ H '' S ∪ H '' F = P ∪ S ∪ F := by
  ext w
  obtain ⟨n, -, hn, -⟩ := exists_index φ w w 0
  have hn' : φ w + 1 ≤ n := by linarith
  simp only [mem_union, h.mem_image_iff _ hn']
  rw [← mem_union, ← mem_union, (h.chain n).stack_union le_rfl]
  simp only [mem_union]

/-- **The sides of the limit surface.** The relation between two points is read in a finite chain. -/
theorem sided (h : IsPushSeq C S P F K r g ℓ φ H) : IsSided C (H '' S) (H '' P) (H '' F) := by
  have hs := (h.chain 0).sided
  refine ⟨H.isOpenMap _ hs.isOpen_past, H.isOpenMap _ hs.isOpen_future,
    by rw [h.image_union]; exact hs.isOpen_union, (disjoint_image_iff H.injective).2 hs.disjoint_past,
    (disjoint_image_iff H.injective).2 hs.disjoint_future,
    (disjoint_image_iff H.injective).2 hs.disjoint, ?_, ?_, fun a b hab ha => ?_, fun a b hab hb => ?_⟩
  · rw [← H.image_closure]; exact image_mono hs.subset_closure_past
  · rw [← H.image_closure]; exact image_mono hs.subset_closure_future
  · obtain ⟨n, -, h1, h2⟩ := exists_index φ a b 0
    rw [mem_union, h.mem_image_iff _ (n := n) (by linarith),
      h.mem_image_iff _ (n := n) (by linarith)] at ha
    rw [h.mem_image_iff _ (n := n) (by linarith)]
    exact ((h.chain n).sided_stack le_rfl).future a b hab ha
  · obtain ⟨n, -, h1, h2⟩ := exists_index φ a b 0
    rw [mem_union, h.mem_image_iff _ (n := n) (by linarith),
      h.mem_image_iff _ (n := n) (by linarith)] at hb
    rw [h.mem_image_iff _ (n := n) (by linarith)]
    exact ((h.chain n).sided_stack le_rfl).past a b hab hb

/-- The point goes to its chronological future or does not move, from any stage to the limit. -/
theorem eq_or_lt (h : IsPushSeq C S P F K r g ℓ φ H) (k : ℕ) (z : M) :
    H z = stack g r k z ∨ C.lt ⊤ (stack g r k z) (H z) := by
  obtain ⟨n, hk, hn, -⟩ := exists_index φ z z k
  rw [h.limit n z (by linarith)]
  exact (h.chain n).eq_or_lt_stack hk le_rfl z

theorem le_limit (h : IsPushSeq C S P F K r g ℓ φ H) (k : ℕ) (z : M) :
    C.le ⊤ (stack g r k z) (H z) := by
  rcases h.eq_or_lt k z with e | e
  · rw [e]; exact C.le_refl trivial
  · exact C.le_of_lt e

/-- **A point of `S` with a non-zero speed at some step moves.** -/
theorem lt_limit (h : IsPushSeq C S P F K r g ℓ φ H) {z : M} (hz : z ∈ S)
    (hℓ : ∃ k, ℓ k z ≠ 0) : C.lt ⊤ z (H z) := by
  obtain ⟨k, hk⟩ := hℓ
  obtain ⟨n, hkn, hn, -⟩ := exists_index φ z z (k + 1)
  rw [h.limit n z (by linarith)]
  exact (h.chain n).lt_stack hz hkn hk

theorem subset_past (h : IsPushSeq C S P F K r g ℓ φ H) : S ⊆ H '' S ∪ H '' P := fun z hz => by
  have := h.le_limit 0 z
  rw [stack_zero] at this
  exact h.sided.le_mem_past this (Or.inl ⟨z, hz, rfl⟩)

theorem image_future_subset (h : IsPushSeq C S P F K r g ℓ φ H) : H '' F ⊆ F := fun w hw => by
  obtain ⟨n, -, hn, -⟩ := exists_index φ w w 0
  rw [h.mem_image_iff _ (n := n) (by linarith)] at hw
  have := (h.chain n).future_anti (Nat.zero_le n) le_rfl hw
  rwa [image_stack_zero] at this

/-- **The future side of the limit surface is its chronological future.** -/
theorem image_eq_Iplus (h : IsPushSeq C S P F K r g ℓ φ H) (hC : C.CausallyArcConnected)
    (hF : F = C.Iplus ⊤ S) : H '' F = C.Iplus ⊤ (H '' S) := by
  have hs := (h.chain 0).sided
  apply Subset.antisymm
  · intro b hb
    obtain ⟨a, ha, hab⟩ : b ∈ C.Iplus ⊤ S := hF ▸ h.image_future_subset hb
    obtain ⟨c, hc, -, hcb⟩ := h.sided.exists_crossing hC hab (h.subset_past ha) hb
      fun c hac _ => by
        rw [h.image_union]
        exact (hs.le_mem hac (Or.inl ha)).elim (fun h => Or.inl (Or.inr h)) Or.inr
    exact ⟨c, hc, hcb⟩
  · rintro b ⟨a, ha, hab⟩
    exact h.sided.mem_future_of_lt hab (Or.inl ha)

/-- **The past side of the limit surface is its chronological past.** -/
theorem image_eq_Iminus [T2Space M] (h : IsPushSeq C S P F K r g ℓ φ H) (hPu : C.PushUp)
    (hP : P = C.Iminus ⊤ S) : H '' P = C.Iminus ⊤ (H '' S) := by
  apply Subset.antisymm
  · intro b hb
    obtain ⟨n, -, hn, -⟩ := exists_index φ b b 0
    rw [h.mem_image_iff _ (n := n) (by linarith), (h.chain n).image_eq_Iminus hP le_rfl] at hb
    obtain ⟨_, ⟨z, hz, rfl⟩, hbz⟩ := hb
    exact ⟨_, ⟨z, hz, rfl⟩, hPu.lt_of_lt_of_le hbz (h.le_limit n z)⟩
  · rintro b ⟨a, ha, hab⟩
    exact h.sided.mem_past_of_lt hab (Or.inl ha)

theorem mem_region_iff (h : IsPushSeq C S P F K r g ℓ φ H) {n : ℕ} {w : M} (hn : φ w + 1 ≤ n) :
    w ∈ region S P F H ↔ w ∈ region S P F (stack g r n) := by
  simp only [region, mem_inter_iff, mem_union, h.mem_image_iff _ hn]

/-- **The region between `S` and the limit surface lies in `S` and the supports.** -/
theorem region_subset (h : IsPushSeq C S P F K r g ℓ φ H) : region S P F H ⊆ S ∪ ⋃ k, K k :=
  fun w hw => by
    obtain ⟨n, -, hn, -⟩ := exists_index φ w w 0
    rw [h.mem_region_iff (n := n) (by linarith)] at hw
    exact (h.chain n).region_subset hw |>.imp_right fun h' => by
      obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 h'
      exact mem_iUnion.2 ⟨k, hk⟩

theorem image_subset_region (h : IsPushSeq C S P F K r g ℓ φ H) : H '' S ⊆ region S P F H := by
  rintro _ ⟨z, hz, rfl⟩
  have := h.le_limit 0 z
  rw [stack_zero] at this
  exact ⟨(h.chain 0).sided.le_mem this (Or.inl hz), Or.inl ⟨z, hz, rfl⟩⟩

end IsPushSeq

/-! ## 2. The tracks, by an explicit formula -/

/-- **The length of the track** of `z` after `n` pushes: the accumulated displacement. -/
def trackLen (g : ℕ → ℝ → M ≃ₜ M) (r : ℕ → ℝ) (ℓ : ℕ → M → ℝ) : ℕ → M → ℝ
  | 0, _ => 0
  | n + 1, z => trackLen g r ℓ n z + r n * ℓ n (stack g r n z)

/-- **The point of the track** of `p.1` at the displacement `p.2`, for `n` pushes. -/
def trackPos (g : ℕ → ℝ → M ≃ₜ M) (r : ℕ → ℝ) (ℓ : ℕ → M → ℝ) : ℕ → M × ℝ → M
  | 0, p => p.1
  | n + 1, p => if p.2 ≤ trackLen g r ℓ n p.1 then trackPos g r ℓ n p else
      trackMap (g n) (ℓ n) (stack g r n p.1, p.2 - trackLen g r ℓ n p.1)

/-- **`H` has tracks from `S`**: the closed region between `S` and `H(S)` is `{(z, s) | z ∈ S,
0 ≤ s ≤ L z}` by `Φ`, continuous and injective, strictly chronological in `s`, from `z` at `0` to
`H z` at `L z`; and `Φ(z, s)` is not far from `z`, as measured by `φ`. -/
def HasTracks (C : Causal.Causality M) (S P F : Set M) (φ : M → ℝ) (H : M ≃ₜ M) : Prop :=
  ∃ (L : M → ℝ) (Φ : M × ℝ → M), ContinuousOn L S ∧ (∀ z ∈ S, 0 ≤ L z) ∧
    ContinuousOn Φ (trackDom S L) ∧ InjOn Φ (trackDom S L) ∧
    Φ '' trackDom S L = region S P F H ∧ (∀ z ∈ S, Φ (z, 0) = z) ∧
    (∀ z ∈ S, Φ (z, L z) = H z) ∧
    (∀ z ∈ S, ∀ s s', 0 ≤ s → s < s' → s' ≤ L z → C.lt ⊤ (Φ (z, s)) (Φ (z, s'))) ∧
    ∀ p ∈ trackDom S L, |φ (Φ p) - φ p.1| ≤ 1

/-- `GX.SlicePushOff.IsPushChain.exists_tracks` with the explicit `trackLen` and `trackPos` (same
proof): their compatibility for different `n` is what the infinite composition needs. -/
theorem tracks_chain [T2Space M] {n : ℕ} (h : IsPushChain C S P F n K r g ℓ) :
    ContinuousOn (trackLen g r ℓ n) S ∧ (∀ z ∈ S, 0 ≤ trackLen g r ℓ n z) ∧
      ContinuousOn (trackPos g r ℓ n) (trackDom S (trackLen g r ℓ n)) ∧
      InjOn (trackPos g r ℓ n) (trackDom S (trackLen g r ℓ n)) ∧
      trackPos g r ℓ n '' trackDom S (trackLen g r ℓ n) = region S P F (stack g r n) ∧
      (∀ z ∈ S, trackPos g r ℓ n (z, 0) = z) ∧
      (∀ z ∈ S, trackPos g r ℓ n (z, trackLen g r ℓ n z) = stack g r n z) ∧
      ∀ z ∈ S, ∀ s s', 0 ≤ s → s < s' → s' ≤ trackLen g r ℓ n z →
        C.lt ⊤ (trackPos g r ℓ n (z, s)) (trackPos g r ℓ n (z, s')) := by
  induction n with
  | zero =>
    refine ⟨continuousOn_const, fun _ _ => le_rfl, continuous_fst.continuousOn,
      ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun z _ s s' h1 h2 h3 =>
        absurd h3 (by rw [trackLen]; linarith)⟩
    · rintro ⟨z, s⟩ ⟨-, h1, h2⟩ ⟨z', s'⟩ ⟨-, h1', h2'⟩ e
      exact Prod.ext e (by simp only [trackLen] at h1 h2 h1' h2' ⊢; linarith)
    · simp only [region, image_stack_zero]
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩; exact ⟨Or.inl hp.1, Or.inl hp.1⟩
      · rintro w ⟨h1, h2⟩
        exact ⟨(w, 0), ⟨h.sided.mem_inter h1 h2, le_rfl, le_rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨hL, hL0, hΦ, hinj, himg, h0, h1, hlt⟩ := ih (h.mono n.le_succ)
    set L := trackLen g r ℓ n with hLdef
    set Φ := trackPos g r ℓ n with hΦdef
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
    have eL : trackLen g r ℓ (n + 1) = L' := rfl
    have eΦ : trackPos g r ℓ (n + 1) = Φ' := rfl
    rw [eL, eΦ]
    refine ⟨hL'c, fun z hz => add_nonneg (hL0 z hz) (hsp z), ?_, ?_, ?_, ?_, ?_, ?_⟩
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

namespace IsPushRoom

theorem trackLen_eq (h : IsPushRoom C S P F K r g ℓ φ) {n m : ℕ} {z : M} (hz : z ∈ S)
    (hn : φ z + 1 ≤ n) (hnm : n ≤ m) : trackLen g r ℓ m z = trackLen g r ℓ n z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [trackLen, h.speed_eq_zero hz (hn.trans (by exact_mod_cast hm)), mul_zero, add_zero, ih]

theorem trackPos_eq (h : IsPushRoom C S P F K r g ℓ φ) {n m : ℕ} {p : M × ℝ} (hz : p.1 ∈ S)
    (hn : φ p.1 + 1 ≤ n) (hnm : n ≤ m) (hp : p.2 ≤ trackLen g r ℓ n p.1) :
    trackPos g r ℓ m p = trackPos g r ℓ n p := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [trackPos, if_pos (by rw [h.trackLen_eq hz hn hm]; exact hp), ih]

/-- **The tracks do not go far.** -/
theorem abs_trackPos [T2Space M] (h : IsPushRoom C S P F K r g ℓ φ) (n : ℕ) :
    ∀ p ∈ trackDom S (trackLen g r ℓ n), |φ (trackPos g r ℓ n p) - φ p.1| ≤ 1 - (1 / 2) ^ n := by
  induction n with
  | zero => intro p _; simp [trackPos]
  | succ n ih =>
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    have h4 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    rintro p ⟨hpS, hp0, hp1⟩
    by_cases hp : p.2 ≤ trackLen g r ℓ n p.1
    · rw [trackPos, if_pos hp, h3]
      have := ih p ⟨hpS, hp0, hp⟩
      linarith
    · rw [trackPos, if_neg hp]
      have hd : (stack g r n p.1, p.2 - trackLen g r ℓ n p.1) ∈
          trackDom (stack g r n '' S) fun a => r n * ℓ n a :=
        ⟨⟨_, hpS, rfl⟩, by simp only; linarith, by
          rw [trackLen] at hp1; simp only at hp1 ⊢; linarith⟩
      obtain ⟨u, hu, e⟩ := (h.step n).exists_time hd
      simp only at e
      rw [e, (h.step n).trackMap_mul ⟨_, hpS, rfl⟩ hu]
      have h1 := h.room n (stack g r n p.1) u hu
      have h2 := abs_sub_le (φ (g n u (stack g r n p.1))) (φ (stack g r n p.1)) (φ p.1)
      have h5 := h.abs_stack n p.1
      rw [h3] at h1 ⊢
      linarith

end IsPushRoom

/-- **The tracks of the infinite composition**: near each point they are those of a finite chain. -/
theorem IsPushSeq.hasTracks [T2Space M] (h : IsPushSeq C S P F K r g ℓ φ H) :
    HasTracks C S P F φ H := by
  let N : M → ℕ := fun z => ⌈φ z⌉₊ + 1
  have hN : ∀ z, φ z + 1 ≤ N z := fun z => by
    have := Nat.le_ceil (φ z)
    simp only [N]; push_cast; linarith
  set L : M → ℝ := fun z => trackLen g r ℓ (N z) z with hL
  set Φ : M × ℝ → M := fun p => trackPos g r ℓ (N p.1) p with hΦ
  have eL : ∀ (n : ℕ), ∀ z ∈ S, φ z + 1 ≤ n → L z = trackLen g r ℓ n z := fun n z hz hn => by
    rcases le_total n (N z) with q | q
    · exact h.trackLen_eq hz hn q
    · exact (h.trackLen_eq hz (hN z) q).symm
  have eΦ : ∀ (n : ℕ), ∀ p ∈ trackDom S L, φ p.1 + 1 ≤ n →
      p ∈ trackDom S (trackLen g r ℓ n) ∧ Φ p = trackPos g r ℓ n p := fun n p hp hn => by
    have e := eL n p.1 hp.1 hn
    refine ⟨⟨hp.1, hp.2.1, e ▸ hp.2.2⟩, ?_⟩
    rcases le_total n (N p.1) with q | q
    · exact h.trackPos_eq hp.1 hn q (e ▸ hp.2.2)
    · exact (h.trackPos_eq hp.1 (hN _) q hp.2.2).symm
  have hT := fun n => tracks_chain (h.chain n)
  have hL0 : ∀ z ∈ S, 0 ≤ L z := fun z hz => (hT _).2.1 z hz
  have hop : ∀ n : ℕ, IsOpen {z | φ z + 1 < n} := fun n =>
    isOpen_lt (h.continuous_exh.add continuous_const) continuous_const
  have hbd : ∀ n, ∀ p ∈ trackDom S (trackLen g r ℓ n), |φ (trackPos g r ℓ n p) - φ p.1| < 1 :=
    fun n p hp => (h.abs_trackPos n p hp).trans_lt (by
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      linarith)
  refine ⟨L, Φ, fun z hz => ?_, hL0, fun p hp => ?_, fun p hp p' hp' he => ?_, ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz s s' h1 h2 h3 => ?_, fun p hp => ?_⟩
  · obtain ⟨n, -, hn, -⟩ := exists_index φ z z 0
    refine ((hT n).1 z hz).congr_of_eventuallyEq ?_ (eL n z hz (by linarith))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hop n).mem_nhds (show φ z + 1 < n by linarith))] with w hw hw'
    exact eL n w hw (le_of_lt hw')
  · obtain ⟨n, -, hn, -⟩ := exists_index φ p.1 p.1 0
    have hnh : {q : M × ℝ | φ q.1 + 1 < n} ∈ 𝓝 p :=
      ((hop n).preimage continuous_fst).mem_nhds (show φ p.1 + 1 < n by linarith)
    have h1 := (hT n).2.2.1 p (eΦ n p hp (by linarith)).1
    have h2 : ContinuousWithinAt (trackPos g r ℓ n) (trackDom S L) p := by
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with q hq hq'
      exact (eΦ n q hq (le_of_lt hq')).1
    refine h2.congr_of_eventuallyEq ?_ (eΦ n p hp (by linarith)).2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with q hq hq'
    exact (eΦ n q hq (le_of_lt hq')).2
  · obtain ⟨n, -, h1, h2⟩ := exists_index φ p.1 p'.1 0
    obtain ⟨a1, a2⟩ := eΦ n p hp (by linarith)
    obtain ⟨b1, b2⟩ := eΦ n p' hp' (by linarith)
    rw [a2, b2] at he
    exact (hT n).2.2.2.1 a1 b1 he
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨n, -, h1, h2⟩ := exists_index φ p.1 (Φ p) 0
      obtain ⟨a1, a2⟩ := eΦ n p hp (by linarith)
      rw [h.mem_region_iff (n := n) (by linarith), ← (hT n).2.2.2.2.1, a2]
      exact mem_image_of_mem _ a1
    · intro w hw
      obtain ⟨n, -, h1, -⟩ := exists_index φ w w 0
      rw [h.mem_region_iff (n := n) (by linarith), ← (hT n).2.2.2.2.1] at hw
      obtain ⟨p, hp, rfl⟩ := hw
      have h2 : φ p.1 + 1 ≤ n := by linarith [(abs_lt.1 (hbd n p hp)).1]
      have hp' : p ∈ trackDom S L := ⟨hp.1, hp.2.1, (eL n p.1 hp.1 h2).symm ▸ hp.2.2⟩
      exact ⟨p, hp', (eΦ n p hp' h2).2⟩
  · exact (hT _).2.2.2.2.2.1 z hz
  · rw [h.limit _ z (hN z)]
    exact (hT _).2.2.2.2.2.2.1 z hz
  · exact (hT _).2.2.2.2.2.2.2 z hz s s' h1 h2 h3
  · exact (hbd _ p (eΦ _ p hp (hN _)).1).le

/-! ## 3. The slab between two homeomorphisms with tracks -/

variable {H' : M ≃ₜ M}

/-- **Coordinates on the closed slab** (`GX.SlicePushOff.IsPushChain.exists_slabMap`, the same proof,
for two homeomorphisms with tracks): `Θ` on `S × [−1, 1]`, and `Θ(z, s)` is not far from `z`. -/
theorem exists_slabMap (hs : IsSided C S P F)
    (hsn : IsSided C (H '' S) (H '' P) (H '' F)) (hsn' : IsSided C.dual (H' '' S) (H' '' F) (H' '' P))
    (hun : H '' P ∪ H '' S ∪ H '' F = P ∪ S ∪ F) (ht : HasTracks C S P F φ H)
    (ht' : HasTracks C.dual S F P φ H') (hm : ∀ z ∈ S, H z ≠ z) (hm' : ∀ z ∈ S, H' z ≠ z) :
    ∃ Θ : M × ℝ → M, ContinuousOn Θ (S ×ˢ Icc (-1) 1) ∧ InjOn Θ (S ×ˢ Icc (-1) 1) ∧
      Θ '' (S ×ˢ Icc (-1) 1) = region S P F H ∪ region S F P H' ∧
      Θ '' (S ×ˢ Ioo (-1) 1) = slab P F H H' ∧
      (∀ z ∈ S, Θ (z, 0) = z) ∧ (∀ z ∈ S, Θ (z, 1) = H z) ∧ (∀ z ∈ S, Θ (z, -1) = H' z) ∧
      (∀ z ∈ S, ∀ s s', -1 ≤ s → s < s' → s' ≤ 1 → C.lt ⊤ (Θ (z, s)) (Θ (z, s'))) ∧
      ∀ p ∈ S ×ˢ Icc (-1 : ℝ) 1, |φ (Θ p) - φ p.1| ≤ 1 := by
  obtain ⟨L, Φ, hL, hL0, hΦ, hinj, himg, h0, h1, hlt, hbd⟩ := ht
  obtain ⟨L', Φ', hL', hL0', hΦ', hinj', himg', h0', h1', hlt', hbd'⟩ := ht'
  have hpos : ∀ z ∈ S, 0 < L z := fun z hz => (hL0 z hz).lt_of_ne fun e => hm z hz (by
    rw [← h1 z hz, ← e, h0 z hz])
  have hpos' : ∀ z ∈ S, 0 < L' z := fun z hz => (hL0' z hz).lt_of_ne fun e => hm' z hz (by
    rw [← h1' z hz, ← e, h0' z hz])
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
  have mup : ∀ p : M × ℝ, p.1 ∈ S → 0 ≤ p.2 → p.2 ≤ 1 → Θ p ∈ region S P F H :=
    fun p hp a b => by rw [hup p a, ← himg]; exact mem_image_of_mem _ (dup p hp a b)
  have mdn : ∀ p : M × ℝ, p.1 ∈ S → p.2 ≤ 0 → -1 ≤ p.2 → Θ p ∈ region S F P H' :=
    fun p hp a b => by rw [hdn p hp a, ← himg']; exact mem_image_of_mem _ (ddn p hp a b)
  have e0 : ∀ z ∈ S, Θ (z, 0) = z := fun z hz => by rw [hup _ le_rfl, zero_mul, h0 z hz]
  have e1 : ∀ z ∈ S, Θ (z, 1) = H z := fun z hz => by
    rw [hup _ zero_le_one, one_mul, h1 z hz]
  have e2 : ∀ z ∈ S, Θ (z, -1) = H' z := fun z hz => by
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
  refine ⟨Θ, ?_, ?_, ?_, ?_, e0, e1, e2, hmono, fun p hp => ?_⟩
  rotate_left 4
  · rcases le_total 0 p.2 with q | q
    · rw [hup p q]; exact hbd _ (dup p hp.1 q hp.2.2)
    · rw [hdn p hp.1 q]; exact hbd' _ (ddn p hp.1 q hp.2.1)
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
      have m3 : Θ p ∈ S := hs.mem_inter m1.1 (he ▸ m2.1)
      have m4 := hmono p'.1 hp'.1 p'.2 0 hp'.2.1 q' zero_le_one
      rw [e0 _ hp'.1, ← he] at m4
      exact hs.isAchronal _ m3 _ hp'.1 m4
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
    have key : ∀ z ∈ S, ∀ s ∈ Ioo (-1 : ℝ) 1, Θ (z, s) ∈ slab P F H H' := by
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
      have hwW : w ∈ P ∪ S ∪ F := by rw [← hun]; exact Or.inl (Or.inl hw)
      have hwR : w ∈ Θ '' (S ×ˢ Icc (-1) 1) := by
        by_cases hwP : w ∈ P
        · have m : w ∈ region S F P H' := ⟨Or.inr hwP, Or.inr hw'⟩
          rw [← himg'] at m
          obtain ⟨⟨z, s⟩, ⟨hz, q1, q2⟩, rfl⟩ := m
          simp only at hz q1 q2
          have q3 : 0 ≤ s / L' z := div_nonneg q1 (hL0' z hz)
          have q4 : s / L' z ≤ 1 := (div_le_one (hpos' z hz)).2 q2
          refine ⟨(z, -(s / L' z)), ⟨hz, by simp only; linarith, by simp only; linarith⟩, ?_⟩
          rw [hdn _ hz (by simp only; linarith)]
          simp only [neg_neg, div_mul_cancel₀ _ (hpos' z hz).ne']
        · have m : w ∈ region S P F H := ⟨(hs.mem_iff_notMem_past hwW).2 hwP, Or.inr hw⟩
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

/-- **The open slab is `S × ℝ`, its frontier is the two surfaces and its closure the two regions**,
`S` closed, not assumed compact: `Θ` is proper, because `φ` is proper and `Θ(z, s)` is not far from
`z`. -/
theorem slab_homeomorph [T2Space M] (hS : IsClosed S) (hφ : Continuous φ)
    (hφc : ∀ c, IsCompact {z | φ z ≤ c}) (hs : IsSided C S P F)
    (hsn : IsSided C (H '' S) (H '' P) (H '' F)) (hsn' : IsSided C.dual (H' '' S) (H' '' F) (H' '' P))
    (hun : H '' P ∪ H '' S ∪ H '' F = P ∪ S ∪ F) (ht : HasTracks C S P F φ H)
    (ht' : HasTracks C.dual S F P φ H') (hm : ∀ z ∈ S, H z ≠ z) (hm' : ∀ z ∈ S, H' z ≠ z) :
    (∃ Ψ : S × ℝ ≃ₜ slab P F H H', ∀ z : S, (Ψ (z, 0) : M) = z ∧
        ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
      closure (slab P F H H') = region S P F H ∪ region S F P H' ∧
      frontier (slab P F H H') = H' '' S ∪ H '' S := by
  haveI : WeaklyLocallyCompactSpace M := ⟨fun x => ⟨_, hφc (φ x + 1),
    mem_of_superset (hφ.continuousAt.eventually (gt_mem_nhds (lt_add_one (φ x))))
      fun _ h => le_of_lt (mem_setOf_eq ▸ h)⟩⟩
  obtain ⟨Θ, hc, hinj, hI, hO, e0, e1, e2, hmono, hbd⟩ := exists_slabMap hs hsn hsn' hun ht ht' hm hm'
  have hopen : IsOpen (slab P F H H') := hsn'.isOpen_past.inter hsn.isOpen_past
  have hsub : S ×ˢ Ioo (-1 : ℝ) 1 ⊆ S ×ˢ Icc (-1) 1 := prod_mono subset_rfl Ioo_subset_Icc_self
  let i : S × Icc (-1 : ℝ) 1 → M := fun p => Θ (p.1, p.2)
  have hic : Continuous i := hc.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have hprop : IsProperMap i := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hic, fun Q hQ => ?_⟩
    obtain ⟨c, hcQ⟩ := (hQ.image hφ).bddAbove
    have hc1 : IsCompact ((Subtype.val ⁻¹' {z | φ z ≤ c + 1} : Set S) ×ˢ
        (univ : Set (Icc (-1 : ℝ) 1))) :=
      (hS.isClosedEmbedding_subtypeVal.isCompact_preimage (hφc _)).prod isCompact_univ
    refine hc1.of_isClosed_subset (hQ.isClosed.preimage hic) fun p hp => ⟨?_, trivial⟩
    have h1 : φ (i p) ≤ c := hcQ (mem_image_of_mem φ hp)
    have h2 := (abs_le.1 (hbd (p.1, p.2) ⟨p.1.2, p.2.2⟩)).1
    show φ p.1 ≤ c + 1
    simp only [i] at h1 h2
    linarith
  have hi : IsClosedEmbedding i := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hic (fun p p' he => ?_)
      hprop.isClosedMap
    have := @hinj ((p.1 : M), (p.2 : ℝ)) ⟨p.1.2, p.2.2⟩ ((p'.1 : M), (p'.2 : ℝ))
      ⟨p'.1.2, p'.2.2⟩ he
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
  have hrg : range i = Θ '' (S ×ˢ Icc (-1) 1) := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨(p.1, p.2), ⟨p.1.2, p.2.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), rfl⟩
  have hcl : closure (slab P F H H') = Θ '' (S ×ˢ Icc (-1) 1) := by
    apply Subset.antisymm
    · refine closure_minimal ?_ (hrg ▸ hi.isClosed_range)
      rw [← hO]; exact image_mono hsub
    · rintro _ ⟨p, hp, rfl⟩
      rw [← hO]
      refine ((hc p hp).mono hsub).mem_closure_image ?_
      rw [closure_prod_eq, closure_Ioo (by norm_num)]
      exact ⟨subset_closure hp.1, hp.2⟩
  refine ⟨?_, hcl.trans hI, ?_⟩
  · have hb : ∀ x : ball (0 : ℝ) 1, -1 < (x : ℝ) ∧ (x : ℝ) < 1 := fun x => by
      have := x.2
      rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at this
    let j₀ : ball (0 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun x => ⟨x, (hb x).1.le, (hb x).2.le⟩
    let j : S × ball (0 : ℝ) 1 → S × Icc (-1 : ℝ) 1 := Prod.map id j₀
    have hj₀ : IsEmbedding j₀ :=
      IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        IsEmbedding.subtypeVal
    have hj : IsEmbedding j := IsEmbedding.id.prodMap hj₀
    have hrange : range (i ∘ j) = slab P F H H' := by
      rw [← hO]
      ext w
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨((p.1 : M), (p.2 : ℝ)), ⟨p.1.2, hb p.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, by
          rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact hp.2⟩), rfl⟩
    let Ψ : S × ℝ ≃ₜ slab P F H H' :=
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

end Seq

/-! ## 4. Boxes: an infinite, locally finite sequence -/

section Boxes

open GX.SingularChartStructure GX.SlicePush

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {O : Set M}

/-- **The clauses of record at a point are local.** -/
theorem clausesAt_congr {S T U : Set M} (hU : IsOpen U) {z : M} (hz : z ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ w ∈ T) (hT : ClausesAt A T z) : ClausesAt A S z := by
  obtain ⟨⟨⟨V, hV, hVa⟩, V', hV', hVe⟩, hreg⟩ := hT
  have hUn := hU.mem_nhds hz
  refine ⟨⟨⟨V ∩ U, inter_mem hV hUn, ?_⟩, ⟨V' ∩ U, inter_mem hV' hUn, ?_⟩⟩, fun hs => ?_⟩
  · exact (hVa.mono_open inter_subset_left).mono_set fun w hw => ⟨hw.1.1, (h w hw.1.2).1 hw.2⟩
  · intro γ hγ hγU h0 h1
    obtain ⟨s, hs, hsS⟩ := (hVe.mono inter_subset_left) γ hγ hγU h0 h1
    exact ⟨s, hs, (h _ (hγU s hs).2).2 hsS⟩
  · obtain ⟨Q, hQ, hzQ, Θ, hΘ, h1, h2⟩ := hreg hs
    exact ⟨Q ∩ U, hQ.inter hU, ⟨hzQ, hz⟩, Θ, hΘ,
      fun w hw => h1 ⟨⟨(h w hw.2.2).1 hw.1.1, hw.1.2⟩, hw.2.1⟩,
      fun w hw => have := h2 ⟨hw.1, hw.2.1⟩; ⟨(h w hw.2.2).2 this.1, this.2⟩⟩

theorem clausesAt_of_isSpacelikeSurface {S : Set M} (h : A.IsSpacelikeSurface S) {z : M}
    (hz : z ∈ S) : ClausesAt A S z :=
  ⟨⟨h.2.2.1 z hz, h.2.1.2 z hz⟩, fun _ => ⟨univ, isOpen_univ, trivial, _, h.2.2.2,
    inter_subset_left, inter_subset_left⟩⟩

/-- **`S` is admissible for all the boxes**: a space-like surface of record that meets each support
in the core. -/
def AdmissibleAll (A : SingularKStructure (-1) M) (b : ℕ → PushBox A O) (S : Set M) : Prop :=
  A.IsSpacelikeSurface S ∧ ∀ i, S ∩ (b i).K ⊆ (b i).G

theorem AdmissibleAll.admissible {b : ℕ → PushBox A O} {S : Set M} (h : AdmissibleAll A b S) (n : ℕ) :
    Admissible A b n S := ⟨h.1, fun i _ => h.2 i⟩

/-- **One amplitude**, for a locally finite sequence of boxes: all small pushes of the box `j` keep
`S` admissible for all the boxes, and change `φ` by at most `η`. -/
theorem AdmissibleAll.exists_amplitude [T2Space M] {b : ℕ → PushBox A O} {S : Set M}
    (h : AdmissibleAll A b S) (hlf : LocallyFinite fun i => (b i).K) {φ : M → ℝ} (hφ : Continuous φ)
    (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ε₀ ≤ (b j).δ₀ ∧ ∀ v, |v| ≤ ε₀ → AdmissibleAll A b ((b j).h v '' S) ∧
      ∀ z, |φ ((b j).h v z) - φ z| ≤ η := by
  obtain ⟨r₀, hr₀, hr₀δ, hamp⟩ := (b j).isPushBox.amplitude S h.1 (h.2 j)
  set Z : Set M := ⋃ i, (b i).K \ (b i).G with hZ
  have hZc : IsClosed Z := (hlf.subset fun i => sdiff_subset).isClosed_iUnion fun i =>
    ((b i).isPushBox.isCompact.diff (b i).isPushBox.isOpen_core).isClosed
  have hSZ : ∀ z ∈ S, z ∉ Z := fun z hz hzZ => by
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hzZ
    exact hzi.2 (h.2 i ⟨hz, hzi.1⟩)
  have hev : ∀ᶠ v : ℝ in 𝓝 0, ∀ z ∈ (b j).K ∩ S, (b j).h v z ∉ Z := by
    refine ((b j).isPushBox.isCompact.inter_right h.1.1).eventually_forall_of_forall_eventually
      fun z hz => ?_
    refine (b j).isPushBox.continuous.continuousAt.eventually_mem (hZc.isOpen_compl.mem_nhds ?_)
    show (b j).h 0 z ∉ Z
    rw [(b j).isPushBox.zero]; exact hSZ z hz.2
  have hev' : ∀ᶠ v : ℝ in 𝓝 0, ∀ z ∈ (b j).K, |φ ((b j).h v z) - φ z| < η := by
    refine (b j).isPushBox.isCompact.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : Continuous fun q : ℝ × M => |φ ((b j).h q.1 q.2) - φ q.2| :=
      ((hφ.comp (b j).isPushBox.continuous).sub (hφ.comp continuous_snd)).abs
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    show |φ ((b j).h 0 z) - φ z| < η
    rw [(b j).isPushBox.zero, sub_self, abs_zero]; exact hη
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 (hev.and hev')
  refine ⟨min r₀ (r₁ / 2), lt_min hr₀ (by linarith), (min_le_left _ _).trans hr₀δ, fun v hv => ?_⟩
  obtain ⟨g1, g2⟩ := hb₁ (y := v) (by
    rw [Real.dist_eq, sub_zero]
    exact (hv.trans (min_le_right _ _)).trans_lt (by linarith))
  refine ⟨⟨hamp v (hv.trans (min_le_left _ _)), fun i => ?_⟩, fun z => ?_⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
    by_contra hG
    have hin : (b j).h v z ∈ Z := mem_iUnion.2 ⟨i, hzK, hG⟩
    by_cases hzj : z ∈ (b j).K
    · exact g1 z ⟨hzj, hz⟩ hin
    · rw [(b j).isPushBox.eq_self v z hzj] at hin
      exact hSZ z hz hin
  · by_cases hzj : z ∈ (b j).K
    · exact (g2 z hzj).le
    · rw [(b j).isPushBox.eq_self v z hzj, sub_self, abs_zero]; exact hη.le

/-- **Amplitudes for all the boxes**, each chosen after the preceding ones: once a first amplitude
`ε` is admissible, there are amplitudes for the others, below any given `δ k > 0`, and so small that
the push `k` changes `φ` by at most `2^(−k−1)`. -/
theorem exists_amplitudes_seq [T2Space M] {b : ℕ → PushBox A O} {S : Set M}
    (h : AdmissibleAll A b S) (hlf : LocallyFinite fun i => (b i).K) {φ : M → ℝ} (hφ : Continuous φ)
    {σ : ℝ} (hσ : |σ| = 1) {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ (b 0).δ₀)
    (hS₁ : AdmissibleAll A b ((b 0).h (σ * ε) '' S))
    (hr₁ : ∀ v, |v| ≤ ε → ∀ z, |φ ((b 0).h v z) - φ z| ≤ 1 / 2) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) :
    ∃ r : ℕ → ℝ, r 0 = ε ∧ (∀ k, 0 < r k ∧ r k ≤ (b k).δ₀ ∧ (0 < k → r k ≤ δ k)) ∧
      (∀ k z, ∀ u ∈ Icc 0 (r k), |φ (pushes b σ k u z) - φ z| ≤ (1 / 2) ^ (k + 1)) ∧
      ∀ k, AdmissibleAll A b (stack (pushes b σ) r k '' S) := by
  have hex : ∀ (j : ℕ) (T : Set M), AdmissibleAll A b T → ∃ v > 0, v ≤ (b j).δ₀ ∧ v ≤ δ j ∧
      ∀ w, |w| ≤ v → AdmissibleAll A b ((b j).h w '' T) ∧
        ∀ z, |φ ((b j).h w z) - φ z| ≤ (1 / 2) ^ (j + 1) := fun j T hT => by
    obtain ⟨v, hv, h1, h2⟩ := hT.exists_amplitude hlf hφ j (η := (1 / 2) ^ (j + 1)) (by positivity)
    exact ⟨min v (δ j), lt_min hv (hδ j), (min_le_left _ _).trans h1, min_le_right _ _,
      fun w hw => h2 w (hw.trans (min_le_left _ _))⟩
  choose! amp a1 a2 a3 a4 using hex
  let ρ : ℕ → Set M → ℝ := fun k T => match k with
    | 0 => ε
    | k + 1 => amp (k + 1) T
  let T : ℕ → Set M := fun k => Nat.rec S (fun k T => (b k).h (σ * ρ k T) '' T) k
  have hT0 : T 0 = S := rfl
  have hTs : ∀ k, T (k + 1) = (b k).h (σ * ρ k (T k)) '' T k := fun _ => rfl
  have habs : ∀ x : ℝ, |σ * x| = |x| := fun x => by rw [abs_mul, hσ, one_mul]
  have hTa : ∀ k, AdmissibleAll A b (T k) := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      cases k with
      | zero => exact hS₁
      | succ k =>
        rw [hTs]
        exact (a4 (k + 1) _ ih _ (by
          rw [habs]; exact (abs_of_pos (a1 (k + 1) _ ih)).le)).1
  have hst : ∀ k, stack (pushes b σ) (fun k => ρ k (T k)) k '' S = T k := fun k => by
    induction k with
    | zero => exact image_stack_zero _ _ _
    | succ k ih => rw [image_stack_succ, ih, hTs]; rfl
  refine ⟨fun k => ρ k (T k), rfl, fun k => ?_, fun k z u hu => ?_, fun k => by
    rw [hst]; exact hTa k⟩
  · cases k with
    | zero => exact ⟨hε, hεδ, fun h => absurd h (lt_irrefl _)⟩
    | succ k => exact ⟨a1 (k + 1) _ (hTa (k + 1)), a2 (k + 1) _ (hTa (k + 1)),
        fun _ => a3 (k + 1) _ (hTa (k + 1))⟩
  · have hu' : |σ * u| ≤ ρ k (T k) := by rw [habs, abs_of_nonneg hu.1]; exact hu.2
    cases k with
    | zero => have := hr₁ _ hu' z; simpa [pushes] using this
    | succ k => exact (a4 (k + 1) _ (hTa (k + 1)) _ hu').2 z

/-- **An exhaustion function adapted to a locally finite sequence**: `φ` continuous, with compact
sublevel sets, and `k ≤ φ` on the `k`-th set. -/
theorem exists_exhaustion [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] {K : ℕ → Set M}
    (hK : LocallyFinite K) : ∃ φ : M → ℝ, Continuous φ ∧ (∀ c, IsCompact {z | φ z ≤ c}) ∧
      ∀ k, ∀ z ∈ K k, (k : ℝ) ≤ φ z := by
  let E := CompactExhaustion.choice M
  let t : M → Set ℝ := fun x => {y | (∀ k, x ∈ K k → (k : ℝ) ≤ y) ∧ ∀ m, x ∉ E m → (m : ℝ) ≤ y}
  have ht : ∀ x, Convex ℝ (t x) := fun x => by
    refine (Set.ordConnected_iff.2 fun y hy y' _ _ w hw => ?_).convex
    exact ⟨fun k hk => (hy.1 k hk).trans hw.1, fun m hm => (hy.2 m hm).trans hw.1⟩
  obtain ⟨φ, hφ⟩ := exists_continuous_forall_mem_convex_of_local_const ht fun x => by
    obtain ⟨U, hU, hfin⟩ := hK x
    obtain ⟨m₀, hm₀⟩ := E.exists_mem_nhds x
    obtain ⟨k₀, hk₀⟩ := hfin.bddAbove
    refine ⟨max k₀ m₀, ?_⟩
    filter_upwards [hU, hm₀] with y hy hy'
    refine ⟨fun k hk => ?_, fun m hm => ?_⟩
    · exact le_max_of_le_left (by exact_mod_cast hk₀ ⟨y, hk, hy⟩)
    · refine le_max_of_le_right ?_
      have : m < m₀ := by
        by_contra hn
        exact hm (E.subset (not_lt.1 hn) hy')
      exact_mod_cast this.le
  refine ⟨φ, φ.continuous, fun c => ?_, fun k z hz => (hφ z).1 k hz⟩
  obtain ⟨m, hm⟩ := exists_nat_gt c
  refine (E.isCompact m).of_isClosed_subset (isClosed_le φ.continuous continuous_const) fun z hz => ?_
  by_contra hn
  have h1 := (hφ z).2 m hn
  have h2 : φ z ≤ c := hz
  linarith

/-- The box that does nothing, in the chart of `b`: empty support. -/
def emptyBox (b : PushBox A O) : PushBox A O :=
  { b with
    K := ∅, G := ∅, V := ∅, h := fun _ => Homeomorph.refl M
    isPushBox :=
      { isStaticChart := b.isPushBox.isStaticChart
        graph := b.isPushBox.graph
        isCompact := isCompact_empty
        subset := empty_subset _
        pos := b.isPushBox.pos
        isOpen_core := isOpen_empty
        core_subset := empty_subset _
        isOpen_nhd := isOpen_empty
        nhd_subset := empty_subset _
        zero := fun _ => rfl
        continuous := continuous_snd
        eq_self := fun _ _ _ => rfl
        mem_sing_iff := fun _ _ => Iff.rfl
        timelike := fun _ => Or.inl fun _ => rfl
        core := fun _ _ _ hz => absurd hz (notMem_empty _)
        continuous_bump := b.isPushBox.continuous_bump
        bump_nonneg := b.isPushBox.bump_nonneg
        bump_le_one := b.isPushBox.bump_le_one
        bump_eq_one := fun _ hz => absurd hz (notMem_empty _)
        amplitude := fun S hS _ => ⟨b.δ₀, b.isPushBox.pos, le_rfl, fun _ _ => by
          rw [show ((Homeomorph.refl M : M ≃ₜ M) '' S) = S from image_id S]; exact hS⟩
        bump_eq := b.isPushBox.bump_eq } }

/-- **The boxes, all fixed before any amplitude**: `S` a space-like surface of record, not assumed
compact, in a σ-compact `M`. A locally finite sequence of boxes in `O`, the first one `b₀`, whose
nuclei cover `S`, each meeting `S` in its core, and an open `N ∋ p` in the nucleus of `b₀` that the
supports of the other boxes avoid. -/
theorem exists_boxes_seq [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
    (hA : A.IsParticleStructure) {S : Set M} (hS : A.IsSpacelikeSurface S) (hO : IsOpen O)
    (hSO : S ⊆ O) (b₀ : PushBox A O) {p : M} (hp : p ∈ b₀.V) (h₀ : S ∩ b₀.K ⊆ b₀.G) :
    ∃ (b : ℕ → PushBox A O) (N : Set M), b 0 = b₀ ∧ (LocallyFinite fun i => (b i).K) ∧
      (∀ i, S ∩ (b i).K ⊆ (b i).G) ∧ (∀ z ∈ S, ∃ k, z ∈ (b k).V) ∧
      IsOpen N ∧ p ∈ N ∧ N ⊆ b₀.V ∧ ∀ j, 0 < j → Disjoint (b j).K N := by
  obtain ⟨N₁, hN₁, hN₁c, hN₁V⟩ := exists_mem_nhds_isClosed_subset
    (b₀.isPushBox.isOpen_nhd.mem_nhds hp)
  let E := (CompactExhaustion.choice M).shiftr
  have hE0 : E 0 = ∅ := rfl
  have hEm : ∀ m, E (m - 1) ⊆ interior (E m) := fun m => by
    cases m with
    | zero => rw [show 0 - 1 = 0 from rfl, hE0]; exact empty_subset _
    | succ m => exact E.subset_interior_succ m
  let T : ℕ → Set M := fun m => (S \ b₀.V) ∩ (E (m + 1) \ interior (E m))
  have hTc : ∀ m, IsCompact (T m) := fun m =>
    ((E.isCompact (m + 1)).diff isOpen_interior).inter_left
      (hS.1.sdiff b₀.isPushBox.isOpen_nhd)
  have hbox : ∀ m, ∀ x ∈ T m, ∃ b : PushBox A O, x ∈ b.V ∧ S ∩ b.K ⊆ b.G ∧
      Disjoint b.K N₁ ∧ Disjoint b.K (E (m - 1)) := by
    rintro m x ⟨⟨hx, hxV⟩, -, hxE⟩
    have hW : O ∩ (N₁ᶜ ∩ (E (m - 1))ᶜ) ∈ 𝓝 x :=
      (hO.inter (hN₁c.isOpen_compl.inter (E.isCompact _).isClosed.isOpen_compl)).mem_nhds
        ⟨hSO hx, fun h => hxV (hN₁V h), fun h => hxE (hEm m h)⟩
    obtain ⟨b, hxb, hSb⟩ := exists_pushBox hA hS hx hW
    exact ⟨b.mono inter_subset_left, hxb, hSb,
      disjoint_left.2 fun z hz => (b.isPushBox.subset hz).2.1,
      disjoint_left.2 fun z hz => (b.isPushBox.subset hz).2.2⟩
  haveI : Nonempty (PushBox A O) := ⟨b₀⟩
  choose! B hBV hBG hBN hBE using hbox
  have hcov := fun m => (hTc m).elim_nhds_subcover (fun x => (B m x).V) fun x hx =>
    (B m x).isPushBox.isOpen_nhd.mem_nhds (hBV m x hx)
  choose t htT htc using hcov
  obtain ⟨enc, henc⟩ := exists_injective_nat (Σ m, t m)
  classical
  let b : ℕ → PushBox A O := fun k => match k with
    | 0 => b₀
    | k + 1 => if h : ∃ i, enc i = k then B h.choose.1 h.choose.2 else emptyBox b₀
  have hb : ∀ i : Σ m, t m, b (enc i + 1) = B i.1 i.2 := fun i => by
    have hi : ∃ j, enc j = enc i := ⟨i, rfl⟩
    have e : hi.choose = i := henc hi.choose_spec
    show (if h : ∃ j, enc j = enc i then B h.choose.1 h.choose.2 else emptyBox b₀) = _
    rw [dif_pos hi, e]
  have hb' : ∀ k, (∃ i, k = enc i + 1) ∨ k = 0 ∨ b k = emptyBox b₀ := fun k => by
    cases k with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k =>
      by_cases h : ∃ i, enc i = k
      · obtain ⟨i, rfl⟩ := h; exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inr (dif_neg h))
  refine ⟨b, interior N₁, rfl, fun x => ?_, fun k => ?_, fun z hz => ?_, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hN₁, interior_subset.trans hN₁V, fun j hj => ?_⟩
  · -- locally finite
    obtain ⟨n, hn⟩ := E.exists_mem_nhds x
    refine ⟨E n, hn, ?_⟩
    have hfin : ((((Finset.range (n + 1)).sigma fun m => (t m).attach).image
        fun i : (Σ m, t m) => enc i + 1 : Finset ℕ) ∪ {0} : Set ℕ).Finite :=
      (Finset.finite_toSet _).union (finite_singleton 0)
    refine hfin.subset ?_
    rintro k ⟨y, hyK, hyE⟩
    rcases hb' k with ⟨i, rfl⟩ | rfl | h
    · refine Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, ?_, rfl⟩))
      refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, Finset.mem_attach _ _⟩
      by_contra hlt
      simp only [hb i] at hyK
      exact disjoint_left.1 (hBE i.1 i.2 (htT _ _ i.2.2)) hyK (E.subset (by omega) hyE)
    · exact Or.inr rfl
    · simp only [h] at hyK
      exact absurd hyK (notMem_empty _)
  · rcases hb' k with ⟨i, rfl⟩ | rfl | h
    · rw [hb i]; exact hBG i.1 i.2 (htT _ _ i.2.2)
    · exact h₀
    · rw [h]; exact fun z hz => absurd hz.2 (notMem_empty _)
  · by_cases hzV : z ∈ b₀.V
    · exact ⟨0, hzV⟩
    · have hzT : z ∈ T (E.find z - 1) := by
        have h0 : E.find z ≠ 0 := fun h => by
          have := E.mem_find z
          rw [h, hE0] at this
          exact this
        refine ⟨⟨hz, hzV⟩, ?_, fun h => ?_⟩
        · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; exact E.mem_find z
        · have := E.mem_iff_find_le.1 (interior_subset h)
          omega
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (htc _ hzT)
      exact ⟨enc ⟨_, x, hx⟩ + 1, by rw [hb]; exact hzx⟩
  · rcases hb' j with ⟨i, rfl⟩ | rfl | h
    · rw [hb i]; exact (hBN i.1 i.2 (htT _ _ i.2.2)).mono_right interior_subset
    · exact absurd hj (lt_irrefl _)
    · rw [h]; exact empty_disjoint _

end Boxes

/-! ## 5. The push-offs of a slice that is not assumed compact -/

section PushOff

open GX.SingularChartStructure GX.SlicePush

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {O : Set M}

/-- **The two push-offs of `S` by an infinite sequence of boxes**, with all their data: the boxes
`b k`, the amplitudes `r k > 0` to the future and `r' k > 0` to the past, an exhaustion function `φ`,
and the two infinite compositions `H` and `H'` of the pushes `u ↦ (b k).h (±u)` (`IsPushSeq`), the one
to the past for the reversed Causality; every intermediate surface is a space-like surface of record
that meets the supports in the cores; every point of `S` is in the nucleus of some box. The
push-offs are `S₊ = H(S)` and `S₋ = H'(S)`. -/
structure IsPushOffSeq (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M)
    (b : ℕ → PushBox A O) (r r' : ℕ → ℝ) (φ : M → ℝ) (H H' : M ≃ₜ M) : Prop where
  future : IsPushSeq C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) (fun k => (b k).K) r (pushes b 1)
    (fun k => speed (b k)) φ H
  past : IsPushSeq C.dual S (C.Iplus ⊤ S) (C.Iminus ⊤ S) (fun k => (b k).K) r' (pushes b (-1))
    (fun k => speed (b k)) φ H'
  admissible : ∀ k, AdmissibleAll A b (stack (pushes b 1) r k '' S)
  admissible' : ∀ k, AdmissibleAll A b (stack (pushes b (-1)) r' k '' S)
  cover : ∀ z ∈ S, ∃ k, z ∈ (b k).V

/-- **A surface that is near each point one of a sequence of space-like surfaces of record is one.** -/
theorem isSpacelikeSurface_of_local {S : Set M} {T : ℕ → Set M} {φ : M → ℝ} (hφ : Continuous φ)
    (hS : IsClosed S) (hT : ∀ n, A.IsSpacelikeSurface (T n))
    (h : ∀ (n : ℕ) w, φ w + 1 ≤ n → (w ∈ S ↔ w ∈ T n)) : A.IsSpacelikeSurface S := by
  refine isSpacelikeSurface_of_clausesAt hS fun z hz => ?_
  obtain ⟨n, -, hn, -⟩ := exists_index φ z z 0
  refine clausesAt_congr (U := {w | φ w + 1 < n})
    (isOpen_lt (hφ.add continuous_const) continuous_const) (show φ z + 1 < n by linarith)
    (fun w hw => h n w (le_of_lt hw)) (clausesAt_of_isSpacelikeSurface (hT n) ?_)
  exact (h n z (by linarith)).1 hz

namespace IsPushOffSeq

variable {S : Set M} {b : ℕ → PushBox A O} {r r' : ℕ → ℝ} {φ : M → ℝ} {H H' : M ≃ₜ M}

theorem speed_ne_zero (h : IsPushOffSeq A C S b r r' φ H H') :
    ∀ z ∈ S, ∃ k, speed (b k) z ≠ 0 := fun z hz => by
  obtain ⟨k, hzk⟩ := h.cover z hz
  exact ⟨k, by rw [speed_eq_one _ hzk]; exact one_ne_zero⟩

/-- **Every point of `S` is chronologically below its image in `S₊`.** -/
theorem lt_top (h : IsPushOffSeq A C S b r r' φ H H') {z : M} (hz : z ∈ S) : C.lt ⊤ z (H z) :=
  h.future.lt_limit hz (h.speed_ne_zero z hz)

/-- **Every point of `S` is chronologically above its image in `S₋`.** -/
theorem bot_lt (h : IsPushOffSeq A C S b r r' φ H H') {z : M} (hz : z ∈ S) : C.lt ⊤ (H' z) z :=
  h.past.lt_limit hz (h.speed_ne_zero z hz)

theorem isSided (h : IsPushOffSeq A C S b r r' φ H H') : IsSided C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) :=
  (h.future.chain 0).sided

theorem isClosed (h : IsPushOffSeq A C S b r r' φ H H') : IsClosed S := by
  have := (h.admissible 0).1.1
  rwa [image_stack_zero] at this

theorem isSpacelikeSurface_top (h : IsPushOffSeq A C S b r r' φ H H') :
    A.IsSpacelikeSurface (H '' S) :=
  isSpacelikeSurface_of_local h.future.continuous_exh (H.isClosed_image.2 h.isClosed)
    (fun n => (h.admissible n).1) fun _ _ hn => h.future.mem_image_iff S hn

theorem isSpacelikeSurface_bot (h : IsPushOffSeq A C S b r r' φ H H') :
    A.IsSpacelikeSurface (H' '' S) :=
  isSpacelikeSurface_of_local h.past.continuous_exh (H'.isClosed_image.2 h.isClosed)
    (fun n => (h.admissible' n).1) fun _ _ hn => h.past.mem_image_iff S hn

theorem region_top_subset (h : IsPushOffSeq A C S b r r' φ H H') (hSO : S ⊆ O) :
    region S (C.Iminus ⊤ S) (C.Iplus ⊤ S) H ⊆ O :=
  h.future.region_subset.trans (union_subset hSO (iUnion_subset fun k => (b k).isPushBox.subset))

theorem region_bot_subset (h : IsPushOffSeq A C S b r r' φ H H') (hSO : S ⊆ O) :
    region S (C.Iplus ⊤ S) (C.Iminus ⊤ S) H' ⊆ O :=
  h.past.region_subset.trans (union_subset hSO (iUnion_subset fun k => (b k).isPushBox.subset))

theorem top_subset (h : IsPushOffSeq A C S b r r' φ H H') (hSO : S ⊆ O) : H '' S ⊆ O :=
  h.future.image_subset_region.trans (h.region_top_subset hSO)

theorem bot_subset (h : IsPushOffSeq A C S b r r' φ H H') (hSO : S ⊆ O) : H' '' S ⊆ O :=
  h.past.image_subset_region.trans (h.region_bot_subset hSO)

theorem subset_Iminus_top (h : IsPushOffSeq A C S b r r' φ H H') : S ⊆ C.Iminus ⊤ (H '' S) :=
  fun _ hz => ⟨_, ⟨_, hz, rfl⟩, h.lt_top hz⟩

theorem top_subset_Iplus (h : IsPushOffSeq A C S b r r' φ H H') : H '' S ⊆ C.Iplus ⊤ S := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, h.lt_top hz⟩

theorem subset_Iplus_bot (h : IsPushOffSeq A C S b r r' φ H H') : S ⊆ C.Iplus ⊤ (H' '' S) :=
  fun _ hz => ⟨_, ⟨_, hz, rfl⟩, h.bot_lt hz⟩

theorem bot_subset_Iminus (h : IsPushOffSeq A C S b r r' φ H H') : H' '' S ⊆ C.Iminus ⊤ S := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, h.bot_lt hz⟩

/-- **The three surfaces are pairwise disjoint.** -/
theorem disjoint (h : IsPushOffSeq A C S b r r' φ H H') : Disjoint S (H '' S) ∧
    Disjoint (H' '' S) S ∧ Disjoint (H' '' S) (H '' S) :=
  ⟨h.isSided.disjoint_future.mono_right h.top_subset_Iplus,
    h.isSided.disjoint_past.mono_left h.bot_subset_Iminus,
    h.isSided.disjoint.mono h.bot_subset_Iminus h.top_subset_Iplus⟩

/-- **The sides of `S₊`** are its chronological past and future, the images of those of `S`. -/
theorem sided_top [T2Space M] (h : IsPushOffSeq A C S b r r' φ H H') (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    IsSided C (H '' S) (C.Iminus ⊤ (H '' S)) (C.Iplus ⊤ (H '' S)) ∧
      H '' C.Iminus ⊤ S = C.Iminus ⊤ (H '' S) ∧ H '' C.Iplus ⊤ S = C.Iplus ⊤ (H '' S) := by
  have e1 := h.future.image_eq_Iminus (pushUp_particle hA hC) rfl
  have e2 := h.future.image_eq_Iplus (causallyArcConnected hC) rfl
  have := h.future.sided
  rw [e1, e2] at this
  exact ⟨this, e1, e2⟩

/-- **The sides of `S₋`.** -/
theorem sided_bot [T2Space M] (h : IsPushOffSeq A C S b r r' φ H H') (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    IsSided C (H' '' S) (C.Iminus ⊤ (H' '' S)) (C.Iplus ⊤ (H' '' S)) ∧
      H' '' C.Iminus ⊤ S = C.Iminus ⊤ (H' '' S) ∧ H' '' C.Iplus ⊤ S = C.Iplus ⊤ (H' '' S) := by
  have e1 := h.past.image_eq_Iminus (Causal.Causality.dual_pushUp.2 (pushUp_particle hA hC)) rfl
  have e2 := h.past.image_eq_Iplus
    (Causal.Causality.dual_causallyArcConnectedOn.2 (causallyArcConnected hC)) rfl
  have := h.past.sided.dual
  rw [e1, e2] at this
  exact ⟨this, e2, e1⟩

/-- **The slab** `I⁺(S₋) ∩ I⁻(S₊)`, `S` not assumed compact: homeomorphic to `S × ℝ` with `S` as the
level `0` and the lines `{z} × ℝ` strictly chronological; its closure is the union of the two closed
regions, between `S` and `S₊` and between `S₋` and `S`; its frontier is `S₋ ∪ S₊`. -/
theorem slab [T2Space M] (h : IsPushOffSeq A C S b r r' φ H H') (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    (∃ Ψ : S × ℝ ≃ₜ (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S) : Set M),
      ∀ z : S, (Ψ (z, 0) : M) = z ∧ ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
      closure (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S)) =
        (S ∪ C.Iplus ⊤ S) ∩ (H '' S ∪ C.Iminus ⊤ (H '' S)) ∪
        (S ∪ C.Iminus ⊤ S) ∩ (H' '' S ∪ C.Iplus ⊤ (H' '' S)) ∧
      frontier (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S)) = H' '' S ∪ H '' S := by
  have hne : ∀ {z w : M}, z ∈ S → C.lt ⊤ z w ∨ C.lt ⊤ w z → w ≠ z := by
    rintro z _ hz hw rfl
    exact h.isSided.isAchronal _ hz _ hz (hw.elim id id)
  have hsl := slab_homeomorph h.isClosed h.future.continuous_exh h.future.isCompact_exh h.isSided
    h.future.sided h.past.sided h.future.image_union h.future.hasTracks h.past.hasTracks
    (fun z hz => hne hz (Or.inl (h.lt_top hz))) fun z hz => hne hz (Or.inr (h.bot_lt hz))
  obtain ⟨-, e1, -⟩ := h.sided_top hA hC
  obtain ⟨-, -, e2⟩ := h.sided_bot hA hC
  have e : IsPushChain.slab (C.Iminus ⊤ S) (C.Iplus ⊤ S) H H' =
      C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S) := by
    rw [IsPushChain.slab, e1, e2]
  rw [e] at hsl
  simp only [region, e1, e2] at hsl
  exact hsl

theorem closure_slab_subset [T2Space M] (h : IsPushOffSeq A C S b r r' φ H H')
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hSO : S ⊆ O) :
    closure (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S)) ⊆ O := by
  have t1 := h.region_top_subset hSO
  have t2 := h.region_bot_subset hSO
  rw [region, (h.sided_top hA hC).2.1] at t1
  rw [region, (h.sided_bot hA hC).2.2] at t2
  rw [(h.slab hA hC).2.1]
  exact union_subset t1 t2

/-- **A causal curve of record from `S` to `S₊` stays in the closed region between them**, hence in
the closure of the slab. -/
theorem mem_region_of_isCurve [T2Space M] (h : IsPushOffSeq A C S b r r' φ H H')
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) {γ : ℝ → M}
    (hγ : A.IsCurve (KLe (-1)) γ) (h0 : γ 0 ∈ S) (h1 : γ 1 ∈ H '' S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    γ s ∈ (S ∪ C.Iplus ⊤ S) ∩ (H '' S ∪ C.Iminus ⊤ (H '' S)) ∧
      γ s ∈ closure (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S)) := by
  have hin : γ s ∈ (S ∪ C.Iplus ⊤ S) ∩ (H '' S ∪ C.Iminus ⊤ (H '' S)) :=
    ⟨h.isSided.le_mem (le_of_isCurve hC hγ le_rfl hs.1 hs.2) (Or.inl h0),
      (h.sided_top hA hC).1.le_mem_past (le_of_isCurve hC hγ hs.1 hs.2 le_rfl) (Or.inl h1)⟩
  exact ⟨hin, by rw [(h.slab hA hC).2.1]; exact Or.inl hin⟩

end IsPushOffSeq

/-- **The push-offs from a given box at `p`, `S` not assumed compact.** `M` Hausdorff and σ-compact,
`A` a particle structure at κ = −1, `C` its Causality of record, `S` a space-like surface of record,
acausal and achronal for `C`, `O` open with `S ⊆ O ⊆ I⁻(S) ∪ S ∪ I⁺(S)`, `b₀` a push box of `S` in `O`
with `p ∈ S` in its nucleus. There are boxes `b k`, `b 0 = b₀`, locally finite, an exhaustion function
`φ`, and a ball of radius `ρ` about `p` in the chart of `b₀` where `S` is the graph of `f`, all fixed
first, and `ε₀ > 0`, such that for every `0 < ε ≤ ε₀` and all `δ k > 0` there are amplitudes, `ε` for
the first push to the future and to the past and `≤ δ k` for the others, giving two push-offs
`H(S)`, `H'(S)` (`IsPushOffSeq`), the graphs of `f + ε` and `f − ε` in that ball. -/
theorem exists_isPushOffSeq [T2Space M] [SigmaCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {S : Set M} (hS : A.IsSpacelikeSurface S)
    (hac : C.IsAcausal S) (hach : C.IsAchronal S) (hO : IsOpen O) (hSO : S ⊆ O)
    (hOW : O ⊆ C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) (b₀ : PushBox A O) {p : M} (hpS : p ∈ S)
    (hp : p ∈ b₀.V) (h₀ : S ∩ b₀.K ⊆ b₀.G) :
    ∃ (b : ℕ → PushBox A O) (φ : M → ℝ) (f : b₀.X → ℝ) (ρ ε₀ : ℝ), b 0 = b₀ ∧
      (LocallyFinite fun k => (b k).K) ∧ 0 < ε₀ ∧ ε₀ < ρ ∧ IsGraphAt b₀.e S p f ρ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) →
        ∃ (r r' : ℕ → ℝ) (H H' : M ≃ₜ M), r 0 = ε ∧ r' 0 = ε ∧
          (∀ k, 0 < k → r k ≤ δ k ∧ r' k ≤ δ k) ∧ IsPushOffSeq A C S b r r' φ H H' ∧
          ∀ q ∈ ball (b₀.e p) ρ, (b₀.e.symm q ∈ H '' S ↔ q.1 = f q.2 + ε) ∧
            (b₀.e.symm q ∈ H' '' S ↔ q.1 = f q.2 - ε) := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  have hs := isSided_of_isAcausal hA hC hS hac hach
  obtain ⟨b, N, hb0, hlf, hcore, hcov, hNo, hpN, hNV, hdis⟩ := exists_boxes_seq hA hS hO hSO b₀ hp h₀
  obtain ⟨φ, hφ, hφc, hφK⟩ := exists_exhaustion hlf
  have hpe : p ∈ b₀.e.source := b₀.isPushBox.core_subset (b₀.isPushBox.nhd_subset hp).1
  obtain ⟨f, ρ₀, hg⟩ := b₀.isPushBox.graph S hS p hpS hpe
  have hadm : AdmissibleAll A b S := ⟨hS, hcore⟩
  obtain ⟨ε₁, hε₁, hε₁δ, hamp⟩ := hadm.exists_amplitude hlf hφ 0 (η := 1 / 2) (by norm_num)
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
  refine ⟨b, φ, f, ρ, min ε₁ (ρ / 2), hb0, hlf, lt_min hε₁ (by linarith),
    (min_le_right _ _).trans_lt (by linarith), hg', fun ε hε hεle δ hδ => ?_⟩
  have hε1 : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hε2 : ε < ρ := (hεle.trans (min_le_right _ _)).trans_lt (by linarith)
  have hεb : ε ≤ b₀.δ₀ := by rw [← hb0]; exact hε1.trans hε₁δ
  have hroom : ∀ v, |v| ≤ ε → ∀ z, |φ ((b 0).h v z) - φ z| ≤ 1 / 2 := fun v hv =>
    (hamp v (hv.trans hε1)).2
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ := exists_amplitudes_seq hadm hlf hφ (σ := 1) (by simp) hε
    (by rw [hb0]; exact hεb) (hamp _ (by rw [one_mul, abs_of_pos hε]; exact hε1)).1 hroom hδ
  obtain ⟨r', hr0', hr1', hr2', hr3'⟩ := exists_amplitudes_seq hadm hlf hφ (σ := -1) (by simp) hε
    (by rw [hb0]; exact hεb)
    (hamp _ (by rw [neg_one_mul, abs_neg, abs_of_pos hε]; exact hε1)).1 hroom hδ
  have hKW : ∀ k, (b k).K ⊆ C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S := fun k =>
    (b k).isPushBox.subset.trans hOW
  have R : IsPushRoom C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) (fun k => (b k).K) r (pushes b 1)
      (fun k => speed (b k)) φ :=
    ⟨fun n => isPushChain_future hC hs (fun k _ => hKW k) (fun k _ => ⟨(hr1 k).1, (hr1 k).2.1⟩)
      fun k _ => (hr3 k).admissible n, hφ, hφc, hφK, hr2⟩
  have R' : IsPushRoom C.dual S (C.Iplus ⊤ S) (C.Iminus ⊤ S) (fun k => (b k).K) r' (pushes b (-1))
      (fun k => speed (b k)) φ :=
    ⟨fun n => isPushChain_past hC hs (fun k _ => hKW k) (fun k _ => ⟨(hr1' k).1, (hr1' k).2.1⟩)
      fun k _ => (hr3' k).admissible n, hφ, hφc, hφK, hr2'⟩
  obtain ⟨H, hH⟩ := R.exists_limit
  obtain ⟨H', hH'⟩ := R'.exists_limit
  refine ⟨r, r', H, H', hr0, hr0', fun k hk => ⟨(hr1 k).2.2 hk, (hr1' k).2.2 hk⟩,
    ⟨hH, hH', hr3, hr3', hcov⟩, ?_⟩
  -- the graphs near `p`
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ s : ℕ → ℝ, s 0 = ε → ∀ m : ℕ, ∀ q ∈ ball (b₀.e p) ρ,
      (b₀.e.symm q ∈ stack (pushes b σ) s (m + 1) '' S ↔ q.1 = f q.2 + σ * ε) := by
    intro σ hσ s hs0 m q hq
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
        (fun j h1 _ => fun h => disjoint_left.1 (hdis j h1) h hqN)]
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
  obtain ⟨n, -, hn, -⟩ := exists_index φ (b₀.e.symm q) (b₀.e.symm q) 0
  have hn1 : φ (b₀.e.symm q) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [hH.mem_image_iff S hn1, hH'.mem_image_iff S hn1]
  refine ⟨?_, ?_⟩
  · have := key 1 (by simp) r hr0 n q hq
    rwa [one_mul] at this
  · have := key (-1) (by simp) r' hr0' n q hq
    rwa [neg_one_mul, ← sub_eq_add_neg] at this

end PushOff

/-! ## 6. A slice with countably many components is second countable -/

section Countable

/-- **A closed set of punctures is countable** as soon as its complement is second countable: `Y`
Hausdorff and locally compact, `T` closed, `Tᶜ` second countable, and every `p ∈ T` with arbitrarily
small open `V ∋ p`, `V ∩ T = {p}`, `V ∖ {p}` connected. Around `p` take a compact neighbourhood that
meets `T` at `p` only; its boundary is in some set `E m` of a compact exhaustion of `Tᶜ`; a small
`V ∖ {p}` avoids `E m` and contains a point `d` of a countable dense set; and `(m, d)` determines `p`. -/
theorem countable_of_punctures {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {T : Set Y} (hT : IsClosed T) [SecondCountableTopology (Tᶜ : Set Y)]
    (h : ∀ p ∈ T, ∀ U ∈ 𝓝 p, ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ V ∩ T = {p} ∧ IsConnected (V \ {p})) :
    T.Countable := by
  haveI : LocallyCompactSpace (Tᶜ : Set Y) := hT.isOpen_compl.locallyCompactSpace
  let E := CompactExhaustion.choice (Tᶜ : Set Y)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Tᶜ : Set Y)
  have hE : ∀ m, IsCompact (Subtype.val '' E m : Set Y) := fun m =>
    (E.isCompact m).image continuous_subtype_val
  have hdat : ∀ p ∈ T, ∃ (m : ℕ) (d : (Tᶜ : Set Y)) (Q V : Set Y), d ∈ D ∧ IsClosed Q ∧
      Q ∩ T ⊆ {p} ∧ Q \ interior Q ⊆ Subtype.val '' E m ∧ V ⊆ interior Q ∧
      Disjoint V (Subtype.val '' E m) ∧ (d : Y) ∈ V \ {p} ∧ IsPreconnected (V \ {p}) ∧
      p ∈ closure (V \ {p}) := by
    intro p hp
    obtain ⟨V₀, -, hV₀, hpV₀, hV₀T, -⟩ := h p hp univ univ_mem
    obtain ⟨Q, hQ, hQV, hQc⟩ := local_compact_nhds (hV₀.mem_nhds hpV₀)
    have hQT : Q ∩ T ⊆ {p} := fun z hz => hV₀T ▸ ⟨hQV hz.1, hz.2⟩
    have hBT : Q \ interior Q ⊆ Tᶜ := fun z hz hzT => by
      have : z = p := hQT ⟨hz.1, hzT⟩
      exact hz.2 (this ▸ mem_interior_iff_mem_nhds.2 hQ)
    have hBc : IsCompact (Subtype.val ⁻¹' (Q \ interior Q) : Set (Tᶜ : Set Y)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by
        rw [Subtype.range_coe]; exact hBT) |>.2 (hQc.diff isOpen_interior)
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hBc
    have hpE : p ∉ (Subtype.val '' E m : Set Y) := by rintro ⟨z, -, rfl⟩; exact z.2 hp
    obtain ⟨V, hVU, hVo, hpV, hVT, hVc⟩ := h p hp (interior Q ∩ (Subtype.val '' E m : Set Y)ᶜ)
      (inter_mem (interior_mem_nhds.2 hQ) ((hE m).isClosed.isOpen_compl.mem_nhds hpE))
    have hVR : V \ {p} ⊆ Tᶜ := fun z hz hzT => hz.2 (hVT ▸ ⟨hz.1, hzT⟩ : z ∈ ({p} : Set Y))
    obtain ⟨z₀, hz₀⟩ := hVc.nonempty
    obtain ⟨d, hdV, hdD⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' (V \ {p}))
      ((hVo.sdiff isClosed_singleton).preimage continuous_subtype_val) ⟨⟨z₀, hVR hz₀⟩, hz₀⟩
    refine ⟨m, d, Q, V, hdD, hQc.isClosed, hQT, fun z hz => ⟨⟨z, hBT hz⟩, hm hz, rfl⟩,
      fun z hz => (hVU hz).1, disjoint_left.2 fun z hz => (hVU hz).2, hdV, hVc.isPreconnected, ?_⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨V', hV'U, -, -, -, hV'c⟩ := h p hp (U ∩ V) (inter_mem hU (hVo.mem_nhds hpV))
    obtain ⟨z, hz⟩ := hV'c.nonempty
    exact ⟨z, (hV'U hz.1).1, (hV'U hz.1).2, hz.2⟩
  rcases T.eq_empty_or_nonempty with hT0 | ⟨p₀, hp₀⟩
  · rw [hT0]; exact countable_empty
  haveI : Nonempty (Tᶜ : Set Y) := by
    obtain ⟨-, d, -⟩ := hdat p₀ hp₀
    exact ⟨d⟩
  choose! m d Q V a1 a2 a3 a4 a5 a6 a7 a8 a9 using hdat
  refine Set.MapsTo.countable_of_injOn (f := fun p => (m p, d p)) (t := univ ×ˢ D)
    (fun p hp => ⟨trivial, a1 p hp⟩) (fun p hp p' hp' he => ?_) (countable_univ.prod hDc)
  obtain ⟨em, ed⟩ := Prod.ext_iff.1 he
  simp only at em ed
  have hsub : V p' \ {p'} ⊆ interior (Q p) := by
    refine (a8 p' hp').subset_left_of_subset_union isOpen_interior (a2 p hp).isOpen_compl
      (disjoint_left.2 fun z hz hz' => hz' (interior_subset hz)) (fun z hz => ?_)
      ⟨d p, by rw [ed]; exact a7 p' hp', a5 p hp (a7 p hp).1⟩
    by_contra hn
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hn
    have := a4 p hp ⟨hn.2, hn.1⟩
    rw [em] at this
    exact disjoint_left.1 (a6 p' hp') hz.1 this
  have : p' ∈ Q p := (a2 p hp).closure_subset_iff.2 (hsub.trans interior_subset) (a9 p' hp')
  exact (a3 p hp ⟨this, hp'⟩ : p' = p).symm

open GX.SingularChartStructure GX.SlicePush

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **Small punctured discs of a space-like surface at a singular point**, from the graph in a static
chart. -/
theorem exists_punctured_nhds [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsSpacelikeSurface S) {p : S} (hp : (p : M) ∈ A.sing) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ V ∩ Subtype.val ⁻¹' A.sing = {p} ∧ IsConnected (V \ {p}) := by
  obtain ⟨X, _, _, _, e, ν, w₀, β, K, G, V₀, δ₀, h, H, hpV, -, hsing, R₀, hR₀, hdisc⟩ :=
    exists_isPushBox hA hS p.2 univ_mem
  have hpe : (p : M) ∈ e.source := H.core_subset (H.nhd_subset hpV).1
  obtain ⟨f, ρ, hg⟩ := H.graph S hS p p.2 hpe
  have hρ := hg.1
  set a := (e p).2 with ha
  have hfl : LipschitzOnWith 1 f (ball a ρ) := LipschitzOnWith.mk_one fun y hy y' hy' => by
    by_cases h : y = y'
    · subst h; simp
    · rw [Real.dist_eq]; exact (hg.2.2.2 y hy y' hy' h).le
  let γ : X → M := fun y => e.symm (f y, y)
  have hγm : ∀ y ∈ ball a ρ, (f y, y) ∈ ball (e p) ρ := fun y hy => graph_mem_ball hg hpe p.2 hy
  have hγS : ∀ y ∈ ball a ρ, γ y ∈ S := fun y hy => (hg.2.2.1 _ (hγm y hy)).2 rfl
  have hγe : ∀ y ∈ ball a ρ, γ y ∈ e.source ∧ e (γ y) = (f y, y) := fun y hy =>
    ⟨e.map_target (hg.2.1 (hγm y hy)), e.right_inv (hg.2.1 (hγm y hy))⟩
  have hγc : ContinuousOn γ (ball a ρ) := e.continuousOn_symm.comp
    (hfl.continuousOn.prodMk continuousOn_id) fun y hy => hg.2.1 (hγm y hy)
  have hfa : (e p).1 = f a := (hg.2.2.1 _ (mem_ball_self hρ)).1 (by rw [e.left_inv hpe]; exact p.2)
  have hγa : γ a = p := by
    show e.symm (f a, a) = p
    rw [← hfa]; exact e.left_inv hpe
  obtain ⟨U₁, hU₁, hU₁U⟩ := mem_nhds_subtype S p U |>.1 hU
  have hpre : γ ⁻¹' U₁ ∈ 𝓝 a := (hγc.continuousAt (ball_mem_nhds a hρ)) (by rw [hγa]; exact hU₁)
  obtain ⟨R₁, hR₁, hR₁U⟩ := Metric.mem_nhds_iff.1 hpre
  set R := min (min R₀ R₁) ρ with hR
  have hR0 : 0 < R := lt_min (lt_min hR₀ hR₁) hρ
  have hRρ : ball a R ⊆ ball a ρ := ball_subset_ball (min_le_right _ _)
  have hRU : ball a R ⊆ γ ⁻¹' U₁ :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hR₁U
  let V : Set S := Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (ball (e p) ρ ∩ Prod.snd ⁻¹' ball a R))
  have hVo : IsOpen V := (e.isOpen_inter_preimage
    (isOpen_ball.inter (isOpen_ball.preimage continuous_snd))).preimage continuous_subtype_val
  have hVγ : ∀ z ∈ V, γ (e z).2 = z := fun z hz => by
    have h1 : (e z).1 = f (e z).2 := (hg.2.2.1 _ hz.2.1).1 (by rw [e.left_inv hz.1]; exact z.2)
    show e.symm (f (e z).2, (e z).2) = z
    rw [← h1]; exact e.left_inv hz.1
  have hpV' : p ∈ V := ⟨hpe, mem_ball_self hρ, mem_ball_self hR0⟩
  have himg : V \ {p} = Subtype.val ⁻¹' (γ '' (ball a R \ {a})) := by
    ext z
    constructor
    · rintro ⟨hz, hzp⟩
      refine ⟨(e z).2, ⟨hz.2.2, fun h => hzp (Subtype.ext ?_)⟩, hVγ z hz⟩
      rw [← hVγ z hz, show (e z).2 = a from h, hγa]
    · rintro ⟨y, ⟨hy, hya⟩, hyz⟩
      obtain ⟨h1, h2⟩ := hγe y (hRρ hy)
      rw [hyz] at h1 h2
      refine ⟨⟨h1, ?_, ?_⟩, fun h => hya ?_⟩
      · show e z ∈ ball (e p) ρ
        rw [h2]; exact hγm y (hRρ hy)
      · show (e z).2 ∈ ball a R
        rw [h2]; exact hy
      · have h3 : z = p := h
        rw [h3] at h2
        exact (congrArg Prod.snd h2).symm
  refine ⟨V, fun z hz => hU₁U ?_, hVo, hpV', ?_, ?_⟩
  · show (z : M) ∈ U₁
    rw [← hVγ z hz]; exact hRU hz.2.2
  · refine Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
    · have h1 : (e z).2 = a := (hsing hp _ hz.1.1).2 hz.2
      exact Subtype.ext (by rw [← hVγ z hz.1, h1, hγa])
    · rw [show z = p from hz]; exact ⟨hpV', hp⟩
  · obtain ⟨Φ⟩ := hdisc R hR0 ((min_le_left _ _).trans (min_le_left _ _))
    have hcon : IsConnected (ball a R \ {a}) := by
      have h1 : IsConnected ({Φ ⟨a, mem_ball_self hR0⟩}ᶜ : Set ℂ) :=
        isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) _
      have h2 := h1.image (fun c => (Φ.symm c : X)) (by fun_prop)
      convert h2 using 1
      ext y
      constructor
      · rintro ⟨hy, hya⟩
        refine ⟨Φ ⟨y, hy⟩, fun h => hya ?_, by simp⟩
        exact congrArg Subtype.val (Φ.injective h)
      · rintro ⟨c, hc, rfl⟩
        refine ⟨(Φ.symm c).2, fun h => hc ?_⟩
        have h3 : Φ.symm c = ⟨a, mem_ball_self hR0⟩ := Subtype.ext h
        rw [mem_singleton_iff, ← h3, Φ.apply_symm_apply]
    have h4 : IsConnected (γ '' (ball a R \ {a})) :=
      hcon.image γ (hγc.mono (sdiff_subset.trans hRρ))
    have h5 : γ '' (ball a R \ {a}) ⊆ S := by
      rintro _ ⟨y, hy, rfl⟩; exact hγS y (hRρ hy.1)
    rw [himg]
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := h4.nonempty
      exact ⟨⟨z, h5 hz⟩, hz⟩
    · refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 h5]
      exact h4.isPreconnected

/-- **A space-like surface of record with countably many components is second countable**: `M`
Hausdorff, `A` a particle structure at κ = −1. A component of `S` lies in a component of `M`, whose
regular part is second countable (Geroch); so the regular part of `S` is second countable, and its
punctures are countably many. -/
theorem secondCountableTopology_of_countable_components [T2Space M] (hA : A.IsParticleStructure)
    {S : Set M} (hS : A.IsSpacelikeSurface S) [Countable (ConnectedComponents S)] :
    SecondCountableTopology S := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  haveI : LocallyCompactSpace S := hS.1.locallyCompactSpace
  set T : Set S := Subtype.val ⁻¹' A.sing with hT
  have hTc : IsClosed T := A.isClosed_sing.preimage continuous_subtype_val
  have hrep : ∀ c : ConnectedComponents S, ∃ y : S, (y : ConnectedComponents S) = c := fun c =>
    ConnectedComponents.surjective_coe c
  choose rep hrep using hrep
  let W : ConnectedComponents S → Set (Tᶜ : Set S) := fun c =>
    {z | ((z : S) : M) ∈ connectedComponent (rep c : M)}
  have hWo : ∀ c, IsOpen (W c) := fun c => (hA.isClopen_connectedComponent _).isOpen.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hWc : ∀ c, SecondCountableTopology (W c) := fun c => by
    obtain ⟨B, hB, -, hconn, hT2, hAB, -⟩ := hA.exists_component (rep c : M)
    haveI := hconn
    haveI := hT2 inferInstance
    haveI := hAB.secondCountableTopology_regOpens
    have hmem : ∀ z : W c, (((z : (Tᶜ : Set S)) : S) : M) ∈ B := fun z => by
      rw [← SetLike.mem_coe, hB]; exact z.2
    let j : W c → (A.restrictOpens B).regOpens := fun z => ⟨⟨_, hmem z⟩, fun h => z.1.2 h⟩
    have hj : IsInducing j := by
      have h1 : IsInducing fun z : W c => (((z : (Tᶜ : Set S)) : S) : M) :=
        IsInducing.subtypeVal.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
      have h2 : Continuous j := (h1.continuous.subtype_mk _).subtype_mk _
      exact IsInducing.of_comp (g := fun z : (A.restrictOpens B).regOpens => ((z : B) : M)) h2
        (continuous_subtype_val.comp continuous_subtype_val) h1
    exact hj.secondCountableTopology
  haveI : SecondCountableTopology (Tᶜ : Set S) := by
    haveI := hWc
    refine TopologicalSpace.secondCountableTopology_of_countable_cover hWo ?_
    refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨((z : S) : ConnectedComponents S), ?_⟩
    have h1 : (z : S) ∈ connectedComponent (rep ((z : S) : ConnectedComponents S)) :=
      ConnectedComponents.coe_eq_coe'.1 (hrep _).symm
    exact (isPreconnected_connectedComponent.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponent
        ⟨_, mem_connectedComponent, rfl⟩ ⟨_, h1, rfl⟩
  have hTn : T.Countable := countable_of_punctures hTc fun p hp U hU =>
    exists_punctured_nhds hA hS hp hU
  refine secondCountableTopology_of_isLindelof_of_forall_nhds hTn.isLindelof hTc.isOpen_compl
    subset_rfl fun x _ => ?_
  obtain ⟨W', hW', hxW', hW'c⟩ := hA.exists_secondCountable_nhds (x : M)
  haveI := hW'c
  refine ⟨Subtype.val ⁻¹' W', hW'.preimage continuous_subtype_val, hxW', ?_⟩
  let j : (Subtype.val ⁻¹' W' : Set S) → W' := fun z => ⟨_, z.2⟩
  have h1 : IsInducing fun z : (Subtype.val ⁻¹' W' : Set S) => ((z : S) : M) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have h2 : Continuous j := h1.continuous.subtype_mk _
  have hj : IsInducing j := IsInducing.of_comp (g := Subtype.val) h2 continuous_subtype_val h1
  exact hj.secondCountableTopology

/-- **A Hausdorff particle structure at κ = −1 with a Cauchy surface of record that has countably many
components is second countable.** -/
theorem secondCountableTopology_of_isCauchySurfaceFor [T2Space M] (hA : A.IsParticleStructure)
    {S : Set M} (hS : A.IsCauchySurfaceFor C S) [Countable (ConnectedComponents S)] :
    SecondCountableTopology M := by
  haveI := secondCountableTopology_of_countable_components hA hS.2.1
  have hCe : C = A.adsParticleCausality hA :=
    causality_eq_of_toPrecausality_eq (hS.1.trans (A.adsParticleCausality_toPrecausality hA).symm)
  exact hA.secondCountableTopology_of_isCauchySurface_of_t2Space (hCe ▸ hS.2.2.2.2.2)

end Countable

/-! ## 7. The two push-offs of a slice -/

section Main

open GX.SingularChartStructure GX.SlicePush

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {O : Set M}

/-- **The two push-offs of a slice** (BBS § 7.2; T-bbs-s7-slice-pushoff-noncompact). `M` Hausdorff,
`A` a particle structure at κ = −1, `C` its Causality, `S₀` a Cauchy surface of record with countably
many components, `O` open with `S₀ ⊆ O`, `p ∈ S₀`. There are a static chart `e` at `p`, centred at
`(e p).2`, a ball of radius `ρ` about `e p` where `S₀` is the graph of `f`, and `ε₀ > 0` such that for
every `0 < ε ≤ ε₀` there are sets `S₋`, `S₊` with:
* `S₋`, `S₊` are space-like surfaces of record in `O`, homeomorphic to `S₀`, disjoint from `S₀` and
  from each other, `S₋ ⊆ I⁻(S₀)`, `S₀ ⊆ I⁻(S₊)`; in the ball they are the graphs of `f − ε`, `f + ε`;
* each of the three surfaces is sided by its chronological past and future (`IsSided`);
* the slab `I⁺(S₋) ∩ I⁻(S₊)` is open, contains `S₀`, has its closure in `O` and frontier `S₋ ∪ S₊`,
  and is homeomorphic to `S₀ × ℝ`, `S₀` being the level `0`;
* a causal curve of record from a point of `S₀` to a point of `S₊` stays in the closed region between
  them, and so in the closure of the slab.
For `S₀` compact this is `GX.SlicePushOff.exists_slicePushOff`, where the closure is compact as well. -/
theorem exists_slicePushOff_of_countable_components [T2Space M] (hA : A.IsParticleStructure)
    {S₀ : Set M} (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)]
    (hO : IsOpen O) (hSO : S₀ ⊆ O) {p : M} (hp : p ∈ S₀) :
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
          frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp ∧
          ∃ Ψ : S₀ × ℝ ≃ₜ (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp : Set M), ∀ z : S₀, (Ψ (z, 0) : M) = z ∧
            ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
        ∀ γ, A.IsCurve (KLe (-1)) γ → γ 0 ∈ S₀ → γ 1 ∈ Sp → ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (S₀ ∪ C.Iplus ⊤ S₀) ∩ (Sp ∪ C.Iminus ⊤ Sp) ∧
            γ s ∈ closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := by
  haveI := secondCountableTopology_of_isCauchySurfaceFor hA hS
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S₀ ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨X, i1, i2, i3, e, ν, w₀, β, K, G, V, δ₀, h, H, hpV, hSK, hsing, hdisc⟩ :=
    exists_isPushBox hA hSs hp (hO'o.mem_nhds (hSO' hp))
  let b₀ : PushBox A O' := ⟨X, e, _, ν, w₀, β, K, G, V, δ₀, h, H⟩
  obtain ⟨b, φ, f, ρ, ε₀, -, -, hε₀, hε₀ρ, hg, hall⟩ := exists_isPushOffSeq hA hC hSs hac hach hO'o
    hSO' inter_subset_right b₀ hp hpV hSK
  refine ⟨X, i1, i2, i3, e, ν, w₀, f, ρ, ε₀, H.core_subset (H.nhd_subset hpV).1, H.isStaticChart,
    hsing, hdisc, hg, hε₀, hε₀ρ, fun ε hε hεle => ?_⟩
  obtain ⟨r, r', J, J', -, -, -, hP, hgr⟩ := hall ε hε hεle (fun _ => 1) fun _ => one_pos
  obtain ⟨d1, d2, d3⟩ := hP.disjoint
  obtain ⟨hΨ, -, hfr⟩ := hP.slab hA hC
  exact ⟨J' '' S₀, J '' S₀,
    ⟨hP.isSpacelikeSurface_bot, hP.isSpacelikeSurface_top,
      (hP.bot_subset hSO').trans inter_subset_left, (hP.top_subset hSO').trans inter_subset_left,
      ⟨J'.image S₀⟩, ⟨J.image S₀⟩, d1, d2, d3, hP.bot_subset_Iminus, hP.subset_Iminus_top⟩, hgr,
    ⟨hs, (hP.sided_bot hA hC).1, (hP.sided_top hA hC).1⟩,
    ⟨C.isOpen_Iplus.inter C.isOpen_Iminus, fun z hz => ⟨hP.subset_Iplus_bot hz,
      hP.subset_Iminus_top hz⟩, (hP.closure_slab_subset hA hC hSO').trans inter_subset_left, hfr, hΨ⟩,
    fun γ hγ h0 h1 s hs' => hP.mem_region_of_isCurve hA hC hγ h0 h1 hs'⟩

end Main

/-! ## 8. An instance that is not compact -/

section Instance

/-- **Instance, not compact**: the static spacetime `ℝ × HypPlaneCone θ` of the hyperbolic plane with
one cone point of angle `θ > 0`, its Cauchy surface `{t = 0}`, connected and not compact, and the
point `p = (0, apex)` of the particle: all the hypotheses of
`exists_slicePushOff_of_countable_components` at once, for every open `O ⊇ {t = 0}`. -/
theorem exists_slicePushOff_of_countable_components_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    T2Space (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      A.IsCauchySurfaceFor (Causal.staticCausality (HypPlaneCone θ)) S₀ ∧ ConnectedSpace S₀ ∧
      Countable (ConnectedComponents S₀) ∧ ¬ IsCompact S₀ ∧
      (0, HypPlaneCone.apex) ∈ S₀ ∧ (0, HypPlaneCone.apex) ∈ A.sing := by
  intro A S₀
  have hM := HypPlaneCone.isConeMetric_self θ
  let E : S₀ ≃ₜ ℂ :=
    ({ toFun := fun x => x.1.2
       invFun := fun y => ⟨(0, y), rfl⟩
       left_inv := fun x => Subtype.ext (Prod.ext (show (0 : ℝ) = x.1.1 from x.2.symm) rfl)
       right_inv := fun _ => rfl
       continuous_toFun := continuous_snd.comp continuous_subtype_val
       continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ } :
      S₀ ≃ₜ HypPlaneCone θ).trans HypPlaneCone.polarHomeo
  haveI : ConnectedSpace S₀ := E.symm.surjective.connectedSpace E.symm.continuous
  refine ⟨inferInstance, (HypPlaneCone.selfConeStructure θ).fuchsK_isParticleStructure,
    (HypPlaneCone.selfConeStructure θ).isCauchySurfaceFor_level hM
      ((HypPlaneCone.selfConeStructure θ).toPrecausality_staticCausality hM) 0, inferInstance,
    inferInstance, fun h => ?_, rfl, ⟨trivial, rfl⟩⟩
  haveI : CompactSpace S₀ := isCompact_iff_compactSpace.1 h
  haveI : CompactSpace ℂ := E.compactSpace
  exact noncompact_univ ℂ isCompact_univ

end Instance

end GX.SlicePushOffSeq
