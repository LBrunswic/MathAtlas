import Causal.CompactSlabs
import Causal.Ers475CauchyForm
import Causal.GluedPgcd
import Causal.PushUpOfMinimalLocal

/-!
# The union of globally hyperbolic developments is globally hyperbolic

Programme target `T-abs-ers-union-gh` (`programme/roadmap.toml`; layer 1: ETT-layer imports only, no
model, no metric). **No label is marked.** Source: Eperon–Reall–Sbierski, arXiv 1802.03020,
`papers/ers-predictability/legacy/orig/ghd_02_19.tex`:

* `ersthm:ThmEx` (Theorem 4.75), `ghd_02_19.tex:1001`: `ers_theorem_4_75_globallyHyperbolic`;
* `ersthm:ThmUMGHD` (Theorem 4.77), `ghd_02_19.tex:1031`: `ers_theorem_4_77_globallyHyperbolic`.

> Hence, we can finish the proof by constructing a GHD u : U → R of the given initial data on S by
> setting U = ⋃_{p∈S} DS_p (proof of Theorem 4.75)

> We thus conclude that U_max is globally hyperbolic with Cauchy hypersurface S. (proof of Theorem 4.77)

## What is proved

* `globallyHyperbolicOn_iSup`, the target. Let `M` be Hausdorff and second countable. Let the open
  sets `U i` be globally hyperbolic, causally arc-connected, with push-up and chronal neighbours, and
  let `S` be a Cauchy surface of each `U i` and of each `U i ∩ U j`. Let the union be absolutely
  minimal (gluing). Then each `U i` is causally convex in the union, `S` is a Cauchy surface of the
  union, and the union is globally hyperbolic. `…_of_ladder` reads the ladder properties on `M`, and
  `globallyHyperbolicOn_sup` is the case of two open sets.
* `IsCauchyFamily.antisymm`, `…le_iff`, `…causallyConvexIn`, `…isCauchySurfaceOn`: the conclusions that
  need neither push-up, nor chronal neighbours, nor compact diamonds. They ask that `≤_{U i}` be
  antisymmetric and realised by causal curves (`JoinedByCurvesOn`). On `U i` the causal relation of
  the union is that of `U i`.
* `IsCauchyFamily.globallyHyperbolicOn`: global hyperbolicity from tarentin pieces with compact slabs.
* `CausallyArcConnectedOn.iSup`, `PushUpOn.iSup`, `ChronalNeighboursOn.iSup`: the union has the other
  hypotheses of the theorem too.
* `IsEMorphismOn.globallyHyperbolicOn_image`: global hyperbolicity passes to the image under an
  injective morphism, when the image glues.
* `ers_theorem_4_77_globallyHyperbolic`, `ers_theorem_4_75_globallyHyperbolic`: the skeletons of
  Theorems 4.77 and 4.75 with global hyperbolicity in the conclusion, and without the hypothesis
  `hcaus` that the union is causal (OQ-41 (d), DEC-161).

## The proof

1. `le_of_le_of_mem_Jplus`: let `A ≤ B` have `S` as Cauchy surface. If `z ∈ J⁺_B(S)`, `x ∈ A` and
   `z ≤_B x`, then `z ≤_A x`. Followed to the past, a causal curve does not leave `A` before it meets
   `S`. This is used with `B = U j` and `A = U j ∩ U i`.
2. By gluing, `≤` of the union is a chain of relations `≤_{U k}`. By step 1 and induction along the
   chain, if `z ∈ J⁺(S)`, `x ∈ U i` and `z ≤ x` in the union, then `z ≤_{U i} x`
   (`IsCauchyFamily.le_of_mem_Jplus`). The past form is that of `C.dual`.
3. Antisymmetry and causal convexity follow, as every point is in `J⁺(S)` or in `J⁻(S)`.
4. `S` is a Cauchy surface of the union by `isCauchySurfaceOn_iSup_of_inf`.
5. Diamonds: see `IsCauchyFamily.globallyHyperbolicOn`.

## Hypothesis checklist

| the target's title | here |
|---|---|
| Hausdorff, second countable | ✓ carried |
| each `U i` globally hyperbolic, causally arc-connected, push-up, chronal neighbours | ✓ carried |
| `S` a Cauchy surface of each `U i` and each `U i ∩ U j` | ✓ carried; `S ⊆ U i` is not asked |
| (not in the title) | ⚠ strengthened: the union is absolutely minimal, that is `C` glues on it. `CausallyArcConnected`, on `M` or on the union, implies it. It cannot be dropped: `timelikeLineTop_union_counterexample`; for precausalities, `NoGluing.timelikeLineTop_union_counterexample` |

| Theorem 4.77 | here |
|---|---|
| the background `ℝ^{d+1}` | ⚠ weakened: any Hausdorff, second countable `M` |
| a development of the data on `S` | ⚠ read: `IsGHDevelopment`, an open `V ⊇ S`, globally hyperbolic, with Cauchy surface `S`, for the one causality `C` of `g(u_max, du_max)` |
| existence of a development | ⚠ named `hex` (Theorem 4.75) |
| intersections of developments (Remark 4.67) | ⚠ named `hpair` (Theorem 4.64, Lemma 4.70) |
| `g(u_max, du_max)` a Lorentzian metric | ⚠ named: `U_max` causally arc-connected, with push-up and chronal neighbours |
| `U_max` globally hyperbolic with Cauchy hypersurface `S`, the greatest development | ✓ proved; `hcaus` of `ers_theorem_4_77_greatest` is not asked |

| Theorem 4.75 | here |
|---|---|
| the patches, and Theorem 4.64 in each component | ⚠ named `hex`, `hdev`, `hcomp`, as in `ers_theorem_4_75_secondCountable` |
| the causality of `g(u_p)` on `DS_p` | ⚠ strengthened: `hglue`, it glues on `DS_p` (DEC-167) |
| the causality `Cu` of `g(u)` on `U` | ⚠ `hcaus` replaced by: `Cu` glues on `U` |
| `U` a globally hyperbolic development | ✓ proved |

## SCOPE (disclosed)

* **No label is marked**: both rows keep their named analytic inputs.
* **Gluing.** The axioms of `Causality` do not contain gluing today; every causality of ETT glues
  (DEC-167), and it is to become a field (`docs/GLUING-DESIGN.md`, step 3). Then `hW` and `hglue` hold
  for every causality.
* **The overlaps.** The hypothesis on `U i ∩ U j` cannot be dropped:
  `timeCylinder_union_counterexample`.
* Counterexamples and instances are in `Causal.Model.UnionGloballyHyperbolic`. Whether
  push-up and chronal neighbours are necessary for the last conclusion is not examined. No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {S : Set M} {A B : Opens M} {x y z : M}

/-! ## 0. `≤_B` realised by causal curves -/

variable (C B) in
/-- **`≤_B` is realised by causal curves of `B`**: the causal half of causal arc-connectedness, on `B`
itself. It follows from `CausallyArcConnectedOn B`, and from global hyperbolicity and gluing
(`Causal.GluedArcs`). -/
def JoinedByCurvesOn : Prop :=
  ∀ ⦃x y : M⦄, C.le B x y → ∃ c : ℝ → M, C.CausalCurveOn B c 0 1 ∧ c 0 = x ∧ c 1 = y

theorem CausallyArcConnectedOn.joinedByCurvesOn (h : C.CausallyArcConnectedOn B) :
    C.JoinedByCurvesOn B := fun x y => (h B le_rfl x y).1.1

/-- On a Hausdorff, second countable space, a globally hyperbolic open set which glues has its causal
relation realised by curves (`Precausality.GloballyHyperbolicOn.exists_causalCurveOn`). -/
theorem GloballyHyperbolicOn.joinedByCurvesOn [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolicOn B) (hA : C.AbsolutelyMinimalOn B) : C.JoinedByCurvesOn B :=
  fun _ _ h => Precausality.GloballyHyperbolicOn.exists_causalCurveOn (P := C.toPrecausality) hG hA h

theorem dual_joinedByCurvesOn : C.dual.JoinedByCurvesOn B ↔ C.JoinedByCurvesOn B := by
  have key : ∀ D : Causality M, D.JoinedByCurvesOn B → D.dual.JoinedByCurvesOn B := by
    intro D h x y hxy
    obtain ⟨c, hc, h0, h1⟩ := h hxy
    exact ⟨_, CurveOn.reverse hc, by simpa using h1, by simpa using h0⟩
  exact ⟨fun h => key _ h, key C⟩

/-- A Cauchy surface of `B` is acausal in `B` when `≤_B` is realised by curves (T1, second
countable): `IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable` with half of its hypothesis. -/
theorem IsCauchySurfaceOn.isAcausalOn_of_joined [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurfaceOn B S) (hC : C.JoinedByCurvesOn B) : C.IsAcausalOn B S := by
  intro x hx y hy hxy
  obtain ⟨γ, hγ, rfl, rfl⟩ := hC hxy
  obtain ⟨I, c, hc, hsub⟩ := curvesExtendOn_of_t1_secondCountable C B γ 0 1 zero_le_one hγ
  exact (hS I c hc).unique ⟨hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hx⟩
    ⟨hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hy⟩

/-! ## 1. One open set: a point of `J⁺(S)` below a point of a smaller development -/

/-- A point of `J⁺_B(S)` lying below a point `s` of `S` is `s`, for `S` acausal in `B`. -/
theorem eq_of_mem_Jplus_of_le_mem (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y)
    (hac : C.IsAcausalOn B S) (hz : z ∈ C.Jplus B S) {s : M} (hs : s ∈ S) (hzs : C.le B z s) :
    z = s := by
  obtain ⟨s₀, hs₀, h⟩ := hz
  obtain rfl := hac s₀ hs₀ s hs (C.le_trans h hzs)
  exact hanti hzs h

/-- The past form. -/
theorem eq_of_mem_Jminus_of_mem_le (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y)
    (hac : C.IsAcausalOn B S) (hz : z ∈ C.Jminus B S) {s : M} (hs : s ∈ S) (hsz : C.le B s z) :
    z = s := by
  obtain ⟨s₀, hs₀, h⟩ := hz
  obtain rfl := hac s hs s₀ hs₀ (C.le_trans hsz h)
  exact hanti h hsz

/-- **Followed to the past from a point of `A`, a causal curve of `B` does not leave `A` before it
meets `S`.** Let `A ≤ B` be open sets with `S` a Cauchy surface of both. If `z ∈ J⁺_B(S)`, `x ∈ A`
and `z ≤_B x`, then `z ≤_A x`.

An inextensible curve of `B` runs through `z` and `x`. Its component in `A` through `x` meets `S`, at
a parameter `τ`. If `τ` is before `z`, the segment from `z` to `x` is in `A`. Otherwise
`s ≤ z ≤ c τ` with `s, c τ ∈ S`, so `z = c τ`, and the segment from `c τ` to `x` is in `A`. -/
theorem le_of_le_of_mem_Jplus [T2Space M] [SecondCountableTopology M]
    (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y) (hC : C.JoinedByCurvesOn B)
    (hAB : A ≤ B) (hA : C.IsCauchySurfaceOn A S) (hB : C.IsCauchySurfaceOn B S)
    (hz : z ∈ C.Jplus B S) (hx : x ∈ A) (hzx : C.le B z x) : C.le A z x := by
  have hac : C.IsAcausalOn B S := hB.isAcausalOn_of_joined hC
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hC hzx
  obtain ⟨I, c, hc, hsub⟩ := curvesExtendOn_of_t1_secondCountable C B γ 0 1 zero_le_one hγ
  obtain ⟨tz, htz, hctz⟩ : z ∈ c '' I := hγ0 ▸ hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨tx, htx, hctx⟩ : x ∈ c '' I := hγ1 ▸ hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hrefl : z = x → C.le A z x := fun h => h ▸ C.le_refl (h ▸ hx)
  -- a segment of the curve in `A`
  have hseg : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (∀ r ∈ Icc s t, c r ∈ A) → C.le A (c s) (c t) := by
    intro s hs t ht hst hmem
    exact (show C.CausalCurveOn A c s t from CurveOn.restrict (hc.1.curve s hs t ht) le_rfl le_rfl
      hAB hmem).le_of_le le_rfl hst le_rfl
  rcases le_total tx tz with h | htzx
  · exact hrefl (hanti hzx (by rw [← hctz, ← hctx]; exact hc.1.le_of_le htx htz h))
  have hJ := inextensible_ordConnectedComponent_of_le hanti hAB hc htx (by rw [hctx]; exact hx)
  obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hτS⟩, -⟩ := hA _ c hJ
  have hτI : τ ∈ I := (ordConnectedComponent_subset hτ).1
  have hoc : (ordConnectedComponent (I ∩ c ⁻¹' A) tx).OrdConnected := inferInstance
  have htxJ : tx ∈ ordConnectedComponent (I ∩ c ⁻¹' A) tx :=
    self_mem_ordConnectedComponent.2 ⟨htx, by rw [mem_preimage, hctx]; exact hx⟩
  have hin : ∀ r ∈ Icc τ tx, c r ∈ A := fun r hr => (ordConnectedComponent_subset (hoc.out hτ htxJ hr)).2
  rcases le_total τ tz with h | h
  · rw [← hctz, ← hctx]
    exact hseg tz htz tx htx htzx fun r hr => hin r ⟨h.trans hr.1, hr.2⟩
  · have hzτ : z = c τ := eq_of_mem_Jplus_of_le_mem hanti hac hz hτS
      (hctz ▸ hc.1.le_of_le htz hτI h)
    rcases le_total τ tx with h' | h'
    · rw [hzτ, ← hctx]
      exact hseg τ hτI tx htx h' hin
    · exact hrefl (hanti hzx (by rw [hzτ, ← hctx]; exact hc.1.le_of_le htx hτI h'))

/-- The past form (`C.dual`, kb/0002). -/
theorem le_of_le_of_mem_Jminus [T2Space M] [SecondCountableTopology M]
    (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y) (hC : C.JoinedByCurvesOn B)
    (hAB : A ≤ B) (hA : C.IsCauchySurfaceOn A S) (hB : C.IsCauchySurfaceOn B S)
    (hz : z ∈ C.Jminus B S) (hx : x ∈ A) (hxz : C.le B x z) : C.le A x z :=
  le_of_le_of_mem_Jplus (C := C.dual) (fun _ _ h h' => hanti h' h)
    (dual_joinedByCurvesOn.2 hC) hAB (dual_isCauchySurfaceOn.2 hA)
    (dual_isCauchySurfaceOn.2 hB) hz hx hxz

/-- **From `J⁻(S)` to `J⁺(S)` one crosses `S`**, in one open set of which `S` is a Cauchy
surface. -/
theorem exists_mem_between_of_isCauchySurfaceOn [T1Space M] [SecondCountableTopology M]
    (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y) (hC : C.JoinedByCurvesOn B)
    (hB : C.IsCauchySurfaceOn B S) (hx : x ∈ C.Jminus B S) (hy : y ∈ C.Jplus B S)
    (hxy : C.le B x y) : ∃ s ∈ S, C.le B x s ∧ C.le B s y := by
  have hac : C.IsAcausalOn B S := hB.isAcausalOn_of_joined hC
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hC hxy
  obtain ⟨I, c, hc, hsub⟩ := curvesExtendOn_of_t1_secondCountable C B γ 0 1 zero_le_one hγ
  obtain ⟨tx, htx, hctx⟩ : x ∈ c '' I := hγ0 ▸ hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨ty, hty, hcty⟩ : y ∈ c '' I := hγ1 ▸ hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hτS⟩, -⟩ := hB I c hc
  rcases le_total τ tx with h | h
  · have := eq_of_mem_Jminus_of_mem_le hanti hac hx hτS (hctx ▸ hc.1.le_of_le hτ htx h)
    exact ⟨x, this ▸ hτS, C.le_refl (C.le_mem_left hxy), hxy⟩
  rcases le_total τ ty with h' | h'
  · exact ⟨c τ, hτS, hctx ▸ hc.1.le_of_le htx hτ h, hcty ▸ hc.1.le_of_le hτ hty h'⟩
  · have := eq_of_mem_Jplus_of_le_mem hanti hac hy hτS (hcty ▸ hc.1.le_of_le hty hτ h')
    exact ⟨y, this ▸ hτS, hxy, C.le_refl (C.le_mem_right hxy)⟩

/-- **`J⁺_B(K) ∩ J⁻_B(y)` is compact** for a compact `K` of a globally hyperbolic, tarentin open set
`B` (`M` Hausdorff). -/
theorem GloballyHyperbolicOn.isCompact_Jplus_inter_Jminus [T2Space M]
    (hG : C.GloballyHyperbolicOn B) (hT : C.TarentinOn B) {K : Set M} (hK : IsCompact K)
    (hKB : K ⊆ B) (y : M) : IsCompact (C.Jplus B K ∩ C.Jminus B {y}) := by
  -- a compact set of `B`, below `y`, containing the slab
  choose! a _ b _ hab using fun q (hq : q ∈ B) => hT q hq univ univ_mem
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun q => C.openDiamond B (a q) (b q))
    fun q hq => isOpen_openDiamond.mem_nhds (hab q (hKB hq))
  have hcomp : IsCompact (⋃ q ∈ t, C.diamond B (a q) y) := t.isCompact_biUnion fun q _ => hG.2 _ _
  have hsub : C.Jplus B K ∩ C.Jminus B {y} ⊆ ⋃ q ∈ t, C.diamond B (a q) y := by
    rintro x ⟨⟨q, hq, hqx⟩, hxy⟩
    obtain ⟨r, hr, hqr⟩ := mem_iUnion₂.1 (ht hq)
    exact mem_iUnion₂.2 ⟨r, hr, mem_diamond.2
      ⟨C.le_trans (mem_diamond.1 (openDiamond_subset_diamond hqr)).1 hqx,
        Precausality.mem_Jminus_singleton.1 hxy⟩⟩
  refine hcomp.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) hsub
  obtain ⟨r, -, hxr⟩ := mem_iUnion₂.1 (closure_minimal hsub hcomp.isClosed hx)
  have hxB : x ∈ B := C.le_mem_right (mem_diamond.1 hxr).1
  refine ⟨?_, Precausality.mem_Jminus_singleton.2 (mem_diamond.1 hxr).2⟩
  -- `J⁺_B(K)` is closed in `B`
  by_contra hxK
  have hq : ∀ q ∈ K, ∃ a' b', q ∈ C.openDiamond B a' b' ∧ ¬ C.le B a' x := by
    intro q hq
    have hqx : q ∉ C.Jminus B {x} := fun h => hxK ⟨q, hq, Precausality.mem_Jminus_singleton.1 h⟩
    have hN : (closure (C.Jminus B {x}))ᶜ ∈ 𝓝 q := isClosed_closure.isOpen_compl.mem_nhds fun h =>
      hqx (hG.closure_Jminus_inter_subset hT x hxB ⟨h, hKB hq⟩)
    obtain ⟨a', ha', b', -, h⟩ := hT q (hKB hq) _ hN
    exact ⟨a', b', h, fun h' => ha' (subset_closure (Precausality.mem_Jminus_singleton.2 h'))⟩
  choose! a' b' hab' hax using hq
  obtain ⟨t', htK', ht'⟩ := hK.elim_nhds_subcover (fun q => C.openDiamond B (a' q) (b' q))
    fun q hq => isOpen_openDiamond.mem_nhds (hab' q hq)
  have hsub' : C.Jplus B K ⊆ ⋃ q ∈ t', C.Jplus B {a' q} := by
    rintro w ⟨q, hq, hqw⟩
    obtain ⟨r, hr, hqr⟩ := mem_iUnion₂.1 (ht' hq)
    exact mem_iUnion₂.2 ⟨r, hr, Precausality.mem_Jplus_singleton.2
      (C.le_trans (mem_diamond.1 (openDiamond_subset_diamond hqr)).1 hqw)⟩
  have hx' := closure_mono (inter_subset_left.trans hsub') hx
  rw [Finset.closure_biUnion] at hx'
  obtain ⟨r, hr, hxr'⟩ := mem_iUnion₂.1 hx'
  have har : a' r ∈ B := C.le_mem_left (mem_diamond.1 (openDiamond_subset_diamond
    (hab' r (htK' r hr)))).1
  exact hax r (htK' r hr) (Precausality.mem_Jplus_singleton.1
    (hG.closure_Jplus_inter_subset hT _ har ⟨hxr', hxB⟩))

/-! ## 2. The union, along chains -/

variable {ι : Type*} {U : ι → Opens M}

/-- A causal relation of the union is a chain of causal relations of the members, when the union is
absolutely minimal. -/
theorem transGen_of_le_iSup (hW : C.AbsolutelyMinimalOn (⨆ i, U i)) (h : C.le (⨆ i, U i) x y) :
    TransGen (fun a b => ∃ i, C.le (U i) a b) x y := by
  refine ((hW (range U) (fun x hx => ?_) _ le_rfl x y).1 h).mono ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ⟨U i, mem_range_self i, hi⟩
  · rintro a b ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, C.le_mono inf_le_right h⟩

/-- A chain of causal relations of the members is a causal relation of the union. -/
theorem le_iSup_of_transGen (h : TransGen (fun a b => ∃ i, C.le (U i) a b) x y) :
    C.le (⨆ i, U i) x y := by
  induction h with
  | single h => exact h.elim fun i h => C.le_mono (le_iSup U i) h
  | tail _ h ih => exact C.le_trans ih (h.elim fun i h => C.le_mono (le_iSup U i) h)

/-- **Developments of `S` with Cauchy overlaps**: open sets `U i` with `≤_{U i}` antisymmetric, `≤_{U i}`
realised by causal curves, `S` a Cauchy surface of each `U i` and of each `U i ∩ U j`. `S` need not lie
in `U i`. -/
structure IsCauchyFamily (C : Causality M) (U : ι → Opens M) (S : Set M) : Prop where
  anti : ∀ i ⦃x y : M⦄, C.le (U i) x y → C.le (U i) y x → x = y
  arc : ∀ i, C.JoinedByCurvesOn (U i)
  cauchy : ∀ i, C.IsCauchySurfaceOn (U i) S
  inf : ∀ i j, C.IsCauchySurfaceOn (U i ⊓ U j) S

theorem IsCauchyFamily.dual (h : C.IsCauchyFamily U S) : C.dual.IsCauchyFamily U S where
  anti i _ _ h₁ h₂ := h.anti i h₂ h₁
  arc i := dual_joinedByCurvesOn.2 (h.arc i)
  cauchy i := dual_isCauchySurfaceOn.2 (h.cauchy i)
  inf i j := dual_isCauchySurfaceOn.2 (h.inf i j)

namespace IsCauchyFamily

variable [T2Space M] [SecondCountableTopology M] {i j : ι}

/-- One step: `z ∈ J⁺_{U j}(S)`, `z ≤_{U j} x`, `x ∈ U i` give `z ≤_{U i} x`. -/
theorem le_of_step (h : C.IsCauchyFamily U S) (hz : z ∈ C.Jplus (U j) S) (hx : x ∈ U i)
    (hzx : C.le (U j) z x) : C.le (U i) z x :=
  C.le_mono inf_le_right (le_of_le_of_mem_Jplus (h.anti j) (h.arc j) inf_le_left (h.inf j i)
    (h.cauchy j) hz ⟨C.le_mem_right hzx, hx⟩ hzx)

/-- `J⁺_{U j}(S)` and `J⁺_{U i}(S)` agree on `U i ∩ U j`. -/
theorem mem_Jplus (h : C.IsCauchyFamily U S) (hz : z ∈ C.Jplus (U j) S) (hzi : z ∈ U i) :
    z ∈ C.Jplus (U i) S := by
  obtain ⟨s, hs, hsz⟩ := hz
  exact ⟨s, hs, h.le_of_step ⟨s, hs, C.le_refl (C.le_mem_left hsz)⟩ hzi hsz⟩

/-- **Below a point of `U i`, the future of `S` in the union lies in `U i`**: if `z ∈ J⁺_{U j}(S)`,
`x ∈ U i` and `z ≤ x` in the union, then `z ≤_{U i} x`. -/
theorem le_of_mem_Jplus (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hz : z ∈ C.Jplus (U j) S) (hx : x ∈ U i) (hzx : C.le (⨆ i, U i) z x) : C.le (U i) z x := by
  have hch := transGen_of_le_iSup hW hzx
  clear hzx
  induction hch using TransGen.head_induction_on generalizing j with
  | @single z hs =>
    obtain ⟨k, hk⟩ := hs
    exact h.le_of_step (h.mem_Jplus hz (C.le_mem_left hk)) hx hk
  | @head z z' hs _ ih =>
    obtain ⟨k, hk⟩ := hs
    have hzk := h.mem_Jplus hz (C.le_mem_left hk)
    have hz' : z' ∈ C.Jplus (U k) S := by
      obtain ⟨s, hs, hsz⟩ := hzk
      exact ⟨s, hs, C.le_trans hsz hk⟩
    have h' := ih hz'
    exact C.le_trans (h.le_of_step hzk (C.le_mem_left h') hk) h'

/-- The past form. -/
theorem le_of_mem_Jminus (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hz : z ∈ C.Jminus (U j) S) (hx : x ∈ U i) (hxz : C.le (⨆ i, U i) x z) : C.le (U i) x z :=
  h.dual.le_of_mem_Jplus (Precausality.dual_absolutelyMinimalOn.2 hW) hz hx hxz

/-- Every point of the union is in the future or in the past of `S` in one member. -/
theorem split (h : C.IsCauchyFamily U S) (hx : x ∈ U i) :
    x ∈ C.Jplus (U i) S ∨ x ∈ C.Jminus (U i) S :=
  splitBy_of_t1_secondCountable (h.cauchy i) x hx

/-- **The union is causal.** -/
theorem antisymm (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hxy : C.le (⨆ i, U i) x y) (hyx : C.le (⨆ i, U i) y x) : x = y := by
  obtain ⟨i, hx⟩ := Opens.mem_iSup.1 (C.le_mem_left hxy)
  -- two cases, exchanged by time reversal
  have key : ∀ {C : Causality M}, C.IsCauchyFamily U S → C.AbsolutelyMinimalOn (⨆ i, U i) →
      x ∈ C.Jplus (U i) S → C.le (⨆ i, U i) x y → C.le (⨆ i, U i) y x → x = y := by
    intro C h hW hxS hxy hyx
    obtain ⟨j, hy⟩ := Opens.mem_iSup.1 (C.le_mem_right hxy)
    have h₁ := h.le_of_mem_Jplus hW hxS hy hxy
    have hyS : y ∈ C.Jplus (U j) S := by
      obtain ⟨s, hs, hsx⟩ := h.mem_Jplus hxS (C.le_mem_left h₁)
      exact ⟨s, hs, C.le_trans hsx h₁⟩
    have h₂ := h.le_of_mem_Jplus hW hyS hx hyx
    exact h.anti i (h.le_of_mem_Jplus hW hxS (C.le_mem_left h₂) hxy) h₂
  rcases h.split hx with hxS | hxS
  · exact key h hW hxS hxy hyx
  · exact key h.dual (Precausality.dual_absolutelyMinimalOn.2 hW) hxS hyx hxy

/-- **From the past of `S` to its future one crosses `S`**, in the union. -/
theorem exists_mem_between (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hx : x ∈ C.Jminus (U i) S) (hy : y ∈ C.Jplus (U j) S) (hxy : C.le (⨆ i, U i) x y) :
    ∃ s ∈ S, C.le (⨆ i, U i) x s ∧ C.le (⨆ i, U i) s y := by
  have hle : ∀ i, U i ≤ ⨆ i, U i := le_iSup U
  -- one step from the past to the future
  have step : ∀ {k : ι} {a b : M}, a ∈ C.Jminus (U k) S → b ∈ C.Jplus (U k) S → C.le (U k) a b →
      ∃ s ∈ S, C.le (⨆ i, U i) a s ∧ C.le (⨆ i, U i) s b := fun {k a b} ha hb hab => by
    obtain ⟨s, hs, h₁, h₂⟩ :=
      exists_mem_between_of_isCauchySurfaceOn (h.anti k) (h.arc k) (h.cauchy k) ha hb hab
    exact ⟨s, hs, C.le_mono (hle k) h₁, C.le_mono (hle k) h₂⟩
  have hch := transGen_of_le_iSup hW hxy
  clear hxy
  induction hch using TransGen.head_induction_on generalizing i with
  | @single x hs =>
    obtain ⟨k, hk⟩ := hs
    exact step (h.dual.mem_Jplus hx (C.le_mem_left hk)) (h.mem_Jplus hy (C.le_mem_right hk)) hk
  | @head x x' hs hch ih =>
    obtain ⟨k, hk⟩ := hs
    have hxk : x ∈ C.Jminus (U k) S := h.dual.mem_Jplus hx (C.le_mem_left hk)
    rcases h.split (C.le_mem_right hk) with hx' | hx'
    · obtain ⟨s, hs, h₁, h₂⟩ := step hxk hx' hk
      exact ⟨s, hs, h₁, C.le_trans h₂ (le_iSup_of_transGen hch)⟩
    · obtain ⟨s, hs, h₁, h₂⟩ := ih hx'
      exact ⟨s, hs, C.le_trans (C.le_mono (hle k) hk) h₁, h₂⟩

/-- **On a member, the causal relation of the union is that of the member.** -/
theorem le_iff (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i)) (hx : x ∈ U i)
    (hy : y ∈ U i) : C.le (⨆ i, U i) x y ↔ C.le (U i) x y := by
  refine ⟨fun hxy => ?_, C.le_mono (le_iSup U i)⟩
  rcases h.split hx with hxS | hxS
  · exact h.le_of_mem_Jplus hW hxS hy hxy
  rcases h.split hy with hyS | hyS
  · obtain ⟨s, hs, h₁, h₂⟩ := h.exists_mem_between hW hxS hyS hxy
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (C.le_mem_right h₁)
    exact C.le_trans (h.le_of_mem_Jminus hW ⟨s, hs, C.le_refl hk⟩ hx h₁)
      (h.le_of_mem_Jplus hW ⟨s, hs, C.le_refl hk⟩ hy h₂)
  · exact h.le_of_mem_Jminus hW hyS hx hxy

/-- **Each member is causally convex in the union.** -/
theorem causallyConvexIn (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (i : ι) : C.CausallyConvexIn (U i : Set M) (⨆ i, U i) := by
  refine ⟨le_iSup U i, fun x hx y hy z hz => ?_⟩
  obtain ⟨hxz, hzy⟩ := mem_diamond.1 hz
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (C.le_mem_right hxz)
  rcases h.split hj with hzS | hzS
  · exact C.le_mem_left (h.le_of_mem_Jplus hW hzS hy hzy)
  · exact C.le_mem_right (h.le_of_mem_Jminus hW hzS hx hxz)

/-- **`S` is a Cauchy surface of the union**: `isCauchySurfaceOn_iSup_of_inf`, whose causality
hypothesis is `IsCauchyFamily.antisymm`. -/
theorem isCauchySurfaceOn (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i)) :
    C.IsCauchySurfaceOn (⨆ i, U i) S :=
  isCauchySurfaceOn_iSup_of_inf U (fun _ _ => h.antisymm hW) h.cauchy h.inf

/-- **The union is globally hyperbolic**, when each member is globally hyperbolic, tarentin and has
compact slabs under `S`.

Let `x ≤ y`. If `x ∈ J⁺(S)`, or if `y ∈ J⁻(S)`, the diamond `J(x, y)` is a diamond of one member.
Otherwise `x ∈ U i ∩ J⁻(S)` and `y ∈ U j ∩ J⁺(S)`. The set `Q = J⁺_{U i}(x) ∩ J⁻_{U j}(y) ∩ S` is the
intersection of two compact slabs, and `J(x, y)` is the union of the compact sets
`J⁺_{U j}(Q) ∩ J⁻_{U j}(y)` and `J⁻_{U i}(Q) ∩ J⁺_{U i}(x)`. -/
theorem globallyHyperbolicOn (h : C.IsCauchyFamily U S) (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hG : ∀ i, C.GloballyHyperbolicOn (U i)) (hT : ∀ i, C.TarentinOn (U i))
    (hK : ∀ i, C.CompactSlabs (U i) S) : C.GloballyHyperbolicOn (⨆ i, U i) := by
  have hle : ∀ i, U i ≤ ⨆ i, U i := le_iSup U
  refine ⟨fun _ _ => h.antisymm hW, fun x y => ?_⟩
  by_cases hxy : C.le (⨆ i, U i) x y
  swap
  · rw [eq_empty_of_forall_notMem fun z hz =>
      hxy (C.le_trans (mem_diamond.1 hz).1 (mem_diamond.1 hz).2)]
    exact isCompact_empty
  -- a diamond with both ends in one member
  have hone : ∀ i, x ∈ U i → y ∈ U i → IsCompact (C.diamond (⨆ i, U i) x y) := by
    intro i hx hy
    have : C.diamond (⨆ i, U i) x y = C.diamond (U i) x y := by
      ext z
      rw [mem_diamond, mem_diamond]
      refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ⟨C.le_mono (hle i) h₁, C.le_mono (hle i) h₂⟩⟩
      have hz : z ∈ U i := (h.causallyConvexIn hW i).2 x hx y hy (mem_diamond.2 ⟨h₁, h₂⟩)
      exact ⟨(h.le_iff hW hx hz).1 h₁, (h.le_iff hW hz hy).1 h₂⟩
    rw [this]
    exact (hG i).2 x y
  obtain ⟨i, hx⟩ := Opens.mem_iSup.1 (C.le_mem_left hxy)
  obtain ⟨j, hy⟩ := Opens.mem_iSup.1 (C.le_mem_right hxy)
  rcases h.split hx with hxS | hxS
  · exact hone j (C.le_mem_left (h.le_of_mem_Jplus hW hxS hy hxy)) hy
  rcases h.split hy with hyS | hyS
  swap
  · exact hone i hx (C.le_mem_right (h.le_of_mem_Jminus hW hyS hx hxy))
  -- `x` in the past of `S`, `y` in its future
  set Q := (C.Jplus (U i) {x} ∩ C.Jminus (U i) S) ∩ (C.Jminus (U j) {y} ∩ C.Jplus (U j) S) with hQ
  have hQc : IsCompact Q := (hK i x).2.inter (hK j y).1
  have hQS : Q ⊆ S := by
    rintro q ⟨⟨-, hqi⟩, -, hqj⟩
    obtain ⟨s, hs, hqs⟩ := hqi
    have hq := h.mem_Jplus hqj (C.le_mem_left hqs)
    exact eq_of_mem_Jplus_of_le_mem (h.anti i) ((h.cauchy i).isAcausalOn_of_joined (h.arc i)) hq hs
      hqs ▸ hs
  have hQi : Q ⊆ U i := fun q hq => C.le_mem_right (Precausality.mem_Jplus_singleton.1 hq.1.1)
  have hQj : Q ⊆ U j := fun q hq => C.le_mem_left (Precausality.mem_Jminus_singleton.1 hq.2.1)
  -- a point of `S` between `x` and `y` is in `Q`
  have hmem : ∀ s ∈ S, C.le (⨆ i, U i) x s → C.le (⨆ i, U i) s y → s ∈ Q := by
    intro s hs h₁ h₂
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (C.le_mem_right h₁)
    have h₁' := h.le_of_mem_Jminus hW ⟨s, hs, C.le_refl hk⟩ hx h₁
    have h₂' := h.le_of_mem_Jplus hW ⟨s, hs, C.le_refl hk⟩ hy h₂
    exact ⟨⟨Precausality.mem_Jplus_singleton.2 h₁', s, hs, C.le_refl (C.le_mem_right h₁')⟩,
      Precausality.mem_Jminus_singleton.2 h₂', s, hs, C.le_refl (C.le_mem_left h₂')⟩
  have hcomp : IsCompact ((C.Jplus (U j) Q ∩ C.Jminus (U j) {y}) ∪
      (C.Jminus (U i) Q ∩ C.Jplus (U i) {x})) :=
    ((hG j).isCompact_Jplus_inter_Jminus (hT j) hQc hQj y).union
      (GloballyHyperbolicOn.isCompact_Jplus_inter_Jminus (C := C.dual)
        (dual_globallyHyperbolicOn.2 (hG i)) (dual_tarentinOn.2 (hT i)) hQc hQi x)
  convert hcomp using 1
  ext z
  constructor
  · intro hz
    obtain ⟨hxz, hzy⟩ := mem_diamond.1 hz
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (C.le_mem_right hxz)
    rcases h.split hk with hzS | hzS
    · obtain ⟨s, hs, h₁, h₂⟩ := h.exists_mem_between hW hxS hzS hxz
      have hzj := h.le_of_mem_Jplus hW hzS hy hzy
      have hsQ := hmem s hs h₁ (C.le_trans h₂ hzy)
      exact Or.inl ⟨⟨s, hsQ, (h.le_iff hW (hQj hsQ) (C.le_mem_left hzj)).1 h₂⟩,
        Precausality.mem_Jminus_singleton.2 hzj⟩
    · obtain ⟨s, hs, h₁, h₂⟩ := h.exists_mem_between hW hzS hyS hzy
      have hzi := h.le_of_mem_Jminus hW hzS hx hxz
      have hsQ := hmem s hs (C.le_trans hxz h₁) h₂
      exact Or.inr ⟨⟨s, hsQ, (h.le_iff hW (C.le_mem_right hzi) (hQi hsQ)).1 h₁⟩,
        Precausality.mem_Jplus_singleton.2 hzi⟩
  · rintro (⟨⟨q, hq, hqz⟩, hzy⟩ | ⟨⟨q, hq, hzq⟩, hxz⟩)
    · exact mem_diamond.2 ⟨C.le_trans (C.le_mono (hle i) (Precausality.mem_Jplus_singleton.1 hq.1.1))
        (C.le_mono (hle j) hqz), C.le_mono (hle j) (Precausality.mem_Jminus_singleton.1 hzy)⟩
    · exact mem_diamond.2 ⟨C.le_mono (hle i) (Precausality.mem_Jplus_singleton.1 hxz),
        C.le_trans (C.le_mono (hle i) hzq)
          (C.le_mono (hle j) (Precausality.mem_Jminus_singleton.1 hq.2.1))⟩

end IsCauchyFamily

/-! ## 3. The theorem -/

/-- Chronal neighbours give the tarentin property, on an open set. -/
theorem ChronalNeighboursOn.tarentinOn (h : C.ChronalNeighboursOn B) : C.TarentinOn B := by
  intro x hx N hN
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hxq⟩ := h (⟨interior N, isOpen_interior⟩ ⊓ B) inf_le_right x
    ⟨mem_interior_iff_mem_nhds.2 hN, hx⟩
  exact ⟨p, interior_subset hp.1, q, interior_subset hq.1,
    mem_openDiamond_of_lt_of_lt (C.lt_mono inf_le_right hpx) (C.lt_mono inf_le_right hxq)⟩

/-- **The union of globally hyperbolic developments is globally hyperbolic**
(target `T-abs-ers-union-gh`). Let `M` be Hausdorff and second countable, and let `U i` be open sets,
each globally hyperbolic, causally arc-connected, with push-up and chronal neighbours. Let `S` be a
Cauchy surface of each `U i` and of each `U i ∩ U j`; `S ⊆ U i` is not asked. Let the union be
absolutely minimal (`hW`: the gluing of `C`, which `CausallyArcConnected` implies). Then each `U i` is
causally convex in the union, `S` is a Cauchy surface of the union, and the union is globally
hyperbolic, in particular causal. -/
theorem globallyHyperbolicOn_iSup [T2Space M] [SecondCountableTopology M] (U : ι → Opens M)
    (hW : C.AbsolutelyMinimalOn (⨆ i, U i)) (hG : ∀ i, C.GloballyHyperbolicOn (U i))
    (hC : ∀ i, C.CausallyArcConnectedOn (U i)) (hP : ∀ i, C.PushUpOn (U i))
    (hN : ∀ i, C.ChronalNeighboursOn (U i)) (hS : ∀ i, C.IsCauchySurfaceOn (U i) S)
    (hpair : ∀ i j, C.IsCauchySurfaceOn (U i ⊓ U j) S) :
    (∀ i, C.CausallyConvexIn (U i : Set M) (⨆ i, U i)) ∧ C.IsCauchySurfaceOn (⨆ i, U i) S ∧
      C.GloballyHyperbolicOn (⨆ i, U i) := by
  have h : C.IsCauchyFamily U S :=
    ⟨fun i => (hG i).1, fun i => (hC i).joinedByCurvesOn, hS, hpair⟩
  exact ⟨h.causallyConvexIn hW, h.isCauchySurfaceOn hW, h.globallyHyperbolicOn hW hG
    (fun i => (hN i).tarentinOn)
    fun i => compactSlabs_of_isCauchySurfaceOn (hG i) (hC i) (hP i) (hN i) (hS i)⟩

/-- **The form from the ladder properties of `M`**: only global hyperbolicity and the Cauchy surfaces
are read on the members. -/
theorem globallyHyperbolicOn_iSup_of_ladder [T2Space M] [SecondCountableTopology M]
    (U : ι → Opens M) (hC : C.CausallyArcConnected) (hP : C.PushUp) (hN : C.ChronalNeighbours)
    (hG : ∀ i, C.GloballyHyperbolicOn (U i)) (hS : ∀ i, C.IsCauchySurfaceOn (U i) S)
    (hpair : ∀ i j, C.IsCauchySurfaceOn (U i ⊓ U j) S) :
    (∀ i, C.CausallyConvexIn (U i : Set M) (⨆ i, U i)) ∧ C.IsCauchySurfaceOn (⨆ i, U i) S ∧
      C.GloballyHyperbolicOn (⨆ i, U i) :=
  globallyHyperbolicOn_iSup U (CausallyArcConnectedOn.mono hC le_top).absolutelyMinimalOn hG
    (fun _ => CausallyArcConnectedOn.mono hC le_top) (fun _ V _ => pushUp_iff.1 hP V)
    (fun i => hN.chronalNeighboursOn (U i)) hS hpair

/-- **Two pieces.** -/
theorem globallyHyperbolicOn_sup [T2Space M] [SecondCountableTopology M] {U₁ U₂ : Opens M}
    (hW : C.AbsolutelyMinimalOn (U₁ ⊔ U₂))
    (hG₁ : C.GloballyHyperbolicOn U₁) (hG₂ : C.GloballyHyperbolicOn U₂)
    (hC₁ : C.CausallyArcConnectedOn U₁) (hC₂ : C.CausallyArcConnectedOn U₂)
    (hP₁ : C.PushUpOn U₁) (hP₂ : C.PushUpOn U₂)
    (hN₁ : C.ChronalNeighboursOn U₁) (hN₂ : C.ChronalNeighboursOn U₂)
    (hS₁ : C.IsCauchySurfaceOn U₁ S) (hS₂ : C.IsCauchySurfaceOn U₂ S)
    (hS₁₂ : C.IsCauchySurfaceOn (U₁ ⊓ U₂) S) :
    C.CausallyConvexIn (U₁ : Set M) (U₁ ⊔ U₂) ∧ C.CausallyConvexIn (U₂ : Set M) (U₁ ⊔ U₂) ∧
      C.IsCauchySurfaceOn (U₁ ⊔ U₂) S ∧ C.GloballyHyperbolicOn (U₁ ⊔ U₂) := by
  have hsup : (⨆ b : Bool, cond b U₁ U₂) = U₁ ⊔ U₂ := iSup_bool_eq
  have h := globallyHyperbolicOn_iSup (C := C) (S := S) (fun b : Bool => cond b U₁ U₂)
    (by rwa [hsup]) (Bool.forall_bool.2 ⟨hG₂, hG₁⟩) (Bool.forall_bool.2 ⟨hC₂, hC₁⟩)
    (Bool.forall_bool.2 ⟨hP₂, hP₁⟩) (Bool.forall_bool.2 ⟨hN₂, hN₁⟩)
    (Bool.forall_bool.2 ⟨hS₂, hS₁⟩)
    (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨by simpa using hS₂, by simpa [inf_comm] using hS₁₂⟩,
      Bool.forall_bool.2 ⟨by simpa using hS₁₂, by simpa using hS₁⟩⟩)
  rw [hsup] at h
  exact ⟨h.1 true, h.1 false, h.2⟩

/-! ### The union has the other hypotheses too -/

/-- A union of causally arc-connected open sets which is absolutely minimal is causally
arc-connected. -/
theorem CausallyArcConnectedOn.iSup (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hC : ∀ i, C.CausallyArcConnectedOn (U i)) : C.CausallyArcConnectedOn (⨆ i, U i) := by
  rw [causallyArcConnectedOn_iff]
  intro V hV p q
  have h := hW (range U) (fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ⟨U i, mem_range_self i, hi⟩) V hV p q
  refine ⟨fun hpq => exists_causalCurveOn_of_transGen hC ((h.1 hpq).mono ?_),
    fun hpq => exists_chronalCurveOn_of_transGen hC ((h.2 hpq).mono ?_)⟩
  all_goals
    rintro a b ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, h⟩

/-- A union of open sets with chronal neighbours has chronal neighbours. -/
theorem ChronalNeighboursOn.iSup (hN : ∀ i, C.ChronalNeighboursOn (U i)) :
    C.ChronalNeighboursOn (⨆ i, U i) := by
  intro V hV v hv
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hv)
  obtain ⟨⟨p, hp, hpv⟩, q, hq, hvq⟩ := hN i (V ⊓ U i) inf_le_right v ⟨hv, hi⟩
  exact ⟨⟨p, hp.1, C.lt_mono inf_le_left hpv⟩, q, hq.1, C.lt_mono inf_le_left hvq⟩

/-- A union of open sets with push-up which is absolutely minimal has push-up (T1). -/
theorem PushUpOn.iSup [T1Space M] (hW : C.AbsolutelyMinimalOn (⨆ i, U i))
    (hP : ∀ i, C.PushUpOn (U i)) : C.PushUpOn (⨆ i, U i) :=
  AbsolutelyMinimalOn.pushUpOn_of_locallyPushUpOn hW fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ⟨U i, hi, hP i⟩

/-! ## 4. ERS Theorems 4.77 and 4.75 -/

variable (C S) in
/-- **A globally hyperbolic development of `S`** on a fixed background: an open set containing `S`,
globally hyperbolic, of which `S` is a Cauchy surface. -/
def IsGHDevelopment (V : Opens M) : Prop :=
  S ⊆ V ∧ C.GloballyHyperbolicOn V ∧ C.IsCauchySurfaceOn V S

/-- **ERS19 Theorem 4.77 with its conclusion, globally hyperbolic** (`ersthm:ThmUMGHD`, unmarked):
`U_max`, the union of the globally hyperbolic developments, is the greatest globally hyperbolic
development of `S`, and every development is causally convex in it. Beside
`ers_theorem_4_77_greatest`: the hypothesis that the union is causal is gone, and global hyperbolicity
is concluded; in exchange the developments are globally hyperbolic, `M` is second countable, and
`hC`, `hP`, `hN` are asked of the union. Neither statement contains the other.

`hex`: local existence (Theorem 4.75). `hpair`: Remark 4.67 (Theorem 4.64 and Lemma 4.70). `hC`, `hP`,
`hN`: ladder properties of the causality of `g(u_max, du_max)` on `U_max`. -/
theorem ers_theorem_4_77_globallyHyperbolic [T2Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnectedOn (sSup {V | C.IsGHDevelopment S V}))
    (hP : C.PushUpOn (sSup {V | C.IsGHDevelopment S V}))
    (hN : C.ChronalNeighboursOn (sSup {V | C.IsGHDevelopment S V}))
    (hex : ∃ V, C.IsGHDevelopment S V)
    (hpair : ∀ V V', C.IsGHDevelopment S V → C.IsGHDevelopment S V' →
      C.IsCauchySurfaceOn (V ⊓ V') S) :
    IsGreatest {V | C.IsGHDevelopment S V} (sSup {V | C.IsGHDevelopment S V}) ∧
      ∀ V, C.IsGHDevelopment S V →
        C.CausallyConvexIn (V : Set M) (sSup {V | C.IsGHDevelopment S V}) := by
  have hle : ∀ V : {V | C.IsGHDevelopment S V}, (V : Opens M) ≤ sSup {V | C.IsGHDevelopment S V} :=
    fun V => le_sSup V.2
  have h := globallyHyperbolicOn_iSup (C := C) (S := S)
    (fun V : {V | C.IsGHDevelopment S V} => (V : Opens M))
    (by rw [← sSup_eq_iSup']; exact hC.absolutelyMinimalOn) (fun V => V.2.2.1)
    (fun V => hC.mono (hle V)) (fun V O hO => hP O (hO.trans (hle V)))
    (fun V O hO => hN O (hO.trans (hle V))) (fun V => V.2.2.2) (fun V V' => hpair _ _ V.2 V'.2)
  rw [← sSup_eq_iSup'] at h
  obtain ⟨V₀, hV₀⟩ := hex
  exact ⟨⟨⟨hV₀.1.trans (hle ⟨V₀, hV₀⟩), h.2.2, h.2.1⟩, fun V hV => le_sSup hV⟩,
    fun V hV => h.1 ⟨V, hV⟩⟩

/-- **ERS19 Theorem 4.75 with its conclusion, globally hyperbolic** (`ersthm:ThmEx`, unmarked).
`ers_theorem_4_75_secondCountable` asks that `≤` of `Cu` be antisymmetric on `U = ⋃ DS_p` and concludes
that `S` is a Cauchy surface of `U`; it asks no gluing, so neither statement contains the other. Here
`Cu` is asked to be absolutely minimal on `U`, that is to
glue there, and each `cau i` on `DS_i`; the conclusion is that `U` is globally hyperbolic with Cauchy
surface `S`, and that each `DS_p` is causally convex in `U`. -/
theorem ers_theorem_4_75_globallyHyperbolic [T2Space M] [SecondCountableTopology M]
    [LocallyConnectedSpace M] {β : Type v} [Nonempty β] (cau : ι → Causality M) (D : ι → Opens M)
    (u : ι → M → β) (hex : ∀ p ∈ S, ∃ i, p ∈ D i)
    (hdev : ∀ i, (cau i).IsCauchyLocalDevelopment (D i) S)
    (hglue : ∀ i, (cau i).AbsolutelyMinimalOn (D i))
    (hcomp : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j,
      (cau i).RestartsIn (D i) (componentOpens (D i ⊓ D j) x) S (fun V => EqOn (u i) (u j) V)) :
    ∃ v : M → β, (∀ i, EqOn v (u i) (D i)) ∧ S ⊆ ((⨆ i, D i : Opens M) : Set M) ∧
      ∀ Cu : Causality M,
        (∀ i, ∀ V : Opens M, V ≤ D i → ∀ x y, (cau i).le V x y ↔ Cu.le V x y) →
        Cu.AbsolutelyMinimalOn (⨆ i, D i) →
        (∀ i, Cu.CausallyConvexIn (D i : Set M) (⨆ i, D i)) ∧
          Cu.IsCauchySurfaceOn (⨆ i, D i) S ∧ Cu.GloballyHyperbolicOn (⨆ i, D i) := by
  obtain ⟨v, hv, hSU, -⟩ := ers_theorem_4_75_secondCountable cau D u hex hdev hcomp
  have hpair := ers_theorem_4_75_eqOn_secondCountable cau D u hdev hcomp
  refine ⟨v, hv, hSU, fun Cu hagree hW => ?_⟩
  -- the properties of `cau i` on `D i` that read `≤` only pass to `Cu`
  have hle : ∀ i x y, (cau i).le (D i) x y ↔ Cu.le (D i) x y := fun i => hagree i _ le_rfl
  have hJp : ∀ i (A : Set M), Cu.Jplus (D i) A = (cau i).Jplus (D i) A := fun i A => by
    ext x; exact exists_congr fun a => and_congr_right fun _ => (hle i a x).symm
  have hJm : ∀ i (A : Set M), Cu.Jminus (D i) A = (cau i).Jminus (D i) A := fun i A => by
    ext x; exact exists_congr fun a => and_congr_right fun _ => (hle i x a).symm
  have hdia : ∀ i p q, Cu.diamond (D i) p q = (cau i).diamond (D i) p q := fun i p q => by
    rw [diamond, diamond, hJp, hJm]
  have hG : ∀ i, Cu.GloballyHyperbolicOn (D i) := fun i =>
    ⟨fun x y h h' => (hdev i).gh.1 ((hle i x y).2 h) ((hle i y x).2 h'),
      fun p q => by rw [hdia]; exact (hdev i).gh.2 p q⟩
  have hfam : Cu.IsCauchyFamily D S := by
    refine ⟨fun i => (hG i).1, fun i x y hxy => ?_, fun i => ?_, fun i j => ?_⟩
    · obtain ⟨c, hc, h0, h1⟩ := (hdev i).gh.joinedByCurvesOn (hglue i) ((hle i x y).2 hxy)
      exact ⟨c, causalCurveOn_of_agree (hagree i) hc, h0, h1⟩
    · exact isCauchySurfaceOn_of_agree (hagree i) (hdev i).cauchy
    · exact isCauchySurfaceOn_of_agree (fun V hV => hagree i V (hV.trans inf_le_left))
        (hpair i j).2
  refine ⟨hfam.causallyConvexIn hW, hfam.isCauchySurfaceOn hW, hfam.globallyHyperbolicOn hW hG
    (fun i x hx N hN => ?_) fun i q => ?_⟩
  · obtain ⟨p, hp, q, hq, h⟩ := (hdev i).tarentin x hx N hN
    exact ⟨p, hp, q, hq, by rw [openDiamond, hdia]; exact h⟩
  · rw [hJp, hJm, hJp, hJm]
    exact (hdev i).slabs q

end Causality

/-! ## 5. Transport of global hyperbolicity -/

open Causality in
/-- **Global hyperbolicity of an open set passes to its image** under a morphism which is injective on
it, when the image glues. -/
theorem IsEMorphismOn.globallyHyperbolicOn_image {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {C : Causality M} {D : Causality N} {W : Opens M} {f : M → N}
    (h : IsEMorphismOn C D W f) (hinj : InjOn f W) {U : Opens N} (hU : (U : Set N) = f '' W)
    (hD : D.AbsolutelyMinimalOn U) (hG : C.GloballyHyperbolicOn W) : D.GloballyHyperbolicOn U := by
  have hmaps : MapsTo f W U := fun x hx => by
    show f x ∈ (U : Set N); rw [hU]; exact mem_image_of_mem f hx
  have hle : ∀ {x y : M}, x ∈ W → y ∈ W → (D.le U (f x) (f y) ↔ C.le W x y) := fun hx hy =>
    ⟨(h.rel_of_glues hinj le_rfl hU hD hx hy).1, fun h' => h.map_le W U le_rfl hmaps h'⟩
  have hex : ∀ {z : N}, z ∈ U → ∃ x ∈ W, f x = z := fun {z} hz => by
    rwa [← SetLike.mem_coe, hU] at hz
  refine ⟨fun x y hxy hyx => ?_, fun p q => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hex (D.le_mem_left hxy)
    obtain ⟨b, hb, rfl⟩ := hex (D.le_mem_right hxy)
    rw [hG.1 ((hle ha hb).1 hxy) ((hle hb ha).1 hyx)]
  · by_cases hp : p ∈ U
    swap
    · rw [eq_empty_of_forall_notMem fun z hz => hp (D.le_mem_left (mem_diamond.1 hz).1)]
      exact isCompact_empty
    by_cases hq : q ∈ U
    swap
    · rw [eq_empty_of_forall_notMem fun z hz => hq (D.le_mem_right (mem_diamond.1 hz).2)]
      exact isCompact_empty
    obtain ⟨a, ha, rfl⟩ := hex hp
    obtain ⟨b, hb, rfl⟩ := hex hq
    have himg : D.diamond U (f a) (f b) = f '' C.diamond W a b := by
      ext z
      rw [mem_diamond]
      constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨c, hc, rfl⟩ := hex (D.le_mem_right h₁)
        exact ⟨c, mem_diamond.2 ⟨(hle ha hc).1 h₁, (hle hc hb).1 h₂⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨h₁, h₂⟩ := mem_diamond.1 hc
        have hcW := C.le_mem_right h₁
        exact ⟨(hle ha hcW).2 h₁, (hle hcW hb).2 h₂⟩
    rw [himg]
    exact (hG.2 a b).image_of_continuousOn
      (h.continuousOn.mono fun c hc => C.le_mem_right (mem_diamond.1 hc).1)

end Causal
