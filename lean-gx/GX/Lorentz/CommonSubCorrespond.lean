import GX.BBS.CommonSubExtension
import GX.BBS.ChronalNeighbours
import GX.BBS.KStructureGlue
import GX.Lorentz.ExtensionGlue
import Causal.CorrespondingPoints
import Causal.CorrespondingSpacelike
import Causal.CompactMinimal

/-!
# BBS § 6.5, toward `bbsprop:extension2`: a common sub-extension is a corresponding pair, its gluing is Hausdorff iff it has no corresponding boundary point, the `K`-calculus of a member follows from global hyperbolicity, Tarentin, push-up and two compactnesses, and Sbierski's Lemma 3.9 holds for it

Target `T-bbs-s6-corr-common-sub` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N36 §§ 2–3 (a), N35, N28; DEC-213, DEC-214, DEC-279, DEC-283). No
ledger label of its own: **nothing is marked**. `bbsprop:extension2` (`colI_v1.tex` l.2686–2765)
is marked in `GX.Lorentz.CauchyGloballyHyperbolic`; this file is the first piece of the Hausdorff step (l.2708–2750) along the route of
record of DEC-283 (Sbierski Thm 3.13: Lemma 3.9, the germ of Lemma 3.8, the slice of Thm 3.6).
Source `papers/bbs/legacy/labeled/colI_v1.tex`. Lives under `GX/Lorentz/`
(DEC-33): imports the strict `GX.BBS.CommonSubExtension`, `GX.BBS.ChronalNeighbours`,
`GX.BBS.KStructureGlue`, `GX.Lorentz.ExtensionGlue` and lean-causal's model-free
`Causal.CorrespondingPoints`, `Causal.CorrespondingSpacelike`, `Causal.CompactMinimal`
(`correspondingSet` comes through `Causal.CBG.Ppcm`). 0 `sorry`, standard axioms only.

> The key point is to prove that $\widehat{M}$ is Hausdorff. Assume not: there is a point $x_1$
> in $\widehat{M}_1$, a point $x_2$ in $\widehat{M}_2$, and a sequence $y_n$ in $M'$ such that
> $\varphi_i(y_n)$ converges to $x_i$, but such that $x_1$ and $x_2$ do not represent the same
> element of $\widehat{M}$. It means that $y_n$ does not converge in $M'$, and that $x_i$ is not
> in the image of $\varphi_i$. (l.2708–2712)
>
> Up to time reversal, we can assume that $x_1$ lies in $S^+_1$: it implies that all the
> $\varphi_1(y_n)$ lies in $I^-(S^+_1)$, and that, if $U_1$ is small enough,
> $U_1 \cap I^-(x_1)$ is contained in $\varphi_1(M')$. (l.2716–2718)

## Main declarations

Setting: `e₁ e₂ : ExtensionFor P A C S`, `W` with `IsCommonSub e₁ e₂ W` and its map
`f : W → N₂`; `ψ : N₁ → N₂` any map extending `f` (`hψ : ∀ w, ψ w = f w`, the roadmap's `f̃`),
`g : N₂ → N₁` any left inverse of `f` on `f(W)` (`IsCommonSub.exists_extend`: both exist).

* § 1, model-free (any Causalities `C`, `D`): `GX.Jminus_subset_closure_Kminus_of_pushUp`,
  `GX.Jplus_subset_closure_Kplus_of_pushUp` (`K^∓` density from push-up and `Z^∓`, the non-BTZ
  branch of `SingularFlatAxioms.K_densite_sing`); **`GX.kSide_of_pushUp`**,
  **`GX.kSide_dual_of_pushUp`** (`KSide C T ∅`, `KSide C.dual T ∅` from global hyperbolicity,
  Tarentin, push-up, `Z^∓` everywhere, causal arc-connectedness, curves extending, `T` Cauchy and
  the two compactnesses); `GX.corrPair_range_eq`, **`GX.corrPair_pairClause_iff`** (the pair
  clause of `GX.t2Space_gluing_iff` is `Corresponds` at a frontier point),
  **`GX.corrPair_t2Space_gluing_iff`** (the gluing along a pair is T2 iff `correspondingSet = ∅`);
  **`GX.corrPair_exists_spacelike_corresponding`**, `…_past`, **`GX.corrPair_exists_spacelike`**
  (Sbierski Lemma 3.9 with `KSide` on both sides and no BTZ point: `K_monotone` replaced by
  push-up).
* § 2, every κ: `GX.SingularChartStructure.IsCauchyEmbeddingFor.lt_iff` (a Cauchy embedding
  reflects `≪_⊤`); `…ExtensionFor.IsCommonSub.isCauchyEmbeddingFor_val`, `…exists_extend`,
  `…causallyConvexIn`; **(i) `…IsCommonSub.isCorrPair`**; **(ii) `…IsCommonSub.pairClause_iff`,
  `…IsCommonSub.t2Space_gluing_iff`**; **(iv) `…IsCommonSub.exists_spacelike`** (`N_k` Hausdorff,
  second countable, `D_k` causal).
* § 3, κ = −1: **(iii) `GX.SingularChartStructure.kSide_of_isParticleStructure`** and
  `…ExtensionFor.kSide_of_mem`; for a class `P ⊆ causalExtensionTargets`:
  `…IsCommonSub.isCorrPair_of_causal`, `…IsCommonSub.t2Space_gluing_iff_of_causal` (the gluing of
  `ExtensionGlue` along `commonSubExt`: its `N` is `W`, `j₁ = val`, `j₂ = f`),
  **`…IsCommonSub.exists_spacelike_of_pushUp`** ((iv) from the named inputs on both members).
* § 4, instances: `GX.timelikeLine_kSide_of_pushUp` ((iii) model-free, every input at lean-causal's
  timelike line), `GX.timelikeLine_exists_spacelike` ((iv) model-free);
  `GX.adsStaticCommonSubTop_t2Space` ((ii), no corresponding pair: the static base through `W = ⊤`, every map `f`);
  **`GX.adsStaticCommonSubStep_not_t2Space`** ((ii), a corresponding pair: the static domain
  through the image of the static base, `f = val`, the frontier point `mk 1 0`,
  `GX.adsStatic_mk_one_mem_frontier`); `GX.mk_zero_mem_adsStaticDomain`,
  `GX.mk_zero_mem_adsStaticSubdomain_iff`.

## Hypothesis checklist

| roadmap (N36 § 3 (a)) | here |
|---|---|
| `P ⊆ causalExtensionTargets` | ⚠ weakened for (i), (ii), (iv): any κ, any class, with `N_k` Hausdorff, second countable and `D_k` causal; the κ = −1 forms with `hP` are corollaries |
| `f̃ : N₁ → N₂` extending `f` (piecewise), `g` its inverse on `V` | ⚠ weakened: any extension `ψ`, any left inverse `g` (both exist, `exists_extend`) |
| (i) causal convexity of `W` and `f(W)`, `le_range_iff`, `lt_range_iff`, arc-connectedness | ✓ as routed (`causallyConvexIn_range` of the two Cauchy embeddings `val` and `f`) |
| (ii) the pair clause of `t2Space_glue_iff` is `Corresponds W f̃ x y` at frontier points | ✓ through `t2Space_gluing_iff` (the open-embedding form `t2Space_glue_iff` unfolds to); the second frontier membership is derived (`IsCorrPair.mem_frontier_of_corresponds`) |
| (iii) named inputs `GloballyHyperbolic`, `Tarentin`, `PushUp`, the two compactnesses | ✓ carried; every other field derived (closed `J^±`, `K^∓ = I^∓` with `Z^∓` of `ChronalNeighbours`, density, `separates`) |
| (iv) Lemma 3.9 under (iii) on `e₁` and `e₂` | ✓ (`exists_spacelike_of_pushUp`); the WLOG « up to time reversal » made explicit (future or past) |

## SCOPE (disclosed)

* **(a) The named inputs of (iii) are carried.** No κ = −1 member is shown globally hyperbolic,
  Tarentin, with push-up and the two compactnesses (T-bbs-s6-pushup, T-bbs-s6-cbg-causal-inputs):
  the instances of (iii) and (iv) are lean-causal's timelike line (model-free), where every input
  holds; it is degenerate for (iv) (`∂U = {1}`), as lean-causal's own witness.
* **(b) No BTZ point.** `KSide _ _ ∅`: BBS's class has no BTZ point at κ = −1. `K_monotone` of
  lean-causal is replaced by push-up (`I⁻(p) ⊆ I⁻(p₀)` for `p ≤ p₀`).
* **(c) Not here.** The germ at a corresponding pair (A3, T-bbs-s6-germ-ext-regular and the line
  case), the slice (T-bbs-s6-cone-slice-regular), the injectivity of the enlarged map, and the
  assembly of Thm 3.13 (T-bbs-s6-no-corresponding).
* **(d) Finding on the proof, not the statement** (N36 § 1): l.2722–2737 continue a germ along a
  maximal past causal curve of `S⁺₁` « by compactness of $l_1$ », which needs the corresponding
  set open and closed along the curve. The route here does not: a `≤`-minimal point of the compact
  `J⁺(S) ∩ J⁻(p₀) ∩ ∂W` corresponds to a point by the cluster argument
  (`IsCorrPair.exists_corresponds_of_le`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
pin `51cbb004` (`Causal.CorrespondingPoints`, `Causal.CorrespondingSpacelike`,
`Causal.CompactMinimal`, `Causal.CBG.Ppcm`).
-/

noncomputable section

open Set Function TopologicalSpace Topology

universe u

namespace GX

/-! ## 1. Model-free: the `K`-calculus from push-up, the Hausdorff clause, Lemma 3.9 -/

section ModelFree

variable {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {C : Causal.Causality M} {D : Causal.Causality N}

/-- **`K⁻` density from push-up and `Z⁻`** (the non-BTZ branch of
`Causal.Causality.SingularFlatAxioms.K_densite_sing`). -/
theorem Jminus_subset_closure_Kminus_of_pushUp [FirstCountableTopology M] (hP : C.PushUp)
    (hZ : ∀ x, x ∈ C.Zminus) (x : M) : C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) := by
  rw [hP.Kminus_eq_Iminus (hZ x)]
  intro y hy
  have hyx : C.le ⊤ y x := by simpa using hy
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨w, hw, hwO⟩ := hZ y O hO
  have hwy : C.lt ⊤ w y := by simpa using hw
  exact ⟨w, hwO, by simpa using hP.lt_of_lt_of_le hwy hyx⟩

/-- **`K⁺` density from push-up and `Z⁺`**. -/
theorem Jplus_subset_closure_Kplus_of_pushUp [FirstCountableTopology M] (hP : C.PushUp)
    (hZ : ∀ x, x ∈ C.Zplus) (x : M) : C.Jplus ⊤ {x} ⊆ closure (C.Kplus ⊤ {x}) := by
  rw [hP.Kplus_eq_Iplus (hZ x)]
  intro y hy
  have hxy : C.le ⊤ x y := by simpa using hy
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨w, hw, hwO⟩ := hZ y O hO
  have hyw : C.lt ⊤ y w := by simpa using hw
  exact ⟨w, hwO, by simpa using hP.lt_of_le_of_lt hxy hyw⟩

/-- **The future `K`-calculus with no BTZ point, from the named inputs**. -/
theorem kSide_of_pushUp [T2Space M] [FirstCountableTopology M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zminus) (hC : C.CausallyArcConnected)
    (hext : C.CurvesExtend) {T : Set M} (hS : C.IsCauchySurface T)
    (hc₁ : ∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x}))
    (hc₂ : ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x})) :
    Causal.CBG.KSide C T ∅ := by
  have hdense := Jminus_subset_closure_Kminus_of_pushUp hP hZ
  exact
    { pushUp := hP
      causal := hG.1
      isClosed_Jplus := hG.isClosed_Jplus_singleton hT
      isClosed_Jminus := hG.isClosed_Jminus_singleton hT
      Kminus_reg := fun x _ => hP.Kminus_eq_Iminus (hZ x)
      mem_Zminus := fun x _ => hZ x
      Kminus_sing := fun x hx => absurd hx (notMem_empty x)
      Iminus_sing := fun x hx => absurd hx (notMem_empty x)
      dense := hdense
      separates := fun y hy => Causal.Causality.Jplus_mem_nhds_of_isCauchySurface hG.1 hC hext hS
        hdense hc₂ hy
      isCompact := hc₁ }

/-- **The past `K`-calculus**. -/
theorem kSide_dual_of_pushUp [T2Space M] [FirstCountableTopology M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zplus) (hC : C.CausallyArcConnected)
    (hext : C.CurvesExtend) {T : Set M} (hS : C.IsCauchySurface T)
    (hc₁ : ∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x}))
    (hc₂ : ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x})) :
    Causal.CBG.KSide C.dual T ∅ := by
  have hdense := Jplus_subset_closure_Kplus_of_pushUp hP hZ
  exact
    { pushUp := Causal.Causality.dual_pushUp.2 hP
      causal := Causal.Causality.dual_isCausal.2 hG.1
      isClosed_Jplus := hG.isClosed_Jminus_singleton hT
      isClosed_Jminus := hG.isClosed_Jplus_singleton hT
      Kminus_reg := fun x _ => hP.Kplus_eq_Iplus (hZ x)
      mem_Zminus := fun x _ => hZ x
      Kminus_sing := fun x hx => absurd hx (notMem_empty x)
      Iminus_sing := fun x hx => absurd hx (notMem_empty x)
      dense := hdense
      separates := fun y hy => Causal.Causality.Jminus_mem_nhds_of_isCauchySurface hG.1 hC hext hS
        hdense hc₁ hy
      isCompact := hc₂ }

variable {U : Opens M} {V : Opens N} {ψ : M → N} {g : N → M}

/-- The image of a pair is the open set `V`. -/
theorem corrPair_range_eq (h : Causal.CBG.IsCorrPair C D U V ψ g) {f : U → N}
    (hψ : ∀ w : U, ψ w = f w) : range f = (V : Set N) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    rw [← hψ w]
    exact h.mapsTo w.2
  · intro hy
    refine ⟨⟨g y, h.mapsTo_inv hy⟩, ?_⟩
    rw [← hψ]
    exact h.rightInvOn hy

/-- **The pair clause of the Hausdorff criterion is Sbierski's Def 3.5 at frontier points**. -/
theorem corrPair_pairClause_iff [T2Space M] (h : Causal.CBG.IsCorrPair C D U V ψ g) {f : U → N}
    (hψ : ∀ w : U, ψ w = f w) (x : M) (y : N) :
    (x ∈ frontier (range (Subtype.val : U → M)) ∧ y ∈ frontier (range f) ∧
        ∀ O ∈ 𝓝 x, ∀ O' ∈ 𝓝 y, ∃ w : U, (w : M) ∈ O ∧ f w ∈ O') ↔
      x ∈ frontier (U : Set M) ∧ Causal.CBG.Corresponds (U : Set M) ψ x y := by
  have hcl : (∀ O ∈ 𝓝 x, ∀ O' ∈ 𝓝 y, ∃ w : U, (w : M) ∈ O ∧ f w ∈ O') ↔
      Causal.CBG.Corresponds (U : Set M) ψ x y := by
    constructor
    · intro hc O hO O' hO'
      obtain ⟨w, h1, h2⟩ := hc O hO O' hO'
      exact ⟨w, w.2, h1, by rw [hψ]; exact h2⟩
    · intro hc O hO O' hO'
      obtain ⟨z, hz, h1, h2⟩ := hc O hO O' hO'
      exact ⟨⟨z, hz⟩, h1, by rw [← hψ]; exact h2⟩
  rw [Subtype.range_coe, hcl, corrPair_range_eq h hψ]
  constructor
  · rintro ⟨hx, -, hc⟩
    exact ⟨hx, hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨hx, h.mem_frontier_of_corresponds hx hc, hc⟩

/-- **The gluing along a pair is Hausdorff iff the corresponding set is empty**. -/
theorem corrPair_t2Space_gluing_iff [T2Space M] [T2Space N]
    (h : Causal.CBG.IsCorrPair C D U V ψ g) {f : U → N} (hψ : ∀ w : U, ψ w = f w) :
    T2Space (Causal.Gluing (Subtype.val : U → M) f) ↔
      Causal.CBG.correspondingSet (U : Set M) ψ = ∅ := by
  have hf : IsOpenEmbedding f := by
    have he : f = ψ ∘ (Subtype.val : U → M) := funext fun w => (hψ w).symm
    rw [he]
    exact h.isOpenEmbedding_comp_val
  refine (t2Space_gluing_iff U.isOpen.isOpenEmbedding_subtypeVal hf).trans ?_
  constructor
  · rintro ⟨-, -, hn⟩
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨hpf, q, hc⟩ := hp
    exact hn p q ((corrPair_pairClause_iff h hψ p q).2 ⟨hpf, hc⟩)
  · intro hemp
    refine ⟨inferInstance, inferInstance, fun x y hxy => ?_⟩
    have hxy' := (corrPair_pairClause_iff h hψ x y).1 hxy
    have hmem : x ∈ Causal.CBG.correspondingSet (U : Set M) ψ := ⟨hxy'.1, y, hxy'.2⟩
    rw [hemp] at hmem
    exact hmem

/-- **Sbierski Lemma 3.9, future side, model-free, no BTZ point**. -/
theorem corrPair_exists_spacelike_corresponding [T2Space M] [FirstCountableTopology M]
    (h : Causal.CBG.IsCorrPair C D U V ψ g) {S : Set M} (kM : Causal.CBG.KSide C S ∅)
    (kN : Causal.CBG.KSide D (ψ '' S) ∅) (hcv : C.CausallyConvexIn (U : Set M) ⊤)
    (hSU : S ⊆ U) {p₀ : M} (hp₀ : p₀ ∈ Causal.CBG.correspondingSet (U : Set M) ψ)
    (hp₀S : p₀ ∈ C.Jplus ⊤ S) :
    ∃ p ∈ Causal.CBG.correspondingSet (U : Set M) ψ,
      C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S = {p} := by
  obtain ⟨hp₀f, q₀, hc₀⟩ := hp₀
  have hK : IsCompact ((C.Jplus ⊤ S ∩ C.Jminus ⊤ {p₀}) ∩ frontier (U : Set M)) :=
    (kM.isCompact p₀).inter_right isClosed_frontier
  obtain ⟨p, hpK, hmin⟩ := Causal.Causality.exists_minimal_of_isCompact kM.causal
    kM.isClosed_Jminus hK
    ⟨p₀, ⟨hp₀S, by simpa using C.le_refl (U := ⊤) (x := p₀) trivial⟩, hp₀f⟩
  have hpp₀ : C.le ⊤ p p₀ := by simpa using hpK.1.2
  have hpnU : p ∉ (U : Set M) := by
    have := hpK.2; rw [U.isOpen.frontier_eq] at this; exact this.2
  have hmono : C.Kminus ⊤ {p} ⊆ C.Kminus ⊤ {p₀} := by
    rw [kM.Kminus_reg p (notMem_empty p), kM.Kminus_reg p₀ (notMem_empty p₀)]
    intro x hx
    have hxp : C.lt ⊤ x p := by simpa using hx
    simpa using kM.pushUp.lt_of_lt_of_le hxp hpp₀
  obtain ⟨q', -, hc'⟩ := h.exists_corresponds_of_le hcv hSU hpK.2
    (kM.separates p ⟨hpK.1.1, fun hm => hpnU (hSU hm)⟩)
    (kM.dense p (by simpa using C.le_refl (U := ⊤) (x := p) trivial))
    hmono kN.isClosed_Jplus (kN.isCompact q₀) hc₀
  refine ⟨p, ⟨hpK.2, q', hc'⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨hxp, hxf⟩, hxS⟩
    have hxp' : C.le ⊤ x p := by simpa using hxp
    exact hmin x ⟨⟨hxS, by simpa using C.le_trans hxp' hpp₀⟩, hxf⟩ hxp'
  · rintro rfl
    exact ⟨⟨by simpa using C.le_refl (U := ⊤) (x := x) trivial, hpK.2⟩, hpK.1.1⟩

/-- **Sbierski Lemma 3.9, past side**. -/
theorem corrPair_exists_spacelike_corresponding_past [T2Space M] [FirstCountableTopology M]
    (h : Causal.CBG.IsCorrPair C D U V ψ g) {S : Set M} (kM : Causal.CBG.KSide C.dual S ∅)
    (kN : Causal.CBG.KSide D.dual (ψ '' S) ∅) (hcv : C.CausallyConvexIn (U : Set M) ⊤)
    (hSU : S ⊆ U) {p₀ : M} (hp₀ : p₀ ∈ Causal.CBG.correspondingSet (U : Set M) ψ)
    (hp₀S : p₀ ∈ C.Jminus ⊤ S) :
    ∃ p ∈ Causal.CBG.correspondingSet (U : Set M) ψ,
      C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ S = {p} := by
  have h' := corrPair_exists_spacelike_corresponding h.dual kM kN
    (Causal.Causality.dual_causallyConvexIn.2 hcv) hSU hp₀ (by simpa using hp₀S)
  simpa using h'

/-- **Sbierski Lemma 3.9 with its WLOG made explicit**. -/
theorem corrPair_exists_spacelike [T2Space M] [FirstCountableTopology M]
    (h : Causal.CBG.IsCorrPair C D U V ψ g) {S : Set M} (kM : Causal.CBG.KSide C S ∅)
    (kN : Causal.CBG.KSide D (ψ '' S) ∅) (kM' : Causal.CBG.KSide C.dual S ∅)
    (kN' : Causal.CBG.KSide D.dual (ψ '' S) ∅) (hcv : C.CausallyConvexIn (U : Set M) ⊤)
    (hSU : S ⊆ U) (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S)
    (hC : (Causal.CBG.correspondingSet (U : Set M) ψ).Nonempty) :
    ∃ p ∈ Causal.CBG.correspondingSet (U : Set M) ψ,
      C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S = {p} ∨
      C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ S = {p} := by
  obtain ⟨p₀, hp₀⟩ := hC
  rcases hcov p₀ with hp₀S | hp₀S
  · obtain ⟨p, hp, e⟩ := corrPair_exists_spacelike_corresponding h kM kN hcv hSU hp₀ hp₀S
    exact ⟨p, hp, Or.inl e⟩
  · obtain ⟨p, hp, e⟩ := corrPair_exists_spacelike_corresponding_past h kM' kN' hcv hSU hp₀ hp₀S
    exact ⟨p, hp, Or.inr e⟩

end ModelFree

/-! ## 2. Every κ: the pair of a common sub-extension -/

namespace SingularChartStructure

section CauchyLt

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure κ M} {B : SingularKStructure κ N} {k : M → N}

/-- **A Cauchy embedding reflects `≪_⊤`** into a Hausdorff, second countable target with a causal
Causality (the chronological twin of `IsCauchyEmbeddingFor.le_iff`). -/
theorem IsCauchyEmbeddingFor.lt_iff [T2Space N] [SecondCountableTopology N]
    {C : Causal.Causality M} {D : Causal.Causality N} {S : Set M}
    (h : A.IsCauchyEmbeddingFor B C D k S) (hD : D.IsCausal) (x y : M) :
    D.lt ⊤ (k x) (k y) ↔ C.lt ⊤ x y := by
  constructor
  · intro hxy
    have h1 := Causal.Causality.lt_of_causallyConvexIn (causallyArcConnected h.2.2.1)
      (V := h.1.rangeOpens) (h.causallyConvexIn_range hD) (mem_range_self x) (mem_range_self y)
      hxy
    exact (h.1.lt_range_iff h.2.1.1 h.2.2.1 x y).1 h1
  · intro hxy
    exact D.lt_mono le_top ((h.1.lt_range_iff h.2.1.1 h.2.2.1 x y).2 hxy)

end CauchyLt

namespace ExtensionFor

section Kappa

variable {κ : ℝ} {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
  {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}
  {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}

/-- **The inclusion of a common sub-extension is a Cauchy embedding** `(W, i₁(S)) → (N₁, i₁(S))`. -/
theorem IsCommonSub.isCauchyEmbeddingFor_val (hW : IsCommonSub e₁ e₂ W) :
    (e₁.B.restrictOpens W).IsCauchyEmbeddingFor e₁.B ((e₁.D.restrict W).toSubtype) e₁.D
      (Subtype.val : W → e₁.N) (Subtype.val ⁻¹' (e₁.i '' S)) := by
  obtain ⟨f, hf, hfi⟩ := hW.2.2
  have hc := hW.isCauchyEmbeddingFor hf hfi
  refine ⟨?_, hc.2.1, ?_⟩
  · rcases isEmpty_or_nonempty W with hE | hne
    · haveI : IsEmpty M := ⟨fun x => isEmptyElim (⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩ : W)⟩
      haveI : IsEmpty e₁.N := e₁.isCauchy.1.isEmpty_of_isEmpty
      exact isIsometricEmbedding_of_isEmpty _
    · exact isIsometricEmbedding_restrictOpens e₁.B W
  · rw [image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 ((image_subset_range _ _).trans hW.1)]
    exact e₁.isCauchy.2.2

/-- **`f` extends to `N₁` and has a left inverse on `N₂`.** -/
theorem IsCommonSub.exists_extend (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f) :
    ∃ (ψ : e₁.N → e₂.N) (g : e₂.N → e₁.N), (∀ w : W, ψ w = f w) ∧ ∀ w : W, g (f w) = w := by
  classical
  rcases isEmpty_or_nonempty W with hE | hne
  · haveI : IsEmpty M := ⟨fun x => isEmptyElim (⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩ : W)⟩
    haveI : IsEmpty e₁.N := e₁.isCauchy.1.isEmpty_of_isEmpty
    haveI : IsEmpty e₂.N := e₂.isCauchy.1.isEmpty_of_isEmpty
    exact ⟨fun x => isEmptyElim x, fun y => isEmptyElim y, fun w => isEmptyElim w,
      fun w => isEmptyElim w⟩
  · obtain ⟨w₀⟩ := hne
    refine ⟨fun x => if hx : x ∈ W then f ⟨x, hx⟩ else f w₀,
      fun y => if hy : y ∈ range f then ((Classical.choose hy : W) : e₁.N) else (w₀ : e₁.N),
      fun w => ?_, fun w => ?_⟩
    · simp only [dif_pos w.2]
    · have hy : f w ∈ range f := ⟨w, rfl⟩
      simp only [dif_pos hy]
      exact congrArg Subtype.val (hf.injective (Classical.choose_spec hy))

variable [T2Space e₁.N] [SecondCountableTopology e₁.N] [T2Space e₂.N]
  [SecondCountableTopology e₂.N]

omit [T2Space e₂.N] [SecondCountableTopology e₂.N] in
/-- **`W` is causally convex in `N₁`.** -/
theorem IsCommonSub.causallyConvexIn (hW : IsCommonSub e₁ e₂ W) (h₁ : e₁.D.IsCausal) :
    e₁.D.CausallyConvexIn (W : Set e₁.N) ⊤ := by
  have h := hW.isCauchyEmbeddingFor_val.causallyConvexIn_range h₁
  rwa [Subtype.range_coe] at h

/-- **(i) The pair of a common sub-extension** (lean-causal's `CGHDData.isCorrPair`). -/
theorem IsCommonSub.isCorrPair (hW : IsCommonSub e₁ e₂ W) (h₁ : e₁.D.IsCausal)
    (h₂ : e₂.D.IsCausal) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w) :
    Causal.CBG.IsCorrPair e₁.D e₂.D W hf.rangeOpens ψ g := by
  have hc₂ := hW.isCauchyEmbeddingFor hf hfi
  have hc₁ := hW.isCauchyEmbeddingFor_val
  obtain ⟨φ, hs, hφf, -⟩ := hf
  have htgt : φ.target = range f := by
    rw [← φ.image_source_eq_target, hs, image_univ, hφf]
  refine
    { mapsTo := ?_
      mapsTo_inv := ?_
      leftInvOn := ?_
      rightInvOn := ?_
      continuousOn := ?_
      continuousOn_inv := ?_
      le_iff := ?_
      lt_iff := ?_ }
  · intro x hx
    exact ⟨⟨x, hx⟩, (hψ ⟨x, hx⟩).symm⟩
  · rintro _ ⟨w, rfl⟩
    show g (f w) ∈ (W : Set e₁.N)
    rw [hg]
    exact w.2
  · intro x hx
    show g (ψ x) = x
    rw [hψ ⟨x, hx⟩, hg]
  · rintro _ ⟨w, rfl⟩
    show ψ (g (f w)) = f w
    rw [hg, hψ]
  · rw [continuousOn_iff_continuous_restrict]
    have : (W : Set e₁.N).restrict ψ = f := funext hψ
    rw [this, ← hφf]
    exact continuousOn_univ.1 (hs ▸ φ.continuousOn)
  · have hcont : ContinuousOn (fun y => ((φ.symm y : W) : e₁.N)) (range f) := by
      rw [← htgt]
      exact continuous_subtype_val.comp_continuousOn φ.continuousOn_symm
    refine hcont.congr ?_
    rintro _ ⟨w, rfl⟩
    show g (f w) = ((φ.symm (f w) : W) : e₁.N)
    rw [hg, ← hφf, φ.left_inv (by rw [hs]; trivial)]
  · intro x hx y hy
    rw [hψ ⟨x, hx⟩, hψ ⟨y, hy⟩]
    exact (hc₁.le_iff h₁ ⟨x, hx⟩ ⟨y, hy⟩).trans (hc₂.le_iff h₂ _ _).symm
  · intro x hx y hy
    rw [hψ ⟨x, hx⟩, hψ ⟨y, hy⟩]
    exact (hc₁.lt_iff h₁ ⟨x, hx⟩ ⟨y, hy⟩).trans (hc₂.lt_iff h₂ _ _).symm

/-- **(ii) The pair clause of the gluing along a common sub-extension is Def 3.5.** -/
theorem IsCommonSub.pairClause_iff (hW : IsCommonSub e₁ e₂ W) (h₁ : e₁.D.IsCausal)
    (h₂ : e₂.D.IsCausal) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) (x : e₁.N) (y : e₂.N) :
    (x ∈ frontier (range (Subtype.val : W → e₁.N)) ∧ y ∈ frontier (range f) ∧
        ∀ O ∈ 𝓝 x, ∀ O' ∈ 𝓝 y, ∃ w : W, (w : e₁.N) ∈ O ∧ f w ∈ O') ↔
      x ∈ frontier (W : Set e₁.N) ∧ Causal.CBG.Corresponds (W : Set e₁.N) ψ x y := by
  obtain ⟨-, g, -, hg⟩ := hW.exists_extend hf
  exact corrPair_pairClause_iff (hW.isCorrPair h₁ h₂ hf hfi hψ hg) hψ x y

/-- **(ii) The gluing along a common sub-extension is Hausdorff iff its corresponding set is
empty.** -/
theorem IsCommonSub.t2Space_gluing_iff (hW : IsCommonSub e₁ e₂ W) (h₁ : e₁.D.IsCausal)
    (h₂ : e₂.D.IsCausal) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) :
    T2Space (Causal.Gluing (Subtype.val : W → e₁.N) f) ↔
      Causal.CBG.correspondingSet (W : Set e₁.N) ψ = ∅ := by
  obtain ⟨-, g, -, hg⟩ := hW.exists_extend hf
  exact corrPair_t2Space_gluing_iff (hW.isCorrPair h₁ h₂ hf hfi hψ hg) hψ

/-- **(iv) Sbierski Lemma 3.9 for a common sub-extension**, given the `K`-calculus of both
members (no BTZ point). -/
theorem IsCommonSub.exists_spacelike (hW : IsCommonSub e₁ e₂ W) (h₁ : e₁.D.IsCausal)
    (h₂ : e₂.D.IsCausal) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w)
    (k₁ : Causal.CBG.KSide e₁.D (e₁.i '' S) ∅) (k₁' : Causal.CBG.KSide e₁.D.dual (e₁.i '' S) ∅)
    (k₂ : Causal.CBG.KSide e₂.D (e₂.i '' S) ∅) (k₂' : Causal.CBG.KSide e₂.D.dual (e₂.i '' S) ∅)
    (hC : (Causal.CBG.correspondingSet (W : Set e₁.N) ψ).Nonempty) :
    ∃ p ∈ Causal.CBG.correspondingSet (W : Set e₁.N) ψ,
      e₁.D.Jminus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jplus ⊤ (e₁.i '' S) = {p} ∨
      e₁.D.Jplus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jminus ⊤ (e₁.i '' S) = {p} := by
  obtain ⟨-, g, -, hg⟩ := hW.exists_extend hf
  have h := hW.isCorrPair h₁ h₂ hf hfi hψ hg
  have himg : ψ '' (e₁.i '' S) = e₂.i '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, ((hψ ⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩).trans (hfi x _)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₁.i x, ⟨x, hx, rfl⟩, (hψ ⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩).trans (hfi x _)⟩
  rw [← himg] at k₂ k₂'
  have hcov : ∀ x, x ∈ e₁.D.Jplus ⊤ (e₁.i '' S) ∪ e₁.D.Jminus ⊤ (e₁.i '' S) :=
    Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface
      (Causal.Causality.curvesExtendOn_of_t1_secondCountable e₁.D ⊤)
      e₁.isCauchy.2.2.2.2.2.2.2
  exact corrPair_exists_spacelike h k₁ k₂ k₁' k₂' (hW.causallyConvexIn h₁)
    ((image_subset_range _ _).trans hW.1) hcov hC

end Kappa

end ExtensionFor

/-! ## 3. κ = −1: the `K`-calculus of a member from the named inputs -/

section Neg

/-- **(iii) The `K`-calculus of a particle structure from the named inputs** (κ = −1, no BTZ
point): global hyperbolicity, Tarentin, push-up and the two compactnesses; every other field is
derived (`Z⁻`/`Z⁺` from `IsParticleStructure.mem_Zminus_inter_Zplus`, causal arc-connectedness of
record, curves extending in a Hausdorff second countable space). -/
theorem kSide_of_isParticleStructure {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] {B : SingularKStructure (-1) N} {D : Causal.Causality N}
    (hB : B.IsParticleStructure) (hD : D.toPrecausality = B.precausality) {T : Set N}
    (hT : D.IsCauchySurface T) (hG : D.GloballyHyperbolic) (hTa : D.Tarentin) (hP : D.PushUp)
    (hc₁ : ∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x}))
    (hc₂ : ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x})) :
    Causal.CBG.KSide D T ∅ ∧ Causal.CBG.KSide D.dual T ∅ := by
  have hZ := fun x => hB.mem_Zminus_inter_Zplus hD x
  have hC := causallyArcConnected hD
  have hext : D.CurvesExtend := Causal.Causality.curvesExtendOn_of_t1_secondCountable D ⊤
  exact ⟨kSide_of_pushUp hG hTa hP (fun x => (hZ x).1) hC hext hT hc₁ hc₂,
    kSide_dual_of_pushUp hG hTa hP (fun x => (hZ x).2) hC hext hT hc₁ hc₂⟩

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)

include hP in
/-- **(iii) for a member** `e` of a class inside DEC-279's, `T = e.i(S)`. -/
theorem kSide_of_mem (e : ExtensionFor P A C S) (hG : e.D.GloballyHyperbolic)
    (hTa : e.D.Tarentin) (hPU : e.D.PushUp)
    (hc₁ : ∀ x, IsCompact (e.D.Jplus ⊤ (e.i '' S) ∩ e.D.Jminus ⊤ {x}))
    (hc₂ : ∀ x, IsCompact (e.D.Jminus ⊤ (e.i '' S) ∩ e.D.Jplus ⊤ {x})) :
    Causal.CBG.KSide e.D (e.i '' S) ∅ ∧ Causal.CBG.KSide e.D.dual (e.i '' S) ∅ := by
  haveI := (hP _ _ _ e.mem).1.1
  haveI := (hP _ _ _ e.mem).1.2.1
  exact kSide_of_isParticleStructure (hP _ _ _ e.mem).1.2.2 e.isCauchy.2.2.1
    e.isCauchy.2.2.2.2.2.2.2 hG hTa hPU hc₁ hc₂

include hP in
/-- **(i) at κ = −1**, for a class inside DEC-279's. -/
theorem IsCommonSub.isCorrPair_of_causal {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}
    (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w) :
    Causal.CBG.IsCorrPair e₁.D e₂.D W hf.rangeOpens ψ g := by
  haveI := (hP _ _ _ e₁.mem).1.1
  haveI := (hP _ _ _ e₁.mem).1.2.1
  haveI := (hP _ _ _ e₂.mem).1.1
  haveI := (hP _ _ _ e₂.mem).1.2.1
  exact hW.isCorrPair (hP _ _ _ e₁.mem).2 (hP _ _ _ e₂.mem).2 hf hfi hψ hg

include hP in
/-- **(ii) at κ = −1**: the gluing of `ExtensionGlue` along the common sub-extension
`commonSubExt` (its `N` is `W`, `j₁ = val`, `j₂ = f`) is Hausdorff iff the corresponding set of
`(W, ψ)` is empty. -/
theorem IsCommonSub.t2Space_gluing_iff_of_causal {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) :
    T2Space (Causal.Gluing (Subtype.val : W → e₁.N) f) ↔
      Causal.CBG.correspondingSet (W : Set e₁.N) ψ = ∅ := by
  haveI := (hP _ _ _ e₁.mem).1.1
  haveI := (hP _ _ _ e₁.mem).1.2.1
  haveI := (hP _ _ _ e₂.mem).1.1
  haveI := (hP _ _ _ e₂.mem).1.2.1
  exact hW.t2Space_gluing_iff (hP _ _ _ e₁.mem).2 (hP _ _ _ e₂.mem).2 hf hfi hψ

include hP in
/-- **(iv) at κ = −1, from the named inputs on both members**: a non-empty corresponding set has
a point satisfying Sbierski's (3.10), in the future or in the past of the Cauchy surface. -/
theorem IsCommonSub.exists_spacelike_of_pushUp {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w)
    (hG₁ : e₁.D.GloballyHyperbolic) (hT₁ : e₁.D.Tarentin) (hP₁ : e₁.D.PushUp)
    (hc₁ : ∀ x, IsCompact (e₁.D.Jplus ⊤ (e₁.i '' S) ∩ e₁.D.Jminus ⊤ {x}))
    (hc₁' : ∀ x, IsCompact (e₁.D.Jminus ⊤ (e₁.i '' S) ∩ e₁.D.Jplus ⊤ {x}))
    (hG₂ : e₂.D.GloballyHyperbolic) (hT₂ : e₂.D.Tarentin) (hP₂ : e₂.D.PushUp)
    (hc₂ : ∀ x, IsCompact (e₂.D.Jplus ⊤ (e₂.i '' S) ∩ e₂.D.Jminus ⊤ {x}))
    (hc₂' : ∀ x, IsCompact (e₂.D.Jminus ⊤ (e₂.i '' S) ∩ e₂.D.Jplus ⊤ {x}))
    (hC : (Causal.CBG.correspondingSet (W : Set e₁.N) ψ).Nonempty) :
    ∃ p ∈ Causal.CBG.correspondingSet (W : Set e₁.N) ψ,
      e₁.D.Jminus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jplus ⊤ (e₁.i '' S) = {p} ∨
      e₁.D.Jplus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jminus ⊤ (e₁.i '' S) = {p} := by
  haveI := (hP _ _ _ e₁.mem).1.1
  haveI := (hP _ _ _ e₁.mem).1.2.1
  haveI := (hP _ _ _ e₂.mem).1.1
  haveI := (hP _ _ _ e₂.mem).1.2.1
  have k₁ := kSide_of_mem hP e₁ hG₁ hT₁ hP₁ hc₁ hc₁'
  have k₂ := kSide_of_mem hP e₂ hG₂ hT₂ hP₂ hc₂ hc₂'
  exact hW.exists_spacelike (hP _ _ _ e₁.mem).2 (hP _ _ _ e₂.mem).2 hf hfi hψ k₁.1 k₁.2
    k₂.1 k₂.2 hC

end ExtensionFor

end Neg

end SingularChartStructure


/-! ## 4. Instances -/

section Instance

open SingularChartStructure SingularChartStructure.ExtensionFor

/-- **Instance of (iii), model-free**: on lean-causal's timelike line, with `T = {0}`, every
named input holds (global hyperbolicity, Tarentin, push-up, `Z⁻ = Z⁺ = ℝ`, causal
arc-connectedness, curves extending, `{0}` a Cauchy surface, `J⁺(0) ∩ J⁻(x) = [0, x]` and
`J⁻(0) ∩ J⁺(x) = [x, 0]` compact), and `kSide_of_pushUp`, `kSide_dual_of_pushUp` give both
`K`-calculi (`Causal.CBG.timelikeLine_kSide` is the first, proved by hand). -/
theorem timelikeLine_kSide_of_pushUp :
    Causal.CBG.KSide Causal.timelikeLine {0} ∅ ∧
      Causal.CBG.KSide Causal.timelikeLine.dual {0} ∅ := by
  have hc₁ : ∀ x : ℝ,
      IsCompact (Causal.timelikeLine.Jplus ⊤ {0} ∩ Causal.timelikeLine.Jminus ⊤ {x}) :=
    fun x => by rw [Causal.timelikeLine_Jplus_zero_inter]; exact isCompact_Icc
  have hc₂ : ∀ x : ℝ,
      IsCompact (Causal.timelikeLine.Jminus ⊤ {0} ∩ Causal.timelikeLine.Jplus ⊤ {x}) :=
    fun x => by
      rw [Causal.timelikeLine_Jminus_top_singleton, Causal.timelikeLine_Jplus_top_singleton,
        inter_comm, Ici_inter_Iic]
      exact isCompact_Icc
  exact ⟨kSide_of_pushUp Causal.timelikeLine_globallyHyperbolic Causal.timelikeLine_tarentin
      Causal.timelikeLine_pushUp Causal.timelikeLine_mem_Zminus
      Causal.timelikeLine_causallyArcConnected Causal.timelikeLine_curvesExtend
      Causal.timelikeLine_isCauchySurface_zero hc₁ hc₂,
    kSide_dual_of_pushUp Causal.timelikeLine_globallyHyperbolic Causal.timelikeLine_tarentin
      Causal.timelikeLine_pushUp Causal.timelikeLine_mem_Zplus
      Causal.timelikeLine_causallyArcConnected Causal.timelikeLine_curvesExtend
      Causal.timelikeLine_isCauchySurface_zero hc₁ hc₂⟩

/-- **Instance of (iv), model-free**: on the timelike line, `U = ]-∞, 1[`, `ψ = g = id`,
`S = {0}`, every hypothesis of `corrPair_exists_spacelike` holds (the `K`-calculi of
`timelikeLine_kSide_of_pushUp`, the corresponding point `1`), hence its conclusion. Degenerate as
lean-causal's own witness: `∂U = {1}`. -/
theorem timelikeLine_exists_spacelike :
    (Causal.CBG.correspondingSet (Causal.CBG.iioOne : Set ℝ) id).Nonempty ∧
    ∃ p ∈ Causal.CBG.correspondingSet (Causal.CBG.iioOne : Set ℝ) id,
      Causal.timelikeLine.Jminus ⊤ {p} ∩ frontier (Causal.CBG.iioOne : Set ℝ) ∩
          Causal.timelikeLine.Jplus ⊤ {0} = {p} ∨
        Causal.timelikeLine.Jplus ⊤ {p} ∩ frontier (Causal.CBG.iioOne : Set ℝ) ∩
          Causal.timelikeLine.Jminus ⊤ {0} = {p} := by
  obtain ⟨k, k'⟩ := timelikeLine_kSide_of_pushUp
  have hk : Causal.CBG.KSide Causal.timelikeLine (id '' {0}) ∅ := by rw [image_id]; exact k
  have hk' : Causal.CBG.KSide Causal.timelikeLine.dual (id '' {0}) ∅ := by
    rw [image_id]; exact k'
  have hC : (Causal.CBG.correspondingSet (Causal.CBG.iioOne : Set ℝ) id).Nonempty := by
    refine ⟨1, ?_, 1, Causal.CBG.timelikeLine_corresponds_one⟩
    show (1 : ℝ) ∈ frontier (Iio (1 : ℝ))
    rw [frontier_Iio]
    exact mem_singleton 1
  refine ⟨hC, corrPair_exists_spacelike Causal.CBG.timelikeLine_isCorrPair_id k hk k' hk'
    Causal.CBG.timelikeLine_causallyConvexIn_iioOne ?_ ?_ hC⟩
  · intro x hx
    rw [mem_singleton_iff.1 hx]
    show (0 : ℝ) < 1
    exact one_pos
  · exact Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface
      Causal.timelikeLine_curvesExtend Causal.timelikeLine_isCauchySurface_zero

/-- **Instance of (ii), no corresponding pair**: the static base `adsStaticCausalBase` is a
common sub-extension of itself through `W = ⊤`; for every map `f` of it and every extension `ψ`
of `f`, the corresponding set is empty (`∂⊤ = ∅`) and the gluing along `W` is Hausdorff, by
`IsCommonSub.t2Space_gluing_iff_of_causal` (the gluing of `GX.adsStaticPairGlueSelf`, read
through `commonSubExt`). -/
theorem adsStaticCommonSubTop_t2Space :
    IsCommonSub adsStaticCausalBase adsStaticCausalBase ⊤ ∧
      ∀ (f : (⊤ : Opens adsStaticCausalBase.N) → adsStaticCausalBase.N),
        (adsStaticCausalBase.B.restrictOpens ⊤).IsIsometricEmbedding adsStaticCausalBase.B f →
        (∀ x (hx : adsStaticCausalBase.i x ∈ (⊤ : Opens adsStaticCausalBase.N)),
          f ⟨adsStaticCausalBase.i x, hx⟩ = adsStaticCausalBase.i x) →
        ∀ ψ : adsStaticCausalBase.N → adsStaticCausalBase.N,
          (∀ w : (⊤ : Opens adsStaticCausalBase.N), ψ w = f w) →
          Causal.CBG.correspondingSet ((⊤ : Opens adsStaticCausalBase.N) : Set _) ψ = ∅ ∧
            T2Space (Causal.Gluing
              (Subtype.val : (⊤ : Opens adsStaticCausalBase.N) → adsStaticCausalBase.N) f) := by
  have hW : IsCommonSub adsStaticCausalBase adsStaticCausalBase ⊤ := isCommonSub_top_of_le le_rfl
  refine ⟨hW, fun f hf hfi ψ hψ => ?_⟩
  have hemp : Causal.CBG.correspondingSet ((⊤ : Opens adsStaticCausalBase.N) : Set _) ψ = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h := hx.1
    rw [Opens.coe_top, frontier_univ] at h
    exact h
  exact ⟨hemp, (IsCommonSub.t2Space_gluing_iff_of_causal (fun _ _ _ _ h => h) hW hf hfi hψ).2 hemp⟩


/-- `mk t 0` lies in the static domain for `|t| < π/2`. -/
theorem mk_zero_mem_adsStaticDomain {t : ℝ} (ht : |t| < Real.pi / 2) :
    (AdSCover.mk t 0 : AdSCover 2) ∈ adsStaticDomain := by
  have h0 : dist (AdSHemi.of (AdSCover.mk t 0 : AdSCover 2).space) (AdSHemi.of 0) = 0 := by
    rw [AdSCover.space_mk, dist_self]
  rw [← SetLike.mem_coe, ← adsStaticDomainOf_pole, SetLike.mem_coe, mem_adsStaticDomainOf, h0,
    AdSCover.angle_mk, sub_zero]
  exact ht

/-- `mk t 0` lies in the sub-domain `V` iff `|t| < 1`. -/
theorem mk_zero_mem_adsStaticSubdomain_iff {t : ℝ} :
    (AdSCover.mk t 0 : AdSCover 2) ∈ adsStaticSubdomain ↔ |t| < 1 := by
  have h0 : adsCapPole (AdSHemi.of (AdSCover.mk t 0 : AdSCover 2).space) = 1 := by
    rw [adsCapPole, AdSCover.space_mk, dist_self, sub_zero]
    exact min_eq_left (by linarith [Real.pi_gt_three])
  show |(AdSCover.mk t 0 : AdSCover 2).angle| <
      adsCapPole (AdSHemi.of (AdSCover.mk t 0 : AdSCover 2).space) ↔ |t| < 1
  rw [h0, AdSCover.angle_mk]

/-- **A frontier point of the static base in the static domain**: `mk 1 0`. -/
theorem adsStatic_mk_one_mem_frontier :
    (⟨AdSCover.mk 1 0, mk_zero_mem_adsStaticDomain (by
        rw [abs_one]; linarith [Real.pi_gt_three])⟩ : adsStaticDomain) ∈
      frontier (range (Subtype.val : AdsStaticBase → adsStaticDomain)) := by
  rw [adsNested_range_val]
  have hopen : IsOpen (Subtype.val ⁻¹' (adsStaticSubdomain : Set (AdSCover 2)) :
      Set adsStaticDomain) := adsStaticSubdomain.isOpen.preimage continuous_subtype_val
  rw [frontier, hopen.interior_eq]
  have ht : ∀ n : ℕ, |1 - 1 / ((n : ℝ) + 1)| < 1 := fun n => by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hdom : ∀ n : ℕ, (AdSCover.mk (1 - 1 / ((n : ℝ) + 1)) 0 : AdSCover 2) ∈ adsStaticDomain :=
    fun n => mk_zero_mem_adsStaticDomain ((ht n).trans (by linarith [Real.pi_gt_three]))
  refine ⟨?_, ?_⟩
  · refine mem_closure_of_tendsto (f := fun n : ℕ =>
      (⟨AdSCover.mk (1 - 1 / ((n : ℝ) + 1)) 0, hdom n⟩ : adsStaticDomain)) (b := Filter.atTop)
      ?_ (Filter.Eventually.of_forall fun n => ?_)
    · rw [tendsto_subtype_rng]
      have h1 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
        simpa using this
      exact (AdSCover.continuous_mk.tendsto ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).comp
        (h1.prodMk_nhds tendsto_const_nhds)
    · exact mk_zero_mem_adsStaticSubdomain_iff.2 (ht n)
  · intro h
    have h' := mk_zero_mem_adsStaticSubdomain_iff.1 h
    rw [abs_one] at h'
    exact lt_irrefl _ h'

/-- The static domain, as a member of DEC-279's class. -/
local notation "𝔢₁" => adsStaticCausalStepSeq 1

/-- **Instance of (ii), a corresponding pair**: the static domain `𝔢₁ = adsStaticCausalStepSeq 1`
is a common sub-extension of itself through the image `W` of the static base, with the map
`val : W → N₁` (an isometric embedding agreeing with `i`); `ψ = id` extends it. The frontier point
`mk 1 0` of `W` corresponds to itself, so the corresponding set is non-empty and the gluing along
`W` (the gluing of `GX.adsStaticPairGlueStep`, read through `commonSubExt`) is not Hausdorff, by
`IsCommonSub.t2Space_gluing_iff_of_causal`. -/
theorem adsStaticCommonSubStep_not_t2Space :
    IsCommonSub 𝔢₁ 𝔢₁ (𝔢₁).isCauchy.1.rangeOpens ∧
      ((𝔢₁).B.restrictOpens (𝔢₁).isCauchy.1.rangeOpens).IsIsometricEmbedding (𝔢₁).B
        (Subtype.val : (𝔢₁).isCauchy.1.rangeOpens → (𝔢₁).N) ∧
      (Causal.CBG.correspondingSet ((𝔢₁).isCauchy.1.rangeOpens : Set (𝔢₁).N) id).Nonempty ∧
      ¬ T2Space (Causal.Gluing (Subtype.val : (𝔢₁).isCauchy.1.rangeOpens → (𝔢₁).N)
        (Subtype.val : (𝔢₁).isCauchy.1.rangeOpens → (𝔢₁).N)) := by
  have hW : IsCommonSub 𝔢₁ 𝔢₁ (𝔢₁).isCauchy.1.rangeOpens := isCommonSub_rangeOpens _ _
  obtain ⟨z⟩ :=
    adsNestedOpens_nonempty adsStaticSubdomain_le adsSlice_zero_subset_adsStaticSubdomain
  haveI : Nonempty (𝔢₁).isCauchy.1.rangeOpens := ⟨⟨(𝔢₁).i z, z, rfl⟩⟩
  have hf : ((𝔢₁).B.restrictOpens (𝔢₁).isCauchy.1.rangeOpens).IsIsometricEmbedding (𝔢₁).B
      (Subtype.val : (𝔢₁).isCauchy.1.rangeOpens → (𝔢₁).N) :=
    isIsometricEmbedding_restrictOpens _ _
  have hx₀ : ((⟨AdSCover.mk 1 0, mk_zero_mem_adsStaticDomain (by
        rw [abs_one]; linarith [Real.pi_gt_three])⟩ : adsStaticDomain) : (𝔢₁).N) ∈
      frontier ((𝔢₁).isCauchy.1.rangeOpens : Set (𝔢₁).N) :=
    adsStatic_mk_one_mem_frontier
  have hC :
      (Causal.CBG.correspondingSet ((𝔢₁).isCauchy.1.rangeOpens : Set (𝔢₁).N) id).Nonempty := by
    have key : ∀ x : (𝔢₁).N, x ∈ frontier ((𝔢₁).isCauchy.1.rangeOpens : Set (𝔢₁).N) →
        x ∈ Causal.CBG.correspondingSet ((𝔢₁).isCauchy.1.rangeOpens : Set (𝔢₁).N) id :=
      fun x hx => ⟨hx, x, fun O hO O' hO' => by
        obtain ⟨y, ⟨hyO, hyO'⟩, hyW⟩ :=
          mem_closure_iff_nhds.1 (frontier_subset_closure hx) (O ∩ O') (Filter.inter_mem hO hO')
        exact ⟨y, hyW, hyO, hyO'⟩⟩
    exact ⟨_, key _ hx₀⟩
  refine ⟨hW, hf, hC, fun hT => ?_⟩
  have hemp := (IsCommonSub.t2Space_gluing_iff_of_causal (fun _ _ _ _ h => h) hW hf
    (fun _ _ => rfl) (ψ := id) (fun _ => rfl)).1 hT
  rw [hemp] at hC
  exact not_nonempty_empty hC

end Instance

end GX
