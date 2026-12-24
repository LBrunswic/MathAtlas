import GX.Lorentz.CommonSubCorrespond
import GX.Lorentz.GermExtRegular
import GX.Lorentz.ConeSliceRegular
import GX.BBS.RegConnected
import GX.BBS.ParticleComponents
import GX.BBS.Coincide
import GX.BBS.PushOff
import Causal.CBG.CausalConvex

/-!
# BBS § 6.5, toward `bbsprop:extension2`: a common sub-extension with a boundary point at its corner carrying a germ, an inverse germ and a cone slice is not maximal (the enlargement step of Sbierski's Thm 3.6 for common sub-extensions)

Target `T-bbs-s6-common-sub-enlarge` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N37 §§ 1–2, N36 § 4; DEC-213, DEC-214, DEC-279, DEC-283). No ledger
label of its own: **nothing is marked**. `bbsprop:extension2` (`colI_v1.tex` l.2686–2765) is
marked in `GX.Lorentz.CauchyGloballyHyperbolic`; this file is the enlargement step of its Hausdorff argument (l.2716–2747), along the route
of record of DEC-283 (Sbierski's Thm 3.13: Lemma 3.9 gives the corner, Lemma 3.8 the germ,
Thm 3.6 the slice and the enlargement). Lives under `GX/Lorentz/` (DEC-33):
imports the strict `GX.Lorentz.CommonSubCorrespond`, `GX.Lorentz.GermExtRegular`,
`GX.Lorentz.ConeSliceRegular`, `GX.BBS.RegConnected`, `GX.BBS.ParticleComponents`,
`GX.BBS.Coincide`, `GX.BBS.PushOff` and lean-causal's `Causal.CBG.CausalConvex` (for `gateArc`,
instance only). **0 `sorry`**, standard axioms only.

> It is an open subset, hence $\varphi$ extends to some AdS isometry $\overline{\varphi}$
> between $U_1$ and $U_2$ (reducing the $U_i$ if necessary). Therefore, every $\varphi_i$ can be
> extended to isometric embeddings $\overline{\varphi}_i$ of a spacetime $M''$ containing $M'$,
> so that $\overline{\varphi}_2 = \overline{\varphi} \circ \overline{\varphi}_1$ (l.2717–2720)
>
> As required, $S_i$ is a Cauchy surface in $U_i \cup \overline{\varphi_i}(M')$. (l.2741)
>
> It is a contradiction with the maximality of $(M', S')$. (l.2749)

## Main declarations

* § 1 `GX.ConeSliceFutureAt C y`, `GX.ConeSlicePastAt C y` (lean-causal's `coneSliceFuture`,
  `coneSlicePast` read at one point of `(M, C)`, without the regularity clause);
  `…coneSliceFutureAt_of_notMem_sing`, `…coneSlicePastAt_of_notMem_sing` (every regular point).
* § 2 model-free: **`GX.exists_isCauchySurfaceOn_sup_of_coneSliceFuture`** (and `…Past`): a
  causally convex open `U` with Cauchy surface `T`, a point `p ∈ closure U` at the future corner
  `J⁻(p) ∩ ∂U ∩ J⁺(T) = {p}`, `J⁺(T) ∈ 𝓝 p`, push-up, `Z⁻` everywhere and the slice at `p`:
  inside every open `O ∋ p` an open `N ∋ p` with `T` a Cauchy surface of `U ⊔ N` (the slice `K`
  lies in `U` by `mem_of_le_of_mem_interior_Jplus_of_mem_Zminus`, then
  `isCauchySurfaceOn_sup_of_slice`).
* § 3 κ = −1: **`…exists_eqOn_symm_comp_of_germs`** (N37 § 2: `Φ' ∘ Φ = id` near `p`, by the
  identity principle on a neighbourhood with connected regular part and density of the regular
  part, at regular and singular `p` alike) and **`…exists_isIsometricEmbedding_sup_of_germs`**
  (the map `ψ` on `W`, `Φ` on `N`, an isometric embedding of `W ⊔ N` extending `f`, for every
  open `N` inside some `O₀ ∋ p`).
* § 4 **`…ExtensionFor.IsCommonSub.exists_lt_of_germs_future`** and **`…_past`** (some common
  sub-extension `W < W' ≤ W ⊔ O`, every open `O ∋ p`), the target's form
  `…IsCommonSub.exists_lt_of_corresponds_future`, `…_past` (`p ∈ correspondingSet`, `Φ p = q`),
  and the corollary **`…IsCommonSub.no_germs_of_maximal`** (Thm 3.6 in contrapositive form).
* § 5 instances: `GX.timelikeLine_enlarge_instance` (§ 2, model-free, every hypothesis at
  lean-causal's timelike line, `U = ]−1, 1[`, `T = {0}`, `p = 1`, non-degenerate: `∂U = {±1}`),
  with `GX.timelikeLine_isEMorphism_of_strictMono`, `GX.timelikeLine_exists_isCauchySurfaceOn_Ioo`,
  `GX.timelikeLine_coneSliceFutureAt`; `GX.adsStaticCommonSub_germs_instance` (§ 3 and the slice
  predicates at the corresponding pair of `GX.adsStaticCommonSubStep_not_t2Space`, germs the
  identity).

## Hypothesis checklist

| roadmap (N37 § 1) | here |
|---|---|
| κ = −1, `P ⊆ causalExtensionTargets`, `e₁ e₂`, `W` with `IsCommonSub`, `f`, `ψ`, `g` | ✓ carried |
| `p ∈ correspondingSet W ψ` and `q` with `Corresponds W ψ p q` | ⚠ weakened: `p ∈ ∂W` suffices (`exists_lt_of_germs_*`); `Corresponds` is not used, `q` enters only as `Φ p` |
| the future corner `J⁻(p) ∩ ∂W ∩ J⁺(T) = {p}` (past form for the dual) | ✓ carried, both forms |
| (G) `Φ`, `p ∈ Φ.source`, `IsIso`, `Φ p = q`, `EqOn Φ ψ (Φ.source ∩ W)` | ✓ carried |
| (G′) `Φ'`, `q ∈ Φ'.source`, `IsIso`, `Φ' q = p`, `EqOn Φ' g (Φ'.source ∩ f(W))` | ⚠ weakened: `Φ' q = p` is not assumed; it follows (`exists_eqOn_symm_comp_of_germs`) |
| (S) the future cone slice at `p` without regularity of `K` | ✓ carried (`ConeSliceFutureAt`; `ConeSlicePastAt` for the past) |
| `e₁.D.GloballyHyperbolic` | ⚠ weakened: not used (causality, which the class gives, suffices for `isCauchySurfaceOn_sup_of_slice` and the convexity of `W`) |
| `e₁.D.PushUp` | ✓ carried |
| `J⁺(T) ∈ 𝓝 p` « from the corner and `Jplus_mem_nhds_of_isCauchySurface` » | ⚠ strengthened: that lemma needs `J⁻(T) ∩ J⁺(x)` compact for every `x` (resp. `J⁺(T) ∩ J⁻(x)` for the past), carried as `hc`; it is among the inputs of `exists_spacelike_of_pushUp`, which produces the corner, so the assembly of Thm 3.13 carries it already. The model-free § 2 takes `J⁺(T) ∈ 𝓝 p` itself |
| conclusion: some `W' > W` with `IsCommonSub e₁ e₂ W'`, past form for the dual | ✓ and more: `W' ≤ W ⊔ O` for every open `O ∋ p` |
| corollary: at a maximal `W` no corresponding point carries (G), (G′), (S) at its corner | ✓ `no_germs_of_maximal` (future or past corner, `q` arbitrary); ⚠ strengthened: it carries both compactnesses (`J⁻(T) ∩ J⁺(x)` and `J⁺(T) ∩ J⁻(x)`) whatever the corner, as `exists_spacelike_of_pushUp` does |

## SCOPE (disclosed)

* **(a) No instance of § 4 with every hypothesis.** At κ = −1 no member of DEC-279's class is
  shown push-up with the compactness of `J⁻(T) ∩ J⁺(x)` and a corner point in lean-causal's sense
  at the pin (N36 § 6; the static domain of `adsStaticCommonSubStep_not_t2Space` has the germs and
  the slices, `adsStaticCommonSub_germs_instance`, but its push-up, compactness and corner at
  `mk 1 0` are not proved). The instances are split: § 2 model-free at the timelike line with every
  hypothesis; § 3 at the static pair with every hypothesis.
* **(b) The germs and the slice are named.** A3 at a regular pair is `germExt_regular_future`
  (strict); at a line pair it is T-bbs-s6-germ-ext-line. The slice at a regular point is
  `coneSliceFuture_of_notMem_sing` (strict); at a line point T-bbs-s6-cone-slice-line.
* **(c) Finding on the proof, not the statement**: l.2717–2720 extend `φ` near `x₁` by an
  isometry `φ̄` and conclude that `φ₁`, `φ₂` extend to `M'' ⊇ M'`. The glued map (`φ` on `M'`,
  `φ̄` on `U₁`) must be injective for `φ̄₂` to be an embedding; the text does not argue it. Here
  it follows from the germ of the inverse pair (`Φ' ∘ Φ = id` near `p`, N37 § 2), which is (G′).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin (`Causal.CBG.FromModel` through `GX.Lorentz.GermExtRegular`, `Causal.CBG.CausalConvex`).
-/

noncomputable section

open Set Function TopologicalSpace Topology Filter

universe u

namespace GX

/-! ## 1. The cone slice at a point, as a predicate -/

section Slice

variable {M : Type*} [TopologicalSpace M]

/-- **The future cone slice at `y`** for a Causality `C` (lean-causal's `coneSliceFuture`,
`Causal/CBG/Geometry.lean` l.680, read on `(M, C)` at the one point `y`, without the regularity
clause `z ∉ singY 0`): in every open `O ∋ y` a set `K ⊆ O` of points `z ≠ y` with `z ≤_O y`
such that every open `V ⊇ K` contains a Cauchy surface `Γ` of an open `N`, `y ∈ N ≤ O`. -/
def ConeSliceFutureAt (C : Causal.Causality M) (y : M) : Prop :=
  ∀ O : Opens M, y ∈ O → ∃ K : Set M, K ⊆ O ∧ (∀ z ∈ K, z ≠ y ∧ C.le O z y) ∧
    ∀ V : Set M, IsOpen V → K ⊆ V →
      ∃ (N : Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧ C.IsCauchySurfaceOn N Γ

/-- **The past cone slice at `y`** (lean-causal's `coneSlicePast`, l.689): the same with
`y ≤_O z`. -/
def ConeSlicePastAt (C : Causal.Causality M) (y : M) : Prop :=
  ∀ O : Opens M, y ∈ O → ∃ K : Set M, K ⊆ O ∧ (∀ z ∈ K, z ≠ y ∧ C.le O y z) ∧
    ∀ V : Set M, IsOpen V → K ⊆ V →
      ∃ (N : Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧ C.IsCauchySurfaceOn N Γ

/-- **Instance**: at a regular point of a singular `(−1)`-structure both slices hold, for every
Causality extending its precausality (`coneSliceFuture_of_notMem_sing`). -/
theorem SingularChartStructure.coneSliceFutureAt_of_notMem_sing {A : SingularKStructure (-1) M}
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) {y : M} (hy : y ∉ A.sing) :
    ConeSliceFutureAt C y := by
  intro O hyO
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSliceFuture_of_notMem_sing hC hy O hyO
  exact ⟨K, hKO, fun z hz => ⟨(hKrel z hz).2.1, (hKrel z hz).2.2⟩, hKV⟩

/-- **Instance, past form**. -/
theorem SingularChartStructure.coneSlicePastAt_of_notMem_sing {A : SingularKStructure (-1) M}
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) {y : M} (hy : y ∉ A.sing) :
    ConeSlicePastAt C y := by
  intro O hyO
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlicePast_of_notMem_sing hC hy O hyO
  exact ⟨K, hKO, fun z hz => ⟨(hKrel z hz).2.1, (hKrel z hz).2.2⟩, hKV⟩

end Slice

/-! ## 2. Model-free: the Cauchy clause of the enlargement -/

section ModelFree

variable {M : Type*} [TopologicalSpace M] [T2Space M] {C : Causal.Causality M}

/-- **The enlargement of a Cauchy open set at a future corner, from a slice** (Sbierski Thm 3.6,
causal half): `U` open, causally convex, with Cauchy surface `T ⊆ U` (`T` acausal, `C` causal), a
point `p ∈ closure U` at a future corner `J⁻(p) ∩ ∂U ∩ J⁺(T) = {p}`, `J⁺(T)` a neighbourhood of
`p`, push-up and `Z⁻` everywhere, and a future cone slice at `p`: in every open `O ∋ p` there is
an open `N ∋ p`, `N ≤ O`, such that `T` is a Cauchy surface of `U ⊔ N`. -/
theorem exists_isCauchySurfaceOn_sup_of_coneSliceFuture (hcaus : C.IsCausal) {T : Set M}
    (hac : C.IsAcausal T) {U : Opens M} (hconv : C.CausallyConvexIn (U : Set M) ⊤)
    (hTU : T ⊆ U) (hUT : C.IsCauchySurfaceOn U T) (hpush : C.PushUp)
    (hZ : ∀ z : M, z ∈ C.Zminus) {p : M} (hpU : p ∈ closure (U : Set M))
    (hcorner : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ T = {p})
    (hsep : C.Jplus ⊤ T ∈ 𝓝 p) (hS : ConeSliceFutureAt C p) (O : Opens M) (hpO : p ∈ O) :
    ∃ N : Opens M, p ∈ N ∧ N ≤ O ∧ C.IsCauchySurfaceOn (U ⊔ N) T := by
  let O' : Opens M := O ⊓ ⟨interior (C.Jplus ⊤ T), isOpen_interior⟩
  have hpO' : p ∈ O' := ⟨hpO, mem_interior_iff_mem_nhds.2 hsep⟩
  obtain ⟨K, hKO, hKrel, hKV⟩ := hS O' hpO'
  have hKU : K ⊆ U := fun z hz =>
    Causal.CBG.mem_of_le_of_mem_interior_Jplus_of_mem_Zminus hconv hTU hpU hpush hcorner (hZ z)
      (hKO hz).2 (C.le_mono le_top (hKrel z hz).2) (hKrel z hz).1
  obtain ⟨N, Γ, hpN, hNO, -, hΓU, hNΓ⟩ := hKV U U.isOpen hKU
  exact ⟨N, hpN, hNO.trans inf_le_left,
    Causal.CBG.isCauchySurfaceOn_sup_of_slice hcaus hac hUT hNΓ hΓU⟩

/-- **Past form** (past corner `J⁺(p) ∩ ∂U ∩ J⁻(T) = {p}`, `J⁻(T) ∈ 𝓝 p`, `Z⁺`, past slice). -/
theorem exists_isCauchySurfaceOn_sup_of_coneSlicePast (hcaus : C.IsCausal) {T : Set M}
    (hac : C.IsAcausal T) {U : Opens M} (hconv : C.CausallyConvexIn (U : Set M) ⊤)
    (hTU : T ⊆ U) (hUT : C.IsCauchySurfaceOn U T) (hpush : C.PushUp)
    (hZ : ∀ z : M, z ∈ C.Zplus) {p : M} (hpU : p ∈ closure (U : Set M))
    (hcorner : C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ T = {p})
    (hsep : C.Jminus ⊤ T ∈ 𝓝 p) (hS : ConeSlicePastAt C p) (O : Opens M) (hpO : p ∈ O) :
    ∃ N : Opens M, p ∈ N ∧ N ≤ O ∧ C.IsCauchySurfaceOn (U ⊔ N) T := by
  let O' : Opens M := O ⊓ ⟨interior (C.Jminus ⊤ T), isOpen_interior⟩
  have hpO' : p ∈ O' := ⟨hpO, mem_interior_iff_mem_nhds.2 hsep⟩
  obtain ⟨K, hKO, hKrel, hKV⟩ := hS O' hpO'
  have hKU : K ⊆ U := fun z hz =>
    Causal.CBG.mem_of_ge_of_mem_interior_Jminus hconv hTU hpU hpush hZ hcorner
      (hKO hz).2 (C.le_mono le_top (hKrel z hz).2) (hKrel z hz).1
  obtain ⟨N, Γ, hpN, hNO, -, hΓU, hNΓ⟩ := hKV U U.isOpen hKU
  exact ⟨N, hpN, hNO.trans inf_le_left,
    Causal.CBG.isCauchySurfaceOn_sup_of_slice hcaus hac hUT hNΓ hΓU⟩

end ModelFree

/-! ## 3. κ = −1: the map of the enlargement, from a germ and an inverse germ -/

namespace SingularChartStructure

section Map

variable {N₁ N₂ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂] [T2Space N₁]
  {A : SingularKStructure (-1) N₁} {B : SingularKStructure (-1) N₂}

/-- **The inverse germ undoes the germ near `p`** (N37 § 2): for a particle structure `A`, any
map `f : W → N₂` of an open `W`, `g` a left inverse of `f` on `f(W)`, `p` in the
closure of `W`, a germ `Φ` at `p` agreeing with `ψ = f` on `Φ.source ∩ W` and a germ `Φ'` at
`Φ p` agreeing with `g` on `Φ'.source ∩ f(W)`: some open `O₀ ∋ p` lies in
`Φ.source ∩ Φ⁻¹(Φ'.source)` and `Φ' ∘ Φ = id` on it (so `Φ' (Φ p) = p` is a consequence).
Identity principle on a neighbourhood with
connected regular part (`exists_isConnected_reg_nhds` at a singular `p`, a connected component of
the regular part at a regular `p`), then density of the regular part. -/
theorem exists_eqOn_symm_comp_of_germs (hA : A.IsParticleStructure) {W : Opens N₁}
    {f : W → N₂} {ψ : N₁ → N₂}
    (hψ : ∀ w : W, ψ w = f w) {g : N₂ → N₁} (hg : ∀ w : W, g (f w) = w) {p : N₁}
    (hpW : p ∈ closure (W : Set N₁)) {Φ : OpenPartialHomeomorph N₁ N₂} (hpΦ : p ∈ Φ.source)
    (hΦ : A.IsIso B Φ) (hΦψ : EqOn Φ ψ (Φ.source ∩ W)) {Φ' : OpenPartialHomeomorph N₂ N₁}
    (hpΦ' : Φ p ∈ Φ'.source) (hΦ' : B.IsIso A Φ') (hΦ'g : EqOn Φ' g (Φ'.source ∩ range f)) :
    ∃ O₀ : Opens N₁, p ∈ O₀ ∧ (O₀ : Set N₁) ⊆ Φ.source ∧ MapsTo Φ O₀ Φ'.source ∧
      ∀ x ∈ O₀, Φ' (Φ x) = x := by
  haveI := hA.locallyConnectedSpace
  set Θ := Φ.trans Φ' with hΘdef
  have hΘ : A.IsIso A Θ := hΦ.trans hΦ'
  have hΘs : ∀ z, z ∈ Θ.source ↔ z ∈ Φ.source ∧ Φ z ∈ Φ'.source := fun z => by
    rw [hΘdef, OpenPartialHomeomorph.trans_source]; exact Iff.rfl
  have hpΘ : p ∈ Θ.source := (hΘs p).2 ⟨hpΦ, hpΦ'⟩
  -- an open `O ∋ p` inside `Θ.source` with preconnected regular part
  obtain ⟨O, hOΘ, hOo, hpO, hOc⟩ : ∃ O ⊆ Θ.source, IsOpen O ∧ p ∈ O ∧
      IsPreconnected (O \ A.sing) := by
    by_cases hps : p ∈ A.sing
    · obtain ⟨V, hV, hVo, hpV, hVc⟩ :=
        hA.exists_isConnected_reg_nhds hps (Θ.open_source.mem_nhds hpΘ)
      exact ⟨V, hV, hVo, hpV, hVc.isPreconnected⟩
    · refine ⟨connectedComponentIn (Θ.source ∩ A.singᶜ) p,
        (connectedComponentIn_subset _ _).trans inter_subset_left,
        (Θ.open_source.inter A.isOpen_compl_sing).connectedComponentIn,
        mem_connectedComponentIn ⟨hpΘ, hps⟩, ?_⟩
      have hd : connectedComponentIn (Θ.source ∩ A.singᶜ) p \ A.sing =
          connectedComponentIn (Θ.source ∩ A.singᶜ) p :=
        sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hs => (connectedComponentIn_subset _ _ hx).2 hs)
      rw [hd]
      exact isPreconnected_connectedComponentIn
  -- `Θ = id` on `O ∩ W`
  have hkey : ∀ y ∈ O, y ∈ W → Θ y = y := fun y hyO hyW => by
    have hyΘ := (hΘs y).1 (hOΘ hyO)
    have h1 : Φ y = f ⟨y, hyW⟩ := (hΦψ ⟨hyΘ.1, hyW⟩).trans (hψ ⟨y, hyW⟩)
    show Φ' (Φ y) = y
    rw [hΦ'g ⟨hyΘ.2, ⟨⟨y, hyW⟩, h1.symm⟩⟩, h1, hg]
  -- a regular point of `O ∩ W`
  obtain ⟨y, hyO, hyW⟩ := mem_closure_iff.1 hpW O hOo hpO
  obtain ⟨x₀, ⟨hx₀O, hx₀W⟩, hx₀s⟩ := hA.exists_notMem_sing (hOo.inter W.isOpen) ⟨hyO, hyW⟩
  -- the identity principle on the regular part of `O`
  have hEq : EqOn Θ (OpenPartialHomeomorph.refl N₁) (O \ A.sing) := by
    refine hΘ.eqOn_of_isPreconnected (isIso_refl A) hOc
      (fun z hz => ⟨hOΘ hz.1, mem_univ _⟩) (fun z hz => hz.2) ⟨hx₀O, hx₀s⟩ ?_
    filter_upwards [(hOo.inter W.isOpen).mem_nhds ⟨hx₀O, hx₀W⟩] with z hz
    exact hkey z hz.1 hz.2
  -- density of the regular part
  have hall : EqOn Θ (OpenPartialHomeomorph.refl N₁) O := by
    refine hEq.of_subset_closure (Θ.continuousOn.mono hOΘ)
      ((OpenPartialHomeomorph.refl N₁).continuousOn.mono fun _ _ => mem_univ _) sdiff_subset ?_
    rw [sdiff_eq]
    exact hA.dense_compl_sing.open_subset_closure_inter hOo
  exact ⟨⟨O, hOo⟩, hpO, fun z hz => ((hΘs z).1 (hOΘ hz)).1,
    fun z hz => ((hΘs z).1 (hOΘ hz)).2, fun z hz => hall hz⟩

/-- **The map of the enlargement** (N37 § 1 steps 3–4): under the hypotheses of
`exists_eqOn_symm_comp_of_germs`, some open `O₀ ∋ p` is such that for every open `N ≤ O₀` the map
`ψ` on `W`, `Φ` on `N`, is an isometric embedding of `W ⊔ N` extending `f`. -/
theorem exists_isIsometricEmbedding_sup_of_germs (hA : A.IsParticleStructure) {W : Opens N₁}
    {f : W → N₂} (hf : (A.restrictOpens W).IsIsometricEmbedding B f) {ψ : N₁ → N₂}
    (hψ : ∀ w : W, ψ w = f w) {g : N₂ → N₁} (hg : ∀ w : W, g (f w) = w) {p : N₁}
    (hpW : p ∈ closure (W : Set N₁)) {Φ : OpenPartialHomeomorph N₁ N₂} (hpΦ : p ∈ Φ.source)
    (hΦ : A.IsIso B Φ) (hΦψ : EqOn Φ ψ (Φ.source ∩ W)) {Φ' : OpenPartialHomeomorph N₂ N₁}
    (hpΦ' : Φ p ∈ Φ'.source) (hΦ' : B.IsIso A Φ') (hΦ'g : EqOn Φ' g (Φ'.source ∩ range f)) :
    ∃ O₀ : Opens N₁, p ∈ O₀ ∧ ∀ N : Opens N₁, N ≤ O₀ →
      ∃ f' : ↥(W ⊔ N) → N₂, (A.restrictOpens (W ⊔ N)).IsIsometricEmbedding B f' ∧
        ∀ w : W, f' ⟨w, (le_sup_left : W ≤ W ⊔ N) w.2⟩ = f w := by
  obtain ⟨O₀, hpO₀, hO₀Φ, hO₀Φ', hO₀id⟩ :=
    exists_eqOn_symm_comp_of_germs hA hψ hg hpW hpΦ hΦ hΦψ hpΦ' hΦ' hΦ'g
  refine ⟨O₀, hpO₀, fun N hN => ?_⟩
  haveI hWne : Nonempty W := by
    obtain ⟨y, -, hy⟩ := mem_closure_iff.1 hpW univ isOpen_univ (mem_univ p)
    exact ⟨⟨y, hy⟩⟩
  obtain ⟨Ψ, hΨs, hΨ, hΨf⟩ := hf.exists_isIso_restrictOpens
  classical
  let F : ↥(W ⊔ N) → N₂ := fun x => if (x : N₁) ∈ W then ψ x else Φ x
  have hFW : ∀ x : ↥(W ⊔ N), (x : N₁) ∈ W → F x = Ψ x := fun x hx => by
    simp only [F, if_pos hx]
    rw [hψ ⟨x, hx⟩, hΨf ⟨x, hx⟩]
  have hFN : ∀ x : ↥(W ⊔ N), (x : N₁) ∈ N → F x = Φ x := fun x hx => by
    by_cases hxW : (x : N₁) ∈ W
    · simp only [F, if_pos hxW]
      exact (hΦψ ⟨hO₀Φ (hN hx), hxW⟩).symm
    · simp only [F, if_neg hxW]
  haveI hne : Nonempty ↥(W ⊔ N) :=
    ⟨⟨_, (le_sup_left : W ≤ W ⊔ N) (Classical.arbitrary W).2⟩⟩
  set ι := (W ⊔ N).openPartialHomeomorphSubtypeCoe hne with hι
  have hιs : ι.source = univ := Opens.openPartialHomeomorphSubtypeCoe_source _ hne
  have hιc : (ι : ↥(W ⊔ N) → N₁) = Subtype.val := Opens.openPartialHomeomorphSubtypeCoe_coe _ hne
  have hloc : ∀ x : ↥(W ⊔ N), ∃ φ' : OpenPartialHomeomorph ↥(W ⊔ N) N₂,
      x ∈ φ'.source ∧ EqOn F φ' φ'.source ∧ (A.restrictOpens (W ⊔ N)).IsIso B φ' := by
    intro x
    rcases Opens.mem_sup.1 x.2 with hx | hx
    · refine ⟨ι.trans Ψ, ?_, fun y hy => ?_, (A.isIso_restrictOpens_incl _ hne).trans hΨ⟩
      · rw [OpenPartialHomeomorph.trans_source, hιs, hΨs, hιc]
        exact ⟨mem_univ _, hx⟩
      · rw [OpenPartialHomeomorph.trans_source, hιs, hΨs, hιc] at hy
        rw [hFW y hy.2, OpenPartialHomeomorph.coe_trans, comp_apply, hιc]
    · refine ⟨ι.trans (Φ.restrOpen N N.isOpen), ?_, fun y hy => ?_,
        (A.isIso_restrictOpens_incl _ hne).trans (hΦ.restrOpen N.isOpen)⟩
      · rw [OpenPartialHomeomorph.trans_source, hιs, OpenPartialHomeomorph.restrOpen_source, hιc]
        exact ⟨mem_univ _, hO₀Φ (hN hx), hx⟩
      · rw [OpenPartialHomeomorph.trans_source, hιs, OpenPartialHomeomorph.restrOpen_source,
          hιc] at hy
        rw [hFN y hy.2.2, OpenPartialHomeomorph.coe_trans, comp_apply, hιc]
        rfl
  have hcross : ∀ x y : ↥(W ⊔ N), (x : N₁) ∈ W → (y : N₁) ∉ W → F x ≠ F y := by
    intro x y hxW hyW hxy
    have hyN : (y : N₁) ∈ N := (Opens.mem_sup.1 y.2).resolve_left hyW
    rw [hFW x hxW, hFN y hyN, hΨf ⟨x, hxW⟩] at hxy
    have h2 : Φ' (Φ y) = g (Φ y) := hΦ'g ⟨hO₀Φ' (hN hyN), ⟨⟨x, hxW⟩, hxy⟩⟩
    rw [hO₀id _ (hN hyN), ← hxy, hg] at h2
    exact hyW (h2 ▸ hxW)
  have hinj : Injective F := by
    intro x y hxy
    by_cases hx : (x : N₁) ∈ W <;> by_cases hy : (y : N₁) ∈ W
    · rw [hFW x hx, hFW y hy] at hxy
      exact Subtype.ext (Ψ.injOn (by rw [hΨs]; exact hx) (by rw [hΨs]; exact hy) hxy)
    · exact absurd hxy (hcross x y hx hy)
    · exact absurd hxy.symm (hcross y x hy hx)
    · have hxN : (x : N₁) ∈ N := (Opens.mem_sup.1 x.2).resolve_left hx
      have hyN : (y : N₁) ∈ N := (Opens.mem_sup.1 y.2).resolve_left hy
      rw [hFN x hxN, hFN y hyN] at hxy
      exact Subtype.ext (Φ.injOn (hO₀Φ (hN hxN)) (hO₀Φ (hN hyN)) hxy)
  have hlh : IsLocalHomeomorph F := IsLocalHomeomorph.mk F fun x => by
    obtain ⟨φ', h1, h2, -⟩ := hloc x
    exact ⟨φ', h1, h2⟩
  have hOE := hlh.isOpenEmbedding_of_injective hinj
  refine ⟨F, ⟨hOE.toOpenPartialHomeomorph F,
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ hOE,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hOE,
    isIso_of_locally_eqOn fun x _ => ?_⟩, fun w => ?_⟩
  · obtain ⟨φ', h1, h2, h3⟩ := hloc x
    refine ⟨φ', h1, fun y hy => ?_, h3⟩
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hOE]
    exact h2 hy
  · show (if (w : N₁) ∈ W then ψ w else Φ w) = f w
    rw [if_pos w.2]
    exact hψ w

end Map

/-! ## 4. The enlargement of a common sub-extension -/

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)

include hP in
/-- **The enlargement, future corner** (N37 § 1; Sbierski Thm 3.6 for a common sub-extension):
`W` a common sub-extension of `e₁`, `e₂` with map `f`, `ψ` extending `f`, `g` a left inverse of
`f`; a point `p ∈ ∂W` at the future corner `J⁻(p) ∩ ∂W ∩ J⁺(T) = {p}` (`T = i₁(S)`), a germ
`Φ` at `p` (an isomorphism agreeing with `ψ` on `Φ.source ∩ W`), a germ `Φ'` at `Φ p` back
(agreeing with `g` on `Φ'.source ∩ f(W)`), the future cone slice at `p`, push-up
of `D₁` and the compactness of `J⁻(T) ∩ J⁺(x)` (the input of `lem:Sigma_separe` giving
`J⁺(T) ∈ 𝓝 p`). Then inside every open `O ∋ p` some strictly larger common sub-extension
`W < W' ≤ W ⊔ O` exists. -/
theorem IsCommonSub.exists_lt_of_germs_future {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}
    (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w) {p : e₁.N}
    (hpW : p ∈ frontier (W : Set e₁.N))
    (hcorner : e₁.D.Jminus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jplus ⊤ (e₁.i '' S) = {p})
    {Φ : OpenPartialHomeomorph e₁.N e₂.N} (hpΦ : p ∈ Φ.source) (hΦ : e₁.B.IsIso e₂.B Φ)
    (hΦψ : EqOn Φ ψ (Φ.source ∩ W)) {Φ' : OpenPartialHomeomorph e₂.N e₁.N}
    (hpΦ' : Φ p ∈ Φ'.source) (hΦ' : e₂.B.IsIso e₁.B Φ')
    (hΦ'g : EqOn Φ' g (Φ'.source ∩ range f)) (hS : ConeSliceFutureAt e₁.D p)
    (hPU : e₁.D.PushUp)
    (hc : ∀ x, IsCompact (e₁.D.Jminus ⊤ (e₁.i '' S) ∩ e₁.D.Jplus ⊤ {x}))
    (O : Opens e₁.N) (hpO : p ∈ O) :
    ∃ W' : Opens e₁.N, W < W' ∧ W' ≤ W ⊔ O ∧ IsCommonSub e₁ e₂ W' := by
  haveI := (hP _ _ _ e₁.mem).1.1
  haveI := (hP _ _ _ e₁.mem).1.2.1
  have hA₁ : e₁.B.IsParticleStructure := (hP _ _ _ e₁.mem).1.2.2
  have hcaus : e₁.D.IsCausal := (hP _ _ _ e₁.mem).2
  have hD : e₁.D.toPrecausality = e₁.B.precausality := e₁.isCauchy.2.2.1
  have hT : e₁.D.IsCauchySurface (e₁.i '' S) := e₁.isCauchy.2.2.2.2.2.2.2
  have harc := causallyArcConnected hD
  have hext : e₁.D.CurvesExtend := Causal.Causality.curvesExtendOn_of_t1_secondCountable e₁.D ⊤
  have hZ := fun x => hA₁.mem_Zminus_inter_Zplus hD x
  have hTW : e₁.i '' S ⊆ W := (image_subset_range _ _).trans hW.1
  have hpW' : p ∉ (W : Set e₁.N) := fun h => hpW.2 (by rwa [W.isOpen.interior_eq])
  have hpS : p ∈ e₁.D.Jplus ⊤ (e₁.i '' S) := by
    have h : p ∈ ({p} : Set e₁.N) := rfl
    rw [← hcorner] at h
    exact h.2
  have hsep : e₁.D.Jplus ⊤ (e₁.i '' S) ∈ 𝓝 p :=
    Causal.Causality.Jplus_mem_nhds_of_isCauchySurface hcaus harc hext hT
      (Jminus_subset_closure_Kminus_of_pushUp hPU fun x => (hZ x).1) hc
      ⟨hpS, fun h => hpW' (hTW h)⟩
  obtain ⟨O₀, hpO₀, hmap⟩ :=
    exists_isIsometricEmbedding_sup_of_germs hA₁ hf hψ hg hpW.1 hpΦ hΦ hΦψ hpΦ' hΦ' hΦ'g
  obtain ⟨N, hpN, hNO, hNc⟩ := exists_isCauchySurfaceOn_sup_of_coneSliceFuture hcaus (hT.isAcausal harc hext)
    (hW.causallyConvexIn hcaus) hTW hW.2.1 hPU (fun x => (hZ x).1) hpW.1 hcorner hsep hS (O ⊓ O₀)
    ⟨hpO, hpO₀⟩
  obtain ⟨f', hf', hf'f⟩ := hmap N (hNO.trans inf_le_right)
  refine ⟨W ⊔ N, lt_of_le_of_ne le_sup_left fun h => hpW' ?_,
    sup_le_sup_left (hNO.trans inf_le_left) _, hW.1.trans le_sup_left, hNc, f', hf',
    fun x hx => ?_⟩
  · have : p ∈ W ⊔ N := Opens.mem_sup.2 (Or.inr hpN)
    rwa [← h] at this
  · have hxW : e₁.i x ∈ W := hW.1 ⟨x, rfl⟩
    exact (hf'f ⟨e₁.i x, hxW⟩).trans (hfi x hxW)

include hP in
/-- **The enlargement, past corner**: the same at `J⁺(p) ∩ ∂W ∩ J⁻(T) = {p}`, with the past
cone slice and the compactness of `J⁺(T) ∩ J⁻(x)`. -/
theorem IsCommonSub.exists_lt_of_germs_past {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}
    (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w) {p : e₁.N}
    (hpW : p ∈ frontier (W : Set e₁.N))
    (hcorner : e₁.D.Jplus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jminus ⊤ (e₁.i '' S) = {p})
    {Φ : OpenPartialHomeomorph e₁.N e₂.N} (hpΦ : p ∈ Φ.source) (hΦ : e₁.B.IsIso e₂.B Φ)
    (hΦψ : EqOn Φ ψ (Φ.source ∩ W)) {Φ' : OpenPartialHomeomorph e₂.N e₁.N}
    (hpΦ' : Φ p ∈ Φ'.source) (hΦ' : e₂.B.IsIso e₁.B Φ')
    (hΦ'g : EqOn Φ' g (Φ'.source ∩ range f)) (hS : ConeSlicePastAt e₁.D p)
    (hPU : e₁.D.PushUp)
    (hc : ∀ x, IsCompact (e₁.D.Jplus ⊤ (e₁.i '' S) ∩ e₁.D.Jminus ⊤ {x}))
    (O : Opens e₁.N) (hpO : p ∈ O) :
    ∃ W' : Opens e₁.N, W < W' ∧ W' ≤ W ⊔ O ∧ IsCommonSub e₁ e₂ W' := by
  haveI := (hP _ _ _ e₁.mem).1.1
  haveI := (hP _ _ _ e₁.mem).1.2.1
  have hA₁ : e₁.B.IsParticleStructure := (hP _ _ _ e₁.mem).1.2.2
  have hcaus : e₁.D.IsCausal := (hP _ _ _ e₁.mem).2
  have hD : e₁.D.toPrecausality = e₁.B.precausality := e₁.isCauchy.2.2.1
  have hT : e₁.D.IsCauchySurface (e₁.i '' S) := e₁.isCauchy.2.2.2.2.2.2.2
  have harc := causallyArcConnected hD
  have hext : e₁.D.CurvesExtend := Causal.Causality.curvesExtendOn_of_t1_secondCountable e₁.D ⊤
  have hZ := fun x => hA₁.mem_Zminus_inter_Zplus hD x
  have hTW : e₁.i '' S ⊆ W := (image_subset_range _ _).trans hW.1
  have hpW' : p ∉ (W : Set e₁.N) := fun h => hpW.2 (by rwa [W.isOpen.interior_eq])
  have hpS : p ∈ e₁.D.Jminus ⊤ (e₁.i '' S) := by
    have h : p ∈ ({p} : Set e₁.N) := rfl
    rw [← hcorner] at h
    exact h.2
  have hsep : e₁.D.Jminus ⊤ (e₁.i '' S) ∈ 𝓝 p :=
    Causal.Causality.Jminus_mem_nhds_of_isCauchySurface hcaus harc hext hT
      (Jplus_subset_closure_Kplus_of_pushUp hPU fun x => (hZ x).2) hc
      ⟨hpS, fun h => hpW' (hTW h)⟩
  obtain ⟨O₀, hpO₀, hmap⟩ :=
    exists_isIsometricEmbedding_sup_of_germs hA₁ hf hψ hg hpW.1 hpΦ hΦ hΦψ hpΦ' hΦ' hΦ'g
  obtain ⟨N, hpN, hNO, hNc⟩ := exists_isCauchySurfaceOn_sup_of_coneSlicePast hcaus (hT.isAcausal harc hext)
    (hW.causallyConvexIn hcaus) hTW hW.2.1 hPU (fun x => (hZ x).2) hpW.1 hcorner hsep hS (O ⊓ O₀)
    ⟨hpO, hpO₀⟩
  obtain ⟨f', hf', hf'f⟩ := hmap N (hNO.trans inf_le_right)
  refine ⟨W ⊔ N, lt_of_le_of_ne le_sup_left fun h => hpW' ?_,
    sup_le_sup_left (hNO.trans inf_le_left) _, hW.1.trans le_sup_left, hNc, f', hf',
    fun x hx => ?_⟩
  · have : p ∈ W ⊔ N := Opens.mem_sup.2 (Or.inr hpN)
    rwa [← h] at this
  · have hxW : e₁.i x ∈ W := hW.1 ⟨x, rfl⟩
    exact (hf'f ⟨e₁.i x, hxW⟩).trans (hfi x hxW)

include hP in
/-- **The target's form** (N37 § 1): `p ∈ correspondingSet W ψ` at its future corner, `q` with
`Corresponds W ψ p q`, germs `Φ` at `(p, q)` and `Φ'` at `(q, p)` (the inverse pair `(f(W), g)`),
the future slice at `p`, push-up and the compactness of `J⁻(T) ∩ J⁺(x)`: some `W' > W` is a
common sub-extension. -/
theorem IsCommonSub.exists_lt_of_corresponds_future {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w) {p : e₁.N}
    (hp : p ∈ Causal.CBG.correspondingSet (W : Set e₁.N) ψ)
    (hcorner : e₁.D.Jminus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jplus ⊤ (e₁.i '' S) = {p})
    {q : e₂.N}
    {Φ : OpenPartialHomeomorph e₁.N e₂.N} (hpΦ : p ∈ Φ.source) (hΦ : e₁.B.IsIso e₂.B Φ)
    (hΦp : Φ p = q) (hΦψ : EqOn Φ ψ (Φ.source ∩ W)) {Φ' : OpenPartialHomeomorph e₂.N e₁.N}
    (hqΦ' : q ∈ Φ'.source) (hΦ' : e₂.B.IsIso e₁.B Φ')
    (hΦ'g : EqOn Φ' g (Φ'.source ∩ range f)) (hS : ConeSliceFutureAt e₁.D p)
    (hPU : e₁.D.PushUp)
    (hc : ∀ x, IsCompact (e₁.D.Jminus ⊤ (e₁.i '' S) ∩ e₁.D.Jplus ⊤ {x})) :
    ∃ W' : Opens e₁.N, W < W' ∧ IsCommonSub e₁ e₂ W' := by
  obtain ⟨W', hlt, -, hW'⟩ := hW.exists_lt_of_germs_future hP hf hfi hψ hg hp.1 hcorner hpΦ hΦ hΦψ
    (by rw [hΦp]; exact hqΦ') hΦ' hΦ'g hS hPU hc ⊤ trivial
  exact ⟨W', hlt, hW'⟩

include hP in
/-- **Past form of the target's form.** -/
theorem IsCommonSub.exists_lt_of_corresponds_past {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w) {p : e₁.N}
    (hp : p ∈ Causal.CBG.correspondingSet (W : Set e₁.N) ψ)
    (hcorner : e₁.D.Jplus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jminus ⊤ (e₁.i '' S) = {p})
    {q : e₂.N}
    {Φ : OpenPartialHomeomorph e₁.N e₂.N} (hpΦ : p ∈ Φ.source) (hΦ : e₁.B.IsIso e₂.B Φ)
    (hΦp : Φ p = q) (hΦψ : EqOn Φ ψ (Φ.source ∩ W)) {Φ' : OpenPartialHomeomorph e₂.N e₁.N}
    (hqΦ' : q ∈ Φ'.source) (hΦ' : e₂.B.IsIso e₁.B Φ')
    (hΦ'g : EqOn Φ' g (Φ'.source ∩ range f)) (hS : ConeSlicePastAt e₁.D p)
    (hPU : e₁.D.PushUp)
    (hc : ∀ x, IsCompact (e₁.D.Jplus ⊤ (e₁.i '' S) ∩ e₁.D.Jminus ⊤ {x})) :
    ∃ W' : Opens e₁.N, W < W' ∧ IsCommonSub e₁ e₂ W' := by
  obtain ⟨W', hlt, -, hW'⟩ := hW.exists_lt_of_germs_past hP hf hfi hψ hg hp.1 hcorner hpΦ hΦ hΦψ
    (by rw [hΦp]; exact hqΦ') hΦ' hΦ'g hS hPU hc ⊤ trivial
  exact ⟨W', hlt, hW'⟩

include hP in
/-- **The corollary: Thm 3.6 in contrapositive form.** At a maximal common sub-extension, no
corresponding point at its future (resp. past) corner carries a germ, an inverse germ and a cone
slice, under push-up and the compactness of record. -/
theorem IsCommonSub.no_germs_of_maximal {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}
    (hmax : Maximal (IsCommonSub e₁ e₂) W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) {g : e₂.N → e₁.N} (hg : ∀ w : W, g (f w) = w)
    (hPU : e₁.D.PushUp)
    (hc : ∀ x, IsCompact (e₁.D.Jminus ⊤ (e₁.i '' S) ∩ e₁.D.Jplus ⊤ {x}))
    (hc' : ∀ x, IsCompact (e₁.D.Jplus ⊤ (e₁.i '' S) ∩ e₁.D.Jminus ⊤ {x}))
    {p : e₁.N} (hp : p ∈ Causal.CBG.correspondingSet (W : Set e₁.N) ψ) (q : e₂.N) :
    ¬ ((e₁.D.Jminus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jplus ⊤ (e₁.i '' S) = {p} ∧
          ConeSliceFutureAt e₁.D p ∨
        e₁.D.Jplus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jminus ⊤ (e₁.i '' S) = {p} ∧
          ConeSlicePastAt e₁.D p) ∧
      ∃ (Φ : OpenPartialHomeomorph e₁.N e₂.N) (Φ' : OpenPartialHomeomorph e₂.N e₁.N),
        p ∈ Φ.source ∧ e₁.B.IsIso e₂.B Φ ∧ Φ p = q ∧ EqOn Φ ψ (Φ.source ∩ W) ∧
        q ∈ Φ'.source ∧ e₂.B.IsIso e₁.B Φ' ∧ EqOn Φ' g (Φ'.source ∩ range f)) := by
  rintro ⟨hcs, Φ, Φ', hpΦ, hΦ, hΦp, hΦψ, hqΦ', hΦ', hΦ'g⟩
  have hq' : Φ p ∈ Φ'.source := by rw [hΦp]; exact hqΦ'
  obtain ⟨W', hlt, -, hW'⟩ : ∃ W' : Opens e₁.N, W < W' ∧ W' ≤ W ⊔ ⊤ ∧ IsCommonSub e₁ e₂ W' := by
    rcases hcs with ⟨hcorner, hS⟩ | ⟨hcorner, hS⟩
    · exact hmax.1.exists_lt_of_germs_future hP hf hfi hψ hg hp.1 hcorner hpΦ hΦ hΦψ hq' hΦ' hΦ'g
        hS hPU hc ⊤ trivial
    · exact hmax.1.exists_lt_of_germs_past hP hf hfi hψ hg hp.1 hcorner hpΦ hΦ hΦψ hq' hΦ' hΦ'g
        hS hPU hc' ⊤ trivial
  exact absurd (hmax.2 hW' hlt.le) (not_le_of_gt hlt)

end ExtensionFor

end SingularChartStructure

/-! ## 5. Instances -/

section TimelikeInstance

/-- **A strictly monotone continuous open self-map of the timelike line is an abstract morphism**
(lean-causal's `timelikeLine_isEMorphism_gateArc`, for every such map). -/
theorem timelikeLine_isEMorphism_of_strictMono {φ : ℝ → ℝ} (hgm : StrictMono φ)
    (hc : Continuous φ) (ho : IsOpenMap φ) :
    Causal.IsEMorphism Causal.timelikeLine Causal.timelikeLine φ := by
  have himg : ∀ {x y : ℝ}, x ≤ y → φ '' Icc x y = Icc (φ x) (φ y) :=
    fun {x y} hxy =>
    Subset.antisymm (image_subset_iff.2 fun w hw => ⟨hgm.monotone hw.1, hgm.monotone hw.2⟩)
      (intermediate_value_Icc hxy hc.continuousOn)
  refine
    { continuousOn := hc.continuousOn
      isOpen_image := fun V _ => ho _ V.isOpen
      map_le := fun V U _ hmaps x y hxy => ?_
      map_lt := fun V U _ hmaps x y hxy => ?_
      locally := fun x _ => ⟨⊤, le_rfl, trivial, hgm.injective.injOn,
        fun V' _ U hU y _ z _ => ?_⟩ }
  · obtain ⟨hxy, hsub⟩ := Causal.timelikeLine_le.1 hxy
    refine Causal.timelikeLine_le.2 ⟨hgm.monotone hxy, ?_⟩
    rw [← himg hxy]
    rintro _ ⟨w, hw, rfl⟩
    exact hmaps (hsub hw)
  · obtain ⟨hxy, hsub⟩ := Causal.timelikeLine_lt.1 hxy
    refine Causal.timelikeLine_lt.2 ⟨hgm hxy, ?_⟩
    rw [← himg hxy.le]
    rintro _ ⟨w, hw, rfl⟩
    exact hmaps (hsub hw)
  · have hsub : y ≤ z →
        (Icc y z ⊆ (V' : Set ℝ) ↔ Icc (φ y) (φ z) ⊆ (U : Set ℝ)) :=
      fun h => by rw [hU, ← himg h, image_subset_image_iff hgm.injective]
    constructor
    · rw [Causal.timelikeLine_le, Causal.timelikeLine_le, hgm.le_iff_le]
      exact and_congr_right hsub
    · rw [Causal.timelikeLine_lt, Causal.timelikeLine_lt, hgm.lt_iff_lt]
      exact and_congr_right fun h => hsub h.le

/-- **The centre of an open interval is a Cauchy surface of it** for the timelike line: the image
of `{0}` under `x ↦ c + r · gateArc x`, an order isomorphism `ℝ ≃ ]c − r, c + r[`. -/
theorem timelikeLine_exists_isCauchySurfaceOn_Ioo (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ U : Opens ℝ, (U : Set ℝ) = Ioo (c - r) (c + r) ∧
      Causal.timelikeLine.IsCauchySurfaceOn U {c} := by
  set φ : ℝ → ℝ := fun x => c + r * Causal.gateArc x with hφ
  have hgm : StrictMono φ := fun x y h => by
    have := Causal.gateArc_strictMono h
    simp only [hφ]
    nlinarith
  have hc : Continuous φ := continuous_const.add (continuous_const.mul Causal.gateArc_continuous)
  have ho : IsOpenMap φ := by
    have h1 : IsOpenMap fun y : ℝ => c + r * y :=
      (Homeomorph.addLeft c).isOpenMap.comp (Homeomorph.mulLeft₀ r hr.ne').isOpenMap
    exact h1.comp Causal.gateArc_isOpenMap
  have hrange : Causal.gateArc '' univ = Ioo (-1) 1 := by
    rw [image_univ]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (orderIsoIooNegOneOne ℝ x).2
    · intro hy
      obtain ⟨x, hx⟩ := (orderIsoIooNegOneOne ℝ).surjective ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  have himg : φ '' univ = Ioo (c - r) (c + r) := by
    have h : φ '' univ = (fun y => c + r * y) '' (Causal.gateArc '' univ) := by
      rw [image_image]
    rw [h, hrange]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor <;> nlinarith [hy.1, hy.2]
    · intro hz
      refine ⟨(z - c) / r, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hr]; linarith [hz.1]
      · rw [div_lt_iff₀ hr]; linarith [hz.2]
      · field_simp
        ring
  let U : Opens ℝ := ⟨φ '' univ, ho _ isOpen_univ⟩
  have h0 : Causal.gateArc 0 = 0 := by
    unfold Causal.gateArc orderIsoIooNegOneOne
    simp
  have hcU := (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff
    (timelikeLine_isEMorphism_of_strictMono hgm hc ho) hgm.injective.injOn (V := ⊤) le_rfl
    (U := U) rfl (S := {0}) (subset_univ _)).1 Causal.timelikeLine_isCauchySurface_zero
  rw [image_singleton] at hcU
  have hφ0 : φ 0 = c := by simp [hφ, h0]
  rw [hφ0] at hcU
  exact ⟨U, himg, hcU⟩

/-- **Instance of the future cone slice at every point of the timelike line**: in an open
`O ⊇ ]y − ε, y + ε[`, `K = Γ = {y − ε/4}` and `N = ]y − 3ε/4, y + ε/4[`. -/
theorem timelikeLine_coneSliceFutureAt (y : ℝ) : ConeSliceFutureAt Causal.timelikeLine y := by
  intro O hyO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 O.isOpen y hyO
  have hmem : ∀ w, y - ε < w → w < y + ε → w ∈ O := fun w h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨N, hN, hNc⟩ :=
    timelikeLine_exists_isCauchySurfaceOn_Ioo (y - ε / 4) (r := ε / 2) (by positivity)
  have hzN : y - ε / 4 ∈ N := by
    rw [← SetLike.mem_coe, hN]; constructor <;> linarith
  refine ⟨{y - ε / 4}, singleton_subset_iff.2 (hmem _ (by linarith) (by linarith)), ?_,
    fun V _ hKV => ⟨N, {y - ε / 4}, ?_, ?_, singleton_subset_iff.2 hzN, hKV, hNc⟩⟩
  · rintro z hz
    rw [mem_singleton_iff] at hz
    subst hz
    refine ⟨fun h => by linarith, Causal.timelikeLine_le.2 ⟨by linarith, fun w hw => ?_⟩⟩
    exact hmem w (by linarith [hw.1]) (by linarith [hw.2])
  · rw [← SetLike.mem_coe, hN]; constructor <;> linarith
  · intro w hw
    rw [← SetLike.mem_coe, hN] at hw
    exact hmem w (by linarith [hw.1]) (by linarith [hw.2])

/-- **Instance of § 2, model-free**: on the timelike line, `U = ]−1, 1[`, `T = {0}`, `p = 1`.
Every hypothesis of `exists_isCauchySurfaceOn_sup_of_coneSliceFuture` holds (causal, `{0}`
acausal, `U` causally convex with Cauchy surface `{0}`, push-up, `Z⁻` everywhere, the corner
`J⁻(1) ∩ ∂U ∩ J⁺(0) = {1}`, `J⁺(0) = [0, ∞[` a neighbourhood of `1`, the future slice at `1`),
hence its conclusion: in every open `O ∋ 1`, `{0}` is a Cauchy surface of `U ⊔ N` for an open
`N ∋ 1` inside `O`. -/
theorem timelikeLine_enlarge_instance :
    ∃ U : Opens ℝ, (U : Set ℝ) = Ioo (-1) 1 ∧
      Causal.timelikeLine.CausallyConvexIn (U : Set ℝ) ⊤ ∧
      Causal.timelikeLine.IsCauchySurfaceOn U {0} ∧ (1 : ℝ) ∈ frontier (U : Set ℝ) ∧
      Causal.timelikeLine.Jminus ⊤ {1} ∩ frontier (U : Set ℝ) ∩
        Causal.timelikeLine.Jplus ⊤ {0} = {1} ∧
      Causal.timelikeLine.Jplus ⊤ {0} ∈ 𝓝 (1 : ℝ) ∧ ConeSliceFutureAt Causal.timelikeLine 1 ∧
      ∀ O : Opens ℝ, (1 : ℝ) ∈ O → ∃ N : Opens ℝ, (1 : ℝ) ∈ N ∧ N ≤ O ∧
        Causal.timelikeLine.IsCauchySurfaceOn (U ⊔ N) {0} := by
  obtain ⟨U, hU, hUc⟩ := timelikeLine_exists_isCauchySurfaceOn_Ioo 0 (r := 1) one_pos
  rw [zero_sub, zero_add] at hU
  have hconv : Causal.timelikeLine.CausallyConvexIn (U : Set ℝ) ⊤ := by
    refine ⟨fun _ _ => trivial, fun a ha b hb z hz => ?_⟩
    rw [Causal.Causality.mem_diamond, Causal.timelikeLine_le, Causal.timelikeLine_le] at hz
    rw [hU] at ha hb ⊢
    exact ⟨lt_of_lt_of_le ha.1 hz.1.1, lt_of_le_of_lt hz.2.1 hb.2⟩
  have hfr : frontier (U : Set ℝ) = {-1, 1} := by
    rw [hU, frontier_Ioo (by norm_num)]
  have h1 : (1 : ℝ) ∈ frontier (U : Set ℝ) := by rw [hfr]; exact Or.inr rfl
  have hcorner : Causal.timelikeLine.Jminus ⊤ {1} ∩ frontier (U : Set ℝ) ∩
      Causal.timelikeLine.Jplus ⊤ {0} = {1} := by
    rw [Causal.timelikeLine_Jminus_top_singleton, Causal.timelikeLine_Jplus_top_singleton, hfr]
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_insert_iff, mem_singleton_iff, mem_Ici]
    constructor
    · rintro ⟨⟨-, h | h⟩, h0⟩
      · subst h; norm_num at h0
      · exact h
    · rintro rfl; norm_num
  have hsep : Causal.timelikeLine.Jplus ⊤ {0} ∈ 𝓝 (1 : ℝ) := by
    rw [Causal.timelikeLine_Jplus_top_singleton]
    exact Ici_mem_nhds one_pos
  have hS := timelikeLine_coneSliceFutureAt 1
  refine ⟨U, hU, hconv, hUc, h1, hcorner, hsep, hS, fun O hO =>
    exists_isCauchySurfaceOn_sup_of_coneSliceFuture Causal.timelikeLine_isCausal
      (fun x hx y hy _ => hx.trans hy.symm) hconv
      (singleton_subset_iff.2 (by rw [hU]; constructor <;> norm_num)) hUc
      Causal.timelikeLine_pushUp Causal.timelikeLine_mem_Zminus (frontier_subset_closure h1)
      hcorner hsep hS O hO⟩

end TimelikeInstance

section StaticInstance

open SingularChartStructure SingularChartStructure.ExtensionFor

/-- The static domain, as a member of DEC-279's class (`CommonSubCorrespond` § 4). -/
local notation "𝔢₁" => adsStaticCausalStepSeq 1

/-- **Instance of § 3 at the corresponding pair of `adsStaticCommonSubStep_not_t2Space`**: the
static domain `𝔢₁` through the image `W` of the static base, `f = val`, `ψ = g = id`, and a
corresponding point `p ∈ ∂W` (regular, since `𝔢₁` has no singular point). The germs are the
identity (`Φ = Φ' = refl`, isomorphisms agreeing with `ψ`, `g`), both cone slices hold at `p`,
and the map of the enlargement exists: some open `O₀ ∋ p` is such that for every open `N ≤ O₀`
the map on `W ⊔ N` is an isometric embedding extending `val`. -/
theorem adsStaticCommonSub_germs_instance :
    ∃ p ∈ Causal.CBG.correspondingSet ((𝔢₁).isCauchy.1.rangeOpens : Set (𝔢₁).N) id,
      p ∉ (𝔢₁).B.sing ∧ ConeSliceFutureAt (𝔢₁).D p ∧ ConeSlicePastAt (𝔢₁).D p ∧
      (𝔢₁).B.IsIso (𝔢₁).B (OpenPartialHomeomorph.refl (𝔢₁).N) ∧
      ∃ O₀ : Opens (𝔢₁).N, p ∈ O₀ ∧ ∀ N : Opens (𝔢₁).N, N ≤ O₀ →
        ∃ f' : ↥((𝔢₁).isCauchy.1.rangeOpens ⊔ N) → (𝔢₁).N,
          ((𝔢₁).B.restrictOpens ((𝔢₁).isCauchy.1.rangeOpens ⊔ N)).IsIsometricEmbedding
            (𝔢₁).B f' ∧
          ∀ w : (𝔢₁).isCauchy.1.rangeOpens,
            f' ⟨w, (le_sup_left : (𝔢₁).isCauchy.1.rangeOpens ≤ _ ⊔ N) w.2⟩ = w := by
  obtain ⟨-, hf, ⟨p, hp⟩, -⟩ := adsStaticCommonSubStep_not_t2Space
  have hps : p ∉ (𝔢₁).B.sing := fun h => h
  have hD := (𝔢₁).isCauchy.2.2.1
  haveI : T2Space (𝔢₁).N := (𝔢₁).mem.1.1
  refine ⟨p, hp, hps, coneSliceFutureAt_of_notMem_sing hD hps,
    coneSlicePastAt_of_notMem_sing hD hps, isIso_refl _, ?_⟩
  exact exists_isIsometricEmbedding_sup_of_germs (𝔢₁).mem.1.2.2 hf (ψ := id) (fun _ => rfl)
    (g := id) (fun _ => rfl) hp.1.1 (Φ := OpenPartialHomeomorph.refl _) (mem_univ p)
    (isIso_refl _) (fun _ _ => rfl) (Φ' := OpenPartialHomeomorph.refl _) (mem_univ _)
    (isIso_refl _) (fun _ _ => rfl)

end StaticInstance

end GX
