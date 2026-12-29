import GX.BTZ.VirtTame

/-!
# btz § 1.3.1: the Liouville lemma, and the type of a singular point of an `𝔼_{≥0}`-manifold

Target `T-btz-curation-general` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`.** `𝔼 = 𝐌³ = Causal.Minkowski 2`, `Isom₀(𝔼) = Causal.Flat.isom 2`.

* **`btzlem:liouville`** — `BTZ_1.tex:361`: `GX.BTZType.liouville`, which is
  `GX.IsAEMorphism.eq_of_eqOn` (`GX/Singular/Atlas.lean`), for every analytical `(G,X)`; the a.e.
  morphisms are those of l.359, `GX.BTZType.isAEMorphism_iff_printed`.
* **`btzcor:manifold_exists_exactly_one`** — `BTZ_1.tex:388`: `GX.BTZType.existsUnique_hasType`,
  for every `𝔼_{≥0}`-manifold, `α` over all the reals `≥ 0`, massive cones and `α = 2π` included.
  Definitions: `GX.BTZType.HasType` (l.271), `GX.BTZType.IsEManifold` (l.273).

> A point $p$ in a singular $\mass{}$-manifold is of type $\alpha$ is there exists a neighborhood
> of $p$ which embeds by an a.e. $\mass{}$-morphism into $\mass{\alpha}$. (l.271)
>
> for $A\subset \RR_+$, we define a $\mass{A}$-manifolds as a singular $\mass{}$-manifold $M$
> such that for every $p\in \sing(M)$ has type in $A$ (l.273)
>
> Let $M \xrightarrow{f,g} N$ be two a.e. $(G,X)$-morphisms with $M$ connected. If $f$ and $g$
> agree on a non-empty open subset $\mathcal W$ of $M$, then they agree on the whole $M$. (l.361)
>
> Let $M$ be a $\mass{\geq 0}$-manifold and let $x\in \sing(M)$. There exists exactly one
> $\alpha\geq 0$ such that $x$ is locally modeled on $\mass{\alpha}$. (l.389)

The models. `𝔼_α`, `α > 0`, is `GX.MassModel α`, with the structure developed on `{r > 0}` by
`(t, r e^{iαθ/2π})` (`GX.BTZType.coneDev_eq_massDevM`), whose metric is the printed `ds_α²` of l.267
(`GX.BTZType.coneDev_pullback`); as a space it is `ℂ × ℝ` (`GX.cylHomeomorph`). `𝔼₀` is `GX.BTZE0`,
with the metric of l.268 (`GX.btzPaperDev_pullback`).

Instances: `GX.BTZType.exists_instance_cone`, `GX.BTZType.exists_instance_btzE0`.

## Hypothesis checklist

| paper | here |
|---|---|
| `(G,X)` an analytical structure, `X` Hausdorff and locally connected (l.358) | ⚠ weakened: `IsRigidAction G X` (two elements of `G` equal on a non-empty open set act in the same way); nothing on `X` |
| `M`, `N` singular `(G,X)`-manifolds: second countable, Hausdorff (l.261) | ⚠ weakened: only `N` Hausdorff, in the lemma; none of it in the corollary |
| `M` connected; `𝒲` open, non-empty | ✓ |
| `M` an `𝔼_{≥0}`-manifold (l.273) | ✓ `IsEManifold M {α \| 0 ≤ α}`: every singular point has a type `α ≥ 0`. No atlas is asked, so an `𝔼`-manifold without singular point is one; local connectedness is a consequence (`IsEManifold.locallyConnectedSpace`) |
| « type `α` », « locally modeled on `𝔼_α` » (l.271, l.389) | ✓ read with « embeds as an open subset »: `HasType α x`, SCOPE (a) |
| `x ∈ sing(M)` | ✓ needed: a regular point has every type (`GX.EGeZeroExtensions.embedsIn_of_mem_reg`) |

## SCOPE (disclosed)

* **(a)** « a neighbourhood which embeds » is an open neighbourhood, with its induced structure, and
  an a.e. `𝔼`-morphism from it into `𝔼_α` which is an **open** embedding. For topological embeddings
  that are not open the corollary fails: `GX.BTZType.half_embeds_every_model`, a boundary point of
  the half-space `{t ≥ 0}`. On a 3-manifold, as the `𝔼_{≥0}`-manifolds of the paper are (l.395,
  l.1264), the two are the same by invariance of domain (not in Lean).
* **(b)** At a singular point, « of type `α` » is `GX.HasXAType` for the library's analytic family
  `(𝔼_θ)`, `θ ≥ 0`, `θ ≠ 2π` (`GX.BTZType.hasType_iff_hasXAType`); `α = 2π` does not occur
  (`GX.BTZType.HasType.ne_two_pi`). The uniqueness is that family's (`GX.hasType_unique`,
  `GX.isAnalyticModelFamily_eFam`): `btzprop:isom`'s « `α = β` » for isomorphisms of open sets.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

namespace BTZType

universe u

open Set Filter Topology Function TopologicalSpace
open scoped Real

attribute [local instance] btzE0Structure

/-! ### The Liouville lemma -/

section Liouville

variable {G X M N : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [TopologicalSpace M]
  [TopologicalSpace N] [SingularGXStructure G X M] [SingularGXStructure G X N]

/-- The definition of l.359, word for word: `f` is an a.e. `(G,X)`-morphism iff it is continuous
and, for some `U ⊆ reg(M)` and `V ⊆ reg(N)`, open, dense and locally connected in `M` and in `N`,
it induces a `(G,X)`-morphism `U → V`. -/
theorem isAEMorphism_iff_printed {f : M → N} : IsAEMorphism G X f ↔
    Continuous f ∧ ∃ U V, IsPortly U ∧ U ⊆ Reg G X M ∧ IsPortly V ∧ V ⊆ Reg G X N ∧
      MapsTo f U V ∧ IsRegularOn G (aeAtlas G X M) (aeAtlas G X N) f U :=
  ⟨fun ⟨hc, U, V, hU, hV, hVN, hm, h⟩ => ⟨hc, U, V, hU, h.subset_support, hV, hVN, hm, h⟩,
    fun ⟨hc, U, V, hU, _, hV, hVN, hm, h⟩ => ⟨hc, U, V, hU, hV, hVN, hm, h⟩⟩

/-- **`btzlem:liouville`** (l.361–362): two a.e. `(G,X)`-morphisms `f, g : M → N`, `M` connected,
which agree on a non-empty open subset of `M` agree on the whole of `M`. For every analytical
`(G,X)` and every singular `(G,X)`-manifolds `M`, `N` (Hausdorff, l.261; used for `N` only). -/
theorem liouville [IsRigidAction G X] [ConnectedSpace M] [T2Space N] {f g : M → N}
    (hf : IsAEMorphism G X f) (hg : IsAEMorphism G X g) {W : Set M} (hW : IsOpen W)
    (hne : W.Nonempty) (h : EqOn f g W) : f = g :=
  hf.eq_of_eqOn hg hW hne h

end Liouville

/-! ### The model spaces `𝔼_α`, for every `α ≥ 0` -/

/-- The structure of the massive cone `𝔼_α` for every `α > 0`, `α = 2π` included. -/
@[reducible] noncomputable def coneStructure {α : ℝ} (h : 0 < α) :
    SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) (MassModel α) :=
  Classical.choose (exists_isMassStructure h.ne')

theorem isMassStructure_coneStructure {α : ℝ} (h : 0 < α) :
    @IsMassStructure α (coneStructure h) :=
  Classical.choose_spec (exists_isMassStructure h.ne')

/-- The developing map of `𝔼_α`, `α > 0`, in the printed cylindrical coordinates `(t, r, θ)`
(l.267): `(t, r e^{iαθ/2π})`. -/
noncomputable def coneDev (α : ℝ) (p : ℝ × ℝ × ℝ) : Causal.Minkowski 2 :=
  (p.1, WithLp.toLp 2 ![p.2.1 * Real.cos (α / (2 * π) * p.2.2),
    p.2.1 * Real.sin (α / (2 * π) * p.2.2)])

/-- It is the developing map of the library's cone at the cylinder point `(r, αθ/2π)`: `θ` goes
round once when the angle of the cylinder grows by `α`. -/
theorem coneDev_eq_massDevM {α r : ℝ} (hr : 0 < r) (t θ : ℝ) :
    coneDev α (t, r, θ) = massDevM (DInfty.posEmb ⟨(r, α / (2 * π) * θ), hr⟩, t) := by
  have key (s : ℝ) : massDevM (DInfty.posEmb ⟨(r, s), hr⟩, t) =
      (t, WithLp.toLp 2 ![r * Real.cos s, r * Real.sin s]) := by
    have h : DInfty.cplx (2 * π) (DInfty.posEmb ⟨(r, s), hr⟩) =
        (r : ℂ) * Complex.exp (((2 * π / (2 * π) * s : ℝ) : ℂ) * Complex.I) := rfl
    rw [div_self Real.two_pi_pos.ne', one_mul] at h
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [massDevM, massRepr, h, Complex.exp_re, Complex.exp_im]
  exact (key _).symm

/-- The derivative of `coneDev α`. -/
theorem hasFDerivAt_coneDev (α : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] Causal.Minkowski 2, HasFDerivAt (coneDev α) L p ∧
      ∀ h : ℝ × ℝ × ℝ, L h = (h.1, WithLp.toLp 2
        ![Real.cos (α / (2 * π) * p.2.2) * h.2.1 -
            p.2.1 * Real.sin (α / (2 * π) * p.2.2) * (α / (2 * π) * h.2.2),
          Real.sin (α / (2 * π) * p.2.2) * h.2.1 +
            p.2.1 * Real.cos (α / (2 * π) * p.2.2) * (α / (2 * π) * h.2.2)]) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => α / (2 * π) * q.2.2) ((α / (2 * π)) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    (HasFDerivAt.comp p hasFDerivAt_snd hasFDerivAt_snd).const_mul _
  have hE := ((h2.mul h3.cos).smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
    ((h2.mul h3.sin).smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)))
  refine ⟨_, (h1.prodMk hE).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_),
    fun h => Prod.ext rfl ?_⟩
  · refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [coneDev]
  · ext i; fin_cases i <;> simp <;> ring

/-- **The metric of `𝔼_α`** (l.267): the pullback of `-dt² + dx² + dy²` by the developing map is
the printed `ds_α² = -dt² + dr² + (α r/2π)² dθ²`, at every point. (For `𝔼₀`, l.268:
`GX.btzPaperDev_pullback`.) -/
theorem coneDev_pullback (α : ℝ) (p h : ℝ × ℝ × ℝ) :
    Causal.Flat.minkQ (fderiv ℝ (coneDev α) p h) =
      -h.1 ^ 2 + h.2.1 ^ 2 + (α / (2 * π) * p.2.1) ^ 2 * h.2.2 ^ 2 := by
  obtain ⟨L, hL, hLh⟩ := hasFDerivAt_coneDev α p
  rw [hL.fderiv, hLh, Causal.Flat.minkQ, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (h.2.1 ^ 2 + (α / (2 * π) * p.2.1) ^ 2 * h.2.2 ^ 2) *
    Real.sin_sq_add_cos_sq (α / (2 * π) * p.2.2)

/-- `sing(𝔼_α) = {r = 0}` for `α > 0`, `α ≠ 2π` (l.271). -/
theorem sing_cone {α : ℝ} (h : 0 < α) (h2 : α ≠ 2 * π) :
    letI := coneStructure h
    Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) (MassModel α) =
      massMk α '' {x : DInfty × ℝ | x.1 = DInfty.apex} :=
  mass_sing ⟨α, h, h2⟩

/-! ### Points locally modelled on `𝔼_α` -/

section Types

variable {G X : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]
  {M : Type*} [TopologicalSpace M] [SingularGXStructure G X M]

variable (G X) in
/-- `x` has a neighbourhood which embeds by an a.e. `(G,X)`-morphism, as an open subset, into `N`
(l.271, for `N = 𝔼_α`; an open neighbourhood `U`, with its induced structure). -/
def EmbedsIn (N : Type*) [TopologicalSpace N] [SingularGXStructure G X N] (x : M) : Prop :=
  ∃ U : Opens M, x ∈ U ∧ ∃ f : U → N, IsOpenEmbedding f ∧ IsAEMorphism G X f

variable {N : Type*} [TopologicalSpace N] [SingularGXStructure G X N]

/-- An open embedding which is an a.e. morphism maps singular points to singular points. -/
theorem mem_sing_of_isOpenEmbedding {U : Opens M} {f : U → N} (hf : IsOpenEmbedding f)
    (hfa : IsAEMorphism G X f) {x : M} (hxU : x ∈ U) (hx : x ∈ Sing G X M) :
    f ⟨x, hxU⟩ ∈ Sing G X N := by
  have h : (⟨x, hxU⟩ : U) ∈ Sing G X U := by rw [sing_opensSingular]; exact hx
  rw [← (hfa.preimage_reg_sing hf.isLocalHomeomorph).2] at h
  exact h

/-- For a singular point, the printed definition and that of an `X_α`-chart
(`RamcovGX.tex:1905`), `S_α = sing(X_α)`, agree. -/
theorem embedsIn_iff_hasXAType [LocallyConnectedSpace M] {A : Type*} {Xα : A → Type u}
    [∀ a, TopologicalSpace (Xα a)] [∀ a, LocallyConnectedSpace (Xα a)]
    [∀ a, SingularGXStructure G X (Xα a)] (a : A) {x : M} (hx : x ∈ Sing G X M) :
    EmbedsIn G X (Xα a) x ↔
      HasXAType (G := G) (X := X) (Xα := Xα) (S := fun a => Sing G X (Xα a)) a x := by
  constructor
  · rintro ⟨U, hxU, f, hf, hfa⟩
    set W : Opens M := ⟨connectedComponentIn (U : Set M) x, U.isOpen.connectedComponentIn⟩
    have hWU : W ≤ U := fun y hy => connectedComponentIn_subset _ _ hy
    have hxW : x ∈ W := mem_connectedComponentIn hxU
    have hWc : IsConnected (W : Set M) := isConnected_connectedComponentIn_iff.2 hxU
    haveI := isConnected_iff_connectedSpace.1 hWc
    set g : W → Xα a := f ∘ fun w => ⟨w, hWU w.2⟩
    have hi : IsOpenEmbedding fun w : W => (⟨w, hWU w.2⟩ : U) :=
      IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
        W.isOpen.isOpenEmbedding_subtypeVal
    have hg : IsOpenEmbedding g := hf.comp hi
    have hga : IsAEMorphism G X g := hfa.comp (isAEMorphism_opensInclusion hWU)
    exact ⟨{
      U := W
      V := ⟨range g, hg.isOpen_range⟩
      φ := hg.isEmbedding.toHomeomorph
      mem := hxW
      isConnected_V := isConnected_range hg.continuous
      isAEMorphism := isAEMorphism_of_val_comp _ hga
      mem_S := mem_sing_of_isOpenEmbedding hg hga hxW hx }⟩
  · rintro ⟨c⟩
    exact ⟨c.U, c.mem, Subtype.val ∘ c.φ,
      c.V.isOpen.isOpenEmbedding_subtypeVal.comp c.φ.isOpenEmbedding,
      (isAEMorphism_opensSingular_val c.V).comp c.isAEMorphism⟩

end Types

section Main

variable {M : Type*} [TopologicalSpace M]
  [SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) M]

/-- **A point of type `α`** (l.271), or locally modelled on `𝔼_α`, for every real `α ≥ 0`
(`α = 2π` included): it has a neighbourhood which embeds by an a.e. `𝔼`-morphism into `𝔼_α`. For
`α < 0` no point has type `α`. -/
def HasType (α : ℝ) (x : M) : Prop :=
  (α = 0 ∧ EmbedsIn (Causal.Flat.isom 2) (Causal.Minkowski 2) BTZE0 x) ∨
    ∃ h : 0 < α, letI := coneStructure h
      EmbedsIn (Causal.Flat.isom 2) (Causal.Minkowski 2) (MassModel α) x

theorem HasType.nonneg {α : ℝ} {x : M} (h : HasType α x) : 0 ≤ α := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  exacts [h.ge, h.le]

variable (M) in
/-- **`𝔼_A`-manifolds** (l.273): every singular point has a type in `A`. The paper's
`𝔼_{≥0}`-manifolds are those for `A = {α | 0 ≤ α}`. -/
def IsEManifold (A : Set ℝ) : Prop :=
  ∀ x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M, ∃ α ∈ A, HasType α x

/-- An `𝔼`-manifold with no singular point is an `𝔼_A`-manifold for every `A`. -/
theorem isEManifold_of_sing_eq_empty
    (h : Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M = ∅) (A : Set ℝ) : IsEManifold M A :=
  fun x hx => by rw [h] at hx; exact hx.elim

omit [SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) M] in
/-- A space covered by locally connected open subsets is locally connected. -/
theorem locallyConnectedSpace_of_opens
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ LocallyConnectedSpace U) : LocallyConnectedSpace M := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x s hs
  obtain ⟨U, hxU, hU⟩ := h x
  obtain ⟨V, hVs, hVo, hxV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 hU
    ⟨x, hxU⟩ (Subtype.val ⁻¹' s) (continuous_subtype_val.continuousAt.preimage_mem_nhds hs)
  exact ⟨Subtype.val '' V, image_subset_iff.2 hVs, U.isOpen.isOpenMap_subtype_val V hVo,
    ⟨_, hxV, rfl⟩, hVc.image _ continuous_subtype_val.continuousOn⟩

/-- An `𝔼_A`-manifold is locally connected (the paper asks it nowhere, l.261). -/
theorem IsEManifold.locallyConnectedSpace {A : Set ℝ} (hM : IsEManifold M A) :
    LocallyConnectedSpace M := by
  refine locallyConnectedSpace_of_opens fun x => ?_
  by_cases hx : x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M
  · obtain ⟨α, -, ⟨-, U, hxU, f, hf, -⟩ | ⟨h, U, hxU, f, hf, -⟩⟩ := hM x hx
    · exact ⟨U, hxU, hf.locallyConnectedSpace⟩
    · haveI := (mass_instances h.ne').2.1
      exact ⟨U, hxU, hf.locallyConnectedSpace⟩
  · obtain ⟨e, -, hxe⟩ := mem_support.1 (not_not.1 hx)
    exact ⟨⟨e.source, e.open_source⟩, hxe, e.isOpenEmbedding_restrict.locallyConnectedSpace⟩

/-- The angle of an index of the library's family `(𝔼_θ)`, `GX.eFam`. -/
def angle : EIdx → ℝ
  | none => 0
  | some θ => θ.1

/-- At a singular point, « of type `α` » is « of type `α` » for the library's analytic family
`(𝔼_θ)`, `θ ≥ 0`, `θ ≠ 2π`; in particular the type is not `2π`. -/
theorem hasType_iff_hasXAType [LocallyConnectedSpace M] {α : ℝ} {x : M}
    (hx : x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M) :
    HasType α x ↔ ∃ a : EIdx, angle a = α ∧ HasXAType (G := Causal.Flat.isom 2)
      (X := Causal.Minkowski 2) (Xα := eFam) (S := eFamS) a x := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h, he⟩)
    · exact ⟨none, rfl, (embedsIn_iff_hasXAType (Xα := eFam) none hx).1 h⟩
    · by_cases h2 : α = 2 * π
      · subst h2
        obtain ⟨U, hxU, f, hf, hfa⟩ := he
        letI := coneStructure h
        have := mem_sing_of_isOpenEmbedding hf hfa hxU hx
        rw [mass_two_pi_sing_eq_empty (isMassStructure_coneStructure h)] at this
        exact this.elim
      · exact ⟨some ⟨α, h, h2⟩, rfl,
          (embedsIn_iff_hasXAType (Xα := eFam) (some ⟨α, h, h2⟩) hx).1 he⟩
  · rintro ⟨_ | θ, rfl, h⟩
    · exact Or.inl ⟨rfl, (embedsIn_iff_hasXAType (Xα := eFam) none hx).2 h⟩
    · exact Or.inr ⟨θ.2.1, (embedsIn_iff_hasXAType (Xα := eFam) (some θ) hx).2 h⟩

/-- A singular point does not have type `2π`: `𝔼_{2π} = 𝔼` is regular. -/
theorem HasType.ne_two_pi [LocallyConnectedSpace M] {α : ℝ} {x : M} (h : HasType α x)
    (hx : x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M) : α ≠ 2 * π := by
  obtain ⟨_ | θ, rfl, -⟩ := (hasType_iff_hasXAType hx).1 h
  exacts [Real.two_pi_pos.ne, θ.2.2]

/-- A singular point has at most one type (l.271–272). -/
theorem HasType.unique [LocallyConnectedSpace M] {α β : ℝ} {x : M}
    (hx : x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M) (h : HasType α x)
    (h' : HasType β x) : α = β := by
  obtain ⟨a, rfl, ha⟩ := (hasType_iff_hasXAType hx).1 h
  obtain ⟨b, rfl, hb⟩ := (hasType_iff_hasXAType hx).1 h'
  rw [hasType_unique isAnalyticModelFamily_eFam ha hb]

/-- **`btzcor:manifold_exists_exactly_one`** (l.388–390): let `M` be an `𝔼_{≥0}`-manifold and
`x ∈ sing(M)`; there exists exactly one `α ≥ 0` such that `x` is locally modelled on `𝔼_α`. -/
theorem existsUnique_hasType (hM : IsEManifold M {α | 0 ≤ α}) {x : M}
    (hx : x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) M) :
    ∃! α : ℝ, 0 ≤ α ∧ HasType α x := by
  haveI := hM.locallyConnectedSpace
  obtain ⟨α, hα, h⟩ := hM x hx
  exact ⟨α, ⟨hα, h⟩, fun β hβ => hβ.2.unique hx h⟩

end Main

/-! ### Instances -/

section Instances

/-- Every point of `𝔼_α`, `α > 0`, has type `α`; so `𝔼_α` is an `𝔼_{α}`-manifold. -/
theorem hasType_cone {α : ℝ} (h : 0 < α) (x : MassModel α) :
    letI := coneStructure h
    HasType α x :=
  letI := coneStructure h
  Or.inr ⟨h, ⊤, trivial, Subtype.val, (⊤ : Opens (MassModel α)).isOpen.isOpenEmbedding_subtypeVal,
    isAEMorphism_opensSingular_val _⟩

/-- Every point of `𝔼₀` has type `0`. -/
theorem hasType_btzE0 (x : BTZE0) : HasType 0 x :=
  Or.inl ⟨rfl, ⊤, trivial, Subtype.val, (⊤ : Opens BTZE0).isOpen.isOpenEmbedding_subtypeVal,
    isAEMorphism_opensSingular_val _⟩

/-- Every hypothesis at once, `α > 0`, `α ≠ 2π`: `𝔼_α` is an `𝔼_{≥0}`-manifold with a singular
point, and `α` is its one type. -/
theorem exists_instance_cone {α : ℝ} (h : 0 < α) (h2 : α ≠ 2 * π) :
    letI := coneStructure h
    IsEManifold (MassModel α) {β | 0 ≤ β} ∧
      ∃ x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) (MassModel α),
        ∀ β, HasType β x ↔ β = α := by
  letI := coneStructure h
  haveI := (mass_instances h.ne').2.1
  refine ⟨fun x _ => ⟨α, h.le, hasType_cone h x⟩, massMk α (DInfty.apex, 0), ?_, fun β => ?_⟩
  · rw [sing_cone h h2]; exact ⟨_, rfl, rfl⟩
  · refine ⟨fun hβ => hβ.unique ?_ (hasType_cone h _), ?_⟩
    · rw [sing_cone h h2]; exact ⟨_, rfl, rfl⟩
    · rintro rfl; exact hasType_cone h _

/-- The same for `𝔼₀`. -/
theorem exists_instance_btzE0 : IsEManifold BTZE0 {β | 0 ≤ β} ∧
    ∃ x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) BTZE0, ∀ β, HasType β x ↔ β = 0 := by
  obtain ⟨x, hx⟩ := btzE0_sing_nonempty
  exact ⟨fun x _ => ⟨0, le_refl (0 : ℝ), hasType_btzE0 x⟩, x, hx, fun β =>
    ⟨fun hβ => hβ.unique hx (hasType_btzE0 x), fun hβ => hβ ▸ hasType_btzE0 x⟩⟩

end Instances

/-! ### « Embeds » is « embeds as an open subset » -/

section Boundary

/-- The half-space `{t ≥ 0}` of `𝔼`. -/
abbrev Half : Type := {v : Causal.Minkowski 2 // 0 ≤ v.1}

/-- The atlas of `𝔼` whose one chart is the identity. -/
def idAtlas : Set (OpenPartialHomeomorph (Causal.Minkowski 2) (Causal.Minkowski 2)) :=
  {OpenPartialHomeomorph.refl _}

theorem support_idAtlas : support idAtlas = univ := by simp [support, idAtlas]

theorem isAEAtlas_idAtlas : IsAEAtlas (Causal.Flat.isom 2) idAtlas := by
  refine ⟨?_, by rw [support_idAtlas]; exact isPortly_univ⟩
  rintro e rfl e' rfl x -
  exact ⟨1, fun y _ => (one_smul _ _).symm⟩

/-- `{t > 0}` is dense and locally connected in `{t ≥ 0}`. -/
theorem isPortly_interior_half : IsPortly {v : Half | 0 < v.1.1} := by
  have ho : IsOpen {v : Half | 0 < v.1.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  rw [← isSkeletal_compl_iff]
  refine isSkeletal_of_local ho.isClosed_compl fun x O hO => ?_
  rw [compl_compl]
  obtain ⟨O', hO', hOO'⟩ := mem_nhds_subtype _ _ _ |>.1 hO
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO'
  have hr2 : 0 < r / 2 := half_pos hr
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, Metric.isOpen_ball.preimage continuous_subtype_val,
    Metric.mem_ball_self hr, fun y hy => hOO' (hrO hy),
    ⟨⟨(x.1.1 + r / 2, x.1.2), add_nonneg x.2 hr2.le⟩, ?_, add_pos_of_nonneg_of_pos x.2 hr2⟩, ?_⟩
  · show dist _ x.1 < r
    rw [Prod.dist_eq]
    simp [abs_of_pos hr, hr]
  · have hi : IsInducing (Subtype.val : Half → Causal.Minkowski 2) := IsInducing.subtypeVal
    rw [← hi.isPreconnected_image]
    have : (Subtype.val '' (Subtype.val ⁻¹' Metric.ball x.1 r ∩ {v : Half | 0 < v.1.1})) =
        Metric.ball x.1 r ∩ {v : Causal.Minkowski 2 | 0 < v.1} := by
      ext v
      constructor
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨v, le_of_lt h2⟩, ⟨h1, h2⟩, rfl⟩
    rw [this]
    exact ((convex_ball _ _).inter
      (convex_halfSpace_gt (LinearMap.fst ℝ ℝ _).isLinear 0)).isPreconnected

/-- `{t ≥ 0}` is locally connected (and Hausdorff, second countable, as a subset of `𝔼`). -/
theorem half_locallyConnectedSpace : LocallyConnectedSpace Half := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x O hO
  obtain ⟨O', hO', hOO'⟩ := mem_nhds_subtype _ _ _ |>.1 hO
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO'
  have hi : IsInducing (Subtype.val : Half → Causal.Minkowski 2) := IsInducing.subtypeVal
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, fun y hy => hOO' (hrO hy),
    Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hr,
    ⟨x, Metric.mem_ball_self hr⟩, ?_⟩
  rw [← hi.isPreconnected_image]
  have : (Subtype.val '' (Subtype.val ⁻¹' Metric.ball x.1 r : Set Half)) =
      {v : Causal.Minkowski 2 | 0 ≤ v.1} ∩ Metric.ball x.1 r := by
    ext v
    constructor
    · rintro ⟨w, h, rfl⟩; exact ⟨w.2, h⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨v, h1⟩, h2, rfl⟩
  rw [this]
  have hc : Convex ℝ {v : Causal.Minkowski 2 | 0 ≤ v.1} :=
    convex_halfSpace_ge (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).isLinear 0
  exact (hc.inter (convex_ball x.1 r)).isPreconnected

/-- The structure of `𝔼`, pulled back to `{t ≥ 0}`; the inclusion is an a.e. `𝔼`-morphism. -/
theorem halfAtlas_spec :
    IsMaximalAEAtlas (Causal.Flat.isom 2)
        (aePullback (Causal.Flat.isom 2) idAtlas (Subtype.val : Half → Causal.Minkowski 2)) ∧
      IsAEMorphismOf (Causal.Flat.isom 2)
        (aePullback (Causal.Flat.isom 2) idAtlas (Subtype.val : Half → Causal.Minkowski 2))
        idAtlas Subtype.val := by
  have ho : IsOpen {v : Causal.Minkowski 2 | 0 < v.1} := isOpen_lt continuous_const continuous_fst
  refine aePullback_spec_of_isAELocalHomeomorph isAEAtlas_idAtlas continuous_subtype_val
    ⟨_, univ, isPortly_interior_half, isPortly_univ, by rw [support_idAtlas], fun _ _ => trivial,
      ?_⟩
  refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
  have hsub : {v : Causal.Minkowski 2 | 0 < v.1} ⊆ {v | 0 ≤ v.1} := fun v hv =>
    le_of_lt (show 0 < v.1 from hv)
  have hint : IsOpenEmbedding (Subtype.val :
      ((⟨_, isPortly_interior_half.isOpen⟩ : Opens Half)) → Half) :=
    isPortly_interior_half.isOpen.isOpenEmbedding_subtypeVal
  have hcomp : IsOpenEmbedding (fun w : ((⟨_, isPortly_interior_half.isOpen⟩ : Opens Half)) =>
      (w.1.1 : Causal.Minkowski 2)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert ho using 1
    ext v
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨⟨v, hsub hv⟩, hv⟩, rfl⟩⟩
  haveI : Nonempty ((⟨_, isPortly_interior_half.isOpen⟩ : Opens Half)) := ⟨⟨x, hx⟩⟩
  refine ⟨(hint.toOpenPartialHomeomorph _).symm.trans (hcomp.toOpenPartialHomeomorph _), ?_, ?_⟩
  · simpa using hx
  · intro y hy
    have hy' : 0 < y.1.1 := by simpa using hy
    have : (hint.toOpenPartialHomeomorph _).symm y = ⟨y, hy'⟩ :=
      (hint.toOpenPartialHomeomorph _).left_inv (x := ⟨y, hy'⟩) trivial
    simp [this]

/-- The half-space `{t ≥ 0}` as a singular `𝔼`-manifold: the structure of `𝔼` on `{t > 0}`. -/
@[reducible] noncomputable def halfStructure :
    SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) Half :=
  ⟨_, halfAtlas_spec.1⟩

attribute [local instance] halfStructure half_locallyConnectedSpace

/-- The points of `{t = 0}` are singular. -/
theorem mem_sing_half {x : Half} (hx : x.1.1 = 0) :
    x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) Half := by
  intro hreg
  have hxR : x ∈ regLocusOf (Causal.Flat.isom 2)
      (aePullback (Causal.Flat.isom 2) idAtlas (Subtype.val : Half → Causal.Minkowski 2)) idAtlas
      Subtype.val := by
    rw [halfAtlas_spec.2.regLocusOf_eq halfAtlas_spec.1.1 isAEAtlas_idAtlas]
    exact ⟨hreg, by rw [mem_preimage, support_idAtlas]; trivial⟩
  have hloc := (isRegularOn_regLocusOf (G := Causal.Flat.isom 2) _ _ _).isLocalHomeomorphOn x hxR
  obtain ⟨e, hxe, he⟩ := hloc
  have h1 : range (Subtype.val : Half → Causal.Minkowski 2) ∈ 𝓝 (x.1) := by
    refine mem_of_superset (e.open_target.mem_nhds (?_ : x.1 ∈ e.target)) fun v hv =>
      ⟨e.symm v, ?_⟩
    · rw [he]; exact e.map_source hxe
    · rw [he]; exact e.right_inv hv
  have hc : ContinuousAt (fun s : ℝ => ((s, x.1.2) : Causal.Minkowski 2)) x.1.1 :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds h1)
  have hm : x.1.1 - ε / 2 ∈ Metric.ball x.1.1 ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x.1.1 - ε / 2 - x.1.1 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨w, hw⟩ := hεs hm
  have h2 : 0 ≤ x.1.1 - ε / 2 := by
    have := w.2; rw [hw] at this; exact this
  rw [hx] at h2
  linarith

/-- Every point of the half-space has an open neighbourhood with an a.e. `𝔼`-morphism into `N`
which is a topological embedding, for every singular `𝔼`-manifold `N` with a regular point. -/
theorem half_embeds {N : Type*} [TopologicalSpace N]
    [SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) N]
    (hN : (Reg (Causal.Flat.isom 2) (Causal.Minkowski 2) N).Nonempty) (x : Half) :
    ∃ U : Opens Half, x ∈ U ∧ ∃ f : U → N, IsEmbedding f ∧
      IsAEMorphism (Causal.Flat.isom 2) (Causal.Minkowski 2) f := by
  obtain ⟨y, hy⟩ := hN
  obtain ⟨c, hc, hyc⟩ := mem_support.1 hy
  obtain ⟨g, hg⟩ : ∃ g : Causal.Flat.isom 2, g • x.1 = c y :=
    ⟨Causal.Flat.isomTrans (c y - x.1), sub_add_cancel (c y) x.1⟩
  have hO : IsOpen {v : Half | g • v.1 ∈ c.target} :=
    c.open_target.preimage ((continuous_const_smul g).comp continuous_subtype_val)
  set U : Opens Half := ⟨_, hO⟩
  have hxU : x ∈ U := by
    show g • x.1 ∈ c.target
    rw [hg]; exact c.map_source hyc
  set f : U → N := fun u => c.symm (g • u.1.1)
  have hfs (u : U) : f u ∈ c.source := c.map_target u.2
  have hcf (u : U) : c (f u) = g • u.1.1 := c.right_inv u.2
  have hfc : Continuous f := c.continuousOn_symm.comp_continuous
    ((continuous_const_smul g).comp (continuous_subtype_val.comp continuous_subtype_val))
    fun u => u.2
  have hemb : IsEmbedding f := by
    refine ⟨isInducing_iff_nhds.2 fun u => le_antisymm (hfc.tendsto u).le_comap ?_, ?_⟩
    · have h3 : (fun u : U => g • u.1.1) = c ∘ f := funext fun u => (hcf u).symm
      have h1 : IsInducing (c ∘ f) := h3 ▸
        ((Homeomorph.smul g).isInducing.comp IsInducing.subtypeVal).comp IsInducing.subtypeVal
      rw [h1.nhds_eq_comap, ← comap_comap]
      exact comap_mono (c.continuousAt (hfs u)).tendsto.le_comap
    · intro u v huv
      have := congrArg c huv
      rw [hcf, hcf] at this
      exact Subtype.ext (Subtype.ext (MulAction.injective g this))
  refine ⟨U, hxU, f, hemb, ?_⟩
  have hAN := (isMaximalAEAtlas_aeAtlas (Causal.Flat.isom 2) (Causal.Minkowski 2) N).1
  have hAU := (isMaximalAEAtlas_aeAtlas (Causal.Flat.isom 2) (Causal.Minkowski 2) U).1
  have hUval : IsAEMorphismOf (Causal.Flat.isom 2)
      (aeAtlas (Causal.Flat.isom 2) (Causal.Minkowski 2) U) idAtlas
      (fun u : U => (u.1.1 : Causal.Minkowski 2)) :=
    IsAEMorphismOf.comp halfAtlas_spec.2 (isAEMorphism_opensSingular_val U)
  obtain ⟨-, R, hR, hreg⟩ := (isAEMorphismOf_iff isAEAtlas_idAtlas).1 hUval
  refine (isAEMorphismOf_iff hAN).2 ⟨hfc, R, hR, IsRegularOn.of_exists hAU.1 hAN.1 hreg.isOpen
    hreg.subset_support (fun u _ => mem_support.2 ⟨c, hc, hfs u⟩) hfc.continuousOn
    fun u hu => ?_⟩
  obtain ⟨e, he, hue⟩ := mem_support.1 (hreg.subset_support hu)
  obtain ⟨h, hh⟩ := hreg.exists_smul_eq u hu e he _ rfl hue trivial
  refine ⟨e, he, c, hc, hue, hfs u, g * h, ?_⟩
  filter_upwards [hh] with v hv
  rw [hcf, mul_smul, ← hv]
  rfl

/-- **Why « embeds » (l.271) is « embeds as an open subset ».** The half-space `{t ≥ 0}` is a
singular `𝔼`-manifold in the sense of l.261–262. A point of `{t = 0}` is singular, and for every
`α ≥ 0` it has an open neighbourhood with an a.e. `𝔼`-morphism into `𝔼_α` which is a topological
embedding. (It is not open, by hand.) By `half_embeds` every point of the half-space has such
neighbourhoods: with « embeds » read so, it would be an `𝔼_{≥0}`-manifold with singular points of
every type. -/
theorem half_embeds_every_model {x : Half} (hx : x.1.1 = 0) :
    x ∈ Sing (Causal.Flat.isom 2) (Causal.Minkowski 2) Half ∧
    (∃ U : Opens Half, x ∈ U ∧ ∃ f : U → BTZE0, IsEmbedding f ∧
      IsAEMorphism (Causal.Flat.isom 2) (Causal.Minkowski 2) f) ∧
    ∀ (α : ℝ) (h : 0 < α), letI := coneStructure h
      ∃ U : Opens Half, x ∈ U ∧ ∃ f : U → MassModel α, IsEmbedding f ∧
        IsAEMorphism (Causal.Flat.isom 2) (Causal.Minkowski 2) f := by
  refine ⟨mem_sing_half hx, half_embeds ?_ x, fun α h => ?_⟩
  · exact (isPortly_reg _ _ BTZE0).dense.nonempty
  · letI := coneStructure h
    haveI := (mass_instances h.ne').2.2.2
    exact half_embeds (isPortly_reg _ _ (MassModel α)).dense.nonempty x

end Boundary

end BTZType

end GX
