import GX.BBS.ChronalNeighbours
import GX.Lorentz.LineInextensible
import Causal.CorrespondingPoints
import Causal.CBG.FromModel

/-!
# BBS § 6.5, toward `bbsprop:extension2`: at a corresponding pair of boundary points, the two points have the same type (singular or regular), and a singular one has a segment of its line below it inside the open set

Target `T-bbs-s6-corr-type-agree` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N37 § 4, on N36 § 4 and N35; DEC-213, DEC-214, DEC-283). Paper `bbs`,
no ledger label of its own, so **nothing is marked**. Imports the strict `GX.BBS.ChronalNeighbours`
and `GX.Lorentz.LineInextensible`, and lean-causal's `Causal.CorrespondingPoints` and
`Causal.CBG.FromModel` (DEC-33). **0 `sorry`**, standard axioms only.

> Model-free core. Let `Ψ` be an isomorphism on `U`, with `ψ = Ψ` there, so that `Ψ` maps
> `sing` to `sing` on `U` by the first clause of `IsIso`. Assume `IsCorrPair` and
> `Corresponds U ψ p q`, with the hypotheses of `germ_tendsto_of_corresponds` for the inverse pair
> `(V, g)` at `(q, p)`.
> - If `q ∈ closure (B.sing ∩ D.Iminus ⊤ {q})`, then the singular points of `V` near `q`, below
>   `q`, are images of singular points of `U` (`Ψ.symm`). Those preimages tend to `p`, and
>   `A.sing` is closed […], so `p ∈ A.sing`.
> - The same holds with the roles exchanged.
>
> At κ = −1, for particle structures, the accumulation hypothesis at a singular `q` is the chronal
> line below `q`. […] Hence: at a corresponding pair, `p` is singular iff `q` is. […] It also
> provides the segment of the line below `p` inside `U` that § 3 uses.
> (`papers/bbs/NOTES-3+1.md`, N37 § 4, [r])

## Main declarations

* **(i) The model-free core.** `GX.mem_of_tendsto_Iminus_of_mem_closure` (the filter argument: a
  map tending to `p` along `𝓝[V ∩ I⁻(q)] q`, carrying a set `S_B` into a closed `S_A`, with `q`
  adherent to `S_B ∩ I⁻(q) ∩ V`, gives `p ∈ S_A`); at a corresponding pair, for **any** closed
  sets matched by `ψ` on `U` (or `g` on `V`): `GX.corrPair_mem_left_of_mem_closure` (accumulation at
  `q` gives `p ∈ S_A`, through `germ_tendsto_of_corresponds` for `IsCorrPair.symm`) and its twin
  `GX.corrPair_mem_right_of_mem_closure`. For singular `(G, X)`-structures, every `G`, `X`:
  `GX.SingularChartStructure.IsIso.corrPair_mem_sing_left` and `…_right` (the target's (i):
  `Ψ` an isomorphism with `U ⊆ Ψ.source`, `ψ = Ψ` on `U`).
* **(ii) The accumulation at a singular point, κ = −1.** `GX.Iminus_inter_Jplus_subset_of_causallyConvexIn`
  (model-free: `I⁻(q) ∩ J⁺(T) ⊆ V` for `V` causally convex, `T ⊆ V`, `q ∈ closure V`; neither
  push-up nor `Z⁻` nor first countability);
  `GX.SingularChartStructure.IsParticleStructure.exists_segment_below` (through every singular `x`
  and inside every neighbourhood of `x`, a chronal segment of singular points ending at `x`, the
  inverse line chart `σ` of the chosen vertex reading), `…mem_closure_sing_inter_Iminus`,
  `…exists_segment_below_inter` and `…mem_closure_sing_inter_Iminus_inter` (the target's (ii):
  the segment lies in `V ∩ I⁻(q)` off its end).
* **(iii) Type agreement.** `GX.SingularChartStructure.IsIso.corrPair_mem_sing_iff`: at a
  corresponding pair of particle structures (κ = −1), `p ∈ A₁.sing ↔ q ∈ A₂.sing`;
  `GX.SingularChartStructure.IsParticleStructure.corrPair_exists_segment_below`: a singular `p` has
  a segment of its line below it inside `U`.
* **Instances.** `GX.timelikeLine_corrType_instance` ((i) at lean-causal's `timelikeLine`,
  `U = V = ]−∞, 1[`, `ψ = g = id`, `p = q = 1`, `S_A = S_B = [0, ∞[`, every hypothesis
  of the core discharged); `GX.exists_particle_segment_below_instance` ((ii) at the local model
  `e(𝔢(L))` of a time-like line, `V = ⊤`, `T = univ`).

## Hypothesis checklist (the target's three clauses)

| target | here |
|---|---|
| (i) `Ψ` isomorphism, `U ⊆ Ψ.source`, `ψ = Ψ` on `U` | ✓ carried (`IsIso` forms); ⚠ weakened in the core: only the matching of two closed sets on `U` |
| (i) `IsCorrPair C D U V ψ g`, `Corresponds U ψ p q` | ✓ carried |
| (i) the hypotheses of `germ_tendsto_of_corresponds` for the inverse pair at `(q, p)` | ✓ carried, verbatim |
| (i) `q ∈ closure (B.sing ∩ D.Iminus ⊤ {q} ∩ V)` ⇒ `p ∈ A.sing`, and the twin | ✓ |
| (ii) κ = −1, `B` particle, `D.toPrecausality = B.precausality` | ✓ carried |
| (ii) `D.PushUp` | ⚠ weakened: not used (`I⁻(q) ∩ J⁺(T) ⊆ V` from convexity directly) |
| (ii) `T ⊆ V`, `D.Jplus ⊤ T ∈ 𝓝 q`, `V` causally convex | ✓ carried |
| (ii) `q ∈ closure V` | ⚠ strengthened (necessary; implied by the correspondence, discharged so in (iii)) |
| (iii) particle structures, a corresponding pair | ✓ carried, with the inputs of `germ_tendsto_of_corresponds` both ways; `Z⁻` at `p`, `q` discharged (`IsParticleStructure.mem_Zminus_inter_Zplus`) |

## SCOPE (disclosed)

* **(a) No label.** The target is a research step of N37 § 4; the file marks nothing.
* **(b) The (iii) instance is not given.** The type agreement asks global hyperbolicity and the
  Tarentin property of `C` and `D` (inputs of `germ_tendsto_of_corresponds`); no strict
  declaration supplies them for a particle-structure causality (`adsParticleCausality` of
  `e(𝔢(L))` or of an extension). The core (i) is instanced at `timelikeLine`, and (ii) at the
  local model, separately.
* **(c) The core is stated for closed sets.** Only the first clause of `IsIso` (sing to sing on
  `U`) is used; the chart clause is not.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

/-! ## 1. The model-free core -/

section ModelFree

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **The filter argument of the core**: if `g` tends to `p` along `𝓝[V ∩ I⁻(q)] q`, carries
`S_B ∩ V` into the closed `S_A`, and `q` is adherent to `S_B ∩ I⁻(q) ∩ V`, then `p ∈ S_A`. -/
theorem mem_of_tendsto_Iminus_of_mem_closure {D : Causal.Causality N} {V : Set N} {g : N → M}
    {p : M} {q : N} {SA : Set M} {SB : Set N} (hSA : IsClosed SA)
    (hg : Tendsto g (𝓝[V ∩ D.Iminus ⊤ {q}] q) (𝓝 p)) (hmaps : MapsTo g (SB ∩ V) SA)
    (hacc : q ∈ closure (SB ∩ D.Iminus ⊤ {q} ∩ V)) : p ∈ SA := by
  have hle : 𝓝[SB ∩ D.Iminus ⊤ {q} ∩ V] q ≤ 𝓝[V ∩ D.Iminus ⊤ {q}] q :=
    nhdsWithin_mono _ fun y hy => ⟨hy.2, hy.1.2⟩
  haveI : NeBot (𝓝[SB ∩ D.Iminus ⊤ {q} ∩ V] q) := mem_closure_iff_nhdsWithin_neBot.1 hacc
  exact hSA.mem_of_tendsto (hg.mono_left hle)
    (eventually_nhdsWithin_of_forall fun y hy => hmaps ⟨hy.1.1, hy.2⟩)

variable {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M} {V : Opens N}
  {ψ : M → N} {g : N → M} {p : M} {q : N}

/-- **(i), accumulation at `q` gives `p ∈ S_A`**: at a corresponding pair, under the hypotheses of
`germ_tendsto_of_corresponds` for the inverse pair `(V, g)` at `(q, p)`, for closed `S_A` and any
`S_B` with `g (S_B ∩ V) ⊆ S_A`. -/
theorem corrPair_mem_left_of_mem_closure (hcorr : Causal.CBG.IsCorrPair C D U V ψ g)
    (hcvU : C.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.CausallyConvexIn (V : Set N) ⊤)
    [T2Space M] (hGC : C.GloballyHyperbolic) (hTC : C.Tarentin)
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {S : Set M} (hSU : S ⊆ U) (hsep : C.Jplus ⊤ S ∈ 𝓝 p)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q) {SA : Set M} {SB : Set N}
    (hSA : IsClosed SA) (hmaps : MapsTo g (SB ∩ V) SA)
    (hacc : q ∈ closure (SB ∩ D.Iminus ⊤ {q} ∩ V)) : p ∈ SA := by
  exact mem_of_tendsto_Iminus_of_mem_closure hSA
    (Causal.CBG.germ_tendsto_of_corresponds hcorr.symm hcvV hcvU hGC hTC hZq hZp hPD hPC hclD hclC
      hSU hsep (hcorr.corresponds_symm hc)) hmaps hacc

/-- **(i), the twin**: accumulation at `p` gives `q ∈ S_B`, under the hypotheses of
`germ_tendsto_of_corresponds` for `(U, ψ)` at `(p, q)`. -/
theorem corrPair_mem_right_of_mem_closure (hcorr : Causal.CBG.IsCorrPair C D U V ψ g)
    (hcvU : C.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.CausallyConvexIn (V : Set N) ⊤)
    [T2Space N] (hGD : D.GloballyHyperbolic) (hTD : D.Tarentin)
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {T : Set N} (hTV : T ⊆ V) (hsep : D.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q) {SA : Set M} {SB : Set N}
    (hSB : IsClosed SB) (hmaps : MapsTo ψ (SA ∩ U) SB)
    (hacc : p ∈ closure (SA ∩ C.Iminus ⊤ {p} ∩ U)) : q ∈ SB := by
  exact mem_of_tendsto_Iminus_of_mem_closure hSB
    (Causal.CBG.germ_tendsto_of_corresponds hcorr hcvU hcvV hGD hTD hZp hZq hPC hPD hclC hclD
      hTV hsep hc) hmaps hacc

/-- **`I⁻(q) ∩ J⁺(T) ⊆ V`** for `V` causally convex in `M`, `T ⊆ V` and `q ∈ closure V`: the
chronological past of `q` is open, so it reaches `V` above any of its points. -/
theorem Iminus_inter_Jplus_subset_of_causallyConvexIn {V : Set N}
    (hcv : D.CausallyConvexIn V ⊤) {T : Set N} (hTV : T ⊆ V) (hq : q ∈ closure V) :
    D.Iminus ⊤ {q} ∩ D.Jplus ⊤ T ⊆ V := by
  rintro y ⟨hy, σ, hσ, hσy⟩
  have hy' : D.lt ⊤ y q := by simpa using hy
  obtain ⟨v, hv, hvV⟩ := mem_closure_iff_nhds.1 hq _ ((D.isOpen_lt_right ⊤ y).mem_nhds hy')
  exact hcv.2 σ (hTV hσ) v hvV (Causal.Causality.mem_diamond.2 ⟨hσy, D.le_of_lt hv⟩)

end ModelFree

/-! ## 2. Singular `(G, X)`-structures: the target's (i) -/

section Structures

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularChartStructure G X M} {B : SingularChartStructure G X N}
  {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M} {V : Opens N}
  {ψ : M → N} {g : N → M} {p : M} {q : N} {Ψ : OpenPartialHomeomorph M N}

namespace SingularChartStructure.IsIso

/-- `g` carries the singular points of `V` to singular points (of `U`). -/
theorem corrPair_mapsTo_sing_inv (hΨ : A.IsIso B Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source)
    (hψ : EqOn ψ Ψ U) (hcorr : Causal.CBG.IsCorrPair C D U V ψ g) :
    MapsTo g (B.sing ∩ V) A.sing := by
  rintro y ⟨hy, hyV⟩
  have hgU : g y ∈ U := hcorr.mapsTo_inv hyV
  refine (hΨ.1 _ (hUΨ hgU)).1 ?_
  rw [← hψ hgU, hcorr.rightInvOn hyV]
  exact hy

/-- `ψ` carries the singular points of `U` to singular points. -/
theorem corrPair_mapsTo_sing (hΨ : A.IsIso B Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source)
    (hψ : EqOn ψ Ψ U) : MapsTo ψ (A.sing ∩ U) B.sing := by
  rintro x ⟨hx, hxU⟩
  rw [hψ hxU]
  exact (hΨ.1 x (hUΨ hxU)).2 hx

/-- **The target's (i)**: `Ψ` an isomorphism with `U ⊆ Ψ.source`, `ψ = Ψ` on `U`; at a
corresponding pair, under the hypotheses of `germ_tendsto_of_corresponds` for the inverse pair at
`(q, p)`, if singular points of `V` below `q` accumulate at `q`, then `p` is singular. -/
theorem corrPair_mem_sing_left (hΨ : A.IsIso B Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source)
    (hψ : EqOn ψ Ψ U) (hcorr : Causal.CBG.IsCorrPair C D U V ψ g)
    (hcvU : C.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.CausallyConvexIn (V : Set N) ⊤)
    [T2Space M] (hGC : C.GloballyHyperbolic) (hTC : C.Tarentin)
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {S : Set M} (hSU : S ⊆ U) (hsep : C.Jplus ⊤ S ∈ 𝓝 p)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (hacc : q ∈ closure (B.sing ∩ D.Iminus ⊤ {q} ∩ V)) : p ∈ A.sing := by
  exact corrPair_mem_left_of_mem_closure hcorr hcvU hcvV hGC hTC hZp hZq hPC hPD hclC hclD hSU
    hsep hc A.isClosed_sing (corrPair_mapsTo_sing_inv hΨ hUΨ hψ hcorr) hacc

/-- **The target's (i), the twin**: the roles exchanged. -/
theorem corrPair_mem_sing_right (hΨ : A.IsIso B Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source)
    (hψ : EqOn ψ Ψ U) (hcorr : Causal.CBG.IsCorrPair C D U V ψ g)
    (hcvU : C.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.CausallyConvexIn (V : Set N) ⊤)
    [T2Space N] (hGD : D.GloballyHyperbolic) (hTD : D.Tarentin)
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {T : Set N} (hTV : T ⊆ V) (hsep : D.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (hacc : p ∈ closure (A.sing ∩ C.Iminus ⊤ {p} ∩ U)) : q ∈ B.sing := by
  exact corrPair_mem_right_of_mem_closure hcorr hcvU hcvV hGD hTD hZp hZq hPC hPD hclC hclD hTV
    hsep hc B.isClosed_sing (corrPair_mapsTo_sing hΨ hUΨ hψ) hacc

end SingularChartStructure.IsIso

end Structures

/-! ## 3. The segment of the line below a singular point, κ = −1: the target's (ii) -/

section Segment

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {D : Causal.Causality M}

namespace SingularChartStructure.IsParticleStructure

/-- **The segment below a singular point**: through every singular `x` of a particle structure
and inside every neighbourhood `W` of `x`, a curve `γ` continuous on `[a, b]`, `a < b`, chronal
for every Causality extending `A.precausality`, of singular points of `W`, ending at `x`. -/
theorem exists_segment_below (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) {x : M} (hx : x ∈ A.sing) {W : Set M}
    (hW : W ∈ 𝓝 x) :
    ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧ γ b = x ∧ D.ChronalCurveOn ⊤ γ a b ∧
      ContinuousOn γ (Icc a b) ∧ ∀ t ∈ Icc a b, γ t ∈ A.sing ∩ W := by
  set R := hA.lineChart ⟨x, hx⟩
  have hxV : x ∈ R.V := hA.mem_lineChart_V ⟨x, hx⟩
  have hu : R.τ x ∈ R.J := R.mapsTo_τ ⟨hx, hxV⟩
  have hσx : R.σ (R.τ x) = x := R.σ_τ x ⟨hx, hxV⟩
  have hJ : R.J ∈ 𝓝 (R.τ x) := R.isOpen_J.mem_nhds hu
  have hcont : ContinuousAt R.σ (R.τ x) := R.continuousOn_σ.continuousAt hJ
  have hW' : R.σ ⁻¹' W ∈ 𝓝 (R.τ x) := hcont.preimage_mem_nhds (by rw [hσx]; exact hW)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hJ hW')
  have hsub : Icc (R.τ x - ε / 2) (R.τ x) ⊆ R.J ∩ R.σ ⁻¹' W := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  refine ⟨R.σ, R.τ x - ε / 2, R.τ x, by linarith, hσx, ?_,
    R.continuousOn_σ.mono fun t ht => (hsub ht).1,
    fun t ht => ⟨(R.mapsTo_σ (hsub ht).1).1, (hsub ht).2⟩⟩
  have h := R.particle_chronalCurveOn_σ hA fun t ht => (hsub ht).1
  show Causal.CurveOn D.toPrecausality.lt ⊤ R.σ _ _
  rw [hD]
  exact h

/-- **Singular points below `x` accumulate at `x`.** -/
theorem mem_closure_sing_inter_Iminus (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) {x : M} (hx : x ∈ A.sing) :
    x ∈ closure (A.sing ∩ D.Iminus ⊤ {x}) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨γ, a, b, hab, hγb, hch, -, hmem⟩ := hA.exists_segment_below hD hx hW
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  refine ⟨γ a, (hmem a ha).2, (hmem a ha).1, ?_⟩
  have h := hch.lt_of_lt le_rfl hab le_rfl
  rw [hγb] at h
  simpa using h

/-- **The segment below `q` inside `V`**: for `V` causally convex, `T ⊆ V`, `J⁺(T) ∈ 𝓝 q` and
`q ∈ closure V`, the segment of `exists_segment_below` can be taken with every point but its end
in `V ∩ I⁻(q)`. -/
theorem exists_segment_below_inter (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) {V : Set M} (hcv : D.CausallyConvexIn V ⊤)
    {T : Set M} (hTV : T ⊆ V) {q : M} (hsep : D.Jplus ⊤ T ∈ 𝓝 q) (hqV : q ∈ closure V)
    (hq : q ∈ A.sing) {W : Set M} (hW : W ∈ 𝓝 q) :
    ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧ γ b = q ∧ D.ChronalCurveOn ⊤ γ a b ∧
      ContinuousOn γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ A.sing ∩ W) ∧
      ∀ t ∈ Ico a b, γ t ∈ V ∩ D.Iminus ⊤ {q} := by
  obtain ⟨γ, a, b, hab, hγb, hch, hcont, hmem⟩ :=
    hA.exists_segment_below hD hq (inter_mem hW hsep)
  refine ⟨γ, a, b, hab, hγb, hch, hcont, fun t ht => ⟨(hmem t ht).1, (hmem t ht).2.1⟩,
    fun t ht => ?_⟩
  have hlt : γ t ∈ D.Iminus ⊤ {q} := by
    have h := hch.lt_of_lt ht.1 ht.2 le_rfl
    rw [hγb] at h
    simpa using h
  exact ⟨Iminus_inter_Jplus_subset_of_causallyConvexIn hcv hTV hqV
    ⟨hlt, (hmem t (Ico_subset_Icc_self ht)).2.2⟩, hlt⟩

/-- **The target's (ii)**: a singular `q` is adherent to the singular points of `V` in `I⁻(q)`. -/
theorem mem_closure_sing_inter_Iminus_inter (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) {V : Set M} (hcv : D.CausallyConvexIn V ⊤)
    {T : Set M} (hTV : T ⊆ V) {q : M} (hsep : D.Jplus ⊤ T ∈ 𝓝 q) (hqV : q ∈ closure V)
    (hq : q ∈ A.sing) : q ∈ closure (A.sing ∩ D.Iminus ⊤ {q} ∩ V) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨γ, a, b, hab, -, -, -, hmem, hV⟩ := hA.exists_segment_below_inter hD hcv hTV hsep hqV hq hW
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  exact ⟨γ a, (hmem a (Ico_subset_Icc_self ha)).2,
    ⟨(hmem a (Ico_subset_Icc_self ha)).1, (hV a ha).2⟩, (hV a ha).1⟩

end SingularChartStructure.IsParticleStructure

end Segment

/-! ## 4. Type agreement at a corresponding pair of particle structures: the target's (iii) -/

section TypeAgree

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A₁ : SingularKStructure (-1) M} {A₂ : SingularKStructure (-1) N}
  {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M} {V : Opens N}
  {ψ : M → N} {g : N → M} {p : M} {q : N} {Ψ : OpenPartialHomeomorph M N}

/-- **The target's (iii), type agreement**: at a corresponding pair of particle structures
(κ = −1), `ψ = Ψ` on `U` for an isomorphism `Ψ`, under the inputs of
`germ_tendsto_of_corresponds` both ways, `p` is singular iff `q` is. -/
theorem SingularChartStructure.IsIso.corrPair_mem_sing_iff (hA₁ : A₁.IsParticleStructure)
    (hA₂ : A₂.IsParticleStructure) (hC : C.toPrecausality = A₁.precausality)
    (hD : D.toPrecausality = A₂.precausality) (hΨ : A₁.IsIso A₂ Ψ)
    (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C D U V ψ g)
    (hcvU : C.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.CausallyConvexIn (V : Set N) ⊤)
    [T2Space M] [T2Space N] (hGC : C.GloballyHyperbolic) (hGD : D.GloballyHyperbolic)
    (hTC : C.Tarentin) (hTD : D.Tarentin) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {S : Set M} (hSU : S ⊆ U) (hsepC : C.Jplus ⊤ S ∈ 𝓝 p)
    {T : Set N} (hTV : T ⊆ V) (hsepD : D.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q) : p ∈ A₁.sing ↔ q ∈ A₂.sing := by
  have hZ₁ := (hA₁.mem_Zminus_inter_Zplus hC p).1
  have hZ₂ := (hA₂.mem_Zminus_inter_Zplus hD q).1
  have hpU : p ∈ closure (U : Set M) := Causal.CBG.mem_closure_of_corresponds hc
  have hqV : q ∈ closure (V : Set N) :=
    Causal.CBG.mem_closure_of_corresponds (hcorr.corresponds_symm hc)
  constructor
  · intro hp
    exact hΨ.corrPair_mem_sing_right hUΨ hψ hcorr hcvU hcvV hGD hTD hZ₁ hZ₂ hPC hPD hclC hclD hTV
      hsepD hc (hA₁.mem_closure_sing_inter_Iminus_inter hC hcvU hSU hsepC hpU hp)
  · intro hq
    exact hΨ.corrPair_mem_sing_left hUΨ hψ hcorr hcvU hcvV hGC hTC hZ₁ hZ₂ hPC hPD hclC hclD hSU
      hsepC hc (hA₂.mem_closure_sing_inter_Iminus_inter hD hcvV hTV hsepD hqV hq)

/-- **The target's (iii), the segment**: at a corresponding pair (only the `U` side is used), a
singular `p` has a chronal segment of singular points ending at `p`, inside any neighbourhood of
`p`, with every point but its end in `U ∩ I⁻(p)`. -/
theorem SingularChartStructure.IsParticleStructure.corrPair_exists_segment_below
    (hA₁ : A₁.IsParticleStructure) (hC : C.toPrecausality = A₁.precausality)
    (hcvU : C.CausallyConvexIn (U : Set M) ⊤) {S : Set M} (hSU : S ⊆ U)
    (hsepC : C.Jplus ⊤ S ∈ 𝓝 p) (hc : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (hp : p ∈ A₁.sing) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧ γ b = p ∧ C.ChronalCurveOn ⊤ γ a b ∧
      ContinuousOn γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ A₁.sing ∩ W) ∧
      ∀ t ∈ Ico a b, γ t ∈ (U : Set M) ∩ C.Iminus ⊤ {p} := by
  exact hA₁.exists_segment_below_inter hC hcvU hSU hsepC
    (Causal.CBG.mem_closure_of_corresponds hc) hp hW

end TypeAgree

/-! ## 5. Instances -/

section Instances

/-- **Instance of the core (i)** at lean-causal's `timelikeLine`: `U = V = ]−∞, 1[`, `ψ = g = id`,
`S = {0}`, `p = q = 1`, `S_A = S_B = [0, ∞[`; every hypothesis of
`corrPair_mem_left_of_mem_closure` holds, the accumulation `1 ∈ closure ([0, ∞[ ∩ I⁻(1) ∩ U)`
included, and the conclusion follows. -/
theorem timelikeLine_corrType_instance :
    Causal.CBG.IsCorrPair Causal.timelikeLine Causal.timelikeLine Causal.CBG.iioOne
        Causal.CBG.iioOne id id ∧
      Causal.CBG.Corresponds (Causal.CBG.iioOne : Set ℝ) id (1 : ℝ) 1 ∧
      Causal.timelikeLine.Jplus ⊤ ({0} : Set ℝ) ∈ 𝓝 (1 : ℝ) ∧
      MapsTo (id : ℝ → ℝ) (Ici 0 ∩ (Causal.CBG.iioOne : Set ℝ)) (Ici 0) ∧
      (1 : ℝ) ∈ closure (Ici 0 ∩ Causal.timelikeLine.Iminus ⊤ {(1 : ℝ)} ∩
        (Causal.CBG.iioOne : Set ℝ)) ∧
      (1 : ℝ) ∈ Ici (0 : ℝ) := by
  have hsep : Causal.timelikeLine.Jplus ⊤ ({0} : Set ℝ) ∈ 𝓝 (1 : ℝ) := by
    rw [Causal.timelikeLine_Jplus_top_singleton]
    exact Ici_mem_nhds (by norm_num)
  have hmaps : MapsTo (id : ℝ → ℝ) (Ici 0 ∩ (Causal.CBG.iioOne : Set ℝ)) (Ici 0) :=
    fun x hx => hx.1
  have hacc : (1 : ℝ) ∈ closure (Ici 0 ∩ Causal.timelikeLine.Iminus ⊤ {(1 : ℝ)} ∩
      (Causal.CBG.iioOne : Set ℝ)) := by
    have e : Ici (0 : ℝ) ∩ Causal.timelikeLine.Iminus ⊤ {(1 : ℝ)} ∩
        (Causal.CBG.iioOne : Set ℝ) = Ico 0 1 := by
      rw [Causal.CBG.timelikeLine_Iminus_singleton]
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_Ico]
      exact ⟨fun h => ⟨h.1.1, h.1.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2⟩⟩
    rw [e, closure_Ico (by norm_num)]
    norm_num
  have hcl : ∀ x : ℝ, IsClosed (Causal.timelikeLine.Jplus ⊤ {x}) := fun x => by
    rw [Causal.timelikeLine_Jplus_top_singleton]; exact isClosed_Ici
  have hsub : ({0} : Set ℝ) ⊆ (Causal.CBG.iioOne : Set ℝ) := by
    rintro _ rfl; show (0 : ℝ) < 1; norm_num
  exact ⟨Causal.CBG.timelikeLine_isCorrPair_id, Causal.CBG.timelikeLine_corresponds_one, hsep,
    hmaps, hacc,
    corrPair_mem_left_of_mem_closure Causal.CBG.timelikeLine_isCorrPair_id
      Causal.CBG.timelikeLine_causallyConvexIn_iioOne
      Causal.CBG.timelikeLine_causallyConvexIn_iioOne Causal.timelikeLine_globallyHyperbolic
      Causal.timelikeLine_tarentin (Causal.timelikeLine_mem_Zminus 1)
      (Causal.timelikeLine_mem_Zminus 1) Causal.timelikeLine_pushUp Causal.timelikeLine_pushUp
      hcl hcl hsub hsep Causal.CBG.timelikeLine_corresponds_one isClosed_Ici hmaps hacc⟩

/-- **Instance of (ii)** at the local model `e(𝔢(L))` of a time-like line (a particle structure),
its § 6 Causality, `V = ⊤`, `T = univ`: every singular point is adherent to the singular points
of its chronological past, and the set of them is non-empty. -/
theorem exists_particle_segment_below_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ∀ x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing,
        x ∈ closure ((Δ.liftedSusp.kSuspStructure (-1)).sing ∩
          ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).Iminus ⊤ {x} ∩ univ) := by
  obtain ⟨L, _, C, Δ, -, -, hQ, -⟩ := exists_timelike_line_futpast
  haveI : Nonempty L := C.nonempty
  have hA := Δ.isParticleStructure (-1) hQ
  refine ⟨L, inferInstance, C, Δ, hA, ?_, fun x hx => ?_⟩
  · rw [Δ.kSuspStructure_sing_eq]
    exact ⟨_, mem_range_self 0⟩
  · set D := (Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA
    have hcv : D.CausallyConvexIn univ ⊤ := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
    have hsep : D.Jplus ⊤ univ ∈ 𝓝 x :=
      Filter.mem_of_superset univ_mem fun y _ => ⟨y, trivial, D.le_refl trivial⟩
    exact hA.mem_closure_sing_inter_Iminus_inter rfl hcv subset_rfl hsep
      (subset_closure (mem_univ x)) hx

end Instances

end GX
