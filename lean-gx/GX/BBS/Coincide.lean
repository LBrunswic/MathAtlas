import GX.BBS.SurfaceRigidity
import GX.BBS.RegConnected
import GX.BBS.PushOff
import GX.BBS.RestrictOpen

/-!
# BBS § 6.5, `bbslem:coincide`: two isometric embeddings of a particle structure agreeing on a Cauchy surface of the source are equal; factorised through surface rigidity, open-set rigidity, the regular points of an edgeless set and the connected regular part

* **`bbslem:coincide`** — `colI_v1.tex:2598` — in the ruled reading DEC-277 (delegated, DEC-213
  widened): `GX.SingularChartStructure.IsCauchyEmbeddingFor.eq_of_eqOn` (the printed form, two
  Cauchy embeddings `(M, S) → (N, ·)` agreeing on `S`), corollary of the statement of record
  `GX.SingularChartStructure.IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor`: at κ = −1, `A` a
  particle structure on a T1, second countable `M`, `B` any singular AdS structure on a Hausdorff
  `N`, `i₁`, `i₂` isometric embeddings agreeing on a Cauchy surface `S` of `A` for `C`
  (`IsCauchySurfaceFor`); then `i₁ = i₂`.

Target `T-bbs-s6-coincide` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-274 (a), DEC-276 (c),
DEC-277; `papers/bbs/NOTES-3+1.md` N20 § 1). Imports the strict `GX.BBS.SurfaceRigidity`,
`GX.BBS.RegConnected`, `GX.BBS.PushOff`, `GX.BBS.RestrictOpen` only (lean-causal through them,
DEC-33). **0 `sorry`**, standard axioms only.

> Let $i_1: (M, S) \to (M', S')$, $i_2: (M, S) \to (M', S')$ two Cauchy embeddings into the same
> marked globally hyperbolic singular AdS spacetime $(M', S')$. Assume that $i_1$ and $i_2$
> coincide on $S$. Then, they coincide on the entire $M$. (l.2600–2602)
>
> Let now $x$ be any point in $M$. Since there is only a finite number of singular lines in $M$,
> there is a time-like geodesic segment $[y, x]$, where $y$ lies in $S$, and such that $[y, x[$ is
> contained in $M^\ast$ ($x$ may be singular). (l.2610–2613)

## Main declarations

* § 1 **open-set rigidity at every point** `GX.kGroup_eq_of_eqOn_open` (every κ): two elements of
  `G_κ` agreeing on a non-empty open subset of `X_κ` are equal; `kGroup_eq_of_eqOn` asks the set to
  meet `{x₀ > −1}`, and the antipodal set `−V` does when `V` does not.
* § 2 **the interior `W` of the coincidence set is closed** (every κ):
  `…IsIsometricEmbedding.mem_interior_eqSet_of_notMem_sing` (at a regular point of `closure W`, the
  readings `g₁`, `g₂` in one pair of charts agree on the open chart image of `W`), and
  `…IsIsometricEmbedding.isClosed_interior_eqSet` (at a singular point, a neighbourhood `V` with
  `V ∖ 𝓛` preconnected, the regular part dense).
* § 3 `…mem_iff_of_transGen_curveJoin`: a clopen set is neither entered nor left along a chain of
  curves continuous on `[0, 1]`.
* § 4 **the assembly, every κ**: `…IsIsometricEmbedding.eq_of_eqOn_of_cover` (named hypotheses:
  `Dense A.singᶜ`, a preconnected regular neighbourhood at every singular point,
  `S ∩ M*` `C¹` space-like, `S ⊆ closure (S ∖ 𝓛)`, `M = J⁺(S) ∪ J⁻(S)`) and
  `…IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor_of_dense` (`S` a Cauchy surface of record,
  `M` T1 and second countable, the cover from lean-causal's `cover_of_t1_secondCountable`).
* § 5 **κ = −1, particle structures**: `…IsParticleStructure.dense_compl_sing`,
  `…IsParticleStructure.subset_closure_diff_sing` (an edgeless set has regular points near each of
  its points: the edge condition applied to the regular time-like curve of a push-off neighbourhood
  from a regular point of `I⁻(s)` to one of `I⁺(s)`), the statement of record and the corollary.
* § 6 **instances** (κ = 0): `GX.sheetStructure_coincide_instance` (every hypothesis of
  `eq_of_eqOn_isCauchySurfaceFor_of_dense`, from which those of `eq_of_eqOn_of_cover` follow, at the
  identity of the flat sheet marked by `t = 0`), `GX.sheetStructure_eq_id_of_eqOn_slice` (an
  isometric embedding of the sheet into itself fixing `t = 0` is the identity),
  `GX.slab_eq_val_of_eqOn_slice` (one of the slab `|t| < 1` agreeing with the inclusion on `t = 0`
  is the inclusion); κ = −1 with a singular point: `GX.particle_coincide_hyps_instance`.

## Hypothesis checklist

| BBS (l.2600–2602) | here |
|---|---|
| `i₁`, `i₂` Cauchy embeddings `(M, S) → (M', S')` | ⚠ weakened: isometric embeddings (`IsIsometricEmbedding`, DEC-273 (b)) with `S` a Cauchy surface of record of `A` (`IsCauchySurfaceFor`); the clause « `i(S)` Cauchy in `M'` » is not used; for Cauchy embeddings, two target Causalities `D₁`, `D₂` independent (`IsCauchyEmbeddingFor.eq_of_eqOn`) |
| `(M', S')` marked globally hyperbolic singular AdS | ⚠ weakened: `B` any singular κ = −1 structure on a Hausdorff `N` (`[T2Space N]`); no global hyperbolicity |
| `M` a singular AdS spacetime of § 6 | ✓ `A.IsParticleStructure` (§ 6 standing hypothesis, every cone angle); `[T1Space M] [SecondCountableTopology M]` the convention of DEC-274 (a), DEC-277 |
| `i₁ = i₂` on `S` | ✓ `EqOn i₁ i₂ S` |
| conclusion: `i₁ = i₂` on `M` | ✓ |

## SCOPE (disclosed)

* **(a) The proof is not the paper's.** The first paragraph (`I⁻(x') ∩ S'`, l.2605–2608) and the
  exponential map at a singular `x` (l.2610–2618) are replaced by surface rigidity
  (`eventuallyEq_of_eqOn_spacelikeC1`), open-set rigidity and an identity principle on the regular
  part (DEC-276 (c), DEC-277). The printed proof's « only a finite number of singular lines »
  (l.2611) is not a hypothesis of the lemma; the route here does not use it.
* **(b)** The library has no κ = −1 Cauchy surface of record yet (no term of
  `IsCauchySurfaceFor` at κ = −1 with `M` non-empty), so the κ = −1 statement of record has no Lean
  instance yet. It is non-vacuous in principle: it applies to every restriction
  `adsCoverStructure.restrictOpens U` of `ũAdS₃` (a particle structure with no singular point), and
  the follow-up route (AUDIT-1) is the domain of dependence `U` of the slice `θ = 0` in `ũAdS₃`,
  restricted with `restrictOpens`, the slice a Cauchy surface of record of it
  (`isCauchySurfaceFor_iff_printed_of_regular`, `isCauchySurfaceFor_iff_meets`), then
  `i₁ = i₂ = Subtype.val`. The every-κ form is used on the flat sheet and on the slab (κ = 0); at
  κ = −1, `particle_coincide_hyps_instance` shows the derived hypotheses (density, preconnected
  regular neighbourhoods) at a structure with a singular point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
(through the strict GX modules imported).
-/

noncomputable section

open Set Filter Topology Relation Function

namespace GX

/-! ## 1. Open-set rigidity of `G_κ` at every point of `X_κ` -/

/-- **Rigidity of `G_κ` on `X_κ`, every open set**: two elements of `G_κ` agreeing on a non-empty
open subset of `X_κ` are equal (every κ). -/
theorem kGroup_eq_of_eqOn_open {κ : ℝ} {g g' : kGroup κ 2} {V : Set (kModel κ 2)}
    (hV : IsOpen V) (hne : V.Nonempty) (h : ∀ q ∈ V, g • q = g' • q) : g = g' := by
  obtain ⟨q, hq⟩ := hne
  by_cases hq1 : -1 < (q : KAmb 2).1
  · exact kGroup_eq_of_eqOn hV hq hq1 h
  -- the antipodal set `−V` meets `{x₀ > −1}`
  have hneg : ∀ p : kModel κ 2, -(p : KAmb 2) ∈ kModel κ 2 := fun p => by
    have := p.2
    simp only [kModel, kForm, mem_setOf_eq] at this ⊢
    simpa [Causal.Flat.minkQ] using this
  set n : kModel κ 2 → kModel κ 2 := fun p => ⟨-(p : KAmb 2), hneg p⟩ with hn
  have hnc : Continuous n := (continuous_subtype_val.neg).subtype_mk _
  have hnn : ∀ p, n (n p) = p := fun p => Subtype.ext (neg_neg _)
  refine kGroup_eq_of_eqOn (V := n ⁻¹' V) (hV.preimage hnc) (q := n q)
    (show n (n q) ∈ V by rw [hnn]; exact hq) (by show -1 < -(q : KAmb 2).1; linarith) ?_
  intro p hp
  have := congrArg Subtype.val (h _ hp)
  apply Subtype.ext
  show (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (p : KAmb 2) = (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (p : KAmb 2)
  have h2 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (-(p : KAmb 2)) =
      (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (-(p : KAmb 2)) := this
  rw [map_neg, map_neg] at h2
  exact neg_injective h2

namespace SingularChartStructure

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-! ## 2. The interior of the coincidence set is closed -/

/-- **At a regular point of its closure, the interior of the coincidence set contains the
point**: in one chart of `A` at `x` and one of `B` at `i₁ x = i₂ x`, the readings of `i₁`, `i₂`
agree on the open chart image of the interior, so they are one element of `G_κ`. -/
theorem IsIsometricEmbedding.mem_interior_eqSet_of_notMem_sing [T2Space N] {i₁ i₂ : M → N}
    (h₁ : A.IsIsometricEmbedding B i₁) (h₂ : A.IsIsometricEmbedding B i₂) {x : M}
    (hx : x ∉ A.sing) (hxc : x ∈ closure (interior {y | i₁ y = i₂ y})) :
    x ∈ interior {y | i₁ y = i₂ y} := by
  have hE : IsClosed {y | i₁ y = i₂ y} :=
    isClosed_eq h₁.isOpenEmbedding.continuous h₂.isOpenEmbedding.continuous
  have hx12 : i₁ x = i₂ x := closure_minimal interior_subset hE hxc
  obtain ⟨ψ₁, hs₁, rfl, hI₁⟩ := h₁
  obtain ⟨ψ₂, hs₂, rfl, hI₂⟩ := h₂
  have hx₁ : x ∈ ψ₁.source := hs₁ ▸ mem_univ x
  have hx₂ : x ∈ ψ₂.source := hs₂ ▸ mem_univ x
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  have hy₁ : ψ₁ x ∉ B.sing := fun h => hx ((hI₁.1 x hx₁).1 h)
  obtain ⟨e', he', hxe'⟩ := B.exists_chart hy₁
  have hxe'₂ : ψ₂ x ∈ e'.source := hx12 ▸ hxe'
  obtain ⟨g₁, hg₁⟩ := hI₁.2 x hx₁ hx e he hxe e' he' hxe'
  obtain ⟨g₂, hg₂⟩ := hI₂.2 x hx₂ hx e he hxe e' he' hxe'₂
  have hc₁ : ∀ᶠ y in 𝓝 x, ψ₁ y ∈ e'.source :=
    (ψ₁.continuousAt hx₁).preimage_mem_nhds (e'.open_source.mem_nhds hxe')
  have hc₂ : ∀ᶠ y in 𝓝 x, ψ₂ y ∈ e'.source :=
    (ψ₂.continuousAt hx₂).preimage_mem_nhds (e'.open_source.mem_nhds hxe'₂)
  have hZ : {y | e' (ψ₁ y) = g₁ • e y} ∩ {y | e' (ψ₂ y) = g₂ • e y} ∩
      ({y | ψ₁ y ∈ e'.source} ∩ {y | ψ₂ y ∈ e'.source}) ∩ e.source ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem hg₁ hg₂) (inter_mem hc₁ hc₂)) (e.open_source.mem_nhds hxe)
  obtain ⟨Z, hZsub, hZo, hxZ⟩ := mem_nhds_iff.1 hZ
  -- the readings agree on the open image of `Z ∩ W`
  have hg : g₁ = g₂ := by
    obtain ⟨y₀, hy₀Z, hy₀W⟩ := mem_closure_iff.1 hxc Z hZo hxZ
    refine kGroup_eq_of_eqOn_open (e.isOpen_image_source_inter (hZo.inter isOpen_interior))
      ⟨e y₀, y₀, ⟨(hZsub hy₀Z).2, hy₀Z, hy₀W⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨-, hyZ, hyW⟩, rfl⟩
    have hy := hZsub hyZ
    rw [← hy.1.1.1, ← hy.1.1.2]
    have h12 : ψ₁ y = ψ₂ y := interior_subset (s := {y | ψ₁ y = ψ₂ y}) hyW
    rw [h12]
  refine mem_interior.2 ⟨Z, fun y hyZ => ?_, hZo, hxZ⟩
  have hy := hZsub hyZ
  exact e'.injOn hy.1.2.1 hy.1.2.2 (by rw [hy.1.1.1, hy.1.1.2, hg])

/-- **The interior of the coincidence set is closed**, when the regular part is dense and every
singular point has an open neighbourhood with preconnected regular part. -/
theorem IsIsometricEmbedding.isClosed_interior_eqSet [T2Space N] {i₁ i₂ : M → N}
    (h₁ : A.IsIsometricEmbedding B i₁) (h₂ : A.IsIsometricEmbedding B i₂)
    (hd : Dense A.singᶜ)
    (hc : ∀ x ∈ A.sing, ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V \ A.sing)) :
    IsClosed (interior {y | i₁ y = i₂ y}) := by
  set E := {y | i₁ y = i₂ y}
  have hE : IsClosed E :=
    isClosed_eq h₁.isOpenEmbedding.continuous h₂.isOpenEmbedding.continuous
  refine closure_subset_iff_isClosed.1 fun x hxc => ?_
  by_cases hx : x ∈ A.sing
  swap
  · exact h₁.mem_interior_eqSet_of_notMem_sing h₂ hx hxc
  obtain ⟨V, hVo, hxV, hVc⟩ := hc x hx
  have hreg : V \ A.sing ⊆ interior E := by
    refine hVc.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · obtain ⟨y, hyV, hyW⟩ := mem_closure_iff.1 hxc V hVo hxV
      obtain ⟨z, ⟨hzV, hzW⟩, hz⟩ := hd.inter_open_nonempty _ (hVo.inter isOpen_interior)
        ⟨y, hyV, hyW⟩
      exact ⟨z, ⟨hzV, hz⟩, hzW⟩
    · rintro y ⟨hyc, -, hy⟩
      exact h₁.mem_interior_eqSet_of_notMem_sing h₂ hy hyc
  have hVE : V ⊆ E := by
    have h1 : V ⊆ closure (V ∩ A.singᶜ) := hd.open_subset_closure_inter hVo
    exact h1.trans (closure_minimal (fun y hy => interior_subset (hreg hy)) hE)
  exact mem_interior.2 ⟨V, hVE, hVo, hxV⟩

/-! ## 3. Clopen sets along chains of curves -/

/-- **A clopen set is entered or left along no chain of curves**: for curves continuous on
`[0, 1]`, a chain of curves from `a` to `b` has `a ∈ W ↔ b ∈ W` for every clopen `W`. -/
theorem mem_iff_of_transGen_curveJoin {Γ : (ℝ → M) → Prop}
    (hΓ : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1)) {U W : Set M} (hW : IsClopen W) {a b : M}
    (h : TransGen (CurveJoin Γ U) a b) : a ∈ W ↔ b ∈ W := by
  have step : ∀ a b, CurveJoin Γ U a b → (a ∈ W ↔ b ∈ W) := by
    rintro a b ⟨γ, hγ, -, h0, h1⟩
    have hp : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image _ (hΓ γ hγ)
    have h0m : a ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
    have h1m : b ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
    exact ⟨fun ha => hp.subset_isClopen hW ⟨a, h0m, ha⟩ h1m,
      fun hb => hp.subset_isClopen hW ⟨b, h1m, hb⟩ h0m⟩
  induction h with
  | single hab => exact step _ _ hab
  | tail _ hbc ih => exact ih.trans (step _ _ hbc)

/-! ## 4. The assembly, every κ -/

/-- **`bbslem:coincide`, factorised, every κ**: two isometric embeddings `i₁`, `i₂` of a singular
κ-structure `A` into a Hausdorff `B` agreeing on a set `S` are equal, if `S ∩ M*` is a `C¹`
space-like surface, `S ⊆ closure (S ∖ 𝓛)`, every point of `M` is in `J⁺(S) ∪ J⁻(S)` for a Causality
extending `A.precausality`, the regular part is dense and every singular point has an open
neighbourhood with preconnected regular part. -/
theorem IsIsometricEmbedding.eq_of_eqOn_of_cover [T2Space N] {i₁ i₂ : M → N}
    (h₁ : A.IsIsometricEmbedding B i₁) (h₂ : A.IsIsometricEmbedding B i₂)
    (hd : Dense A.singᶜ)
    (hc : ∀ x ∈ A.sing, ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V \ A.sing))
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) {S : Set M}
    (hT : A.IsSpacelikeC1 (S ∩ A.singᶜ)) (hSc : S ⊆ closure (S \ A.sing))
    (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) (heq : EqOn i₁ i₂ S) : i₁ = i₂ := by
  set W := interior {y | i₁ y = i₂ y}
  have hWc : IsClopen W := ⟨h₁.isClosed_interior_eqSet h₂ hd hc, isOpen_interior⟩
  -- `S ∖ 𝓛 ⊆ W` by surface rigidity, then `S ⊆ W` by closure
  have hreg : S \ A.sing ⊆ W := fun s ⟨hs, hsr⟩ =>
    mem_interior_iff_mem_nhds.2
      (h₁.eventuallyEq_of_eqOn_spacelikeC1 h₂ hT (heq.mono inter_subset_left) ⟨hs, hsr⟩ hsr)
  have hSW : S ⊆ W := hSc.trans ((closure_mono hreg).trans hWc.isClosed.closure_subset)
  have hΓ : ∀ γ, A.IsCurve (KLe κ) γ → ContinuousOn γ (Icc 0 1) := fun _ hγ => hγ.1
  funext x
  have hxW : x ∈ W := by
    rcases hcov x with ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
    · exact (mem_iff_of_transGen_curveJoin hΓ hWc
        ((le_iff_of_toPrecausality hC ⊤ s x).1 hle)).1 (hSW hs)
    · exact (mem_iff_of_transGen_curveJoin hΓ hWc
        ((le_iff_of_toPrecausality hC ⊤ x s).1 hle)).2 (hSW hs)
  exact interior_subset (s := {y | i₁ y = i₂ y}) hxW

/-- **The same for a Cauchy surface of record**, every κ: `M` T1 and second countable
(DEC-274 (a)), `S` a Cauchy surface of `A` for `C` (`IsCauchySurfaceFor`). -/
theorem IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor_of_dense [T1Space M]
    [SecondCountableTopology M] [T2Space N] {i₁ i₂ : M → N}
    (h₁ : A.IsIsometricEmbedding B i₁) (h₂ : A.IsIsometricEmbedding B i₂)
    (hd : Dense A.singᶜ)
    (hc : ∀ x ∈ A.sing, ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V \ A.sing))
    {C : Causal.Causality M} {S : Set M} (hS : A.IsCauchySurfaceFor C S)
    (hSc : S ⊆ closure (S \ A.sing)) (heq : EqOn i₁ i₂ S) : i₁ = i₂ :=
  h₁.eq_of_eqOn_of_cover h₂ hd hc hS.1 hS.2.1.2.2.2 hSc
    (fun x => hS.2.2.2.2.2.cover_of_t1_secondCountable x) heq

end SingularChartStructure

/-! ## 5. κ = −1: particle structures -/

namespace SingularChartStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}

/-- **The regular part of a particle structure is dense.** -/
theorem IsParticleStructure.dense_compl_sing (hA : A.IsParticleStructure) : Dense A.singᶜ := by
  refine dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_
  obtain ⟨y, hyO, hy⟩ := hA.exists_notMem_sing hO hx
  exact ⟨y, hyO, hy⟩

/-- **An edgeless set of a particle structure has regular points near each of its points**:
`S ⊆ closure (S ∖ 𝓛)`. At a singular `s ∈ S` and inside a given open `O ∋ s`: a regular point of
`I⁻(s)` and one of `I⁺(s)` in a small ball of a vertex model, joined by the regular time-like curve
of a push-off neighbourhood inside `O` and the edge neighbourhood of `s`, a curve which the edge
condition makes meet `S`. -/
theorem IsParticleStructure.subset_closure_diff_sing (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsEdgeless S) : S ⊆ closure (S \ A.sing) := by
  intro s hs
  by_cases hss : s ∈ A.sing
  swap
  · exact subset_closure ⟨hs, hss⟩
  refine mem_closure_iff.2 fun O hO hsO => ?_
  obtain ⟨U, hU, hedge⟩ := hS.2 s hs
  have hO' : IsOpen (O ∩ interior U) := hO.inter isOpen_interior
  have hsO' : s ∈ O ∩ interior U := ⟨hsO, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨V, hVo, hsV, hVsub, -, -, hjoin⟩ := hA.exists_isPushNbhd hO' hsO'
  -- a vertex model at `s` and a small ball inside `V`
  obtain ⟨L, _, C, Δ, ⟨φ, hsφ, hOφ, hφ⟩, hp⟩ := hA s hss
  obtain ⟨ε₀, hε₀, hball₀, hF⟩ := A.futIn_ball_eq_all hsφ hOφ hφ
  have ht : IsOpen (φ.target ∩ φ.symm ⁻¹' V) := φ.isOpen_inter_preimage_symm hVo
  have hst : φ s ∈ φ.target ∩ φ.symm ⁻¹' V :=
    ⟨φ.map_source hsφ, by rw [mem_preimage, φ.left_inv hsφ]; exact hsV⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Susp.exists_ball_subset_of_isOpen ht hOφ hst
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  obtain ⟨eF, eP⟩ := hF ε hε (min_le_left _ _)
  have hUV : φ.source ∩ φ ⁻¹' Susp.ball ε ⊆ V := fun y ⟨hy, hyb⟩ => by
    have := (hball₁ (Susp.ball_mono (min_le_right _ _) hyb)).2
    rwa [mem_preimage, φ.left_inv hy] at this
  -- regular points of the local past and future of `s`, inside the ball
  have hpt : ∀ b : Bool, ∃ y, y ∉ A.sing ∧ y ∈ φ.source ∧
      φ y ∈ suspCone (Δ.hypPart b) ∩ Susp.ball ε := by
    intro b
    haveI : Nonempty L := C.nonempty
    obtain ⟨t, r, -, -, -, hm, hreg⟩ := Δ.exists_reg_page hp b (Classical.arbitrary L) hε
    have hmt : Susp.mk (BiSusp.mk (Classical.arbitrary L) t, r) ∈ φ.target :=
      hball₀ (Susp.ball_mono (min_le_left _ _) hm.2)
    refine ⟨φ.symm _, fun h => hreg ?_, φ.map_target hmt, by rw [φ.right_inv hmt]; exact hm⟩
    have := (hφ.1 _ (φ.map_target hmt)).2 h
    rwa [φ.right_inv hmt] at this
  obtain ⟨a, ha, haφ, ham⟩ := hpt false
  obtain ⟨b, hb, hbφ, hbm⟩ := hpt true
  have haP : a ∈ A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) s := by
    rw [eP]; exact ⟨haφ, ham⟩
  have hbF : b ∈ A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) s := by
    rw [eF]; exact ⟨hbφ, hbm⟩
  obtain ⟨γa, hγa, hγaU, hγa0, hγa1⟩ := haP
  obtain ⟨γb, hγb, hγbU, hγb0, hγb1⟩ := hbF
  have haV : a ∈ A.PastIn (KLt (-1)) V s := ⟨γa, hγa, fun u hu => hUV (hγaU u hu), hγa0, hγa1⟩
  have hbV : b ∈ A.FutIn (KLt (-1)) V s := ⟨γb, hγb, fun u hu => hUV (hγbU u hu), hγb0, hγb1⟩
  obtain ⟨γ, hγ, h0, h1, hγp⟩ := hjoin a b ha hb (Or.inl haV) (Or.inl hbV) (Or.inl haV)
  have hVU : ∀ y ∈ V, y ∈ U := fun y hy => interior_subset (hVsub hy).2
  obtain ⟨u, hu, huS⟩ := hedge γ (hγ.mono fun _ _ h => KLt.kle h)
    (fun u hu => interior_subset (hγp u hu).2.2)
    (by rw [h0]; exact ⟨γa, hγa, fun u hu => hVU _ (hUV (hγaU u hu)), hγa0, hγa1⟩)
    (by rw [h1]; exact ⟨γb, hγb, fun u hu => hVU _ (hUV (hγbU u hu)), hγb0, hγb1⟩)
  exact ⟨γ u, (hγp u hu).2.1, huS, (hγp u hu).1⟩

/-- **`bbslem:coincide` in the reading of record (DEC-277)**: at κ = −1, for a particle structure
`A` on a T1, second countable `M` and any singular AdS structure `B` on a Hausdorff `N`, two
isometric embeddings agreeing on a Cauchy surface `S` of `A` (`IsCauchySurfaceFor`) are equal. -/
theorem IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor [T1Space M]
    [SecondCountableTopology M] [T2Space N] (hA : A.IsParticleStructure) {i₁ i₂ : M → N}
    (h₁ : A.IsIsometricEmbedding B i₁) (h₂ : A.IsIsometricEmbedding B i₂)
    {C : Causal.Causality M} {S : Set M} (hS : A.IsCauchySurfaceFor C S)
    (heq : EqOn i₁ i₂ S) : i₁ = i₂ :=
  h₁.eq_of_eqOn_isCauchySurfaceFor_of_dense h₂ hA.dense_compl_sing
    (fun _ hx => by
      obtain ⟨V, -, hVo, hxV, hVc⟩ := hA.exists_isConnected_reg_nhds hx univ_mem
      exact ⟨V, hVo, hxV, hVc.isPreconnected⟩)
    hS (hA.subset_closure_diff_sing hS.2.1.2.1) heq

/-- **`bbslem:coincide`** (l.2598–2602), the printed form for Cauchy embeddings: two Cauchy
embeddings `(M, S) → (N, ·)` of a particle structure agreeing on `S` are equal (the Cauchy clause
of the target is not used, and the two target Causalities may differ). DEC-277. -/
theorem IsCauchyEmbeddingFor.eq_of_eqOn [T1Space M] [SecondCountableTopology M] [T2Space N]
    (hA : A.IsParticleStructure) {C : Causal.Causality M} {D₁ D₂ : Causal.Causality N}
    {i₁ i₂ : M → N} {S : Set M} (h₁ : A.IsCauchyEmbeddingFor B C D₁ i₁ S)
    (h₂ : A.IsCauchyEmbeddingFor B C D₂ i₂ S) (heq : EqOn i₁ i₂ S) : i₁ = i₂ :=
  h₁.1.eq_of_eqOn_isCauchySurfaceFor hA h₂.1 h₁.2.1 heq

end SingularChartStructure

/-! ## 6. Instances -/

section Instance

open SingularChartStructure

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **Instance of the hypotheses of `eq_of_eqOn_isCauchySurfaceFor_of_dense`**, κ = 0: the identity
of the flat sheet marked by `t = 0`; the regular part is everything. -/
theorem sheetStructure_coincide_instance :
    sheetStructure.IsIsometricEmbedding sheetStructure (id : 𝕄 → 𝕄) ∧
      Dense sheetStructure.singᶜ ∧
      (∀ x ∈ sheetStructure.sing, ∃ V, IsOpen V ∧ x ∈ V ∧
        IsPreconnected (V \ sheetStructure.sing)) ∧
      sheetStructure.IsCauchySurfaceFor sheetCausality {p : 𝕄 | p.1 = 0} ∧
      {p : 𝕄 | p.1 = 0} ⊆ closure ({p : 𝕄 | p.1 = 0} \ sheetStructure.sing) := by
  have hs : sheetStructure.sing = ∅ := rfl
  refine ⟨sheetStructure_isIsometricEmbedding_id, ?_, fun x hx => ?_,
    sheetStructure_isCauchySurfaceFor_slice, ?_⟩
  · rw [hs, compl_empty]; exact dense_univ
  · rw [hs] at hx; exact absurd hx (notMem_empty x)
  · rw [hs, sdiff_empty]; exact subset_closure

/-- **The lemma at work on the sheet**: an isometric embedding of the flat sheet into itself
fixing the slice `t = 0` pointwise is the identity. -/
theorem sheetStructure_eq_id_of_eqOn_slice {i : 𝕄 → 𝕄}
    (hi : sheetStructure.IsIsometricEmbedding sheetStructure i)
    (heq : EqOn i id {p : 𝕄 | p.1 = 0}) : i = id := by
  obtain ⟨hid, hd, hc, hS, hSc⟩ := sheetStructure_coincide_instance
  exact hi.eq_of_eqOn_isCauchySurfaceFor_of_dense hid hd hc hS hSc heq

/-- **The lemma at work on the slab**: an isometric embedding of the slab `|t| < 1` into the sheet
agreeing with the inclusion on the slice `t = 0` is the inclusion. -/
theorem slab_eq_val_of_eqOn_slice {i : slabOpens → 𝕄}
    (hi : slabStructure.IsIsometricEmbedding sheetStructure i)
    (heq : EqOn i Subtype.val slabSlice) : i = Subtype.val := by
  have hs : slabStructure.sing = ∅ := slabStructure_sing
  exact hi.eq_of_eqOn_isCauchySurfaceFor_of_dense slab_isCauchyEmbeddingFor.1
    (by rw [hs, compl_empty]; exact dense_univ)
    (fun x hx => by rw [hs] at hx; exact absurd hx (notMem_empty x))
    slab_isCauchyEmbeddingFor.2.1 (by rw [hs, sdiff_empty]; exact subset_closure) heq

/-- **κ = −1 with a singular point**: the elliptic suspension of cone angle `π` is a particle
structure with a singular point at which the two hypotheses of § 4 that § 5 derives hold: the
regular part is dense and every singular point has an open neighbourhood with preconnected regular
part. -/
theorem particle_coincide_hyps_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure ∧
        (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
        Dense (Δ.liftedSusp.kSuspStructure (-1)).singᶜ ∧
        ∀ x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing, ∃ V, IsOpen V ∧ x ∈ V ∧
          IsPreconnected (V \ (Δ.liftedSusp.kSuspStructure (-1)).sing) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isParticleStructure_isConnected_reg
  obtain ⟨hA, x, hx, -⟩ := h (-1)
  refine ⟨L, inferInstance, C, Δ, hA, ⟨x, hx⟩, hA.dense_compl_sing, fun y hy => ?_⟩
  obtain ⟨V, -, hVo, hyV, hVc⟩ := hA.exists_isConnected_reg_nhds hy univ_mem
  exact ⟨V, hVo, hyV, hVc.isPreconnected⟩

end Instance

end GX
