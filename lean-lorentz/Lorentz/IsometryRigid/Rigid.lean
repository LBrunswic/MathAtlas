import Lorentz.Exp.Isometry
import Lorentz.IsometryRigid.Morphism
import Causal.CBG.Geometry

/-!
# Rigidity of isometric maps: Sbierski's Lemma 3.1, and A1 for smooth Lorentzian metrics

**`mghdlem:IsoConnected`** — `Maximal_GHD2.tex:437`

> Let $(M,g)$ and $(M',g')$ be Lorentzian manifolds, where $M$ is connected. Furthermore, let
> $\psi_1, \psi_2 : M \to M'$ be two isometric immersions with $\psi_1(p) = \psi_2(p)$ and
> $d\psi_1 (p) = d\psi_2(p)$ for some $p \in M$. It then follows that $\psi_1 = \psi_2$.

> We moreover assume that all Lorentzian manifolds we consider are connected and time oriented. The
> dimension of the Lorentzian manifolds is denoted by $d+1$, where $d \geq 1$. (l.343)

Target T-loc-vacuum-rigid (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`, provides `rigid`).
Used, not marked: `mghdcor:welldefined` — `Maximal_GHD2.tex:452`.

* `Metric.IsIsometricMap.eq_of_firstOrderEqAt`: **the lemma**.
* `Metric.IsIsometricMap.eq_of_firstOrderEqAt_of_surjective`: the same for strong metrics in any
  dimension, `dψ₁` and `dψ₂` onto.
* `Metric.IsIsometricOn.eqOn_of_firstOrderEqAt`: the same on a connected open `V`, the maps being given on
  `V` only.
* `TimeOrientation.isRigidFor`: **A1**, `Causal.CBG.IsRigidFor` for the morphisms `IsMorOn`, in the shape
  of the field `Causal.CBG.Geometry.rigid`. `Metric.isRigidFor_isIsometricOn` is the same without time
  orientations.

The proof is Sbierski's. `FirstOrderEqAt` is `ψ₁(x) = ψ₂(x)`, `dψ₁(x) = dψ₂(x)`, stated in the tangent
bundle (`firstOrderEqAt_iff`). The set of these points is closed (`isClosed_setOf_firstOrderEqAt`: the
tangent bundle of `M'` is Hausdorff and the projection of the one of `M` is open), and open
(`IsIsometricMap.eventuallyEq`: `ψᵢ ∘ exp_x = exp ∘ dψᵢ`, and `exp_x` covers a neighbourhood of `x`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `M` connected | ✓ carried (preconnected) |
| `M` Hausdorff | ⚠ weakened: not used; `exp` is used in the domain of a chart |
| `M'` Hausdorff | ✓ carried (part of « manifold »; needed, `Causal.CBG.not_isRigidFor_branchingLine`) |
| the same dimension (l.343) | ✓ carried: `finrank E = finrank E'`, both finite; needed, `timeAxis_hyperbola` |
| `M`, `M'` time-oriented, `d ≥ 1`, second countable | ⚠ weakened: not used |
| `g`, `g'` smooth | ⚠ weakened: C² on C³ manifolds |
| `ψ₁`, `ψ₂` smooth | ⚠ weakened: C² |
| `ψ₁`, `ψ₂` immersions | ⚠ weakened: a consequence of `ψᵢ^* g' = g` (`mfderiv_injective`) |

## SCOPE (disclosed)

* The same dimension is read off the stipulation of l.343. Without it the lemma is false
  (`timeAxis_hyperbola`, `IsometryRigid/Examples.lean`).
* For isometric maps that are only C¹ nothing is claimed: the transformation of the Christoffel map uses
  the second derivative.
* Cor 3.2 needs, before this, that two morphisms equal on `Σ` have the same differential there
  (T-lor-hypersurfaces) and the connectedness of `U₁ ∩ U₂` (lean-causal).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {ψ₁ ψ₂ : N → M} {x : N}

/-! ### First-order agreement -/

variable (E E') in
/-- `ψ₁` and `ψ₂` **agree to first order at `x`**: `ψ₁(x) = ψ₂(x)` and `dψ₁(x) = dψ₂(x)`. Stated in the
tangent bundle, since the two derivatives have values in the fibres over `ψ₁(x)` and `ψ₂(x)`. -/
def FirstOrderEqAt (ψ₁ ψ₂ : N → M) (x : N) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, E) x,
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₁ ⟨x, v⟩ = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₂ ⟨x, v⟩

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
theorem firstOrderEqAt_iff : FirstOrderEqAt E E' ψ₁ ψ₂ x ↔ ψ₁ x = ψ₂ x ∧
    ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₁ x v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₂ x v := by
  have key : ∀ (y z : M) (a b : E'), ((⟨y, a⟩ : TangentBundle 𝓘(ℝ, E') M) = ⟨z, b⟩) ↔ y = z ∧ a = b := by
    intro y z a b
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := TotalSpace.mk.inj h
      exact ⟨h1, eq_of_heq h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  exact ⟨fun h ↦ ⟨((key _ _ _ _).1 (h 0)).1, fun v ↦ ((key _ _ _ _).1 (h v)).2⟩,
    fun h v ↦ (key _ _ _ _).2 ⟨h.1, h.2 v⟩⟩

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- Maps that agree near `x` agree to first order at `x`. -/
theorem firstOrderEqAt_of_eventuallyEq (h : ψ₁ =ᶠ[𝓝 x] ψ₂) : FirstOrderEqAt E E' ψ₁ ψ₂ x :=
  firstOrderEqAt_iff.2 ⟨h.self_of_nhds,
    fun v ↦ congrArg (fun L : E →L[ℝ] E' ↦ L v) (h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')))⟩

/-- The tangent bundle of a Hausdorff manifold is Hausdorff. -/
theorem t2Space_tangentBundle [T2Space M] : T2Space (TangentBundle 𝓘(ℝ, E') M) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  have hc : Continuous (TotalSpace.proj : TangentBundle 𝓘(ℝ, E') M → M) :=
    FiberBundle.continuous_proj _ _
  by_cases h : p.proj = q.proj
  · let T := trivializationAt E' (TangentSpace 𝓘(ℝ, E')) p.proj
    have hp : p ∈ T.source := T.mem_source.2 (mem_baseSet_trivializationAt E' _ p.proj)
    have hq : q ∈ T.source := T.mem_source.2 (h ▸ mem_baseSet_trivializationAt E' _ p.proj)
    have hne : T p ≠ T q := fun h' ↦ hpq (T.toOpenPartialHomeomorph.injOn hp hq h')
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hne
    refine ⟨T.source ∩ T ⁻¹' U, T.source ∩ T ⁻¹' V,
      T.toOpenPartialHomeomorph.isOpen_inter_preimage hU,
      T.toOpenPartialHomeomorph.isOpen_inter_preimage hV, ⟨hp, hpU⟩, ⟨hq, hqV⟩, ?_⟩
    exact (hUV.preimage T).mono inter_subset_right inter_subset_right
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage hc, hV.preimage hc, hpU, hqV, hUV.preimage _⟩

/-- **The closed step**: the points where two C¹ maps into a Hausdorff manifold agree to first order
form a closed set. The source need not be Hausdorff. -/
theorem isClosed_setOf_firstOrderEqAt [T2Space M] (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ψ₁)
    (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ψ₂) : IsClosed {x | FirstOrderEqAt E E' ψ₁ ψ₂ x} := by
  haveI := t2Space_tangentBundle (E' := E') (M := M)
  have h3 : IsClosed {p : TangentBundle 𝓘(ℝ, E) N |
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₁ p = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₂ p} :=
    isClosed_eq (h₁.continuous_tangentMap le_rfl) (h₂.continuous_tangentMap le_rfl)
  have h4 := FiberBundle.isOpenMap_proj E (TangentSpace 𝓘(ℝ, E) : N → Type u) _ h3.isOpen_compl
  rw [← isOpen_compl_iff]
  convert h4 using 1
  ext x
  constructor
  · intro hx
    simp only [mem_compl_iff, mem_setOf_eq, FirstOrderEqAt, not_forall] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨⟨x, v⟩, hv, rfl⟩
  · rintro ⟨⟨x, v⟩, hv, rfl⟩ h
    exact hv (h v)

/-! ### Sbierski's Lemma 3.1 -/

namespace Metric

variable {gN : Metric E N} {gM : Metric E' M}

instance [gN.IsStrong] (W : Opens N) : (gN.restrict W).IsStrong :=
  ⟨fun x ↦ IsStrong.isInvertible (g := gN) x.1⟩

/-- Every isometric map between the manifolds restricts to an open subset. -/
theorem IsIsometricMap.comp_opens_val (h : gN.IsIsometricMap gM ψ₁) (W : Opens N) :
    (gN.restrict W).IsIsometricMap gM (fun y : W ↦ ψ₁ y) :=
  (IsIsometricOn.of_isIsometricMap h h.contMDiff W).isIsometricMap one_ne_zero

section General

variable [gN.IsStrong] [gM.IsStrong] [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M] [T2Space M]
  (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
  (h₁ : gN.IsIsometricMap gM ψ₁) (h₂ : gN.IsIsometricMap gM ψ₂)
  (hψ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ₁) (hψ₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ₂)
  (hs₁ : ∀ x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₁ x))
  (hs₂ : ∀ x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₂ x))
include hgN hgM h₁ h₂ hψ₁ hψ₂ hs₁ hs₂

theorem IsIsometricMap.eventuallyEq_of_t2 [T2Space N] (h : FirstOrderEqAt E E' ψ₁ ψ₂ x) :
    ψ₁ =ᶠ[𝓝 x] ψ₂ := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := 3) (by norm_num)
  rw [Filter.EventuallyEq, ← map_expAt_nhds hgN x, eventually_map]
  filter_upwards [h₁.eventually_expAt hψ₁ hs₁ hgN hgM x, h₂.eventually_expAt hψ₂ hs₂ hgN hgM x]
    with v h3 h4
  rw [← h3, ← h4]
  exact congrArg gM.exp (h v)

/-- **The open step of Lemma 3.1**: two C² isometric maps with onto derivatives that agree to first
order at `x` agree near `x`. -/
theorem IsIsometricMap.eventuallyEq (h : FirstOrderEqAt E E' ψ₁ ψ₂ x) : ψ₁ =ᶠ[𝓝 x] ψ₂ := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := 3) (by norm_num)
  let W : Opens N := ⟨(chartAt E x).source, (chartAt E x).open_source⟩
  haveI : T2Space W := T2Space.of_injective_continuous (f := fun y : W ↦ chartAt E x y)
    (fun a b hab ↦ Subtype.ext ((chartAt E x).injOn a.2 b.2 hab))
    ((chartAt E x).continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2)
  have hd : ∀ {ψ : N → M}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ → ∀ (y : W) (v : E),
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : W ↦ ψ y) y v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ y.1 v :=
    fun hψ y v ↦ mfderiv_comp_opens_val (hψ.mdifferentiable two_ne_zero _) v
  have hc : ∀ {ψ : N → M}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 (fun y : W ↦ ψ y) := fun hψ ↦ hψ.comp contMDiff_subtype_val
  have hs : ∀ {ψ : N → M}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ →
      (∀ x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x)) →
      ∀ y : W, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : W ↦ ψ y) y) := fun hψ hs y a ↦ by
    obtain ⟨v, hv⟩ := hs y.1 a
    exact ⟨v, (hd hψ y v).trans hv⟩
  have hx : x ∈ W := mem_chart_source E x
  have h3 := (firstOrderEqAt_iff.1 h)
  have h4 := IsIsometricMap.eventuallyEq_of_t2 (hgN.restrict W) hgM (h₁.comp_opens_val W)
    (h₂.comp_opens_val W) (hc hψ₁) (hc hψ₂) (hs hψ₁ hs₁) (hs hψ₂ hs₂) (x := ⟨x, hx⟩)
    (firstOrderEqAt_iff.2 ⟨h3.1, fun v ↦ (hd hψ₁ ⟨x, hx⟩ v).trans
      ((h3.2 v).trans (hd hψ₂ ⟨x, hx⟩ v).symm)⟩)
  rw [← map_nhds_subtype_coe_eq_nhds hx (W.isOpen.mem_nhds hx)]
  exact h4

/-- **Lemma 3.1, for strong metrics**: `dψᵢ` onto replaces the equality of finite dimensions. -/
theorem IsIsometricMap.eq_of_firstOrderEqAt_of_surjective [PreconnectedSpace N]
    (h : FirstOrderEqAt E E' ψ₁ ψ₂ x) : ψ₁ = ψ₂ := by
  have hA : IsClopen {x | FirstOrderEqAt E E' ψ₁ ψ₂ x} := by
    refine ⟨isClosed_setOf_firstOrderEqAt h₁.contMDiff h₂.contMDiff, isOpen_iff_mem_nhds.2 ?_⟩
    intro y hy
    have h3 := IsIsometricMap.eventuallyEq hgN hgM h₁ h₂ hψ₁ hψ₂ hs₁ hs₂ hy
    exact (eventually_eventually_nhds.2 h3).mono fun z hz ↦ firstOrderEqAt_of_eventuallyEq hz
  have h4 := hA.eq_univ ⟨x, h⟩
  exact funext fun y ↦ (firstOrderEqAt_iff.1 (h4 ▸ mem_univ y : y ∈ {x | _})).1

end General

section EqualDimension

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E) 3 N]
  [IsManifold 𝓘(ℝ, E') 3 M] [T2Space M]
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
include hdim hgN hgM

/-- **Sbierski, Lemma 3.1**: two C² isometric maps `ψ₁, ψ₂ : N → M` from a connected Lorentzian
manifold to a Hausdorff one of the same finite dimension, with `ψ₁(p) = ψ₂(p)` and `dψ₁(p) = dψ₂(p)` at
one point `p`, are equal. -/
theorem IsIsometricMap.eq_of_firstOrderEqAt [PreconnectedSpace N]
    (h₁ : gN.IsIsometricMap gM ψ₁) (h₂ : gN.IsIsometricMap gM ψ₂)
    (hψ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ₁) (hψ₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ψ₂)
    {p : N} (h : FirstOrderEqAt E E' ψ₁ ψ₂ p) : ψ₁ = ψ₂ :=
  IsIsometricMap.eq_of_firstOrderEqAt_of_surjective hgN hgM h₁ h₂ hψ₁ hψ₂
    (h₁.mfderiv_surjective hdim) (h₂.mfderiv_surjective hdim) h

variable {n : ℕ∞ω} {V : Opens N} {f f' : N → M}

/-- **Lemma 3.1 on a connected open set** `V`, for maps defined and isometric on `V` only. -/
theorem IsIsometricOn.eqOn_of_firstOrderEqAt (hn : 2 ≤ n) (hV : IsPreconnected (V : Set N))
    (h₁ : gN.IsIsometricOn gM n V f) (h₂ : gN.IsIsometricOn gM n V f') {p : N} (hp : p ∈ V)
    (h : FirstOrderEqAt E E' f f' p) : EqOn f f' V := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  haveI : PreconnectedSpace V := Subtype.preconnectedSpace hV
  obtain ⟨h3, h4⟩ := (isIsometricOn_iff hn0).1 h₁
  obtain ⟨h5, h6⟩ := (isIsometricOn_iff hn0).1 h₂
  obtain ⟨h7, h8⟩ := firstOrderEqAt_iff.1 h
  have h9 := IsIsometricMap.eq_of_firstOrderEqAt hdim (hgN.restrict V) hgM h3 h5 (h4.of_le hn)
    (h6.of_le hn) (p := ⟨p, hp⟩) (firstOrderEqAt_iff.2 ⟨h7, fun v ↦
      (mfderiv_comp_opens_val (x := ⟨p, hp⟩) (h₁.mdifferentiableAt hn0 hp) v).trans
        ((h8 v).trans (mfderiv_comp_opens_val (x := ⟨p, hp⟩)
          (h₂.mdifferentiableAt hn0 hp) v).symm)⟩)
  exact fun x hx ↦ congrFun h9 ⟨x, hx⟩

/-- **Rigidity of the isometric maps**, without time orientations: `Causal.CBG.IsRigidFor`. -/
theorem isRigidFor_isIsometricOn (hn : 2 ≤ n) :
    Causal.CBG.IsRigidFor (fun (V : Opens N) (f : N → M) ↦ gN.IsIsometricOn gM n V f) := by
  rintro V hV f f' hf hf' O hOV ⟨p, hp⟩ hO
  exact IsIsometricOn.eqOn_of_firstOrderEqAt hdim hgN hgM hn hV.isPreconnected hf hf' (hOV hp)
    (firstOrderEqAt_of_eventuallyEq (eventually_of_mem (O.isOpen.mem_nhds hp) hO))

/-- **A1 for smooth Lorentzian metrics**, the field `Causal.CBG.Geometry.rigid`: two morphisms on a
connected open `V`, with values in a Hausdorff manifold of the same dimension, that agree on a
non-empty open subset of `V` agree on `V`. The source need not be Hausdorff. -/
theorem _root_.Lorentz.TimeOrientation.isRigidFor (τN : TimeOrientation gN)
    (τM : TimeOrientation gM) (hn : 2 ≤ n) :
    Causal.CBG.IsRigidFor (fun (V : Opens N) (f : N → M) ↦ τN.IsMorOn τM n V f) :=
  fun V hV f f' hf hf' ↦ isRigidFor_isIsometricOn hdim hgN hgM hn V hV f f' hf.1 hf'.1

end EqualDimension

end Metric

end Lorentz
