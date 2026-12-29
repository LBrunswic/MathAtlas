import GX.BBS.CollisionGlue
import GX.BBS.InextensibleCurves
import GX.BBS.InteractionClause
import GX.BBS.CommonSubExtension
import GX.Lorentz.CauchyTrap
import GX.Lorentz.ParticleSplitting

/-!
# BBS § 6.5: Cauchy surfaces of a spacetime with an interaction; the level `τ = 1` is one of the spacetime with the collision, and one spacetime has two globally hyperbolic extensions with no common one

Target `T-bbs-s6-collision-cauchy` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N73 § 3), towards `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2766–2771). No label is marked. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> A space-like surface $S$ is a Cauchy surface if it is acausal and intersects every inextendible causal curve in $M$. (l.2451)

> A singular AdS spacetime is globally hyperbolic if it admits a Cauchy surface. (l.2465)

> The uniqueness of the maximal globally hyperbolic AdS extension is no longer true if we allow interactions. (l.2767–2768)

`M₂` is the spacetime of `GX.CollisionGlue`: in the part `I⁺(S₋)` of a globally hyperbolic particle structure `M₁`, `S₋` a slice before `p`, the past cone of a point `p` of a particle is replaced by that of the interaction `p₀` of `e(Σ)`, `Σ` the double of a triangle. `N₀ = I⁺(S₋) ∖ J⁻(p)` is open in both, `τ` is a time function of `M₁` with Cauchy levels, `τ(p) = 0`.

## Main declarations

* **The definition** (every `κ`) `IsCauchySurfaceV A S`: l.2451 word for word, « causal curve » being the curve of record with its clause at the interactions, `IsCurveV` (DEC-269 (c)), and « inextendible » the reading of record, no causal curve extends it by a new point (`IsInextendibleFor`). `IsGloballyHyperbolicV`: l.2465. **With no interaction they are the definitions of record**: `isCauchySurfaceV_iff` (`κ ≤ 0`), `isGloballyHyperbolicV_iff`. `IsCauchySurfaceV.existsUnique`: an inextendible curve meets `S` at exactly one point.
* **Why a definition is needed** `IsCollisionChart.causality_false`: `IsCauchySurfaceFor` asks a Causality made of the curves with no clause at `p₀`; there is none in `M₂`. `leCausality A` has the causal relation of `A` and no chronology; its inextensible curves are the maximal causal curves of `A` (`inextensible_iff`).
* **`τ = 1` is a Cauchy surface of `M₂`** `IsCollisionChart.isCauchySurfaceV`, from what is used of `M₂` (`IsCollisionChart`): closed, space-like, acausal, met by every inextendible causal curve. `IsCollisionChart.isCurveV_iff`: in `M₂` every causal curve that is only continuous at `p₀` has the clause there, so the result is the same for the two classes. `IsCollisionChart.isCausal`.
* **Of `N₀`** `isCauchySurfaceFor_common`, in the sense of record.
* **The assembly** `exists_two_extensions`: every `M₁`, every `p` on a particle of angle `< 2π`; `S`, `N₀`, `M₂` with `AreTwoExtensions` (one `S`, a Cauchy surface of `N₀`, `M₁`, `M₂`), and no Hausdorff `M₃` that receives `M₁` and `M₂` by isometric embeddings that agree on `N₀` (`no_common_extension`). `S` is compact if `M₁` has a compact Cauchy surface.
* **Instances** `instance_two_extensions`: `ℝ × HypPlaneCone θ`, every `θ ∈ ]0, 2π[`; `instance_two_extensions_compact`: `ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`, every point of its particles.
* **Tools** `extensible_of_compact`: no imprisonment where there is a time function, for a locally static Causality; `le_of_tendsto_interaction`; `kle_of_vertex`: the clause at the vertex of `e(Σ)`.

## The proof

*The common part.* `N₀` is a future set of `M₂`: `σ + t` does not decrease along a causal curve that is off the closed past cone of `p₀` (`past_cone_notMem`). An inextendible curve that misses `τ = 1` is on one side. If it is in `N₀` with `τ > 1`, it lies on a curve of `M₁` that goes down to `τ = 1` inside `N₀`, so it goes on in the past. If it is once in `N₀` with `τ < 1`, it goes on in the future in the same way.
*The past cone.* If the curve stays in the closed past cone, `t ≤ 0` increases along it and it stays in a compact set of `e(Σ)`. If `t → 0` it tends to `p₀`, or is at `p₀`: at `p₀` continuity is enough, and a radial curve goes on. If `t ≤ ℓ < 0`, it stays in a compact set of `e(Σ) ∖ {p₀}`, a particle structure where `t` is a time function; it has an end point, on the cone over `[v₁, v₂]` or not, and goes on.
*The clause at `p₀`.* A causal curve comes to `p₀` from its closed past cone and goes to its closed future cone, and the segments of `ℝ^{1,2}` from and to `0` are causal in the charts.

## Hypothesis checklist

| the target | here |
|---|---|
| `S = τ⁻¹(1) ⊂ N₀` closed, edgeless, acausal in `M₂` | ✓ `A₂.IsSpacelikeSurface`, `IsAchronalFor (A₂.IsCurveV (KLe (-1)))` |
| met by every inextensible curve of record, `IsCurveV` | ✓ `isCauchySurfaceV`; at exactly one point, `existsUnique` |
| a Cauchy surface of `N₀` | ✓ of record, and `IsCauchySurfaceV` |
| agreement with the definition of record | ✓ `isCauchySurfaceV_iff`; `κ ≤ 0`, `C` a Causality of record |
| `M₁` globally hyperbolic, particles only | ✓ `IsParticleStructure`, `IsGloballyHyperbolicFor`; ⚠ Hausdorff and second countable (DEC-338 (a)) |
| § 6.5: `S` compact (l.2578) | ✓ not needed; kept if `M₁` has a compact Cauchy surface |

## SCOPE (disclosed)

* **(a) No maximal extension** is built, of `N₀` or of `M₂`; the statement of record of l.2767–2768 has them, `GX.InteractionExists.exists_two_maximal_extensions` (DEC-352). The second paragraph (l.2773–2779) is `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy`. `Σ` is that of l.2844–2848 and, as in l.2934, two particles collide and one goes out; the gluing is not that of l.2921–2928 or l.3053–3059.
* **(b) « Space-like surface »** in `IsCauchySurfaceV` is that of record, whose local clauses use the curves with no clause at the interactions; `S` contains no interaction. It asks `C¹` off the lines; that `S` is `C^∞` there is stated in `M₁` only.
* **(c) Global hyperbolicity of `M₂`** is l.2465, the existence of a Cauchy surface. A time function with Cauchy levels (l.2476), a splitting (l.2552) and compact diamonds are not proved for `M₂`.
* **(d) `M₃`** is any Hausdorff structure at κ = −1; the embeddings must agree on `N₀`. That `M₁` and `M₂` are not isometric by another map is immediate, `M₁` having no interaction.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. `past_cone_notMem` is from `lean-gx/campaign/T-bbs-s6-collision-glue/AUDIT-1.json`, `no_common_extension` from the planner's probe of N73.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Relation
open scoped NNReal
open GX.HSTri GX.HSTri.SideTriangle GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.InextensibleCurves

namespace GX.CollisionCauchy

universe u v

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Cauchy surfaces for a class of curves, and at an interaction -/

section Classes

/-- **A curve of the class `Γ` over the interval `I`**: `I` is a non-empty interval, and on every segment `[a, b]` of `I`, `a < b`,
the map `c`, reparametrised by `[0, 1]`, is in `Γ`. -/
def CurveOver {M : Type*} (Γ : (ℝ → M) → Prop) (I : Set ℝ) (c : ℝ → M) : Prop :=
  I.Nonempty ∧ I.OrdConnected ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → Γ fun r => c (a + (b - a) * r)

/-- **An inextendible curve of the class `Γ`**: no curve of `Γ` extends it, up to a reparametrisation, by a point which is not on it.
For the causal curves without the clause at the interactions this is `GX.InextensibleCurves.IsMaximalCausalCurve` (`isInextendibleFor_iff`). -/
def IsInextendibleFor {M : Type*} (Γ : (ℝ → M) → Prop) (I : Set ℝ) (c : ℝ → M) : Prop :=
  CurveOver Γ I c ∧ ¬ ∃ I' c', CurveOver Γ I' c' ∧
    (∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ MapsTo φ I I' ∧ (φ '' I).OrdConnected ∧ ∀ t ∈ I, c' (φ t) = c t) ∧
    ∃ t' ∈ I', ∀ t ∈ I, c' t' ≠ c t

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **A Cauchy surface of a spacetime that may have interactions** (l.2451): « A space-like surface `S` is a Cauchy surface if it is
acausal and intersects every inextendible causal curve in `M` », the causal curves being those of record, with their clause at the
interactions (`IsCurveV`, DEC-269 (c)). -/
def IsCauchySurfaceV (A : SingularKStructure κ M) (S : Set M) : Prop :=
  A.IsSpacelikeSurface S ∧ IsAchronalFor (A.IsCurveV (KLe κ)) univ S ∧
    ∀ (I : Set ℝ) (c : ℝ → M), IsInextendibleFor (A.IsCurveV (KLe κ)) I c → (c '' I ∩ S).Nonempty

/-- **Globally hyperbolic** (l.2465), for a spacetime that may have interactions: some Cauchy surface exists. -/
def IsGloballyHyperbolicV (A : SingularKStructure κ M) : Prop := ∃ S, IsCauchySurfaceV A S

variable {A : SingularKStructure κ M} {S : Set M}

theorem isInextendibleFor_iff {I : Set ℝ} {c : ℝ → M} : IsInextendibleFor (A.IsCurve (KLe κ)) I c ↔ IsMaximalCausalCurve A I c :=
  and_congr Iff.rfl (not_congr (exists_congr fun _ => exists_congr fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩))

/-- If the clause at the interactions holds for every causal curve, the definition is the one with no clause,
`GX.InextensibleCurves.IsCauchySurfaceOfCurves`. -/
theorem isCauchySurfaceV_iff_of_forall (h : ∀ γ, A.IsCurveV (KLe κ) γ ↔ A.IsCurve (KLe κ) γ) :
    IsCauchySurfaceV A S ↔ IsCauchySurfaceOfCurves A S := by
  have e : A.IsCurveV (KLe κ) = A.IsCurve (KLe κ) := funext fun γ => propext (h γ)
  unfold IsCauchySurfaceV IsCauchySurfaceOfCurves
  rw [e]
  simp only [isInextendibleFor_iff]
  exact Iff.rfl

/-- **With no interaction, the definition of record**: `κ ≤ 0`, `C` a Causality of record of `A`. -/
theorem isCauchySurfaceV_iff {C : Causal.Causality M} (hκ : κ ≤ 0) (hA : ∀ x, ¬ A.IsInteraction x)
    (hC : C.toPrecausality = A.precausality) : IsCauchySurfaceV A S ↔ A.IsCauchySurfaceFor C S :=
  (isCauchySurfaceV_iff_of_forall fun _ => isCurveV_iff_of_not_interaction fun _ _ => hA _).trans (isCauchySurfaceFor_iff hκ hA hC).symm

/-- **With particles only, « globally hyperbolic » of record**. -/
theorem isGloballyHyperbolicV_iff {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) :
    IsGloballyHyperbolicV A ↔ A.IsGloballyHyperbolic :=
  (exists_congr fun _ => isCauchySurfaceV_iff_of_forall fun _ => isCurveV_iff_of_not_interaction fun _ _ => hA.not_isInteraction _).trans
    (isGloballyHyperbolic_iff_curves hA).symm

/-- **An inextendible causal curve meets a Cauchy surface at exactly one point.** -/
theorem IsCauchySurfaceV.existsUnique (h : IsCauchySurfaceV A S) {I : Set ℝ} {c : ℝ → M} (hc : IsInextendibleFor (A.IsCurveV (KLe κ)) I c) :
    ∃! x, x ∈ c '' I ∩ S := by
  obtain ⟨x, hx⟩ := h.2.2 I c hc
  have key : ∀ a ∈ I, ∀ b ∈ I, a < b → c a ∈ S → c b ∈ S → c a = c b := fun a ha b hb hab hSa hSb => by
    by_contra hne
    refine h.2.1 _ (hc.1.2.2 a ha b hb hab) (fun _ _ => trivial) (by simpa using hSa) (by simpa using hSb) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa using Ne.symm hne
  refine ⟨x, hx, ?_⟩
  obtain ⟨⟨a, ha, rfl⟩, hSa⟩ := hx
  rintro _ ⟨⟨b, hb, rfl⟩, hSb⟩
  rcases lt_trichotomy a b with h1 | rfl | h1
  · exact (key a ha b hb h1 hSa hSb).symm
  · rfl
  · exact key b hb a ha h1 hSb hSa

end Classes

/-! ## 2. The causal relation of a structure with interactions, as a Causality without chronology -/

section Le

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **The causal relations of `A`, with the empty chronology.** A structure with an interaction has in general no Causality of record
(`causality_false`); this one has its causal curves, which is enough to speak of inextendible curves. -/
def leCausality (A : SingularKStructure κ M) : Causal.Causality M where
  le := A.precausality.le
  lt _ _ _ := False
  le_mem_left := A.precausality.le_mem_left
  le_mem_right := A.precausality.le_mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl := A.precausality.le_refl
  le_trans := A.precausality.le_trans
  lt_trans h _ := h
  le_mono := A.precausality.le_mono
  lt_mono _ _ _ h := h
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues W S hS V hV x y := ⟨(A.precausality_glues W S hS V hV x y).1, fun h => h.elim⟩

variable {A : SingularKStructure κ M}

/-- One causal curve is enough. -/
theorem le_iff (hκ : κ ≤ 0) {U : Opens M} {x y : M} : (leCausality A).le U x y ↔ CurveJoin (A.IsCurve (KLe κ)) U x y :=
  GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ)

theorem causalCurveIn_iff (hκ : κ ≤ 0) {I : Set ℝ} {c : ℝ → M} : (leCausality A).CausalCurveIn ⊤ I c ↔ IsCausalCurveOver A I c := by
  have key : ∀ {a b : ℝ}, a < b → ((leCausality A).CausalCurveOn ⊤ c a b ↔ A.IsCurve (KLe κ) fun r => c (a + (b - a) * r)) := by
    intro a b hab
    have hk : 0 < b - a := sub_pos.2 hab
    rw [isCurve_iff_curveOn (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ) fun _ h => kle_refl h]
    change Causal.CurveOn (leCausality A).le ⊤ c a b ↔ Causal.CurveOn (leCausality A).le ⊤ _ 0 1
    constructor
    · intro h
      refine (Causal.CurveOn.comp_affine (a' := 0) (b' := 1) (m := a) hk (c := c) ?_).congr fun r _ => by rw [add_comm]
      rwa [mul_zero, zero_add, mul_one, sub_add_cancel]
    · intro h
      refine (Causal.CurveOn.comp_affine (a' := a) (b' := b) (m := -(b - a)⁻¹ * a) (c := fun r => c (a + (b - a) * r)) (inv_pos.2 hk) ?_).congr fun t _ => ?_
      · rwa [show (b - a)⁻¹ * a + -(b - a)⁻¹ * a = 0 by ring, show (b - a)⁻¹ * b + -(b - a)⁻¹ * a = 1 by field_simp; ring]
      · show c (a + (b - a) * ((b - a)⁻¹ * t + -(b - a)⁻¹ * a)) = c t
        congr 1
        field_simp
        ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb hab => (key hab).1 (h3 a ha b hb)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha b hb => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (key hab).2 (h3 a ha b hb hab)
    · exact ⟨fun _ _ => trivial, fun t _ N _ _ => ⟨t - 1, t + 1, by linarith, by linarith,
        fun s hs s' hs' _ h _ => by linarith [hs.1, hs'.2]⟩⟩
    · exact Causal.CurveOn.of_lt hab

/-- The inextensible curves of `leCausality A` are the maximal causal curves of `A`. -/
theorem inextensible_iff (hκ : κ ≤ 0) {I : Set ℝ} {c : ℝ → M} : (leCausality A).Inextensible ⊤ I c ↔ IsMaximalCausalCurve A I c :=
  and_congr (causalCurveIn_iff hκ) (not_congr (exists_congr fun _ => exists_congr fun _ =>
    ⟨fun h => ⟨(causalCurveIn_iff hκ).1 h.1, h.2, h.3⟩, fun h => ⟨(causalCurveIn_iff hκ).2 h.1, h.2, h.3⟩⟩))

theorem causallyArcConnected : (leCausality A).CausallyArcConnected := by
  rw [Causal.Causality.CausallyArcConnected, Causal.Causality.causallyArcConnectedOn_iff]
  intro U _ p q
  refine ⟨fun h => ?_, fun h => h.elim⟩
  exact exists_curveOn_of_transGen_curveJoin (leCausality A).isRelFamily_le (fun γ hγ hγU => hγ.curveOn_Icc le_rfl le_rfl hγU) h

/-- An extension in an open part is an extension in the whole. -/
theorem extensible_of_isIso {N : Type*} [TopologicalSpace N] {B : SingularKStructure κ N} (hκ : κ ≤ 0) {ψ : OpenPartialHomeomorph M N}
    (hψ : A.IsIso B ψ) (hs : ψ.source = univ) {I : Set ℝ} {c : ℝ → M} (h : ∃ I' c', StrictlyExtends A I c I' c') :
    (leCausality B).Extensible ⊤ I (ψ ∘ c) := by
  obtain ⟨I', c', h1, ⟨φ, p1, p2, p3, p4⟩, t', ht', h3⟩ := h
  have hin : Function.Injective ψ := fun x y h => ψ.injOn (hs ▸ mem_univ x) (hs ▸ mem_univ y) h
  exact ⟨I', ψ ∘ c', (causalCurveIn_iff hκ).2 ⟨h1.1, h1.2.1, fun a ha b hb hab => hψ.isCurve (isKInvariant_kle κ) (h1.2.2 a ha b hb hab)
    fun _ _ => hs ▸ mem_univ _⟩, ⟨φ, p1, p2, p3, fun t ht => congrArg ψ (p4 t ht)⟩, t', ht', fun t ht e => h3 t ht (hin e)⟩

end Le

/-! ## 3. A causal curve that stays in a compact set, where there is a time function, is extensible -/

section Trap

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {I : Set ℝ} {c : ℝ → M}

/-- **No imprisonment.** `C` causally arc-connected, causal and locally static, `f` continuous and strictly increasing along the causal
relation: a causal curve that stays, from a time on, in a compact set, has an end point and goes on. At a cluster point `z` of the end, the
curve would leave a compact ball of a static chart through a point `q` of the sphere with `z ≤ q` nearly, and `f q ≤ f z`. -/
theorem extensible_of_compact [T2Space M] (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hl : GX.CauchyTrap.IsLocStatic C) {f : M → ℝ}
    (hf : Continuous f) (hfs : ∀ x y, C.le ⊤ x y → x ≠ y → f x < f y) {K : Set M} (hK : IsCompact K) (hc : C.CausalCurveIn ⊤ I c) {s₁ : ℝ}
    (hs₁ : s₁ ∈ I) (hmem : ∀ s ∈ I, s₁ ≤ s → c s ∈ K) : C.Extensible ⊤ I c := by
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → f (c s) ≤ f (c s') := fun s hs s' hs' h => by
    by_cases e : c s = c s'
    · rw [e]
    · exact (hfs _ _ (hc.le_of_le hs hs' h) e).le
  haveI : Nonempty I := ⟨⟨s₁, hs₁⟩⟩
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt (f := (atTop : Filter I)) (u := fun s : I => c s)
    (le_principal_iff.2 (mem_map.2 (by filter_upwards [eventually_ge_atTop (⟨s₁, hs₁⟩ : I)] with s hs using hmem s s.2 hs)))
  rw [mapClusterPt_iff_frequently] at hz
  have hfz : ∀ s ∈ I, f (c s) ≤ f z := fun s hs => by
    by_contra hn
    obtain ⟨s', h1, h2⟩ := ((hz _ ((isOpen_lt hf continuous_const).mem_nhds (not_le.1 hn))).and_eventually (eventually_ge_atTop (⟨s, hs⟩ : I))).exists
    exact absurd (hmono s hs s' s'.2 h2) (not_le.2 h1)
  obtain ⟨X, _, _, _, e, hze, he⟩ := hl z
  obtain ⟨R₀, hR₀, hK₀⟩ := Metric.exists_isCompact_closedBall (e z)
  obtain ⟨R₁, hR₁, ht₁⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hze)
  obtain ⟨R, hR, h1, h2⟩ : ∃ R, 0 < R ∧ R ≤ R₀ ∧ R < R₁ :=
    ⟨min R₀ (R₁ / 2), lt_min hR₀ (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hKR : IsCompact (Metric.closedBall (e z) R) := hK₀.of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall h1)
  have hsub : Metric.closedBall (e z) R ⊆ e.target := (Metric.closedBall_subset_ball h2).trans ht₁
  -- the points of the sphere where `f ≤ f z` are not after `z`
  set Q : Set (ℝ × X) := Metric.closedBall (e z) R ∩ {q | R ≤ dist q (e z) ∧ f (e.symm q) ≤ f z} with hQ
  have hQc : IsCompact Q := by
    refine hKR.of_isClosed_subset ?_ inter_subset_left
    have h3 : ContinuousOn (fun q => (dist q (e z), f (e.symm q))) (Metric.closedBall (e z) R) :=
      (continuous_id.dist continuous_const).continuousOn.prodMk (hf.comp_continuousOn (e.continuousOn_symm.mono hsub))
    have h4 := h3.preimage_isClosed_of_isClosed Metric.isClosed_closedBall (t := {w : ℝ × ℝ | R ≤ w.1 ∧ w.2 ≤ f z})
      ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd continuous_const))
    exact h4
  have hQpos : ∀ q ∈ Q, 0 < dist (e z).2 q.2 - (q.1 - (e z).1) := fun q hq => by
    by_contra hn
    have h3 : dist (e z).2 q.2 ≤ q.1 - (e z).1 := by linarith
    have h4 : q.1 - (e z).1 < R₁ := by
      have := hq.1
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at this
      linarith [le_abs_self (q.1 - (e z).1), this.1]
    have h5 := (GX.CauchyTrap.rel_of_ball he (N := ⊤) (p := e z) (q := q) ht₁ (fun _ _ => trivial) h4).1 h3
    rw [e.left_inv hze] at h5
    have hne : z ≠ e.symm q := fun h => by
      have h6 : e z = q := by rw [h, e.right_inv (hsub hq.1)]
      have h7 : R ≤ dist q (e z) := hq.2.1
      rw [h6, dist_self] at h7; linarith
    exact absurd (hfs _ _ h5 hne) (not_lt.2 hq.2.2)
  obtain ⟨m, hm, hmQ⟩ : ∃ m > 0, ∀ q ∈ Q, m ≤ dist (e z).2 q.2 - (q.1 - (e z).1) := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by rw [h] at hq; exact absurd hq (notMem_empty _)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hQc.exists_isMinOn h (f := fun q => dist (e z).2 q.2 - (q.1 - (e z).1)) (by fun_prop)
      exact ⟨_, hQpos q₀ hq₀, fun q hq => hmin hq⟩
  -- a time at which the curve is very near `z`
  obtain ⟨δ, hδ, hδR, hδm⟩ : ∃ δ, 0 < δ ∧ δ < R ∧ 2 * δ < m := ⟨min (R / 2) (m / 4), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (R / 2) (m / 4)]⟩
  obtain ⟨s₂, h3, h4⟩ := (hz _ ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    (⟨hze, Metric.mem_ball_self hδ⟩ : z ∈ e.source ∩ e ⁻¹' Metric.ball (e z) δ))).exists
  -- from then on it stays in the ball
  set O : Set M := e.source ∩ e ⁻¹' Metric.ball (e z) R with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage Metric.isOpen_ball
  have hcl : closure O ⊆ e.source ∩ e ⁻¹' Metric.closedBall (e z) R := by
    have h5 : IsClosed (e.symm '' Metric.closedBall (e z) R) := (hKR.image_of_continuousOn (e.continuousOn_symm.mono hsub)).isClosed
    have h6 : O ⊆ e.symm '' Metric.closedBall (e z) R := fun x hx => ⟨e x, Metric.ball_subset_closedBall hx.2, e.left_inv hx.1⟩
    intro x hx
    obtain ⟨q, hq, rfl⟩ := closure_minimal h6 h5 hx
    exact ⟨e.map_target (hsub hq), by rw [mem_preimage, e.right_inv (hsub hq)]; exact hq⟩
  have hstay : ∀ s ∈ I, (s₂ : ℝ) ≤ s → c s ∈ O := by
    intro s₃ hs₃ h23
    by_contra hn
    have hcont : ContinuousOn c (Icc s₂ s₃) := Causal.CurveOn.continuousOn C.isRelFamily_le (hc.curve s₂ s₂.2 s₃ hs₃)
    have hZ : IsCompact (Icc (s₂ : ℝ) s₃ ∩ c ⁻¹' Oᶜ) :=
      isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc hOo.isClosed_compl) inter_subset_left
    obtain ⟨σ, ⟨hσ, hσO⟩, hmin⟩ := hZ.exists_isLeast ⟨s₃, right_mem_Icc.2 h23, hn⟩
    have hs₂O : c s₂ ∈ O := ⟨h3, Metric.ball_subset_ball hδR.le h4⟩
    have hlt : (s₂ : ℝ) < σ := lt_of_le_of_ne hσ.1 fun h => hσO (h ▸ hs₂O)
    have hσI : σ ∈ I := hc.ordConnected.out s₂.2 hs₃ hσ
    have hin : ∀ u ∈ Ico (s₂ : ℝ) σ, c u ∈ O := fun u hu => by
      by_contra hu'
      exact absurd (hmin ⟨⟨hu.1, hu.2.le.trans hσ.2⟩, hu'⟩) (not_le.2 hu.2)
    have hσcl : c σ ∈ closure O := by
      haveI : (𝓝[<] σ).NeBot := inferInstance
      have hle : 𝓝[<] σ ≤ 𝓝[Icc (s₂ : ℝ) s₃] σ := by
        refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
        filter_upwards [Ico_mem_nhdsLT hlt] with u hu using ⟨hu.1, hu.2.le.trans hσ.2⟩
      exact mem_closure_of_tendsto ((hcont σ hσ).mono_left hle) (by filter_upwards [Ico_mem_nhdsLT hlt] with u hu using hin u hu)
    obtain ⟨g1, g2⟩ := hcl hσcl
    have hall : ∀ u ∈ Icc (s₂ : ℝ) σ, c u ∈ e.source := fun u hu => by
      rcases hu.2.eq_or_lt with h | h
      · rw [h]; exact g1
      · exact (hin u ⟨hu.1, h⟩).1
    have h5 : C.CausalCurveOn (Causal.chartSource e) c s₂ σ := (hc.curve s₂ s₂.2 σ hσI).restrict le_rfl le_rfl le_top hall
    have h6 := h5.le_of_le le_rfl hlt.le le_rfl
    have h7 := Causal.staticLe.dist_le ((he _ le_rfl _ (C.le_mem_left h6) _ (C.le_mem_right h6)).1.1 h6)
    have hq : e (c σ) ∈ Q := by
      refine ⟨g2, ?_, ?_⟩
      · by_contra h8
        exact hσO ⟨g1, not_le.1 h8⟩
      · rw [e.left_inv g1]; exact hfz σ hσI
    have h8 := hmQ _ hq
    have h9 : dist (e (c s₂)) (e z) < δ := h4
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h9
    have h10 := dist_triangle (e z).2 (e (c s₂)).2 (e (c σ)).2
    rw [dist_comm (e z).2 (e (c s₂)).2] at h10
    linarith [(abs_lt.1 h9.1).1, h9.2]
  exact GX.CauchyTrap.extensible_of_mem_closedBall hC hcaus he h2 hKR ht₁ hc s₂.2 fun s hs h => ⟨(hstay s hs h).1, Metric.ball_subset_closedBall (hstay s hs h).2⟩

end Trap

/-! ## 4. A causal curve that tends to an interaction -/

section Adjoin

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- A curve of record depends only on its values on `[0, 1]`, every `κ`. -/
theorem isCurve_congr {R : KAmb 2 → KAmb 2 → Prop} {γ γ' : ℝ → M} (hγ : A.IsCurve R γ) (h : ∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ s) :
    A.IsCurve R γ' := by
  obtain ⟨hc, hreg, hline⟩ := isCurve_iff.1 hγ
  have hw : ∀ s, ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', id u ∈ parWin s ε ∧ γ' u = γ (id u) := fun s ε hε => ⟨ε, hε, fun u hu => ⟨hu, h u hu.2⟩⟩
  exact isCurve_iff.2 ⟨hc.congr h, fun s hs hr => regClause_transfer (hw s) (fun _ _ h => h) (hreg s hs (h s hs ▸ hr)),
    fun s hs hl => lineClauseS_transfer (hw s) (fun _ _ h => h) (hline s hs (h s hs ▸ hl))⟩

/-- **An interaction is an end point**: a causal curve on `[0, 1[` that tends to an interaction `p₀` at `1` is, with the value `p₀` at `1`, a
causal curve (`IsCurve`: at `p₀` only the continuity is asked). -/
theorem isCurve_of_tendsto_interaction {p₀ : M} (hp₀ : A.IsInteraction p₀) {g : ℝ → M} (h1 : g 1 = p₀) (hlim : Tendsto g (𝓝[<] 1) (𝓝 p₀))
    (h : ∀ b ∈ Ioo (0 : ℝ) 1, A.IsCurve (KLe κ) fun r => g (0 + (b - 0) * r)) : A.IsCurve (KLe κ) g := by
  have hw : ∀ s ∈ Ico (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1, s < b ∧ s / b ∈ Icc (0 : ℝ) 1 ∧ g s = (fun r => g (0 + (b - 0) * r)) (s / b) ∧
      ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', u / b ∈ parWin (s / b) ε ∧ g u = (fun r => g (0 + (b - 0) * r)) (u / b) := fun s hs => by
    refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    have hb : 0 < (s + 1) / 2 := by linarith [hs.1]
    have hsb : s < (s + 1) / 2 := by linarith [hs.2]
    generalize (s + 1) / 2 = b at hb hsb
    have e : ∀ u, g u = (fun r => g (0 + (b - 0) * r)) (u / b) := fun u => by
      show g u = g (0 + (b - 0) * (u / b))
      congr 1; field_simp; ring
    refine ⟨hsb, ⟨div_nonneg hs.1 hb.le, (div_le_one hb).2 hsb.le⟩, e s, fun ε hε => ⟨min (b * ε) (b - s), lt_min (mul_pos hb hε) (by linarith), fun u hu => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, e u⟩⟩⟩
    · have := hu.1.1; have := min_le_left (b * ε) (b - s)
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hb]; linarith
    · have := hu.1.2; have := min_le_left (b * ε) (b - s)
      rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hb]; linarith
    · exact div_nonneg hu.2.1 hb.le
    · exact (div_le_one hb).2 (by have := hu.1.2; have := min_le_right (b * ε) (b - s); linarith)
  rw [isCurve_iff]
  have hp₀' := isInteraction_iff.1 hp₀
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ p₀ → s ∈ Ico (0 : ℝ) 1 := fun s hs h => ⟨hs.1, lt_of_le_of_ne hs.2 fun e => h (e ▸ h1)⟩
  refine ⟨fun s hs => ?_, fun s hs hr => ?_, fun s hs hl => ?_⟩
  · rcases hs.2.eq_or_lt with e | e
    · subst e
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, h1]
      refine hlim.mono_left (nhdsWithin_mono _ fun u hu => lt_of_le_of_ne hu.1.2 hu.2)
    · obtain ⟨b, hb, hsb, h2, h3, h4⟩ := hw s ⟨hs.1, e⟩
      have h5 := (h b hb).1 _ h2
      have h6 : ContinuousWithinAt ((fun r => g (0 + (b - 0) * r)) ∘ fun u => u / b) (Icc 0 1 ∩ Iio b) s := by
        have hb0 := hb.1
        refine ContinuousWithinAt.comp (t := Icc 0 1) h5 (by fun_prop) fun u hu => ⟨div_nonneg hu.1.1 hb0.le, (div_le_one hb0).2 (le_of_lt hu.2)⟩
      have h7 : ContinuousWithinAt g (Icc 0 1 ∩ Iio b) s := h6.congr (fun u _ => by
        show g u = g (0 + (b - 0) * (u / b))
        congr 1; have := hb.1.ne'; field_simp; ring) h3
      exact (continuousWithinAt_inter (Iio_mem_nhds hsb)).1 h7
  · obtain ⟨b, hb, hsb, h2, h3, h4⟩ := hw s (hlt s hs fun e => hr (e ▸ hp₀'.1))
    exact regClause_transfer h4 (fun u v huv => div_lt_div_of_pos_right huv hb.1) ((h b hb).2.1 _ h2 (h3 ▸ hr))
  · obtain ⟨b, hb, hsb, h2, h3, h4⟩ := hw s (hlt s hs fun e => hp₀'.2 (e ▸ hl))
    exact lineClauseS_transfer h4 (fun u v huv => div_lt_div_of_pos_right huv hb.1) ((h b hb).2.2 _ h2 (h3 ▸ hl))

/-- **A causal curve that tends to an interaction `p₀` in the future is before `p₀`**, in every open set in which it stays. -/
theorem le_of_tendsto_interaction (hκ : κ ≤ 0) {p₀ : M} (hp₀ : A.IsInteraction p₀) {I : Set ℝ} {c : ℝ → M} (hc : (leCausality A).CausalCurveIn ⊤ I c)
    (hno : ∀ b, ¬ IsGreatest I b) (hlim : ∀ N : Opens M, p₀ ∈ N → ∃ s₀ ∈ I, ∀ s ∈ I, s₀ ≤ s → c s ∈ N) (N : Opens M) (hN : p₀ ∈ N) :
    ∃ s₀ ∈ I, ∀ s ∈ I, s₀ ≤ s → (leCausality A).le N (c s) p₀ := by
  obtain ⟨s₀, hs₀, h0⟩ := hlim N hN
  refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
  have hπ := Real.pi_pos
  set I' := Real.arctan '' I with hI'
  have hbdd : BddAbove I' := ⟨Real.pi / 2, by rintro _ ⟨t, -, rfl⟩; exact (Real.arctan_lt_pi_div_two t).le⟩
  set b := sSup I' with hb
  have hsb : Real.arctan s < b := by
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ I, s < t := by
      by_contra hn
      push Not at hn
      exact hno s ⟨hs, fun t ht => hn t ht⟩
    exact (Real.arctan_strictMono hst).trans_le (le_csSup hbdd (mem_image_of_mem _ ht))
  have hbπ : b ≤ Real.pi / 2 := csSup_le ⟨_, mem_image_of_mem _ hs⟩ (by rintro _ ⟨t, -, rfl⟩; exact (Real.arctan_lt_pi_div_two t).le)
  have hsπ := Real.neg_pi_div_two_lt_arctan s
  set a := Real.arctan s with ha
  set ψ : ℝ → ℝ := fun u => Real.tan (a + (b - a) * u) with hψ
  have hba : 0 < b - a := sub_pos.2 hsb
  have hin : ∀ u ∈ Ico (0 : ℝ) 1, a + (b - a) * u ∈ Ico a b := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hin' : ∀ u ∈ Ico (0 : ℝ) 1, a + (b - a) * u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun u hu =>
    ⟨hsπ.trans_le (hin u hu).1, (hin u hu).2.trans_le hbπ⟩
  have hψa : ∀ u ∈ Ico (0 : ℝ) 1, Real.arctan (ψ u) = a + (b - a) * u := fun u hu => Real.arctan_tan (hin' u hu).1 (hin' u hu).2
  have hψI : ∀ u ∈ Ico (0 : ℝ) 1, ψ u ∈ I ∧ s ≤ ψ u := fun u hu => by
    have h1 : s ≤ ψ u := Real.arctan_strictMono.le_iff_le.1 (by rw [hψa u hu]; exact (hin u hu).1)
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (⟨_, mem_image_of_mem _ hs⟩ : I'.Nonempty) (hin u hu).2
    rw [← hψa u hu] at h2
    exact ⟨hc.ordConnected.out hs ht ⟨h1, (Real.arctan_strictMono.lt_iff_lt.1 h2).le⟩, h1⟩
  have hψm : StrictMonoOn ψ (Ico 0 1) := fun u hu v hv huv => Real.arctan_strictMono.lt_iff_lt.1 (by
    rw [hψa u hu, hψa v hv]; nlinarith)
  have hψc : ContinuousOn ψ (Ico 0 1) := Real.continuousOn_tan_Ioo.comp (by fun_prop) hin'
  have h2 : (leCausality A).CausalCurveIn ⊤ (Ico 0 1) (c ∘ ψ) := hc.comp ⟨0, le_rfl, one_pos⟩ ordConnected_Ico hψm hψc fun u hu => (hψI u hu).1
  have h3 := (causalCurveIn_iff hκ).1 h2
  classical
  set g : ℝ → M := fun u => if u < 1 then c (ψ u) else p₀ with hg
  have hg1 : ∀ u, u < 1 → g u = c (ψ u) := fun u hu => if_pos hu
  have hg2 : g 1 = p₀ := if_neg (lt_irrefl _)
  have hcurve : A.IsCurve (KLe κ) g := by
    refine isCurve_of_tendsto_interaction hp₀ hg2 ?_ fun b' hb' => ?_
    · intro W hW
      obtain ⟨W', hW', hWo, hpW⟩ := mem_nhds_iff.1 hW
      obtain ⟨t, ht, h4⟩ := hlim ⟨W', hWo⟩ hpW
      have h5 : ∃ u₀ ∈ Ico (0 : ℝ) 1, t ≤ ψ u₀ := by
        have h6 : Real.arctan t < b := by
          obtain ⟨t', ht', hst⟩ : ∃ t' ∈ I, t < t' := by
            by_contra hn
            push Not at hn
            exact hno t ⟨ht, fun t' ht' => hn t' ht'⟩
          exact (Real.arctan_strictMono hst).trans_le (le_csSup hbdd (mem_image_of_mem _ ht'))
        have h7 : max 0 ((Real.arctan t - a) / (b - a)) ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by rw [div_lt_one hba]; linarith)⟩
        refine ⟨_, h7, Real.arctan_strictMono.le_iff_le.1 ?_⟩
        rw [hψa _ h7]
        have h8 := le_max_right 0 ((Real.arctan t - a) / (b - a))
        rw [div_le_iff₀ hba] at h8
        linarith
      obtain ⟨u₀, hu₀, h6⟩ := h5
      show ∀ᶠ u in 𝓝[<] 1, g u ∈ W
      filter_upwards [Ico_mem_nhdsLT hu₀.2] with u hu
      rw [hg1 u hu.2]
      have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
      exact hW' (h4 _ (hψI u hu').1 (h6.trans (hψm.monotoneOn hu₀ hu' hu.1)))
    · refine isCurve_congr (h3.2.2 0 ⟨le_rfl, one_pos⟩ b' ⟨hb'.1.le, hb'.2⟩ hb'.1) fun r hr => ?_
      exact hg1 _ (by nlinarith [hr.1, hr.2, hb'.1, hb'.2])
  have hψ0 : ψ 0 = s := by
    show Real.tan (a + (b - a) * 0) = s
    rw [mul_zero, add_zero]; exact Real.tan_arctan s
  refine (le_iff hκ).2 ⟨g, hcurve, fun u hu => ?_, by rw [hg1 0 one_pos, hψ0], hg2⟩
  rcases hu.2.eq_or_lt with e | e
  · rw [e, hg2]; exact hN
  · rw [hg1 u e]
    obtain ⟨k1, k2⟩ := hψI u ⟨hu.1, e⟩
    exact h0 _ k1 (hss.trans k2)

end Adjoin

/-! ## 5. The causal curves of `e(Σ)` at the vertex -/

section Vertex

/-- A vector at static time 0 and distance 0 is 0. -/
theorem eq_zero_of_tm_rd {v : 𝕄} (h1 : tm v = 0) (h2 : rd v = 0) : v = 0 := by
  have key : ∀ w : 𝕄, rd w = 0 → (adsConeLift 1 w).space = 0 := fun w hw => norm_eq_zero.1 (Real.arctan_eq_zero_iff.1 hw)
  exact adsConeLift_injective (Or.inl rfl) (AdSCover.ext_iff'.2 ⟨h1.trans tm_zero.symm, (key v h2).trans (key 0 rd_zero).symm⟩)

/-- A vector over the closed future cone, near `p₀`, is future causal. -/
theorem isFutureCausal_of_rd_le {v : 𝕄} (h : rd v ≤ tm v) (h2 : tm v < Real.pi / 2) : Causal.Flat.IsFutureCausal v := by
  set y := (adsConeLift 1 v).space with hy
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) v
  rw [one_smul] at hcov
  have hr := adsRad_pos y
  have hm := kStrM_pos (-1 * Causal.Flat.minkQ v)
  have e2 : adsRad y * Real.sin (tm v) = kStrM (-1 * Causal.Flat.minkQ v) * v.1 := congrArg (fun q : KAmb 2 => q.2.1) hcov
  have e3 : ‖y‖ = kStrM (-1 * Causal.Flat.minkQ v) * ‖v.2‖ := by rw [hy, adsConeLift_space, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
  have hsin : Real.sin (rd v) = ‖y‖ / adsRad y := by
    show Real.sin (Real.arctan ‖y‖) = _
    rw [Real.sin_arctan]; rfl
  have h3 : Real.sin (rd v) ≤ Real.sin (tm v) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [rd_nonneg v, Real.pi_pos]) h2.le h
  rw [hsin, div_le_iff₀ hr, mul_comm, e2, e3] at h3
  exact Causal.Flat.isFutureCausal_iff_norm_le.2 (le_of_mul_le_mul_left h3 hm)

theorem isFutureCausal_neg_of_rd_le {v : 𝕄} (h : rd v ≤ -tm v) (h2 : -(Real.pi / 2) < tm v) : Causal.Flat.IsFutureCausal (-v) := by
  set y := (adsConeLift 1 v).space with hy
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) v
  rw [one_smul] at hcov
  have hr := adsRad_pos y
  have hm := kStrM_pos (-1 * Causal.Flat.minkQ v)
  have e2 : adsRad y * Real.sin (tm v) = kStrM (-1 * Causal.Flat.minkQ v) * v.1 := congrArg (fun q : KAmb 2 => q.2.1) hcov
  have e3 : ‖y‖ = kStrM (-1 * Causal.Flat.minkQ v) * ‖v.2‖ := by rw [hy, adsConeLift_space, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
  have hsin : Real.sin (rd v) = ‖y‖ / adsRad y := by
    show Real.sin (Real.arctan ‖y‖) = _
    rw [Real.sin_arctan]; rfl
  have h3 : Real.sin (rd v) ≤ Real.sin (-tm v) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [rd_nonneg v, Real.pi_pos]) (by linarith) h
  rw [hsin, div_le_iff₀ hr, mul_comm, Real.sin_neg, mul_neg, e2, e3, ← mul_neg] at h3
  refine Causal.Flat.isFutureCausal_iff_norm_le.2 ?_
  rw [Prod.snd_neg, norm_neg, Prod.fst_neg]
  exact le_of_mul_le_mul_left h3 hm

/-- The reflection in a time-like plane keeps the closed future cone. -/
theorem isFutureCausal_minkRefl {n : 𝕄} (hn : Causal.Flat.minkQ n = 1) {x : 𝕄} (hx : Causal.Flat.IsFutureCausal x) :
    Causal.Flat.IsFutureCausal (minkRefl n hn x) := by
  have hQ := minkQ_minkRefl hn x
  set y := minkRefl n hn x with hy
  refine ⟨?_, hQ.trans_le hx.2⟩
  by_contra hlt
  rw [not_le] at hlt
  have e1 : y = x - (2 * Causal.Flat.minkB n x) • n := rfl
  have e2 : Causal.Flat.minkB x y = Causal.Flat.minkQ x - 2 * Causal.Flat.minkB n x ^ 2 := by
    rw [e1, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm x n]; ring
  have k1 : ‖x.2‖ ≤ x.1 := Causal.Flat.isFutureCausal_iff_norm_le.1 hx
  have k2 : ‖y.2‖ ≤ -y.1 := by
    have : Causal.Flat.IsFutureCausal (-y) := ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, hQ]; exact hx.2⟩
    have := Causal.Flat.isFutureCausal_iff_norm_le.1 this
    rwa [Prod.snd_neg, norm_neg, Prod.fst_neg] at this
  have k3 : 0 ≤ Causal.Flat.minkB x y := by
    have h1 := neg_le_of_abs_le (abs_real_inner_le_norm x.2 y.2)
    have h2 : ‖x.2‖ * ‖y.2‖ ≤ x.1 * -y.1 := mul_le_mul k1 k2 (norm_nonneg _) hx.1
    show 0 ≤ -(x.1 * y.1) + inner ℝ x.2 y.2
    linarith
  have k4 : Causal.Flat.minkB n x = 0 := by
    have := hx.2
    have h1 : Causal.Flat.minkB n x ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  rw [k4, mul_zero, zero_smul, sub_zero] at e1
  rw [e1] at hlt
  exact absurd hx.1 (not_le.2 hlt)

theorem isFutureCausal_smul {c : ℝ} (hc : 0 < c) {v : 𝕄} : Causal.Flat.IsFutureCausal (c • v) ↔ Causal.Flat.IsFutureCausal v := by
  unfold Causal.Flat.IsFutureCausal
  rw [Prod.smul_fst, smul_eq_mul, mul_nonneg_iff_of_pos_left hc, Causal.Flat.minkQ_smul]
  exact and_congr_right fun _ => ⟨fun h => nonpos_of_mul_nonpos_right h (by positivity), fun h => mul_nonpos_of_nonneg_of_nonpos (by positivity) h⟩

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {γ : ℝ → Susp Dbl}

/-- The vertex is the only point of `e(Σ)` at `t = 0`, `σ = 0`. -/
theorem mem_O_of_tm_rd (h : IsFoldModel T B J V) {z : Susp Dbl} (h1 : tm (V z) = 0) (h2 : rd (V z) = 0) : z ∈ (Susp.O : Set (Susp Dbl)) := by
  obtain ⟨g, ρ, hρ0, hV, -⟩ := h.lifts
  have h3 := eq_zero_of_tm_rd h1 h2
  obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective z
  by_contra hO
  have hr : 0 < r := Susp.notMem_O_iff.1 hO
  rw [hV] at h3
  exact smul_ne_zero (NNReal.coe_pos.2 (mul_pos hr (hρ0 y))).ne' ((LinearEquiv.map_ne_zero_iff _).2 (T.foldV_ne_zero y)) h3

/-- **The small tubes are a basis at the vertex.** -/
theorem exists_tube_subset (h : IsFoldModel T B J V) {N : Set (Susp Dbl)} (hN : IsOpen N) {x₀ : Susp Dbl} (hx₀ : x₀ ∈ (Susp.O : Set (Susp Dbl)))
    (hxN : x₀ ∈ N) : ∃ ε > 0, ∀ z, |tm (V z)| ≤ ε → rd (V z) ≤ ε → z ∈ N := by
  have hπ := Real.pi_gt_three
  have hK := (h.isCompact_tube (δ := 1) (r := 1) (by linarith) (by linarith)).diff hN
  rcases ({z | |tm (V z)| ≤ 1 ∧ rd (V z) ≤ 1} \ N).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun z h1 h2 => by
      by_contra hz
      exact notMem_empty z (h0 ▸ (⟨⟨h1, h2⟩, hz⟩ : z ∈ {z | |tm (V z)| ≤ 1 ∧ rd (V z) ≤ 1} \ N))⟩
  have hc : Continuous fun z => max |tm (V z)| (rd (V z)) := (continuous_tm.comp h.cont).abs.max (continuous_rd.comp h.cont)
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn h0 hc.continuousOn
  have hpos : 0 < max |tm (V z₀)| (rd (V z₀)) := by
    by_contra hn
    have h1 : max |tm (V z₀)| (rd (V z₀)) ≤ 0 := not_lt.1 hn
    have h2 : tm (V z₀) = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans h1)
    have h3 : rd (V z₀) = 0 := le_antisymm ((le_max_right _ _).trans h1) (rd_nonneg _)
    exact hz₀.2 (Susp.eq_of_mem_O (mem_O_of_tm_rd h h2 h3) hx₀ ▸ hxN)
  refine ⟨min 1 (max |tm (V z₀)| (rd (V z₀)) / 2), lt_min one_pos (by linarith), fun z h1 h2 => ?_⟩
  by_contra hz
  have h3 : max |tm (V z₀)| (rd (V z₀)) ≤ max |tm (V z)| (rd (V z)) := hmin (⟨⟨h1.trans (min_le_left _ _), h2.trans (min_le_left _ _)⟩, hz⟩ : z ∈ {z | |tm (V z)| ≤ 1 ∧ rd (V z) ≤ 1} \ N)
  have h4 : max |tm (V z)| (rd (V z)) ≤ max |tm (V z₀)| (rd (V z₀)) / 2 := max_le (h1.trans (min_le_right _ _)) (h2.trans (min_le_right _ _))
  linarith

/-- The static time does not decrease along a causal curve. -/
theorem tm_le (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2) : tm (V (γ a)) ≤ tm (V (γ b)) := by
  by_cases hne : ∃ s ∈ Icc a b, γ s ≠ γ a
  · exact (time_strict h hB hB' hγ ha hb hC hne).le
  · push Not at hne
    rw [hne b (right_mem_Icc.2 hab)]

/-- **The closed past cone of the vertex is not entered**, with continuity alone at the vertex: `σ + t` does not decrease off it. -/
theorem past_cone_notMem (h : IsFoldModel T B J V) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h0 : ¬ rd (V (γ a)) ≤ -tm (V (γ a))) : ¬ rd (V (γ b)) ≤ -tm (V (γ b)) := by
  intro hbZ
  have hf : ContinuousOn (fun s => rd (V (γ s)) + tm (V (γ s))) (Icc a b) :=
    ((continuous_rd.comp h.cont).add (continuous_tm.comp h.cont)).comp_continuousOn (hγ.1.mono (Icc_subset_Icc ha hb))
  have hK : IsCompact (Icc a b ∩ (fun s => rd (V (γ s)) + tm (V (γ s))) ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨z, ⟨hz, hzZ⟩, hmin⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.2 hab, by show _ ≤ (0:ℝ); linarith⟩
  have hzZ : rd (V (γ z)) + tm (V (γ z)) ≤ 0 := hzZ
  have haz : a < z := lt_of_le_of_ne hz.1 fun e => h0 (by rw [e]; linarith)
  have hoff : ∀ u ∈ Ico a z, ¬ rd (V (γ u)) ≤ -tm (V (γ u)) := fun u hu hh => absurd (hmin ⟨⟨hu.1, hu.2.le.trans hz.2⟩, by show _ ≤ (0:ℝ); linarith⟩) (not_le.2 hu.2)
  have hge : ∀ u ∈ Ico a z, rd (V (γ a)) + tm (V (γ a)) ≤ rd (V (γ u)) + tm (V (γ u)) := fun u hu => by
    rcases hu.1.eq_or_lt with e | e
    · rw [e]
    have hs : ∀ s ∈ Icc a u, γ s ∈ J.source := fun s hs => mem_source_of_not_past h (hoff s ⟨hs.1, hs.2.trans_lt hu.2⟩)
    have k := dist_le_of_isCurve_sub h.iso hγ ha e ((hu.2.le.trans hz.2).trans hb) hs
    have k' := rad_le_add_dist (J (γ u)).2 (J (γ a)).2
    rw [dist_comm] at k'
    obtain ⟨e1, e2⟩ := h.coord _ (hs a (left_mem_Icc.2 hu.1))
    obtain ⟨e3, e4⟩ := h.coord _ (hs u (right_mem_Icc.2 hu.1))
    rw [e1, e3] at k; rw [e2, e4] at k'; linarith
  have hle : 𝓝[<] z ≤ 𝓝[Icc a b] z := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [Ico_mem_nhdsLT haz] with u hu using ⟨hu.1, hu.2.le.trans hz.2⟩
  haveI : (𝓝[<] z).NeBot := inferInstance
  have := ge_of_tendsto ((hf z hz).mono_left hle) (by filter_upwards [Ico_mem_nhdsLT haz] with u hu using hge u hu)
  exact h0 (by have := this.trans hzZ; linarith)

/-- **From the vertex a causal curve goes in the closed future cone.** -/
theorem rd_le_tm_of_vertex (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2) (h0 : γ a ∈ (Susp.O : Set (Susp Dbl))) :
    rd (V (γ b)) ≤ tm (V (γ b)) := by
  have hcont : ContinuousOn γ (Icc a b) := hγ.1.mono (Icc_subset_Icc ha hb)
  have hK : IsCompact (Icc a b ∩ γ ⁻¹' Susp.O) := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton.preimage Susp.continuous_r)) inter_subset_left
  obtain ⟨z, ⟨hz, hzO⟩, hmax⟩ := hK.exists_isGreatest ⟨a, left_mem_Icc.2 hab, h0⟩
  have hVz : V (γ z) = 0 := h.vertex _ hzO
  rcases hz.2.eq_or_lt with e | hzb
  · rw [← e, hVz, tm_zero, rd_zero]
  have hoff : ∀ u ∈ Ioc z b, ¬ rd (V (γ u)) ≤ -tm (V (γ u)) := fun u hu hh => by
    have h1 : 0 ≤ tm (V (γ u)) := by
      have := tm_le h hB hB' hγ (ha.trans hz.1) hu.1.le (hu.2.trans hb) fun s hs => hC s ⟨hz.1.trans hs.1, hs.2.trans hu.2⟩
      rwa [hVz, tm_zero] at this
    have h2 := rd_nonneg (V (γ u))
    exact absurd (hmax ⟨⟨hz.1.trans hu.1.le, hu.2⟩, mem_O_of_tm_rd h (by linarith) (by linarith)⟩) (not_le.2 hu.1)
  have hge : ∀ u ∈ Ioc z b, rd (V (γ b)) - tm (V (γ b)) ≤ rd (V (γ u)) - tm (V (γ u)) := fun u hu => by
    rcases hu.2.eq_or_lt with e | e
    · rw [e]
    have hs : ∀ s ∈ Icc u b, γ s ∈ J.source := fun s hs => mem_source_of_not_past h (hoff s ⟨hu.1.trans_le hs.1, hs.2⟩)
    have k := dist_le_of_isCurve_sub h.iso hγ ((ha.trans hz.1).trans hu.1.le) e hb hs
    have k' := rad_le_add_dist (J (γ u)).2 (J (γ b)).2
    obtain ⟨e1, e2⟩ := h.coord _ (hs u (left_mem_Icc.2 hu.2))
    obtain ⟨e3, e4⟩ := h.coord _ (hs b (right_mem_Icc.2 hu.2))
    rw [e1, e3] at k; rw [e2, e4] at k'; linarith
  have hf : ContinuousOn (fun s => rd (V (γ s)) - tm (V (γ s))) (Icc a b) :=
    ((continuous_rd.comp h.cont).sub (continuous_tm.comp h.cont)).comp_continuousOn hcont
  have hle : 𝓝[>] z ≤ 𝓝[Icc a b] z := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [Ioc_mem_nhdsGT hzb] with u hu using ⟨hz.1.trans hu.1.le, hu.2⟩
  haveI : (𝓝[>] z).NeBot := inferInstance
  have h3 := ge_of_tendsto ((hf z hz).mono_left hle) (by filter_upwards [Ioc_mem_nhdsGT hzb] with u hu using hge u hu)
  simp only [hVz, tm_zero, rd_zero, sub_zero] at h3
  linarith

/-- A developed value of a point of the closed future (past) cone is the straight image of a future (past) causal vector. -/
theorem exists_vector (h : IsFoldModel T B J V) {z : Susp Dbl} {q : KAmb 2} (hq : B.IsVDevVal (-1) z q) :
    (Causal.Flat.IsFutureCausal (V z) → ∃ w : 𝕄, Causal.Flat.IsFutureCausal w ∧ q = kStraight (-1) w) ∧
      (Causal.Flat.IsFutureCausal (-V z) → ∃ w : 𝕄, Causal.Flat.IsFutureCausal w ∧ q = kStraight (-1) (-w)) := by
  obtain ⟨g, ρ, hρ0, hV, hl⟩ := h.lifts
  have h00 : Causal.Flat.IsFutureCausal (0 : 𝕄) := ⟨le_rfl, by simp [Causal.Flat.minkQ]⟩
  rcases hq with ⟨hn, a, ha, hz, rfl⟩ | ⟨-, rfl⟩
  swap
  · exact ⟨fun _ => ⟨0, h00, (kStraight_zero _).symm⟩, fun _ => ⟨0, h00, by rw [neg_zero]; exact (kStraight_zero _).symm⟩⟩
  rw [LiftedChart.kConeChart_source] at hz
  obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hz
  obtain ⟨k, hk, hkl⟩ := hl a ha
  have hyU : y ∈ U k := by rw [hk, devK_source] at hy; exact hy
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hc : (0 : ℝ) < r * ρ y := mul_pos hr' (NNReal.coe_pos.2 (hρ0 y))
  have hσ : ∀ x : 𝕄, Causal.Flat.IsFutureCausal x → Causal.Flat.IsFutureCausal (T.σ k x) := fun x hx => isFutureCausal_minkRefl _ hx
  have e1 : (a.kConeChart (-1) (Susp.mk (y, r)) : KAmb 2) = kStraight (-1) (((r : ℝ) * ρ y) • T.devV k y) := by
    rw [LiftedChart.kConeChart_mk]
    show kStraight (-1) ((r : ℝ) • a.lift y) = _
    rw [hkl y hyU, smul_smul]
  rw [hV, NNReal.coe_mul, e1]
  refine ⟨fun hf => ⟨_, ?_, rfl⟩, fun hf => ⟨-(((r : ℝ) * ρ y) • T.devV k y), ?_, by rw [neg_neg]⟩⟩
  · rw [isFutureCausal_smul hc, Causal.Flat.lorentz.isFutureCausal_apply_iff g.2] at hf
    rw [isFutureCausal_smul hc]
    unfold devV
    split_ifs
    exacts [hf, hσ _ hf]
  · rw [← smul_neg, ← map_neg, isFutureCausal_smul hc, Causal.Flat.lorentz.isFutureCausal_apply_iff g.2] at hf
    rw [← smul_neg, isFutureCausal_smul hc]
    unfold devV
    split_ifs
    · exact hf
    · rw [← map_neg]; exact hσ _ hf

/-- **The clause at the vertex holds for every causal curve of `e(Σ)`**, `|t| < π/2`: two parameters, one of them at the vertex, are related
through the developed values. -/
theorem kle_of_vertex (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2)
    (h0 : γ a ∈ (Susp.O : Set (Susp Dbl)) ∨ γ b ∈ (Susp.O : Set (Susp Dbl))) {q₁ q₂ : KAmb 2} (hq₁ : B.IsVDevVal (-1) (γ a) q₁)
    (hq₂ : B.IsVDevVal (-1) (γ b) q₂) : KLe (-1) q₁ q₂ := by
  have hOq : ∀ {z q}, z ∈ (Susp.O : Set (Susp Dbl)) → B.IsVDevVal (-1) z q → q = kBase 2 := fun hz hq => by
    rcases hq with ⟨hn, -⟩ | ⟨-, e⟩
    · exact absurd (Or.inl hz) hn
    · exact e
  have e0 : ∀ w : 𝕄, kBase 2 = kStraight (-1) ((0 : ℝ) • w) := fun w => by rw [zero_smul, kStraight_zero]
  rcases h0 with h0 | h0
  · rw [hOq h0 hq₁]
    have h1 := rd_le_tm_of_vertex h hB hB' hγ ha hab.le hb hC h0
    obtain ⟨w, hw, rfl⟩ := (exists_vector h hq₂).1 (isFutureCausal_of_rd_le h1 (abs_lt.1 (hC b (right_mem_Icc.2 hab.le))).2)
    have := kle_kStraight_smul hw (t₁ := 0) (t₂ := 1) one_pos (by norm_num)
    rwa [← e0, one_smul] at this
  · rw [hOq h0 hq₂]
    have h1 : rd (V (γ a)) ≤ -tm (V (γ a)) := by
      by_contra hn
      refine past_cone_notMem h hγ ha hab.le hb hn ?_
      rw [h.vertex _ h0, tm_zero, rd_zero, neg_zero]
    obtain ⟨w, hw, rfl⟩ := (exists_vector h hq₁).2 (isFutureCausal_neg_of_rd_le h1 (abs_lt.1 (hC a (left_mem_Icc.2 hab.le))).1)
    have := kle_kStraight_smul hw (t₁ := -1) (t₂ := 0) (by norm_num) (by norm_num)
    rwa [← e0, neg_smul, one_smul] at this

/-- `Σ` has a regular point whose lifts are future time-like: near `v₀`. -/
theorem hypRegion_nonempty (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) : (B.hypRegion true).Nonempty := by
  obtain ⟨g, ρ, hρ0, hV, hl⟩ := h.lifts
  let β : ℝ → Fin 3 → ℝ := fun t => ![1 - 2 * t, t, t]
  have hβ : ∀ t, ∑ i, β t i = 1 := fun t => by simp [β, Fin.sum_univ_three]; ring
  let w : ℝ → 𝕄 := fun t => ∑ i, β t i • T.v i
  have hwc : Continuous w := by
    simp only [w, β, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fun_prop
  have hw0 : w 0 = T.v 0 := by simp [w, β, Fin.sum_univ_three]
  have hopen : IsOpen {v : 𝕄 | Causal.Flat.IsFutureTimelike v} := by
    have : Continuous (Causal.Flat.minkQ : 𝕄 → ℝ) := by unfold Causal.Flat.minkQ; fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt this continuous_const)
  have h0 : w 0 ∈ {v : 𝕄 | Causal.Flat.IsFutureTimelike v} := by
    rw [hw0]; have := T.u_future 0; rwa [HSTriangle.u, if_pos rfl] at this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Causal.Flat.IsFutureTimelike (w t) := (hwc.continuousAt.eventually (hopen.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hpos : ∀ i, 0 < bc i (ofBary (β t)) := fun i => by
    rw [bc_ofBary (hβ t)]
    fin_cases i
    · show 0 < 1 - 2 * t; linarith [ht2.2]
    · exact ht2.1
    · exact ht2.1
  set y := mkD (ofBary (β t)) 1 with hy
  have hh : 0 < height y := height_mkD_pos hpos zero_le_one
  have hfold : T.foldV y = w t := by
    show ∑ i, bary y i • T.v i = ∑ i, β t i • T.v i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy, bary_mkD (fun i => (hpos i).le), bc_ofBary (hβ t)]
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  refine ⟨y, ?_, fun a ha hya => ?_⟩
  · rw [hsing]
    rintro ⟨i, hi⟩
    rw [← hi, height_vertex] at hh
    exact lt_irrefl _ hh
  · obtain ⟨k, hk, hkl⟩ := hl a ha
    have hyU : y ∈ U k := by rw [hk, devK_source] at hya; exact hya
    show Causal.Flat.IsFutureTimelike (a.lift y)
    have hc : (0 : ℝ) < ρ y := NNReal.coe_pos.2 (hρ0 y)
    rw [hkl y hyU, devV, if_pos hh.le, hfold]
    refine ⟨mul_pos hc ht1.1, ?_⟩
    rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos hc 2) ht1.2

/-- **From the vertex a causal curve starts**, in every open set. -/
theorem exists_curve_of_vertex (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) {N : Set (Susp Dbl)} (hN : IsOpen N) {x₀ : Susp Dbl}
    (hx₀ : x₀ ∈ (Susp.O : Set (Susp Dbl))) (hxN : x₀ ∈ N) :
    ∃ γ, (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ ∧ γ 0 = x₀ ∧ γ 1 ∉ (Susp.O : Set (Susp Dbl)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N := by
  obtain ⟨y, hy⟩ := hypRegion_nonempty h hB
  obtain ⟨γ, hγ, h0, -⟩ := B.suspCone_subset_vRadial hx₀ true (y := Susp.mk (y, 1)) ⟨(y, 1), ⟨hy, (one_pos : (0 : ℝ≥0) < 1)⟩, rfl⟩
  have h0 : γ 0 = x₀ := h0
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hs0 : γ 0 ∈ (B.kSuspStructure (-1)).sing := Or.inl (h0 ▸ hx₀)
  obtain ⟨hO, ε, hε, hcl⟩ := hγ.2.2 0 i0 hs0
  obtain ⟨ε', hε', hw⟩ := exists_parWin (hγ.1 0 i0) (hN.mem_nhds (h0 ▸ hxN))
  obtain ⟨b, hb0, hb1, hbε, hbε'⟩ : ∃ b, 0 < b ∧ b ≤ 1 ∧ b < ε ∧ b < ε' :=
    ⟨min 1 (min (ε / 2) (ε' / 2)), lt_min one_pos (lt_min (by linarith) (by linarith)), min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith), ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hint : ∀ x ∈ (Susp.O : Set (Susp Dbl)), ¬ (B.kSuspStructure (-1)).IsSingLinePoint x := fun x hx =>
    (isInteraction_iff.1 (T.interaction.2 B hB hB' x hx).2.2.2.2.1).2
  have hc : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun s => γ (0 + (b - 0) * s) :=
    ((B.isCurveV_of_isVCurve hint hγ).isCurve.mono fun _ _ => KLt.kle).comp_affine le_rfl hb0 hb1
  refine ⟨_, hc, by simp [h0], fun h1 => ?_, fun s hs => hw _ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [sub_zero, mul_one, zero_add] at h1
    exact not_klt_kBase_self (hcl 0 ⟨⟨by linarith, by linarith⟩, i0⟩ b ⟨⟨by linarith, by linarith⟩, hb0.le, hb1⟩ hb0 (Or.inl hO) _ _
      (Or.inr ⟨hO, rfl⟩) (Or.inr ⟨h1, rfl⟩))
  all_goals nlinarith [hs.1, hs.2]

end Vertex

/-! ## 6. A spacetime that contains the future of a Cauchy surface: extensions through the common part -/

section Common

variable {M₁ X : Type*} [TopologicalSpace M₁] [TopologicalSpace X] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ}
  {A : SingularKStructure (-1) X} {E : OpenPartialHomeomorph M₁ X}

/-- **A time function `τ` whose levels are Cauchy surfaces.** -/
structure IsCauchyTime (A₁ : SingularKStructure (-1) M₁) (C : Causal.Causality M₁) (τ : M₁ → ℝ) : Prop where
  record : C.toPrecausality = A₁.precausality
  cont : Continuous τ
  strict : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y
  cauchy : ∀ t : ℝ, C.IsCauchySurface (τ ⁻¹' {t})

/-- **`E` reads in `X` a future part of `M₁` which contains `{τ ≥ 1}`.** -/
structure IsFuturePart (A₁ : SingularKStructure (-1) M₁) (C : Causal.Causality M₁) (τ : M₁ → ℝ) (A : SingularKStructure (-1) X)
    (E : OpenPartialHomeomorph M₁ X) : Prop where
  iso : A₁.IsIso A E
  future : ∀ x ∈ E.source, ∀ y, C.le ⊤ x y → y ∈ E.source
  level : ∀ x, 1 ≤ τ x → x ∈ E.source

/-- A causal curve of `M₁` lies on one that is parametrised by `τ` over all of `ℝ`. -/
theorem IsCauchyTime.exists_curve (hτ : IsCauchyTime A₁ C τ) {I : Set ℝ} {c : ℝ → M₁} (hc : C.CausalCurveIn ⊤ I c) :
    ∃ γ : ℝ → M₁, C.CausalCurveIn ⊤ univ γ ∧ (∀ t, τ (γ t) = t) ∧ ∀ s ∈ I, γ (τ (c s)) = c s := by
  obtain ⟨J, γ, hγ, h1, h2⟩ := Causal.Causality.exists_inextensible_of_timeFunction hτ.cont hτ.strict hc
  have hJ : J = univ := eq_univ_of_forall fun t => by
    obtain ⟨_, ⟨⟨a, ha, rfl⟩, h3⟩, -⟩ := hτ.cauchy t J γ hγ
    have h3 : τ (γ a) = t := h3
    rw [h2 a ha] at h3
    exact h3 ▸ ha
  subst hJ
  refine ⟨γ, hγ.1, fun t => h2 t trivial, fun s hs => ?_⟩
  obtain ⟨t, -, ht⟩ := h1 (mem_image_of_mem c hs)
  rw [← ht, h2 t trivial]

/-- A causal curve of `M₁` in the common part gives the relation of `X`, in an open set in which it stays. -/
theorem le_image (hC : C.toPrecausality = A₁.precausality) (hE : A₁.IsIso A E) {γ : ℝ → M₁} (hγ : C.CausalCurveIn ⊤ univ γ) {a b : ℝ} (hab : a ≤ b) {N : Opens X}
    (h : ∀ t ∈ Icc a b, γ t ∈ E.source ∧ E (γ t) ∈ N) : (leCausality A).le N (E (γ a)) (E (γ b)) := by
  rcases hab.eq_or_lt with e | hab
  · rw [e]; exact (leCausality A).le_refl (h b ⟨hab, le_rfl⟩).2
  have h1 := ((InextensibleCurves.causalCurveIn_iff (by norm_num) hC).1 hγ).2.2 a trivial b trivial hab
  have h2 : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  refine (le_iff (by norm_num)).2 ⟨_, hE.isCurve (isKInvariant_kle _) h1 fun u hu => (h _ (h2 u hu)).1, fun u hu => (h _ (h2 u hu)).2, ?_, ?_⟩
  · show E (γ (a + (b - a) * 0)) = _
    rw [mul_zero, add_zero]
  · show E (γ (a + (b - a) * 1)) = _
    rw [mul_one, add_sub_cancel]

/-- The part of a causal curve of `X` that is in the common part is a causal curve of `M₁`. -/
theorem causalCurveIn_symm (hC : C.toPrecausality = A₁.precausality) (hE : A₁.IsIso A E) {I : Set ℝ} {c : ℝ → X} (hc : (leCausality A).CausalCurveIn ⊤ I c)
    {I' : Set ℝ} (hI : I' ⊆ I) (hne : I'.Nonempty) (ho : I'.OrdConnected) (h : ∀ s ∈ I', c s ∈ E.target) : C.CausalCurveIn ⊤ I' (E.symm ∘ c) := by
  refine (InextensibleCurves.causalCurveIn_iff (by norm_num) hC).2 ⟨hne, ho, fun a ha b hb hab => ?_⟩
  refine hE.symm.isCurve (isKInvariant_kle _) (((causalCurveIn_iff (by norm_num)).1 hc).2.2 a (hI ha) b (hI hb) hab) fun u hu => ?_
  exact h _ (ho.out ha hb ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)

/-- **A causal curve that is, from a time on, in the common part and before `τ = 1`, goes on in the future.** -/
theorem extensible_of_low [T1Space X] (hτ : IsCauchyTime A₁ C τ) (hE : IsFuturePart A₁ C τ A E) (hcaus : (leCausality A).IsCausal) {I : Set ℝ} {c : ℝ → X}
    (hc : (leCausality A).CausalCurveIn ⊤ I c) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hlow : ∀ s ∈ I, s₀ ≤ s → c s ∈ E.target ∧ τ (E.symm (c s)) < 1) :
    (leCausality A).Extensible ⊤ I c := by
  have hsub : I ∩ Ici s₀ ⊆ I := inter_subset_left
  have hc' := causalCurveIn_symm hτ.record hE.iso hc hsub ⟨s₀, hs₀, self_mem_Ici⟩ (hc.ordConnected.inter ordConnected_Ici) fun s hs => (hlow s hs.1 hs.2).1
  obtain ⟨γ, hγ, hγτ, hγc⟩ := hτ.exists_curve hc'
  have hle : ∀ t t' : ℝ, t ≤ t' → C.le ⊤ (γ t) (γ t') := fun t t' h => hγ.le_of_le trivial trivial h
  have hcont : Continuous γ := hγ.continuous
  have hcE : ∀ s ∈ I, s₀ ≤ s → c s = E (γ (τ (E.symm (c s)))) := fun s hs h => by
    have := hγc s ⟨hs, h⟩
    simp only [Function.comp_apply] at this
    rw [this, E.right_inv (hlow s hs h).1]
  set H : Set ℝ := (fun s => τ (E.symm (c s))) '' (I ∩ Ici s₀) with hH
  have hHne : H.Nonempty := ⟨_, mem_image_of_mem _ ⟨hs₀, self_mem_Ici⟩⟩
  have hHb : BddAbove H := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hlow s hs.1 hs.2).2.le⟩
  set k := sSup H with hk
  have hk1 : k ≤ 1 := csSup_le hHne (by rintro _ ⟨s, hs, rfl⟩; exact (hlow s hs.1 hs.2).2.le)
  have hhk : ∀ s ∈ I, s₀ ≤ s → τ (E.symm (c s)) ≤ k := fun s hs h => le_csSup hHb (mem_image_of_mem _ ⟨hs, h⟩)
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s₀ ≤ s → s ≤ s' → τ (E.symm (c s)) ≤ τ (E.symm (c s')) := fun s hs s' hs' h h' => by
    have h1 := hc'.le_of_le ⟨hs, h⟩ ⟨hs', h.trans h'⟩ h'
    by_cases e : (E.symm ∘ c) s = (E.symm ∘ c) s'
    · exact (congrArg τ e).le
    · exact (hτ.strict _ _ h1 e).le
  have hsrc : ∀ t, τ (E.symm (c s₀)) ≤ t → γ t ∈ E.source := fun t ht => by
    refine hE.future (γ (τ (E.symm (c s₀)))) ?_ _ (hle _ _ ht)
    have := hγc s₀ ⟨hs₀, self_mem_Ici⟩
    simp only [Function.comp_apply] at this
    rw [this]; exact E.map_target (hlow s₀ hs₀ le_rfl).1
  have hks := hsrc k (hhk s₀ hs₀ le_rfl)
  refine GX.CauchyTrap.extensible_of_le_future causallyArcConnected hcaus hc (p := E (γ k)) (q := E (γ 2))
    (le_image hτ.record hE.iso hγ (by linarith) fun t ht => ⟨hsrc t ((hhk s₀ hs₀ le_rfl).trans ht.1), trivial⟩) (fun e => ?_) fun N hN => ?_
  · have := congrArg τ (E.injOn (hsrc 2 ((hhk s₀ hs₀ le_rfl).trans (by linarith))) hks e)
    rw [hγτ, hγτ] at this
    linarith
  · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((E.isOpen_inter_preimage N.isOpen).preimage hcont) k ⟨hks, hN⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hHne (show k - d < k by linarith)
    refine ⟨s, hs.1, fun s' hs' h => ?_⟩
    have h2 : s₀ ≤ s' := le_trans hs.2 h
    have h3 := hmono s hs.1 s' hs' hs.2 h
    rw [hcE s' hs' h2]
    refine le_image hτ.record hE.iso hγ (hhk s' hs' h2) fun t ht => hball ?_
    have h1 : k - d < τ (E.symm (c s)) := h1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- **A causal curve in the common part, after `τ = 1`, goes on in the past.** -/
theorem extensible_of_high [T1Space X] (hτ : IsCauchyTime A₁ C τ) (hE : IsFuturePart A₁ C τ A E) (hcaus : (leCausality A).IsCausal) {I : Set ℝ} {c : ℝ → X}
    (hc : (leCausality A).CausalCurveIn ⊤ I c) (hhigh : ∀ s ∈ I, c s ∈ E.target ∧ 1 < τ (E.symm (c s))) : (leCausality A).Extensible ⊤ I c := by
  have hc' := causalCurveIn_symm hτ.record hE.iso hc subset_rfl hc.nonempty hc.ordConnected fun s hs => (hhigh s hs).1
  obtain ⟨γ, hγ, hγτ, hγc⟩ := hτ.exists_curve hc'
  have hcont : Continuous γ := hγ.continuous
  have hcE : ∀ s ∈ I, c s = E (γ (τ (E.symm (c s)))) := fun s hs => by
    have := hγc s hs
    simp only [Function.comp_apply] at this
    rw [this, E.right_inv (hhigh s hs).1]
  set H : Set ℝ := (fun s => τ (E.symm (c s))) '' I with hH
  have hHne : H.Nonempty := hc.nonempty.image _
  have hHb : BddBelow H := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hhigh s hs).2.le⟩
  set k := sInf H with hk
  have hk1 : 1 ≤ k := le_csInf hHne (by rintro _ ⟨s, hs, rfl⟩; exact (hhigh s hs).2.le)
  have hhk : ∀ s ∈ I, k ≤ τ (E.symm (c s)) := fun s hs => csInf_le hHb (mem_image_of_mem _ hs)
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → τ (E.symm (c s)) ≤ τ (E.symm (c s')) := fun s hs s' hs' h' => by
    have h1 := hc'.le_of_le hs hs' h'
    by_cases e : (E.symm ∘ c) s = (E.symm ∘ c) s'
    · exact (congrArg τ e).le
    · exact (hτ.strict _ _ h1 e).le
  have hks : γ k ∈ E.source := hE.level _ (by rw [hγτ]; exact hk1)
  obtain ⟨d₀, hd₀, hball₀⟩ := Metric.isOpen_iff.1 (E.open_source.preimage hcont) k hks
  have hin₀ : ∀ t ∈ Icc (k - d₀ / 2) k, γ t ∈ E.source := fun t ht => hball₀ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  refine GX.CauchyTrap.extensible_of_le_past causallyArcConnected hcaus hc (p := E (γ k)) (q := E (γ (k - d₀ / 2)))
    (le_image hτ.record hE.iso hγ (by linarith) fun t ht => ⟨hin₀ t ht, trivial⟩) (fun e => ?_) fun N hN => ?_
  · have := congrArg τ (E.injOn (hin₀ _ ⟨le_rfl, by linarith⟩) hks e)
    rw [hγτ, hγτ] at this
    linarith
  · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((E.isOpen_inter_preimage N.isOpen).preimage hcont) k ⟨hks, hN⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hHne (show k < k + d by linarith)
    refine ⟨s, hs, fun s' hs' h => ?_⟩
    have h3 := hmono s' hs' s hs h
    rw [hcE s' hs']
    refine le_image hτ.record hE.iso hγ (hhk s' hs') fun t ht => hball ?_
    have h1 : τ (E.symm (c s)) < k + d := h1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- The relation of `X` from a point of the common part, if the common part is a future set of `X`. -/
theorem le_symm (hC : C.toPrecausality = A₁.precausality) (hE : A₁.IsIso A E)
    (hstay : ∀ γ, A.IsCurve (KLe (-1)) γ → γ 0 ∈ E.target → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ E.target) {x y : X}
    (h : (leCausality A).le ⊤ x y) (hx : x ∈ E.target) : y ∈ E.target ∧ C.le ⊤ (E.symm x) (E.symm y) := by
  obtain ⟨γ, hγ, -, rfl, rfl⟩ := (le_iff (by norm_num)).1 h
  have h1 := hstay γ hγ hx
  refine ⟨h1 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [le_iff_of_toPrecausality hC]
  exact .single ⟨_, hE.symm.isCurve (isKInvariant_kle _) hγ h1, fun _ _ => trivial, rfl, rfl⟩

/-- **The level `τ = 1` in `X`** is a space-like surface and acausal, for the curves with no clause at the interactions. -/
theorem isSpacelikeSurface_level (hE : IsFuturePart A₁ C τ A E) (hS : A₁.IsCauchySurfaceFor C (τ ⁻¹' {1}))
    (hstay : ∀ γ, A.IsCurve (KLe (-1)) γ → γ 0 ∈ E.target → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ E.target) (hcl : IsClosed (E '' (τ ⁻¹' {1}))) :
    A.IsSpacelikeSurface (E '' (τ ⁻¹' {1})) ∧ A.IsAcausal (E '' (τ ⁻¹' {1})) := by
  have hSE : τ ⁻¹' {1} ⊆ E.source := fun x hx => hE.level x (le_of_eq (show τ x = 1 from hx).symm)
  refine ⟨hE.iso.isSpacelikeSurface_image hSE hS.2.1 hcl, fun γ hγ _ h0 h1 => ?_⟩
  have h2 : γ 0 ∈ E.target := by obtain ⟨x, hx, e⟩ := h0; rw [← e]; exact E.map_source (hSE hx)
  refine hE.iso.isAchronalFor_image (isKInvariant_kle (-1)) (U := E.source) subset_rfl hSE (hS.2.2.1.mono_open (subset_univ _)) γ hγ (fun s hs => ?_) h0 h1
  rw [E.image_source_eq_target]; exact hstay γ hγ h2 s hs

end Common

/-! ## 7. The level `τ = 1` is a Cauchy surface of the spacetime with the collision -/

section Collision

variable {M₁ : Type*} [TopologicalSpace M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ}
  {X : Type*} [TopologicalSpace X] {A : SingularKStructure (-1) X} {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {E : OpenPartialHomeomorph M₁ X} {K : OpenPartialHomeomorph (Susp Dbl) X}
  {δ r : ℝ} {p₀ : X}

/-- **What is used of `M₂`**: `E` reads in it a future part `N₀` of `M₁` that contains `{τ ≥ 1}`, `K` a tube `C₀ = {|t| < δ, σ < r}` of `e(Σ)`; what
is not in `N₀` is the closed past cone of the vertex in `C₀`; in `C₀` one has `τ < 1`; `p₀`, the image of the vertex, is the only interaction. -/
structure IsCollisionChart (A₁ : SingularKStructure (-1) M₁) (C : Causal.Causality M₁) (τ : M₁ → ℝ) (A : SingularKStructure (-1) X)
    (B : LiftedSingularHSStructure Dbl) (V : Susp Dbl → 𝕄) (E : OpenPartialHomeomorph M₁ X) (K : OpenPartialHomeomorph (Susp Dbl) X) (δ r : ℝ) (p₀ : X) :
    Prop extends IsFuturePart A₁ C τ A E where
  isoK : (B.kSuspStructure (-1)).IsIso A K
  sourceK : K.source = piece V δ r
  small : 0 < δ ∧ δ < r ∧ r < Real.pi / 2
  target : E.target = (K '' {z | z ∈ piece V δ r ∧ rd (V z) ≤ -tm (V z)})ᶜ
  low : ∀ x ∈ E.source, E x ∈ K.target → τ x < 1
  vertex : ∀ z ∈ (Susp.O : Set (Susp Dbl)), K z = p₀
  interaction : A.IsInteraction p₀
  unique : ∀ x, A.IsInteraction x → x = p₀

namespace IsCollisionChart

variable (H : IsCollisionChart A₁ C τ A B V E K δ r p₀) (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B)

include H

theorem notMem_iff {x : X} : x ∉ E.target ↔ x ∈ K.target ∧ rd (V (K.symm x)) ≤ -tm (V (K.symm x)) := by
  rw [H.target, notMem_compl_iff]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    have hz : z ∈ K.source := H.sourceK ▸ h1
    rw [K.left_inv hz]
    exact ⟨K.map_source hz, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨H.sourceK ▸ K.map_target h1, h2⟩, K.right_inv h1⟩

theorem tube {x : X} (hx : x ∈ K.target) : |tm (V (K.symm x))| < δ ∧ rd (V (K.symm x)) < r := by
  have := K.map_target hx
  rwa [H.sourceK] at this

theorem tube_lt {x : X} (hx : x ∈ K.target) : |tm (V (K.symm x))| < Real.pi / 2 :=
  (H.tube hx).1.trans (H.small.2.1.trans H.small.2.2)

include h in
theorem vertex_mem {z : Susp Dbl} (hz : z ∈ (Susp.O : Set (Susp Dbl))) : z ∈ K.source := by
  rw [H.sourceK]
  show |tm (V z)| < δ ∧ rd (V z) < r
  rw [h.vertex z hz, tm_zero, rd_zero, abs_zero]
  exact ⟨H.small.1, H.small.1.trans H.small.2.1⟩

/-- A sub-arc of a causal curve that is in the tube is a causal curve of `e(Σ)`. -/
theorem isCurve_sub {γ : ℝ → X} (hγ : A.IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hK : ∀ s ∈ Icc a b, γ s ∈ K.target) :
    (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun u => K.symm (γ (a + (b - a) * u)) :=
  H.isoK.symm.isCurve (isKInvariant_kle _) (hγ.comp_affine ha hab hb) fun u hu => hK _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

include h in
/-- **`N₀` is a future set of `M₂`**: the closed past cone of `p₀` is not entered. -/
theorem stay {γ : ℝ → X} (hγ : A.IsCurve (KLe (-1)) γ) (h0 : γ 0 ∈ E.target) : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ E.target := by
  intro b hb
  by_contra hn
  have hc : ContinuousOn γ (Icc 0 b) := hγ.1.mono (Icc_subset_Icc le_rfl hb.2)
  have hZ : IsCompact (Icc 0 b ∩ γ ⁻¹' E.targetᶜ) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc E.open_target.isClosed_compl) inter_subset_left
  obtain ⟨z, ⟨hz, hzE⟩, hmin⟩ := hZ.exists_isLeast ⟨b, right_mem_Icc.2 hb.1, hn⟩
  have h0z : 0 < z := lt_of_le_of_ne hz.1 fun e => hzE (e ▸ h0)
  have hz1 : z ≤ 1 := hz.2.trans hb.2
  obtain ⟨hzK, hzr⟩ := H.notMem_iff.1 hzE
  obtain ⟨d, hd, hw⟩ := exists_parWin (hγ.1 z ⟨hz.1, hz1⟩) (K.open_target.mem_nhds hzK)
  obtain ⟨a, ha0, haz, had⟩ : ∃ a, 0 ≤ a ∧ a < z ∧ z - d < a := ⟨max 0 (z - d / 2), le_max_left _ _, max_lt h0z (by linarith), lt_max_of_lt_right (by linarith)⟩
  have hsub : ∀ s ∈ Icc a z, γ s ∈ K.target := fun s hs => hw s ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ha0.trans hs.1, hs.2.trans hz1⟩
  have haE : γ a ∈ E.target := by
    by_contra h1
    exact absurd (hmin ⟨⟨ha0, haz.le.trans hz.2⟩, h1⟩) (not_le.2 haz)
  have hc1 := H.isCurve_sub hγ ha0 haz hz1 hsub
  refine past_cone_notMem h hc1 le_rfl zero_le_one le_rfl (fun h1 => ?_) ?_
  · rw [mul_zero, add_zero] at h1
    exact H.notMem_iff.2 ⟨hsub a (left_mem_Icc.2 haz.le), h1⟩ haE
  · rw [mul_one, add_sub_cancel]; exact hzr

include h hB hB' in
/-- In the past cone of `p₀` the causal relation increases the static time. -/
theorem tm_lt {x y : X} (hxy : (leCausality A).le ⊤ x y) (hy : y ∉ E.target) :
    x ∉ E.target ∧ (x = y ∨ tm (V (K.symm x)) < tm (V (K.symm y))) := by
  obtain ⟨γ, hγ, -, rfl, rfl⟩ := (le_iff (by norm_num)).1 hxy
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ E.target := fun s hs h1 => by
    rcases hs.2.eq_or_lt with e | e
    · exact hy (e ▸ h1)
    have := H.stay h (hγ.comp_affine hs.1 e le_rfl) (by show γ (s + (1 - s) * 0) ∈ _; rwa [mul_zero, add_zero]) 1 i1
    simp only [mul_one, add_sub_cancel] at this
    exact hy this
  refine ⟨hall 0 i0, ?_⟩
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K.target := fun s hs => (H.notMem_iff.1 (hall s hs)).1
  have hc := H.isoK.symm.isCurve (isKInvariant_kle _) hγ hK
  by_cases hne : ∃ s ∈ Icc (0 : ℝ) 1, K.symm (γ s) ≠ K.symm (γ 0)
  · exact Or.inr (time_strict (γ := K.symm ∘ γ) h hB hB' hc le_rfl le_rfl (fun s hs => H.tube_lt (hK s hs)) hne)
  · push Not at hne
    exact Or.inl (K.symm.injOn (hK 0 i0) (hK 1 i1) (hne 1 i1).symm)

include h hB hB' in
/-- **`M₂` is causal**, for the curves with no clause at `p₀`. -/
theorem isCausal (hτ : IsCauchyTime A₁ C τ) : (leCausality A).IsCausal := by
  intro x y hxy hyx
  by_cases hy : y ∈ E.target
  · obtain ⟨hx, h1⟩ := le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) hyx hy
    obtain ⟨-, h2⟩ := le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) hxy hx
    refine E.symm.injOn hx hy ?_
    by_contra hne
    exact absurd (hτ.strict _ _ h1 (Ne.symm hne)) (not_lt.2 (hτ.strict _ _ h2 hne).le)
  · obtain ⟨hx, h1⟩ := H.tm_lt h hB hB' hxy hy
    obtain ⟨-, h2⟩ := H.tm_lt h hB hB' hyx hx
    rcases h1 with h1 | h1
    · exact h1
    rcases h2 with h2 | h2
    · exact h2.symm
    · exact absurd h1 (not_lt.2 h2.le)

include h hB hB' in
/-- **A causal curve that stays in the closed past cone of `p₀` goes on in the future**, the curves that end at `p₀` and those that accumulate on
the cone over `[v₁, v₂]` included. -/
theorem extensible_of_past [T2Space X] (hτ : IsCauchyTime A₁ C τ) {I : Set ℝ} {c : ℝ → X} (hc : (leCausality A).CausalCurveIn ⊤ I c)
    (hP : ∀ s ∈ I, c s ∉ E.target) : (leCausality A).Extensible ⊤ I c := by
  have hcaus := H.isCausal h hB hB' hτ
  have hK : ∀ s ∈ I, c s ∈ K.target := fun s hs => (H.notMem_iff.1 (hP s hs)).1
  have hrd : ∀ s ∈ I, rd (V (K.symm (c s))) ≤ -tm (V (K.symm (c s))) := fun s hs => (H.notMem_iff.1 (hP s hs)).2
  have htm0 : ∀ s ∈ I, tm (V (K.symm (c s))) ≤ 0 := fun s hs => by linarith [hrd s hs, rd_nonneg (V (K.symm (c s)))]
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → tm (V (K.symm (c s))) ≤ tm (V (K.symm (c s'))) := fun s hs s' hs' h1 => by
    rcases (H.tm_lt h hB hB' (hc.le_of_le hs hs' h1) (hP s' hs')).2 with e | e
    · rw [e]
    · exact e.le
  have hOv : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  set o : Susp Dbl := Susp.mk (HSTri.vertex 0, 0) with ho
  have hoK := H.vertex_mem h hOv
  have hKo : K o = p₀ := H.vertex o hOv
  -- a point after `p₀`
  obtain ⟨q, hq, hqne⟩ : ∃ q, (leCausality A).le ⊤ p₀ q ∧ q ≠ p₀ := by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_curve_of_vertex h hB hB' K.open_source hOv hoK
    refine ⟨K (γ 1), (le_iff (by norm_num)).2 ⟨K ∘ γ, H.isoK.isCurve (isKInvariant_kle _) hγ h2, fun _ _ => trivial, ?_, rfl⟩, fun e => h1 ?_⟩
    · show K (γ 0) = p₀
      rw [h0, hKo]
    · rw [← hKo] at e
      rw [K.injOn (h2 1 ⟨zero_le_one, le_rfl⟩) hoK e]; exact hOv
  have hmemO : ∀ s ∈ I, 0 ≤ tm (V (K.symm (c s))) → c s = p₀ := fun s hs h1 => by
    have h2 := mem_O_of_tm_rd h (z := K.symm (c s)) (le_antisymm (htm0 s hs) h1) (le_antisymm (by linarith [hrd s hs]) (rd_nonneg _))
    rw [← K.right_inv (hK s hs)]; exact H.vertex _ h2
  by_cases hv : ∃ s ∈ I, c s = p₀
  · -- the curve ends at `p₀`
    obtain ⟨s₀, hs₀, hsv⟩ := hv
    refine GX.CauchyTrap.extensible_of_le_future causallyArcConnected hcaus hc hq hqne fun N hN => ⟨s₀, hs₀, fun s hs hss => ?_⟩
    have h1 : c s = p₀ := hmemO s hs (by
      have := hmono s₀ hs₀ s hs hss
      rwa [hsv, ← hKo, K.left_inv hoK, h.vertex o hOv, tm_zero] at this)
    rw [h1]; exact (leCausality A).le_refl hN
  push Not at hv
  by_cases hlim : ∀ a < 0, ∃ s ∈ I, a < tm (V (K.symm (c s)))
  · -- the curve tends to `p₀`
    have hno : ∀ b, ¬ IsGreatest I b := fun b hb => by
      refine hv b hb.1 (hmemO b hb.1 ?_)
      by_contra hn
      obtain ⟨s, hs, h1⟩ := hlim _ (not_le.1 hn)
      exact absurd (hmono s hs b hb.1 (hb.2 hs)) (not_le.2 h1)
    refine GX.CauchyTrap.extensible_of_le_future causallyArcConnected hcaus hc hq hqne
      (le_of_tendsto_interaction (by norm_num) H.interaction hc hno fun N hN => ?_)
    obtain ⟨ε, hε, h1⟩ := exists_tube_subset h (K.isOpen_inter_preimage N.isOpen) hOv ⟨hoK, by rw [mem_preimage, hKo]; exact hN⟩
    obtain ⟨s₀, hs₀, h2⟩ := hlim (-ε) (by linarith)
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    have h3 := hmono s₀ hs₀ s hs hss
    have h4 := (h1 (K.symm (c s)) (abs_le.2 ⟨by linarith, by linarith [htm0 s hs]⟩) (by linarith [hrd s hs])).2
    rw [mem_preimage, K.right_inv (hK s hs)] at h4
    exact h4
  -- the curve stays in a compact set of `e(Σ)` less the vertex
  push Not at hlim
  obtain ⟨ℓ, hℓ, hle⟩ := hlim
  let Y : Opens (Susp Dbl) := ⟨K.source \ Susp.O, K.open_source.sdiff (isClosed_singleton.preimage Susp.continuous_r)⟩
  obtain ⟨s₁, hs₁⟩ := hc.nonempty
  have hcO : ∀ s ∈ I, K.symm (c s) ∈ Y := fun s hs => ⟨K.map_target (hK s hs), fun h1 => hv s hs (by rw [← K.right_inv (hK s hs)]; exact H.vertex _ h1)⟩
  haveI hYne : Nonempty Y := ⟨⟨_, hcO s₁ hs₁⟩⟩
  classical
  let d : ℝ → Y := fun s => if hs : s ∈ I then ⟨_, hcO s hs⟩ else ⟨_, hcO s₁ hs₁⟩
  have hd : ∀ s ∈ I, (d s : Susp Dbl) = K.symm (c s) := fun s hs => by simp only [d, dif_pos hs]
  set AY := (B.kSuspStructure (-1)).restrictOpens Y with hAY
  have hpart : AY.IsParticleStructure := by
    intro z hz
    have hzs : (z : Susp Dbl) ∈ (B.kSuspStructure (-1)).sing := hz
    obtain ⟨L, _, C', Δ, k1, k2⟩ := (T.interaction.2 B hB hB' o hOv).2.2.2.2.2.1.particles z hzs fun e => z.2.2 (e ▸ hOv)
    exact ⟨L, _, C', Δ, k1.restrictOpens, k2⟩
  let CY := AY.adsParticleCausality hpart
  have hCY : CY.toPrecausality = AY.precausality := rfl
  have hYt : ∀ z : Y, |tm (V z)| < Real.pi / 2 := fun z => by
    have h1 : (z : Susp Dbl) ∈ piece V δ r := H.sourceK ▸ z.2.1
    exact h1.1.trans (H.small.2.1.trans H.small.2.2)
  have hstrict : ∀ x y : Y, CY.le ⊤ x y → x ≠ y → tm (V x) < tm (V y) := fun x y hxy hne => by
    obtain ⟨γ, hγ, -, rfl, rfl⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1
      ((le_iff_of_toPrecausality hCY _ _ _).1 hxy)
    exact time_strict (γ := fun s => (γ s : Susp Dbl)) h hB hB' ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ) le_rfl le_rfl (fun s _ => hYt _)
      ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => hne (Subtype.ext e).symm⟩
  have hdc : IsCausalCurveOver AY I d := by
    refine ⟨hc.nonempty, hc.ordConnected, fun a ha b hb hab => (isCurve_restrictOpens_iff (isKInvariant_kle _)).2 ?_⟩
    have hin : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ I := fun u hu => hc.ordConnected.out ha hb ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine isCurve_congr (H.isoK.symm.isCurve (isKInvariant_kle _) (((causalCurveIn_iff (by norm_num)).1 hc).2.2 a ha b hb hab) fun u hu => hK _ (hin u hu)) fun u hu => ?_
    exact hd _ (hin u hu)
  set t₁ := tm (V (K.symm (c s₁))) with ht₁
  have hcomp : IsCompact {z : Y | t₁ ≤ tm (V z) ∧ tm (V z) ≤ ℓ ∧ rd (V z) ≤ -t₁} := by
    have h1 := H.tube (hK s₁ hs₁)
    have h2 := abs_lt.1 h1.1
    have h3 := h.isCompact_tube (δ := -t₁) (r := -t₁) (by linarith [H.small.2.1, H.small.2.2]) (by linarith [H.small.2.1, H.small.2.2])
    have h4 : IsCompact {z : Susp Dbl | t₁ ≤ tm (V z) ∧ tm (V z) ≤ ℓ ∧ rd (V z) ≤ -t₁} := by
      refine h3.of_isClosed_subset ((isClosed_le continuous_const (continuous_tm.comp h.cont)).inter
        ((isClosed_le (continuous_tm.comp h.cont) continuous_const).inter (isClosed_le (continuous_rd.comp h.cont) continuous_const))) fun z hz => ⟨abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1, hz.1]⟩, hz.2.2⟩
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 h4
    intro z hz
    rw [Subtype.range_coe]
    refine ⟨?_, fun hzO => ?_⟩
    · rw [H.sourceK]
      exact ⟨abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2.1, H.small.1]⟩, by linarith [hz.2.2, H.small.2.1]⟩
    · have := hz.2.1
      rw [h.vertex z hzO, tm_zero] at this
      linarith
  have hext := extensible_of_compact (C := CY) (GX.SingularChartStructure.causallyArcConnected hCY) (fun x y h1 h2 => by
      by_contra hne
      exact absurd (hstrict x y h1 hne) (not_lt.2 (hstrict y x h2 (Ne.symm hne)).le))
    (GX.CauchyTrap.isLocStatic_particle hpart hCY) (f := fun z => tm (V z)) ((continuous_tm.comp h.cont).comp continuous_subtype_val) hstrict hcomp
    ((InextensibleCurves.causalCurveIn_iff (by norm_num) hCY).2 hdc) hs₁ fun s hs hss => by
      show t₁ ≤ tm (V (d s)) ∧ tm (V (d s)) ≤ ℓ ∧ rd (V (d s)) ≤ -t₁
      rw [hd s hs]
      exact ⟨hmono s₁ hs₁ s hs hss, hle s hs, by linarith [hrd s hs, hmono s₁ hs₁ s hs hss]⟩
  have hext' : ∃ I' c', StrictlyExtends AY I d I' c' := by
    obtain ⟨I', c', h1⟩ := hext
    exact ⟨I', c', (InextensibleCurves.strictlyExtends_iff (by norm_num) hCY).1 h1⟩
  -- back in `M₂`
  obtain ⟨ψ, hψs, hψ, hψi⟩ := (B.kSuspStructure (-1)).isIsometricEmbedding_restrictOpens Y
  have hYK : ∀ z : Y, (z : Susp Dbl) ∈ K.source := fun z => z.2.1
  have h1 := extensible_of_isIso (by norm_num) (hψi.trans H.isoK) (by
    rw [OpenPartialHomeomorph.trans_source, hψs, univ_inter]
    exact eq_univ_of_forall fun z => by rw [mem_preimage, hψ]; exact hYK z) hext'
  refine h1.of_comp (ψ := id) strictMonoOn_id (mapsTo_id _) (surjOn_id _) fun s hs => ?_
  show K (ψ (d s)) = c s
  rw [hψ, hd s hs, K.right_inv (hK s hs)]

include h hB hB' in
/-- **The clause at the interaction is automatic in `M₂`**: the causal curves with only the continuity at `p₀` are the causal curves of record. -/
theorem isCurveV_iff {γ : ℝ → X} : A.IsCurveV (KLe (-1)) γ ↔ A.IsCurve (KLe (-1)) γ := by
  refine ⟨fun h1 => h1.isCurve, fun hγ => ⟨hγ, fun s hs hi => ?_⟩⟩
  have hOv : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  have hoK := H.vertex_mem h hOv
  have hs0 : γ s = p₀ := H.unique _ hi
  have hsK : γ s ∈ K.target := by rw [hs0, ← H.vertex _ hOv]; exact K.map_source hoK
  obtain ⟨ε, hε, hw⟩ := exists_parWin (hγ.1 s hs) (K.open_target.mem_nhds hsK)
  refine ⟨Dbl, inferInstance, B, K.symm, H.isoK.symm, ?_, ε, hε, hw, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
  · rw [hs0, ← H.vertex _ hOv, K.left_inv hoK]; exact hOv
  have hsub : ∀ u ∈ Icc s₁ s₂, γ u ∈ K.target := fun u hu => hw u (parWin_ordConnected h₁ h₂ hu)
  have hc := H.isCurve_sub hγ h₁.2.1 h12 h₂.2.2 hsub
  have e0 : s₁ + (s₂ - s₁) * 0 = s₁ := by ring
  have e1 : s₁ + (s₂ - s₁) * 1 = s₂ := by ring
  refine kle_of_vertex h hB hB' hc le_rfl one_pos le_rfl (fun u hu => H.tube_lt (hsub _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)) ?_ (q₁ := q₁) (q₂ := q₂) ?_ ?_
  · simpa only [e0, e1] using hor
  · simpa only [e0] using hq₁
  · simpa only [e1] using hq₂

include h hB hB' in
/-- **`τ = 1` is a Cauchy surface of `M₂`** (l.2451), for the causal curves of record. -/
theorem isCauchySurfaceV [T2Space X] (hτ : IsCauchyTime A₁ C τ) (hS : A₁.IsCauchySurfaceFor C (τ ⁻¹' {1})) : IsCauchySurfaceV A (E '' (τ ⁻¹' {1})) := by
  have hSE : τ ⁻¹' {1} ⊆ E.source := fun x hx => H.level x (le_of_eq (show τ x = 1 from hx).symm)
  have hcaus := H.isCausal h hB hB' hτ
  -- the two sides of the surface
  set G₁ : Set X := K.target ∪ (E.target ∩ E.symm ⁻¹' (τ ⁻¹' Iio 1)) with hG₁
  set G₂ : Set X := E.target ∩ E.symm ⁻¹' (τ ⁻¹' Ioi 1) with hG₂
  have o1 : IsOpen G₁ := K.open_target.union (E.isOpen_inter_preimage_symm (isOpen_Iio.preimage hτ.cont))
  have o2 : IsOpen G₂ := E.isOpen_inter_preimage_symm (isOpen_Ioi.preimage hτ.cont)
  have hKE : ∀ x ∈ K.target, x ∈ E.target → τ (E.symm x) < 1 := fun x h1 h2 => H.low _ (E.map_target h2) (by rw [E.right_inv h2]; exact h1)
  have hdis : Disjoint G₁ G₂ := by
    rw [disjoint_left]
    rintro x (h1 | h1) ⟨h2, h3⟩
    · exact absurd (hKE x h1 h2) (not_lt.2 (le_of_lt h3))
    · exact absurd (show τ (E.symm x) < 1 from h1.2) (not_lt.2 (le_of_lt h3))
  have hcov : (E '' (τ ⁻¹' {1}))ᶜ = G₁ ∪ G₂ := by
    ext x
    constructor
    · intro hx
      by_cases hxE : x ∈ E.target
      · rcases lt_trichotomy (τ (E.symm x)) 1 with h1 | h1 | h1
        · exact Or.inl (Or.inr ⟨hxE, h1⟩)
        · exact absurd ⟨E.symm x, h1, E.right_inv hxE⟩ hx
        · exact Or.inr ⟨hxE, h1⟩
      · exact Or.inl (Or.inl (H.notMem_iff.1 hxE).1)
    · rintro hx ⟨y, hy, rfl⟩
      have hyE := hSE hy
      have hy : τ y = 1 := hy
      rcases hx with (h1 | ⟨-, h1⟩) | ⟨-, h1⟩
      · exact absurd (H.low y hyE h1) (by rw [hy]; exact lt_irrefl _)
      · have h1 : τ (E.symm (E y)) < 1 := h1
        rw [E.left_inv hyE, hy] at h1; exact lt_irrefl _ h1
      · have h1 : 1 < τ (E.symm (E y)) := h1
        rw [E.left_inv hyE, hy] at h1; exact lt_irrefl _ h1
  have hcl : IsClosed (E '' (τ ⁻¹' {1})) := ⟨by rw [hcov]; exact o1.union o2⟩
  refine (isCauchySurfaceV_iff_of_forall fun _ => H.isCurveV_iff h hB hB').2 ?_
  obtain ⟨s1, s2⟩ := isSpacelikeSurface_level H.toIsFuturePart hS (fun γ hγ h0 => H.stay h hγ h0) hcl
  refine ⟨s1, s2, fun I c hc => ?_⟩
  obtain ⟨hc1, hc2⟩ := (inextensible_iff (by norm_num)).2 hc
  by_contra hmeet
  have hsub : c '' I ⊆ G₁ ∪ G₂ := fun x hx => by
    rw [← hcov]; exact fun h1 => hmeet ⟨x, hx, h1⟩
  have hpre : IsPreconnected (c '' I) := by
    have key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ t ⊆ c '' I, c a ∈ t ∧ c b ∈ t ∧ IsPreconnected t := fun a ha b hb hab =>
      ⟨c '' Icc a b, image_mono (hc1.ordConnected.out ha hb), mem_image_of_mem c (left_mem_Icc.2 hab), mem_image_of_mem c (right_mem_Icc.2 hab),
        isPreconnected_Icc.image _ (Causal.CurveOn.continuousOn (leCausality A).isRelFamily_le (hc1.curve a ha b hb))⟩
    refine isPreconnected_of_forall_pair ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hab
    · exact key a ha b hb hab
    · obtain ⟨t, h1, h2, h3, h4⟩ := key b hb a ha hab
      exact ⟨t, h1, h3, h2, h4⟩
  rcases hpre.subset_or_subset o1 o2 hdis hsub with h1 | h1
  · by_cases h2 : ∃ s ∈ I, c s ∈ E.target
    · obtain ⟨s₀, hs₀, h3⟩ := h2
      refine hc2 (extensible_of_low hτ H.toIsFuturePart hcaus hc1 hs₀ fun s hs hss => ?_)
      have h4 := (le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) (hc1.le_of_le hs₀ hs hss) h3).1
      refine ⟨h4, ?_⟩
      rcases h1 (mem_image_of_mem c hs) with h5 | h5
      exacts [hKE _ h5 h4, h5.2]
    · push Not at h2
      exact hc2 (H.extensible_of_past h hB hB' hτ hc1 h2)
  · exact hc2 (extensible_of_high hτ H.toIsFuturePart hcaus hc1 fun s hs => h1 (mem_image_of_mem c hs))

omit hθ0 in
/-- **No Causality has the causal and time-like curves with no clause at `p₀`**, `p₀` not isolated: `GX.SingularChartStructure.IsCauchySurfaceFor`, which
asks such a Causality, has no instance in `M₂`. At `p₀` the constant curve is time-like, so `I⁺(p₀) ∩ I⁻(p₀)` would be a neighbourhood of `p₀`. -/
theorem causality_false [T2Space X] [(𝓝[≠] p₀).NeBot] (hcaus : (leCausality A).IsCausal) (D : Causal.Causality X) (hD : D.toPrecausality = A.precausality) : False := by
  have hle : ∀ x y, D.le ⊤ x y → (leCausality A).le ⊤ x y := fun x y hxy => (le_iff_of_toPrecausality hD ⊤ x y).1 hxy
  have hxx : D.lt ⊤ p₀ p₀ := (lt_iff_of_toPrecausality hD ⊤ p₀ p₀).2
    (.single ⟨fun _ => p₀, GX.CauchyPrinted.isCurve_klt_const_iff.2 H.interaction, fun _ _ => trivial, rfl, rfl⟩)
  have hN : {z | D.lt ⊤ p₀ z} ∩ {z | D.lt ⊤ z p₀} ∩ {p₀}ᶜ ∈ 𝓝[≠] p₀ := inter_mem
    (mem_nhdsWithin_of_mem_nhds (((D.isOpen_lt_right ⊤ p₀).inter (D.isOpen_lt_left ⊤ p₀)).mem_nhds ⟨hxx, hxx⟩)) self_mem_nhdsWithin
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := Filter.nonempty_of_mem hN
  exact h3 (hcaus (hle _ _ (D.le_of_lt h2)) (hle _ _ (D.le_of_lt h1)))

end IsCollisionChart

end Collision

/-! ## 8. The common part, and no common extension -/

section Assembly

/-- **An isometric embedding of an open part `N`** of `M`, read as a chart of `M` with source `N`. -/
theorem exists_reading {κ : ℝ} {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {A : SingularKStructure κ M} {A' : SingularKStructure κ X} {N : Opens M}
    (hne : Nonempty N) {e : N → X} (he : (A.restrictOpens N).IsIsometricEmbedding A' e) :
    ∃ E : OpenPartialHomeomorph M X, E.source = N ∧ E.target = range e ∧ (∀ z : N, E z = e z) ∧ A.IsIso A' E := by
  obtain ⟨ψ, h1, h2, h3⟩ := he
  have h4 := (A.isIso_restrictOpens_incl N hne).symm.trans h3
  have hE : ∀ z : N, (N.openPartialHomeomorphSubtypeCoe hne).symm z = z := fun z =>
    (N.openPartialHomeomorphSubtypeCoe hne).left_inv (x := z) (by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have hs : ((N.openPartialHomeomorphSubtypeCoe hne).symm.trans ψ).source = N := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target, h1, preimage_univ, inter_univ]
  have hv : ∀ z : N, ((N.openPartialHomeomorphSubtypeCoe hne).symm.trans ψ) z = e z := fun z => by
    rw [OpenPartialHomeomorph.trans_apply, hE, h2]
  refine ⟨_, hs, ?_, hv, h4⟩
  rw [← OpenPartialHomeomorph.image_source_eq_target, hs]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (hv ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩; exact ⟨z, z.2, hv z⟩

/-- **The common part `N₀`, as a spacetime, has the Cauchy surface `τ = 1`**: a causal curve that leaves the future part `N₀` of `M₁` leaves it in the past,
after it has met `τ = 1`. -/
theorem isCauchySurfaceFor_common {M₁ : Type*} [TopologicalSpace M₁] [T1Space M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ} (hA : A₁.IsParticleStructure)
    (hτ : IsCauchyTime A₁ C τ) (hS : A₁.IsCauchySurfaceFor C (τ ⁻¹' {1})) {N₀ : Opens M₁} (hN₀ : Nonempty N₀)
    (hfut : ∀ x ∈ N₀, ∀ y, C.le ⊤ x y → y ∈ N₀) (hlev : ∀ x, 1 ≤ τ x → x ∈ N₀) :
    (A₁.restrictOpens N₀).IsCauchySurfaceFor ((C.restrict N₀).toSubtype) (Subtype.val ⁻¹' (τ ⁻¹' {1})) := by
  set A := A₁.restrictOpens N₀ with hAdef
  let E := (N₀.openPartialHomeomorphSubtypeCoe hN₀).symm
  have hEs : E.source = N₀ := Opens.openPartialHomeomorphSubtypeCoe_target _ hN₀
  have hEt : E.target = univ := Opens.openPartialHomeomorphSubtypeCoe_source _ hN₀
  have hEv : ∀ z : N₀, E.symm z = z := fun z => rfl
  have hE : IsFuturePart A₁ C τ A E := ⟨(A₁.isIso_restrictOpens_incl N₀ hN₀).symm, fun x hx y hxy => by rw [hEs] at hx ⊢; exact hfut x hx y hxy,
    fun x hx => by rw [hEs]; exact hlev x hx⟩
  have hmem : ∀ z : N₀, z ∈ E.target := fun z => hEt ▸ mem_univ z
  have himg : E '' (τ ⁻¹' {1}) = Subtype.val ⁻¹' (τ ⁻¹' {1}) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ E.source := hE.level x (le_of_eq (show τ x = 1 from hx).symm)
      show τ (E.symm (E x)) = 1
      rw [E.left_inv hx1]; exact hx
    · intro hz
      exact ⟨z, hz, E.right_inv (hmem z)⟩
  have hle : ∀ x y : N₀, (leCausality A).le ⊤ x y → C.le ⊤ (x : M₁) y := fun x y hxy =>
    (le_symm hτ.record hE.iso (fun _ _ _ s _ => hmem _) hxy (hmem x)).2
  have hcaus : (leCausality A).IsCausal := fun x y h1 h2 => by
    by_contra hne
    have hne' : (x : M₁) ≠ y := fun e => hne (Subtype.ext e)
    exact absurd (hτ.strict _ _ (hle _ _ h1) hne') (not_lt.2 (hτ.strict _ _ (hle _ _ h2) (Ne.symm hne')).le)
  have hcl : IsClosed (E '' (τ ⁻¹' {1})) := by
    rw [himg]; exact (isClosed_singleton.preimage hτ.cont).preimage continuous_subtype_val
  obtain ⟨s1, s2⟩ := isSpacelikeSurface_level hE hS (fun _ _ _ s _ => hmem _) hcl
  rw [himg] at s1 s2
  refine (isCauchySurfaceFor_iff (by norm_num) hA.restrictOpens.not_isInteraction (toPrecausality_restrict_toSubtype hτ.record)).2 ⟨s1, s2, fun I c hc => ?_⟩
  obtain ⟨hc1, hc2⟩ := (inextensible_iff (by norm_num)).2 hc
  by_contra hmeet
  have hne1 : ∀ s ∈ I, τ (c s) ≠ 1 := fun s hs e => hmeet ⟨c s, mem_image_of_mem c hs, e⟩
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → τ (c s) ≤ τ (c s') := fun s hs s' hs' h => by
    by_cases e : (c s : M₁) = c s'
    · rw [e]
    · exact (hτ.strict _ _ (hle _ _ (hc1.le_of_le hs hs' h)) e).le
  by_cases h : ∃ s ∈ I, τ (c s) < 1
  · obtain ⟨s₀, hs₀, h0⟩ := h
    refine hc2 (extensible_of_low hτ hE hcaus hc1 hs₀ fun s hs hss => ⟨hmem _, ?_⟩)
    show τ (c s) < 1
    by_contra hn
    have hcont : ContinuousOn (fun u => τ (c u)) (Icc s₀ s) := (hτ.cont.comp continuous_subtype_val).comp_continuousOn
      (Causal.CurveOn.continuousOn (leCausality A).isRelFamily_le (hc1.curve s₀ hs₀ s hs))
    obtain ⟨u, hu, h1⟩ := intermediate_value_Icc hss hcont ⟨h0.le, not_lt.1 hn⟩
    exact hne1 u (hc1.ordConnected.out hs₀ hs hu) h1
  · push Not at h
    exact hc2 (extensible_of_high hτ hE hcaus hc1 fun s hs => ⟨hmem _, lt_of_le_of_ne (h s hs) (Ne.symm (hne1 s hs))⟩)

/-- **Two Cauchy surfaces are compact together.** -/
theorem isCompact_of_isCauchySurfaceFor {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
    (hA : A.IsParticleStructure) {S₀ S : Set M} (h₀ : A.IsCauchySurfaceFor C S₀) (h : A.IsCauchySurfaceFor C S) (hK : IsCompact S₀) : IsCompact S := by
  obtain ⟨T, F, -, -, hF, -⟩ := GX.ParticleSplitting.exists_splitting_of_isGloballyHyperbolicFor hA ⟨S₀, h₀⟩
  obtain ⟨G, -, hG⟩ := hF.exists_homeomorph_onto hA (isTopCauchySurfaceFor_of_record h₀)
  obtain ⟨G', -, hG'⟩ := hF.exists_homeomorph_onto hA (isTopCauchySurfaceFor_of_record h)
  haveI := isCompact_iff_compactSpace.1 hK
  have hc : Continuous fun σ : S₀ => ((G' σ).1 : M) := continuous_subtype_val.comp (continuous_fst.comp (G'.continuous.comp continuous_subtype_val))
  have e1 : ∀ x : M, (F ((G x).1 : M)).1 = (F x).1 := fun x => by
    have := hG (G x).1 (G x).2
    rw [Prod.mk.eta, G.symm_apply_apply] at this
    exact ((congrArg (fun y => (F y).1) this).trans (by simp only [F.apply_symm_apply])).symm
  have e2 : ∀ x : M, (F ((G' x).1 : M)).1 = (F x).1 := fun x => by
    have := hG' (G' x).1 (G' x).2
    rw [Prod.mk.eta, G'.symm_apply_apply] at this
    exact ((congrArg (fun y => (F y).1) this).trans (by simp only [F.apply_symm_apply])).symm
  have key : S = range fun σ : S₀ => ((G' σ).1 : M) := by
    refine Subset.antisymm (fun s hs => ⟨(G s).1, ?_⟩) (by rintro _ ⟨σ, rfl⟩; exact (G' σ).1.2)
    have e3 : (F ((G' ((G s).1 : M)).1 : M)).1 = (F s).1 := (e2 _).trans (e1 s)
    have e4 := hG' (G' ((G s).1 : M)).1 0
    have e5 := hG' ⟨s, hs⟩ 0
    rw [e3] at e4
    have e6 := congrArg Prod.fst (G'.symm.injective (e4.trans e5.symm))
    exact congrArg Subtype.val e6
  rw [key]
  exact isCompact_range hc

section Embeddings

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- An isometric embedding keeps and reflects the interactions. -/
theorem isInteraction_iff_of_embedding {i : M → N} (h : A.IsIsometricEmbedding B i) (x : M) : A.IsInteraction x ↔ B.IsInteraction (i x) := by
  obtain ⟨φ, h1, rfl, h2⟩ := h
  have hx : x ∈ φ.source := h1 ▸ mem_univ x
  refine ⟨isInteraction_of_isIso h2 hx, fun h3 => ?_⟩
  have := isInteraction_of_isIso h2.symm (φ.map_source hx) h3
  rwa [φ.left_inv hx] at this

/-- **No common extension.** `i₁ : N₀ → M₁`, `i₂ : N₀ → M₂`, a filter of `N₀` that tends to `p` in `M₁`, no interaction, and to an interaction `p₀` in
`M₂`: no Hausdorff `M₃` receives `M₁` and `M₂` by isometric embeddings that agree on `N₀`, since they would send `p` and `p₀` to one point. -/
theorem no_common_extension {N₀ M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃] [T2Space M₃] {A₁ : SingularKStructure κ M₁}
    {A₂ : SingularKStructure κ M₂} {A₃ : SingularKStructure κ M₃} {i₁ : N₀ → M₁} {i₂ : N₀ → M₂} {l : Filter N₀} [l.NeBot] {p : M₁} {p₀ : M₂}
    (h1 : Tendsto i₁ l (𝓝 p)) (h2 : Tendsto i₂ l (𝓝 p₀)) (hp : ¬ A₁.IsInteraction p) (hp₀ : A₂.IsInteraction p₀) :
    ¬ ∃ (j₁ : M₁ → M₃) (j₂ : M₂ → M₃), A₁.IsIsometricEmbedding A₃ j₁ ∧ A₂.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ i₁ = j₂ ∘ i₂ := by
  rintro ⟨j₁, j₂, k1, k2, k3⟩
  have e : j₁ p = j₂ p₀ := by
    refine tendsto_nhds_unique ((k1.isOpenEmbedding.continuous.tendsto p).comp h1) ?_
    rw [k3]; exact (k2.isOpenEmbedding.continuous.tendsto p₀).comp h2
  exact hp ((isInteraction_iff_of_embedding k1 p).2 (e ▸ (isInteraction_iff_of_embedding k2 p₀).1 hp₀))

end Embeddings

/-- **One spacetime `N₀` with a Cauchy surface `S`, and two globally hyperbolic extensions of it**: `M₁`, with particles only, in which `N₀` is an open part, and
`M₂`, with one interaction `p₀`, by the isometric embedding `e`; `S` is a Cauchy surface of the three. `IsCauchySurfaceV` is the one definition used for the
three; for `N₀` and `M₁` it is the definition of record. In `M₂` the clause at `p₀` holds for every causal curve (`second_curves`), no causal curve is closed unless constant
(`second_causal`), and there is no Causality of record (`second_no_causality`), so `IsCauchySurfaceFor` has no instance there. -/
structure AreTwoExtensions {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] (A₁ : SingularKStructure (-1) M₁) (C : Causal.Causality M₁) (S : Set M₁)
    (N₀ : Opens M₁) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂) : Prop where
  subset : S ⊆ N₀
  common_record : (A₁.restrictOpens N₀).IsCauchySurfaceFor ((C.restrict N₀).toSubtype) (Subtype.val ⁻¹' S)
  common : IsCauchySurfaceV (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S)
  first_record : IsSmoothCauchySurfaceFor A₁ C S
  first_emb : (A₁.restrictOpens N₀).IsIsometricEmbedding A₁ Subtype.val
  first : IsCauchySurfaceV A₁ S
  second_t2 : T2Space M₂
  second_countable : SecondCountableTopology M₂
  second_spacetime : IsOneInteractionSpacetime A₂ p₀
  second_emb : (A₁.restrictOpens N₀).IsIsometricEmbedding A₂ e
  second : IsCauchySurfaceV A₂ (e '' (Subtype.val ⁻¹' S))
  second_curves : ∀ γ, A₂.IsCurveV (KLe (-1)) γ ↔ A₂.IsCurve (KLe (-1)) γ
  second_causal : ∀ γ, A₂.IsCurveV (KLe (-1)) γ → γ 0 = γ 1 → ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0
  second_no_causality : ∀ D : Causal.Causality M₂, D.toPrecausality ≠ A₂.precausality

/-- **The construction gives two globally hyperbolic extensions with no common one** (l.2767–2771). `M₁` a Hausdorff, second countable, globally hyperbolic particle
structure at κ = −1, `p` a point of a particle of cone angle `< 2π`. There are a smooth Cauchy surface `S` of `M₁`, an open `N₀ ⊇ S` with `p ∉ N₀`, and `M₂` with one
interaction `p₀`, such that `S` is a Cauchy surface of `N₀`, of `M₁` and of `M₂`; and no Hausdorff singular spacetime `M₃`, with interactions or not, globally hyperbolic or not, receives `M₁` and `M₂` by isometric
embeddings that agree on `N₀`. If `M₁` has a compact Cauchy surface, as in all of § 6.5 (l.2578), `S` is compact. -/
theorem exists_two_extensions {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁}
    (hA : A₁.IsParticleStructure) (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) :
    ∃ (S : Set M₁) (N₀ : Opens M₁) (M₂ : Type u) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂),
      p ∉ N₀ ∧ p₀ ∉ range e ∧ AreTwoExtensions A₁ C S N₀ A₂ e p₀ ∧ (∀ S₀, A₁.IsCauchySurfaceFor C S₀ → IsCompact S₀ → IsCompact S) ∧
      ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : M₁ → M₃) (j₂ : M₂ → M₃), A₁.IsIsometricEmbedding A₃ j₁ ∧ A₂.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ Subtype.val = j₂ ∘ e := by
  haveI hθ0 : Fact (0 < Γ.coneAngle) := ⟨Γ.coneAngle_pos_of_timelike hQ⟩
  have h0 : 0 < Γ.coneAngle := hθ0.out
  obtain ⟨T, hT⟩ := HSTriangle.exists_angle (Γ.coneAngle / 2) (by linarith) (by linarith)
  obtain ⟨B, hB, hB'⟩ := T.interaction.1
  obtain ⟨τ, ψ₁, J, V, r₀, a1, a2, a3, a4, a5, a6, a7, h, a9, a10, a11⟩ :=
    exists_collision_of_globallyHyperbolic (θ := Γ.coneAngle) hA hG hv hQ rfl (T := T) (B := B) (by rw [hT]; ring) hB hB' univ_mem
  obtain ⟨-, -, Sm, Sp, M', U, N₀, C₀, c1, -, -, c4, c5, -, c7, c8, -, -, -, c12, hNM, hNU, M₂, _, A₂, i, k, p₀, d1, d2, H, D⟩ :=
    a11 (r₀ / 2) r₀ (by linarith) (by linarith) le_rfl
  have hC : C.toPrecausality = A₁.precausality := (a3 1).1.1
  have hτ : IsCauchyTime A₁ C τ := ⟨hC, a1.1.continuous, a2, fun t => (a3 t).1.2.2.2.2.2⟩
  -- `N₀` is a future set that contains `{τ ≥ 1}`
  have hmem : ∀ z, z ∈ N₀ ↔ z ∈ C.Iplus ⊤ Sm ∧ z ∉ C.Jminus ⊤ {p} := fun z => by
    rw [← SetLike.mem_coe, c7, c5]; rfl
  have hfut : ∀ x ∈ N₀, ∀ y, C.le ⊤ x y → y ∈ N₀ := fun x hx y hxy => by
    obtain ⟨⟨m, hm, h1⟩, h2⟩ := (hmem x).1 hx
    exact (hmem y).2 ⟨⟨m, hm, (pushUp_particle hA hC).lt_of_lt_of_le h1 hxy⟩, fun ⟨q, hq, h3⟩ => h2 ⟨q, hq, C.le_trans hxy h3⟩⟩
  have hlev : ∀ x, 1 ≤ τ x → x ∈ N₀ := fun x hx => by
    obtain ⟨γ, hγ, hγτ, hγc⟩ := hτ.exists_curve (Causal.Causality.CausalCurveOn.causalCurveIn_Icc
      (Causal.Causality.causalCurveOn_const (a := 0) (b := 0) (show x ∈ (⊤ : Opens M₁) from trivial)) le_rfl)
    have h1 := hfut (γ 1) (c12 (hγτ 1)) _ (hγ.le_of_le trivial trivial hx)
    rwa [hγc 0 ⟨le_rfl, le_rfl⟩] at h1
  have hpN : p ∉ N₀ := fun h1 => ((hmem p).1 h1).2 ⟨p, rfl, C.le_refl trivial⟩
  obtain ⟨l, f1, f2, f3⟩ := D.limit
  haveI hN₀ne : Nonempty N₀ := l.nonempty_of_neBot
  haveI hC₀ne : Nonempty C₀ := ⟨⟨Susp.mk (HSTri.vertex 0, 0), by
    rw [← SetLike.mem_coe, c8]
    show |tm (V _)| < _ ∧ rd (V _) < _
    rw [h.vertex _ (rfl : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl))), tm_zero, rd_zero, abs_zero]
    constructor <;> linarith⟩⟩
  obtain ⟨E, E1, E2, E3, E4⟩ := exists_reading hN₀ne D.emb₂
  obtain ⟨K, K1, K2, K3, K4⟩ := exists_reading hC₀ne H.emb₂
  have hrange : (range (i ∘ opensIncl hNU))ᶜ = K '' {z | z ∈ piece V (r₀ / 2) r₀ ∧ rd (V z) ≤ -tm (V z)} := by
    rw [D.range₂, compl_compl]
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, ⟨c8 ▸ c.2, hc⟩, K3 c⟩
    · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
      have hz' : z ∈ C₀ := by rw [← SetLike.mem_coe, c8]; exact hz
      exact ⟨⟨z, hz'⟩, hc, (K3 ⟨z, hz'⟩).symm⟩
  have hchart : IsCollisionChart A₁ C τ A₂ B V E K (r₀ / 2) r₀ p₀ :=
    { iso := E4
      future := by rw [E1]; exact hfut
      level := by rw [E1]; exact hlev
      isoK := K4
      sourceK := by rw [K1, c8]
      small := ⟨by linarith, by linarith, a10⟩
      target := by rw [E2, ← hrange, compl_compl]
      low := fun x hx hK => by
        rw [E1] at hx
        rw [K2] at hK
        obtain ⟨c, hc⟩ := hK
        rw [E3 ⟨x, hx⟩] at hc
        have h1 := (c1.subset ((H.glue _ _).1 hc.symm).1).2
        obtain ⟨y, hy, h2⟩ := h1
        have h3 := (abs_lt.1 (show |τ y| < 1 from c4 (Or.inr hy))).2
        by_cases e : x = y
        · rw [e]; exact h3
        · exact (a2 x y (C.le_of_lt h2) e).trans h3
      vertex := fun z hz => by
        have hz' : z ∈ C₀ := by
          rw [← SetLike.mem_coe, c8]
          show |tm (V _)| < _ ∧ rd (V _) < _
          rw [h.vertex _ hz, tm_zero, rd_zero, abs_zero]
          constructor <;> linarith
        exact (K3 ⟨z, hz'⟩).trans (H.vertex _ hz)
      interaction := H.spacetime.interaction
      unique := fun x hx => by
        by_contra hne
        obtain ⟨L', _, Γ', Δ', k1, -⟩ := H.spacetime.particles x (isInteraction_iff.1 hx).1 hne
        exact (isInteraction_iff.1 hx).2 ⟨(isInteraction_iff.1 hx).1, L', _, Γ', Δ', k1⟩ }
  have hS := (a3 1).1
  have himg : E '' (τ ⁻¹' {1}) = (i ∘ opensIncl hNU) '' (Subtype.val ⁻¹' (τ ⁻¹' {1})) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, c12 hz⟩, hz, (E3 ⟨z, c12 hz⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, E3 z⟩
  have hcom := isCauchySurfaceFor_common hA hτ hS hN₀ne hfut hlev
  have hsec := hchart.isCauchySurfaceV h hB hB' hτ hS
  rw [himg] at hsec
  have hp₀ : p₀ ∉ range (i ∘ opensIncl hNU) := fun h1 => by
    have hO : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := rfl
    have h2 : p₀ ∈ (range (i ∘ opensIncl hNU))ᶜ := by
      rw [hrange]
      refine ⟨_, ⟨hchart.sourceK ▸ hchart.vertex_mem h hO, ?_⟩, hchart.vertex _ hO⟩
      rw [h.vertex _ hO, tm_zero, rd_zero, neg_zero]
    exact h2 h1
  haveI : (𝓝[≠] p₀).NeBot := (f1.map (i ∘ opensIncl hNU)).mono (tendsto_nhdsWithin_iff.2 ⟨f3, Eventually.of_forall fun z hz => hp₀ ⟨z, hz⟩⟩)
  exact ⟨τ ⁻¹' {1}, N₀, M₂, _, A₂, i ∘ opensIncl hNU, p₀, hpN, hp₀,
    { subset := c12
      common_record := hcom
      common := (isCauchySurfaceV_iff (by norm_num) hA.restrictOpens.not_isInteraction hcom.1).2 hcom
      first_record := a3 1
      first_emb := A₁.isIsometricEmbedding_restrictOpens N₀
      first := (isCauchySurfaceV_iff (by norm_num) hA.not_isInteraction hC).2 hS
      second_t2 := d1
      second_countable := d2
      second_spacetime := H.spacetime
      second_emb := D.emb₂
      second := hsec
      second_curves := fun _ => hchart.isCurveV_iff h hB hB'
      second_causal := fun γ hγ h01 s hs => by
        have h1 := (causalCurveIn_iff (A := A₂) (by norm_num)).2 (isCausalCurveOver_Icc_iff.2 hγ.isCurve)
        exact (hchart.isCausal h hB hB' hτ (h1.le_of_le ⟨le_rfl, zero_le_one⟩ hs hs.1) (h01 ▸ h1.le_of_le hs ⟨zero_le_one, le_rfl⟩ hs.2)).symm
      second_no_causality := fun Q hQ' => hchart.causality_false (hchart.isCausal h hB hB' hτ) Q hQ' },
    fun S₀ h1 h2 => isCompact_of_isCauchySurfaceFor hA h1 hS h2,
    fun M₃ _ _ A₃ => no_common_extension f2 f3 (hA.not_isInteraction p) H.spacetime.interaction⟩

/-- **Instance**, every `θ ∈ ]0, 2π[`: `M₁ = ℝ × HypPlaneCone θ`, the Fuchsian spacetime of the hyperbolic plane with one cone point, `p = (0, apex)` on its particle. All the hypotheses of
`exists_two_extensions` hold, so its conclusion. -/
theorem instance_two_extensions {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A₁ := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    ∃ (S : Set (ℝ × HypPlaneCone θ)) (N₀ : Opens (ℝ × HypPlaneCone θ)) (M₂ : Type) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂),
      p ∉ N₀ ∧ p₀ ∉ range e ∧ AreTwoExtensions A₁ C S N₀ A₂ e p₀ ∧
      ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : ℝ × HypPlaneCone θ → M₃) (j₂ : M₂ → M₃), A₁.IsIsometricEmbedding A₃ j₁ ∧ A₂.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ Subtype.val = j₂ ∘ e := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A₁ C p
  obtain ⟨a1, a2, a3, -, a4, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  haveI := a1; haveI := a2
  obtain ⟨S, N₀, M₂, t, A₂, e, p₀, b1, b2, b3, -, b4⟩ := exists_two_extensions.{0, v} a3 ⟨_, a4.1⟩ a6 a7 (a8.trans_lt h2)
  exact ⟨S, N₀, M₂, t, A₂, e, p₀, b1, b2, b3, b4⟩

/-- **Instance with a compact Cauchy surface**, the standing hypothesis of § 6.5 (l.2578): `M₁ = ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`; `p` any
point of one of its three particles. -/
theorem instance_two_extensions_compact :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (A₁ : SingularKStructure (-1) (ℝ × Q)) (C : Causal.Causality (ℝ × Q)),
      T2Space (ℝ × Q) ∧ SecondCountableTopology (ℝ × Q) ∧ A₁.IsMassiveParticleStructure ∧ A₁.IsGloballyHyperbolicFor C ∧ A₁.sing.Nonempty ∧
      ∀ p ∈ A₁.sing, ∃ (S : Set (ℝ × Q)) (N₀ : Opens (ℝ × Q)) (M₂ : Type) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂),
        IsCompact S ∧ p ∉ N₀ ∧ p₀ ∉ range e ∧ AreTwoExtensions A₁ C S N₀ A₂ e p₀ ∧
        ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
          ¬ ∃ (j₁ : ℝ × Q → M₃) (j₂ : M₂ → M₃), A₁.IsIsometricEmbedding A₃ j₁ ∧ A₂.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ Subtype.val = j₂ ∘ e := by
  obtain ⟨Q, _, A₁, C, S₀, h1, h2, h3, h4, h5, h6, h7, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance_compact
  haveI := h1; haveI := h2
  refine ⟨Q, _, A₁, C, h1, h2, h3, ⟨S₀, h6⟩, h5, fun p hp => ?_⟩
  obtain ⟨L, _, Γ, Δ, k1, k2, k3⟩ := h3 p hp
  obtain ⟨S, N₀, M₂, t, A₂, e, p₀, b1, b2, b3, b4, b5⟩ := exists_two_extensions.{0, v} h4 ⟨S₀, h6⟩ k1 k2 k3
  exact ⟨S, N₀, M₂, t, A₂, e, p₀, b4 S₀ h6 h7, b1, b2, b3, b5⟩

end Assembly

end GX.CollisionCauchy
