import Lorentz.ExtendIsometry.Examples
import Lorentz.ExtendIsometry.TimelikeCurves
import Lorentz.GloballyHyperbolic
import Causal.Ers464SecondCountable
import Causal.ErsSecondCountable
import Causal.LocalOfOpens
import Causal.NestedConverse
import Causal.Model.QuasilinearOneSided

/-!
# Cones to curve nestings for the metric `g(u, du)` of a quasilinear wave equation

Programme target T-loc-quasilinear-nesting (`programme/roadmap.toml`; layer 3, model `quasilinear`;
provides `curve_nested`, `is_causal`). Paper: Eperon–Reall–Sbierski 1802.03020,
`papers/ers-predictability/legacy/labeled/ghd_02_19.tex`.

**`erslem:PropertyTimelike`** (Lemma 4.86, `:1143–1152`): `Lorentz.Quasilinear.ers_lemma_4_86_printed`.

> Let $u_1 : U_1 \to \R$ be a GHD of given initial data posed on an open and connected subset $S$ of
> $\{x^0=0\}$ for a quasilinear wave equation of the form \eqref{QuasilinearEq}. Furthermore, assume that
> [(4.87), below]. Then the condition \eqref{PropertyBoundary} is satisfied.

> for every $p \in (\partial U_1 \setminus \partial S)$ there exists a neighbourhood $V$ of $p$ together with a
> chart $\psi : V \to (-\varepsilon, \varepsilon)^{d+1}$, $\varepsilon >0$, and a continuous function
> $f : (-\varepsilon, \varepsilon)^d \to (-\varepsilon, \varepsilon)$ such that
> $\psi^{-1}(\mathrm{graph} f) = \partial U_1 \cap V$, all points below $\mathrm{graph} f$ in
> $(-\varepsilon, \varepsilon)^{d+1}$ are mapped into $U_1$ and all points above $\mathrm{graph} f$ in
> $(-\varepsilon, \varepsilon)^{d+1}$ are mapped into $\R^{d+1} \setminus U_1$. ((4.83), PropertyBoundary, `:1104`)

> We recall that a quasilinear wave equation of the form \eqref{QuasilinearEq} is called
> \emph{subluminal} iff the causal cone of $g(u,du)$ is contained inside the causal cone of the
> Minkowski metric $m = \mathrm{diag}(-1, 1, \ldots, 1)$. (`:973`)

> We call the above equation {\it subluminal} if, whenever $g^{\mu\nu}$ is Lorentzian, every vector
> that is causal w.r.t. $g_{\mu\nu}$ is also causal w.r.t. $m_{\mu\nu}$ (`:102`)

> there exists a $\delta >0$ such that $\partial_0 + \sum_{i=1}^d \delta_i \partial_i$ is timelike
> with respect to $g(u_1, du_1)$ for all $\delta_i \in \R$ with $\sum_{i=1}^d |\delta_i| < \delta$.
> ((4.87), `:1148`)

1. `TimeOrientation.ambientCausality`: the causality of a metric given on an open `W ⊆ M` only, as a
   `Causal.Causality M`. Cones inside those of a metric of `M` give `LeNested`, `LtNested` and
   `CurveNestedOn` (`ambientCausality_nested_of_cones`, `ambientCausality_curveNestedOn_of_cones`);
   with a metric other than Minkowski's this is the nesting behind the remark after Corollary 4.73
   (better bounds on the light cones); the improved uniqueness of that remark is in `Lorentz.SubluminalUniqueness`.
2. **Subluminal.** `Quasilinear.curveNestedOn_minkowski`: `CurveNestedOn C_g C_m U` for the time
   orientation pointing to increasing `x⁰`, which exists (`Quasilinear.exists_timeOrientation`, the
   paper's `T^μ = -g^{0μ}`, `:108`); `curveNestedOn_minkowski_or_dual` for any time orientation, `U`
   preconnected; `isCausal_of_isPreconnected`: `C_g` is causal. `C_m` is the causality of
   `Lorentz.minkowskiTime`.
3. **(4.87).** `Quasilinear.PropertyTimelike.exists_curveNestedOn`: the condition as printed gives the
   hypothesis `hnest` of `Causal.ers_lemma_4_86_oneSidedBoundary`, with `Causal.slopeCone`.
   `SlopeTimelike.curveNestedOn` is the form for any norm on the space `X`, with the same `δ`: the
   open cone of (4.87) gives the closed cone of `slopeCone`.
4. **The consumers.** `Quasilinear.ers_lemma_4_72`, `Quasilinear.ers_lemma_4_86`: the two ERS lemmas
   for `g(u, du)`, the nesting no longer a hypothesis, `S` a Cauchy surface in ETT's sense.
   `Quasilinear.ers_lemma_4_86_printed`: 4.86 as printed, `S` a Cauchy hypersurface for the inextendible
   timelike curves; it does not use the nesting, only straight lines.
5. **Instance.** `Quasilinear.instance_slab`: `g(u, du) = -dt² + (1 + u² + (∂₀u)²)|dx|²`, `u = t`, on
   `{|t| < 1}`. (4.87) holds there and, for `d ≥ 1`, fails for the same `u` on `ℝ^{d+1}`
   (`exU_propertyTimelike_slab`, `exU_not_propertyTimelike_top`). `ers_lemma_4_86_printed` applies to the slab
   with `S = {t = 0}`, and `∂U₁ ∖ ∂S` is not empty (`instance_ers_lemma_4_86_printed`).

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, `u` a smooth solution on `U` | ⚠ weakened: `x ↦ g(u(x), du(x))` continuous on `U` (`IsHyperbolicOn`); `g` continuous and `u` of class C¹ on `U` suffice (`IsHyperbolicOn.of_contDiffOn`). The equation is not used |
| `g` Lorentz metric valued (`:812`) | ⚠ weakened: Lorentzian along `u` on `U`, the paper's hyperbolic solutions (`:100`) |
| `U` a globally hyperbolic development | ⚠ weakened: `U` open; preconnected only in the nestings for an arbitrary time orientation and in `ers_lemma_4_72`, `ers_lemma_4_86` (it is when `S` is preconnected and Cauchy); not in `ers_lemma_4_86_printed` |
| subluminal, all values of `(u, du)` | ✓ `IsSubluminal`; ⚠ weakened to `IsSubluminalOn`, along `u` on `U` |
| `ℝ^{d+1}` | ⚠ weakened: `ℝ × F`, `F` a real inner product space, of finite dimension only for `exists_timeOrientation`, second countable only for `ers_lemma_4_72`; (4.87) as printed is on `ℝ × EuclideanSpace ℝ (Fin d)` |
| (4.87), the `ℓ¹` cone of slope `δ` | ✓ `PropertyTimelike`; the slope in the Euclidean norm is any `δ₂ > 0` with `√d δ₂ ≤ δ`; in the `ℓ¹` norm it is `δ` (`slopeTimelike_l1_iff`) |
| `∂₀` future-directed, "without loss of generality" (`:1160`) | ✓ `C_g` or its dual; in `ers_lemma_4_86_printed` any time orientation |
| 4.86: a GHD with Cauchy hypersurface `S` | ✓ `ers_lemma_4_86_printed`: `S` met in exactly one point by every inextendible timelike curve, piecewise C^n, any `n` (`IsTimelikeCauchyOn`). If the curves are read as smooth, without corners: `ers_lemma_4_86_timelike`, where `S` need only meet them. ⚠ weakened: global hyperbolicity and `S` spacelike are not asked. `ers_lemma_4_86` has ETT's notion |
| 4.72: a GHD with Cauchy hypersurface `S` | ⚠ strengthened: `S` a Cauchy surface of `U` in ETT's sense (DEC-14), met once by every inextensible causal curve, only continuous. For `g(u, du)` smooth, `S` spacelike and `U` globally hyperbolic for it, as in a GHD (`:814`), it is the notion by timelike curves (`TimeOrientation.isTimelikeCauchyOn_iff_ambient`, `Lorentz.CauchyNotions`). ⚠ weakened: global hyperbolicity is not asked |
| 4.72: `u₁` an m-GHD, `S` connected and m-achronal | `S` Cauchy in `U₁` for `C_m`, same sense; `S` preconnected; ⚠ strengthened: `S` m-acausal. That `U₁` is a GHD for `g(u₁, du₁)` and that the data agree are not used |
| 4.86: `S` open and connected in `{x⁰ = 0}`, `S ⊆ U₁` (`:814`) | ✓ `S ⊆ U₁`; ⚠ weakened: `S ⊆ {x⁰ = 0}`; preconnected in `ers_lemma_4_86` only |
| 4.86: (4.83) | ✓ `PrintedBoundaryAt` in `ers_lemma_4_86_printed`: a C^∞ chart onto the cube, time-reversed where `t₀ < 0`; `∂S` is the boundary of `S` in `{x⁰ = 0}`, `closure S ∖ S` (the boundary in `ℝ^{d+1}` is `closure S`; off `U₁` the two are the same set). `ers_lemma_4_86` has `Causal.BoundaryGraph`, a cylinder |

## SCOPE (disclosed)

* `g` has covariant components `g_{μν}`; the paper's equation has `g^{μν}`, its inverse (`:100`).
* `ambientCausality` relates a point outside `U` to itself only.
* The paper does not define « Cauchy hypersurface ». `ers_lemma_4_86_printed` takes O'Neill's notion, by
  inextendible timelike curves, piecewise C^n. Its proof uses it on straight lines only, and
  `ers_lemma_4_86_timelike` asks only that `S` meet the curves without corners. The hypothesis of
  `ers_lemma_4_86` implies it (`TimeOrientation.isTimelikeCauchyOn_of_ambient`).
* `≤` is defined by `δ`-Lipschitz graphs for `Causal.slopeCone` and by chains of C¹ arcs for `C_g`. The
  nesting is between the causal curves of the two causalities (`Causal.Causality.CausalCurveOn`), which
  need not be C¹ for either; no equality of `≤` is claimed.
* `Quasilinear.ers_lemma_4_72` keeps `S` acausal for Minkowski, where the paper prints achronal (OQ-41 (c),
  accepted by DEC-161). The lemma as printed is `Quasilinear.WaveData.ers_lemma_4_72_printed` (`Lorentz.AchronalOverlap`).
* `{t = 0}` is shown to be a Cauchy surface of the slab for the timelike curves of `g(u, du)` only, not in
  ETT's sense, so neither `Quasilinear.ers_lemma_4_72` nor `Quasilinear.ers_lemma_4_86` is applied to it.
* Not here: `InextensibleNestedOn` (`Lorentz.QuasilinearInextensible`), the integral curves of (4.62)
  (T-loc-quasilinear-timelike-lines), the equality of `C_m` with lean-causal's
  `Causal.staticCausality` (`Lorentz.MinkowskiComparison`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. The causality of a metric on an open set, read in the ambient space -/

section Ambient

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {W : Opens M} {k : Metric E W}

namespace TimeOrientation

/-- **The causality of a metric given on `W` only, as a causality of the ambient `M`**: that of the
manifold `W`, carried to the open subsets of `W ⊆ M` (`Causal.LocalCausality.ofOpens`) and extended
by equality outside `W` (`Causal.LocalCausality.extend`). -/
def ambientCausality (σ : TimeOrientation k) : Causal.Causality M :=
  (Causal.LocalCausality.ofOpens σ.causality).extend

/-- On an open `U ⊆ W` and points of `W` it is the causality of the manifold `W`. -/
theorem ambientCausality_le_iff (σ : TimeOrientation k) {U : Opens M} (hU : U ≤ W) (x y : W) :
    σ.ambientCausality.le U x y ↔
      σ.causality.le (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) x y :=
  (Causal.LocalCausality.extend_le_iff hU).trans
    ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.2, y.2, h⟩⟩

theorem ambientCausality_lt_iff (σ : TimeOrientation k) {U : Opens M} (hU : U ≤ W) (x y : W) :
    σ.ambientCausality.lt U x y ↔
      σ.causality.lt (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) x y :=
  (Causal.LocalCausality.extend_lt_iff hU).trans
    ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.2, y.2, h⟩⟩

/-- For the restriction to `W` of a metric of `M` nothing changes on the open subsets of `W`. -/
theorem restrict_ambientCausality_iff {g : Metric E M} (τ : TimeOrientation g) {U : Opens M}
    (hU : U ≤ W) (x y : W) :
    ((τ.restrict W).ambientCausality.le U x y ↔ τ.causality.le U x y) ∧
      ((τ.restrict W).ambientCausality.lt U x y ↔ τ.causality.lt U x y) :=
  ⟨((τ.restrict W).ambientCausality_le_iff hU x y).trans
      (τ.precausality_le_iff_restrict W hU x y).symm,
    ((τ.restrict W).ambientCausality_lt_iff hU x y).trans
      (τ.precausality_lt_iff_restrict W hU x y).symm⟩

theorem ambientCausality_congr {σ σ' : TimeOrientation k}
    (h : σ.precausality = σ'.precausality) : σ.ambientCausality = σ'.ambientCausality := by
  have : σ.causality = σ'.causality := Causal.causality_eq_of_toPrecausality h
  rw [ambientCausality, this, ambientCausality]

/-- The opposite time orientation gives the dual causality. -/
theorem reverse_ambientCausality (σ : TimeOrientation k) :
    σ.reverse.ambientCausality = σ.ambientCausality.dual := by
  rw [ambientCausality, reverse_causality, ambientCausality]
  refine Causal.causality_eq_of_toPrecausality ?_
  ext U x y
  · refine or_congr ⟨fun ⟨h, h'⟩ ↦ ⟨h.symm, h ▸ h'⟩, fun ⟨h, h'⟩ ↦ ⟨h.symm, h ▸ h'⟩⟩ ?_
    exact ⟨fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩, fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩⟩
  · exact ⟨fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩, fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩⟩

/-- On a preconnected `W` two time orientations of one metric give the same causality or dual
ones. -/
theorem ambientCausality_eq_or_eq_dual (hW : IsPreconnected (W : Set M))
    (σ σ' : TimeOrientation k) :
    σ'.ambientCausality = σ.ambientCausality ∨
      σ'.ambientCausality = σ.ambientCausality.dual := by
  haveI : PreconnectedSpace W := Subtype.preconnectedSpace hW
  rcases precausality_eq_or_eq_dual σ σ' with h | h
  · exact Or.inl (ambientCausality_congr h)
  · right
    rw [← reverse_ambientCausality]
    exact ambientCausality_congr (h.trans σ.reverse_precausality.symm)

variable {g : Metric E M} {τ : TimeOrientation g} {σ : TimeOrientation k}

/-- **Cones of `k` on `W` inside those of `g`: the relations are nested**, on every open set of
`M`. -/
theorem ambientCausality_nested_of_cones
    (h : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x),
      σ.IsFutureCausal v → τ.IsFutureCausal (x := x.1) v) :
    Causal.Causality.LeNested σ.ambientCausality τ.causality ∧
      Causal.Causality.LtNested σ.ambientCausality τ.causality := by
  have himg : ∀ U : Opens M, Causal.imageOpens (Causal.preimageOpens
      (continuous_subtype_val (p := (· ∈ W))) (U ⊓ W)) ≤ U := fun U ↦ by
    rw [imageOpens_preimageOpens]; exact inf_le_left.trans inf_le_left
  constructor
  · rintro U x y (⟨rfl, hx⟩ | ⟨hx, hy, H⟩)
    · exact Or.inl ⟨rfl, hx⟩
    · exact τ.causality.le_mono (himg U)
        ((precausality_of_cones_opens h _ ⟨x, hx⟩ ⟨y, hy⟩).1 H)
  · rintro U x y ⟨hx, hy, H⟩
    exact τ.causality.lt_mono (himg U)
      ((precausality_of_cones_opens h _ ⟨x, hx⟩ ⟨y, hy⟩).2 H)

/-- **Cones of `k` on `W` inside those of `g` give `Causal.Causality.CurveNestedOn`** on every open
set, `W` included. `g` is any metric of the ambient space: this is the nesting behind ERS's remark
after Corollary 4.73. -/
theorem ambientCausality_curveNestedOn_of_cones
    (h : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x),
      σ.IsFutureCausal v → τ.IsFutureCausal (x := x.1) v) (U : Opens M) :
    Causal.Causality.CurveNestedOn σ.ambientCausality τ.causality U :=
  (ambientCausality_nested_of_cones h).1.curveNestedOn U

/-- The manifold `W` is causal when its ambient reading is. -/
theorem causality_isCausal_of_ambient (h : σ.ambientCausality.IsCausal) :
    σ.causality.IsCausal := fun x y hxy hyx ↦ by
  have key : ∀ a b : W, σ.causality.le ⊤ a b → σ.ambientCausality.le ⊤ a b := fun a b hab ↦
    σ.ambientCausality.le_mono le_top
      ((σ.ambientCausality_le_iff le_rfl a b).2 (by
        convert hab using 1
        ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ z.2⟩))
  exact Subtype.ext (h (key x y hxy) (key y x hyx))

end TimeOrientation

end Ambient

/-! ## 2. The slope-`δ` cone inside the cones of a metric -/

section Slope

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens (ℝ × X)}
  {k : Metric (ℝ × X) U}

/-- **A segment in the slope-`δ` cone is a causal arc**, when the vectors `(1, v)`, `‖v‖ ≤ δ`, are
future causal for `σ`. -/
theorem ambientCausality_le_of_segment {σ : TimeOrientation k} {δ : ℝ}
    (hcone : ∀ (x : U) (v : X), ‖v‖ ≤ δ → σ.IsFutureCausal (x := x) ((1, v) : ℝ × X))
    {N : Opens (ℝ × X)} (hNU : N ≤ U) {x y : ℝ × X} (h : ‖y.2 - x.2‖ ≤ δ * (y.1 - x.1))
    (hδ : 0 < δ) (hN : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ N) :
    σ.ambientCausality.le N x y := by
  have hxN : x ∈ N := by simpa using hN 0 (by simp)
  have hyN : y ∈ N := by simpa using hN 1 (by simp)
  by_cases hxy : x = y
  · exact Or.inl ⟨hxy, hxN⟩
  have hpos : 0 < y.1 - x.1 := by
    have h1 : 0 ≤ y.1 - x.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) hδ
    refine lt_of_le_of_ne h1 fun h0 ↦ hxy ?_
    rw [← h0, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact Prod.ext (sub_eq_zero.1 h0.symm).symm h.symm
  let P : ∀ {z : ℝ × X}, TangentSpace 𝓘(ℝ, ℝ × X) z → Prop :=
    fun {z} v ↦ ∃ hz : z ∈ U, σ.IsFutureCausal (x := ⟨z, hz⟩) v
  set V : Opens U := Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U))) N with hV
  have hVN : Causal.imageOpens V = N := by
    rw [hV, imageOpens_preimageOpens, inf_eq_left.2 hNU]
  have harc : TimeOrientation.IsArc P (Causal.imageOpens V) (fun t : ℝ ↦ x + t • (y - x)) x y := by
    refine ⟨contMDiffOn_iff_contDiffOn.2 (by fun_prop), fun t ht ↦ hVN ▸ hN t ht, fun t ht ↦ ?_,
      by simp, by simp⟩
    refine ⟨hNU (hN t ht), ?_⟩
    have hv : (velocity (E := ℝ × X) (fun t : ℝ ↦ x + t • (y - x)) t : ℝ × X) = y - x := by
      refine velocity_eq_of_hasDerivWithinAt ht (HasDerivAt.hasDerivWithinAt ?_)
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hw : y - x = (y.1 - x.1) • ((1, (y.1 - x.1)⁻¹ • (y.2 - x.2)) : ℝ × X) := by
      refine Prod.ext (by simp) ?_
      simp [smul_smul, mul_inv_cancel₀ hpos.ne']
    have hn : ‖(y.1 - x.1)⁻¹ • (y.2 - x.2)‖ ≤ δ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm]
      exact h
    have := (hcone ⟨_, hNU (hN t ht)⟩ _ hn).smul hpos
    exact (congrArg (fun w : ℝ × X ↦ σ.IsFutureCausal (x := ⟨_, hNU (hN t ht)⟩) w)
      (hv.trans hw)).mpr this
  obtain ⟨γ, hγ⟩ := TimeOrientation.exists_isArc_opens (P := P) (V := V)
    (x := ⟨x, hNU hxN⟩) (y := ⟨y, hNU hyN⟩) harc
  refine (σ.ambientCausality_le_iff hNU ⟨x, hNU hxN⟩ ⟨y, hNU hyN⟩).2
    (Or.inr (TransGen.single ⟨γ, hγ.contMDiffOn, hγ.mem, fun t ht ↦ ?_, hγ.source, hγ.target⟩))
  exact (hγ.velocity t ht).2

/-- **The slope-`δ` cone inside the future cones of `σ` gives the curve nesting** of
`Causal.slopeCone` in the causality of the metric. The curves of `slopeCone` need not be C¹ (the
`δ`-Lipschitz graphs are among them): near a point two of their points are joined by a segment. -/
theorem slopeCone_curveNestedOn_of_isFutureCausal {σ : TimeOrientation k} {δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ (x : U) (v : X), ‖v‖ ≤ δ → σ.IsFutureCausal (x := x) ((1, v) : ℝ × X)) :
    Causal.Causality.CurveNestedOn (Causal.slopeCone X δ hδ) σ.ambientCausality U := by
  intro c a b hc
  refine ⟨hc.mem, fun t ht N hN htN ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 N.isOpen (c t) htN
  set B : Opens (ℝ × X) := ⟨Metric.ball (c t) r, Metric.isOpen_ball⟩ with hB
  have hBN : B ≤ N := hball
  obtain ⟨l, w, hl, hw, h⟩ := hc.rel t ht B (hBN.trans hN) (Metric.mem_ball_self hr)
  refine ⟨l, w, hl, hw, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  have hle := h s hs s' hs' h1 h2 h3
  have hsB : c s ∈ Metric.ball (c t) r := (Causal.slopeCone X δ hδ).le_mem_left hle
  have hsB' : c s' ∈ Metric.ball (c t) r := (Causal.slopeCone X δ hδ).le_mem_right hle
  refine ambientCausality_le_of_segment hcone hN ((Causal.slopeCone_le_top_iff hδ).1
    ((Causal.slopeCone X δ hδ).le_mono le_top hle)) hδ fun q hq ↦ hBN ?_
  exact (convex_ball (c t) r).add_smul_sub_mem hsB hsB' hq

/-- **(4.87) for a metric on `U ⊆ ℝ × X`**: `∂₀ + v` is timelike for all `‖v‖ < δ`. -/
def SlopeTimelike (k : Metric (ℝ × X) U) (δ : ℝ) : Prop :=
  ∀ (x : U) (v : X), ‖v‖ < δ → k.form x ((1, v) : ℝ × X) (1, v) < 0

/-- The time orientation by `∂₀`, which (4.87) provides. -/
def SlopeTimelike.orientation {δ : ℝ} (hδ : 0 < δ) (h : SlopeTimelike k δ) : TimeOrientation k :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × X)) continuousOn_const
    fun x ↦ h x 0 (by simpa using hδ)

/-- The **closed** cone `‖v‖ ≤ δ` is future causal: by continuity `∂₀ + v` is causal, and it is
never orthogonal to `∂₀` on the segment from `∂₀`. -/
theorem SlopeTimelike.isFutureCausal {δ : ℝ} (hδ : 0 < δ) (h : SlopeTimelike k δ) (x : U) {v : X}
    (hv : ‖v‖ ≤ δ) : (h.orientation hδ).IsFutureCausal (x := x) ((1, v) : ℝ × X) := by
  have hcausal : ∀ s ∈ Icc (0 : ℝ) 1, k.IsCausalVector (x := x) ((1, s • v) : ℝ × X) := by
    have hlt : ∀ s ∈ Ico (0 : ℝ) 1, k.form x ((1, s • v) : ℝ × X) (1, s • v) < 0 := by
      intro s hs
      refine h x _ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      nlinarith [mul_le_mul_of_nonneg_left hv hs.1, mul_lt_mul_of_pos_right hs.2 hδ]
    have hcont : Continuous fun s : ℝ ↦ k.form x ((1, s • v) : ℝ × X) (1, s • v) := by
      have h1 : Continuous fun s : ℝ ↦ ((1, s • v) : ℝ × X) := by fun_prop
      exact ((k.form x).continuous.comp h1).clm_apply h1
    have hle : ∀ s ∈ closure (Ico (0 : ℝ) 1),
        k.form x ((1, s • v) : ℝ × X) (1, s • v) ≤ 0 := fun s hs ↦
      closure_minimal (fun q hq ↦ (hlt q hq).le)
        (isClosed_le hcont continuous_const) hs
    rw [closure_Ico zero_ne_one] at hle
    refine fun s hs ↦ ⟨fun h0 ↦ ?_, hle s hs⟩
    exact one_ne_zero (congrArg Prod.fst h0 : (1 : ℝ) = 0)
  refine ⟨by simpa using hcausal 1 (by simp), ?_⟩
  by_contra hn
  have hn' : 0 ≤ k.form x ((1, 0) : ℝ × X) (1, v) := not_lt.1 hn
  have h0 : k.form x ((1, 0) : ℝ × X) (1, 0) < 0 := h x 0 (by simpa using hδ)
  have hsplit : ∀ s : ℝ, k.form x ((1, 0) : ℝ × X) (1, s • v) =
      (1 - s) * k.form x ((1, 0) : ℝ × X) (1, 0) + s * k.form x ((1, 0) : ℝ × X) (1, v) := by
    intro s
    have : ((1, s • v) : ℝ × X) = (1 - s) • ((1, 0) : ℝ × X) + s • ((1, v) : ℝ × X) := by
      refine Prod.ext (by simp) (by simp)
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set a := k.form x ((1, 0) : ℝ × X) (1, 0)
  set b := k.form x ((1, 0) : ℝ × X) (1, v)
  have hba : 0 < b - a := by linarith
  refine (h.orientation hδ).val_field_ne_zero (hcausal (-a / (b - a))
    ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).2 (by linarith)⟩) ?_
  change k.form x ((1, 0) : ℝ × X) (1, (-a / (b - a)) • v) = 0
  rw [hsplit]
  field_simp
  ring

/-- **(4.87) gives the nesting of `Causal.slopeCone X δ`, with the same `δ`, in the causality of the
metric, `∂₀` future-directed** (the paper's "without loss of generality", `ghd_02_19.tex:1160`). -/
theorem SlopeTimelike.curveNestedOn {δ : ℝ} (hδ : 0 < δ) (h : SlopeTimelike k δ)
    {σ : TimeOrientation k} (hσ : ∀ x : U, σ.IsFutureCausal (x := x) ((1, 0) : ℝ × X)) :
    Causal.Causality.CurveNestedOn (Causal.slopeCone X δ hδ) σ.ambientCausality U := by
  rw [TimeOrientation.ambientCausality_congr
    (TimeOrientation.precausality_eq_of_val_field_neg (τ' := h.orientation hδ) fun x ↦ (hσ x).2)]
  exact slopeCone_curveNestedOn_of_isFutureCausal hδ fun x v ↦ h.isFutureCausal hδ x

/-- **(4.87) for any time orientation, `U` preconnected**: `∂₀` is future-directed on `U` or
past-directed on `U`. This is the hypothesis `hnest` of `Causal.ers_lemma_4_86_oneSidedBoundary`. -/
theorem SlopeTimelike.curveNestedOn_or_dual {δ : ℝ} (hδ : 0 < δ) (h : SlopeTimelike k δ)
    (hU : IsPreconnected (U : Set (ℝ × X))) (σ : TimeOrientation k) :
    Causal.Causality.CurveNestedOn (Causal.slopeCone X δ hδ) σ.ambientCausality U ∨
      Causal.Causality.CurveNestedOn (Causal.slopeCone X δ hδ) σ.ambientCausality.dual U := by
  have key := slopeCone_curveNestedOn_of_isFutureCausal (σ := h.orientation hδ) hδ
    fun x v ↦ h.isFutureCausal hδ x
  rcases TimeOrientation.ambientCausality_eq_or_eq_dual hU σ (h.orientation hδ) with e | e
  · exact Or.inl (e ▸ key)
  · exact Or.inr (e ▸ key)

end Slope

/-! ## 3. The metric `g(u, du)` -/

namespace Quasilinear

section Field

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The field `x ↦ g(u(x), du(x))`** of a function `g` of the values of `u` and `du`, with values
in the bilinear forms of `V = ℝ^{d+1}` (covariant components `g_{μν}`). -/
def field (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (u : V → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  g (u x) (fderiv ℝ u x)

variable {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u : V → ℝ} {U : Opens V}

/-- `g(u, du)` is C^n on `U` when `g` is C^n and `u` is C^{n+1} on `U`. -/
theorem contDiffOn_field {n : ℕ∞ω} (hg : ContDiff ℝ n (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (field g u) U :=
  hg.comp_contDiffOn ((hu.of_le le_self_add).prodMk
    (hu.fderiv_of_isOpen U.isOpen le_rfl))

/-- `g(u, du)` is continuous on `U` when `g` is continuous and `u` is C¹ on `U`. -/
theorem continuousOn_field (hg : Continuous (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hu : ContDiffOn ℝ 1 u U) : ContinuousOn (field g u) U :=
  hg.comp_continuousOn (hu.continuousOn.prodMk (hu.continuousOn_fderiv_of_isOpen U.isOpen le_rfl))

variable (g u U) in
/-- What the causality of `g(u, du)` on `U` needs of `g` and `u`: `u` is a *hyperbolic* function on
`U`, i.e. `g(u, du)` is Lorentzian at the points of `U` (`ghd_02_19.tex:100`), and `g(u, du)` is
continuous there. The equation is not used. -/
structure IsHyperbolicOn : Prop where
  lorentz : ∀ x ∈ U, IsLorentzForm (field g u x)
  continuousOn : ContinuousOn (field g u) U

/-- The paper's case (`ghd_02_19.tex:812`): `g` Lorentz metric valued, everywhere. `g` continuous
and `u` of class C¹ suffice. -/
theorem IsHyperbolicOn.of_contDiffOn (hL : ∀ a p, IsLorentzForm (g a p))
    (hg : Continuous (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 1 u U) :
    IsHyperbolicOn g u U :=
  ⟨fun _ _ ↦ hL _ _, continuousOn_field hg hu⟩

/-- **The Lorentzian metric `g(u, du)` on `U`.** -/
def metric (h : IsHyperbolicOn g u U) : Metric V U :=
  Metric.ofFormOn U (field g u) h.lorentz h.continuousOn

@[simp] theorem form_metric (h : IsHyperbolicOn g u U) (x : U) :
    (metric h).form x = g (u x) (fderiv ℝ u x) := rfl

/-- `g(u, du)` is a C^n metric for `g` of class C^n and `u` of class C^{n+1}. -/
theorem metric_isCkMetric (h : IsHyperbolicOn g u U) {n : ℕ∞ω}
    (hg : ContDiff ℝ n (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ (n + 1) u U) :
    (metric h).IsCkMetric n :=
  (Metric.ofFormOn_isCkMetric_iff _ _ _ n).2 (contDiffOn_field hg hu)

end Field

/-! ## 4. Subluminal equations -/

section Subluminal

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {u : ℝ × F → ℝ} {U : Opens (ℝ × F)}

variable (g) in
/-- **Subluminal** (`ghd_02_19.tex:102`, `:973`): whenever `g` is Lorentzian, every vector that is
causal for `g` is causal for the Minkowski metric. -/
def IsSubluminal : Prop :=
  ∀ a p, IsLorentzForm (g a p) → ∀ v : ℝ × F, v ≠ 0 → g a p v v ≤ 0 → minkowskiForm F v v ≤ 0

variable (g u U) in
/-- The same for the one metric `g(u, du)` on `U`: what the nesting uses. -/
def IsSubluminalOn : Prop :=
  ∀ x ∈ U, ∀ v : ℝ × F, v ≠ 0 → g (u x) (fderiv ℝ u x) v v ≤ 0 → minkowskiForm F v v ≤ 0

theorem IsSubluminal.isSubluminalOn (hs : IsSubluminal g) (h : IsHyperbolicOn g u U) :
    IsSubluminalOn g u U := fun x hx ↦ hs _ _ (h.lorentz x hx)

/-- A nonzero vector with `m(v, v) ≤ 0` has a nonzero time component. -/
theorem fst_ne_zero_of_minkowskiForm_nonpos {v : ℝ × F} (hv : v ≠ 0)
    (h : minkowskiForm F v v ≤ 0) : v.1 ≠ 0 := by
  intro h0
  obtain ⟨t, x⟩ := v
  simp only at h0
  subst h0
  have hx : x ≠ 0 := fun h ↦ hv (by rw [h]; rfl)
  have := pow_pos (norm_pos_iff.2 hx) 2
  simp only [minkowskiForm_apply, mul_zero, neg_zero, zero_add,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- The future causal vectors of a subluminal `g(u, du)` are Minkowski's future causal, if the
orienting field of `σ` points to increasing `x⁰`. -/
theorem isFutureCausal_minkowski {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    {σ : TimeOrientation (metric h)} (hσ : ∀ x : U, 0 < (σ.field x : ℝ × F).1) (x : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × F) x) (hv : σ.IsFutureCausal v) :
    (minkowskiTime F).IsFutureCausal (x := x.1) v := by
  have hcausal : ∀ w : ℝ × F, w ≠ 0 ∧ (metric h).form x w w ≤ 0 →
      w ≠ 0 ∧ minkowskiForm F w w ≤ 0 := fun w hw ↦ ⟨hw.1, hs x x.2 w hw.1 hw.2⟩
  refine TimeOrientation.isFutureCausal_of_isCausalVector (x := x) σ
    ((minkowskiTime F).restrict U) hcausal ?_ hv
  change minkowskiForm F ((1, 0) : ℝ × F) (σ.field x : ℝ × F) < 0
  simpa using hσ x

/-- **Subluminal gives `CurveNestedOn C_g C_m U`**: `C_g` the causality of `g(u, du)` on `U`, read in
`ℝ × F`, `C_m` Minkowski's, for the time orientation of `g(u, du)` pointing to increasing `x⁰`. -/
theorem curveNestedOn_minkowski {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    {σ : TimeOrientation (metric h)} (hσ : ∀ x : U, 0 < (σ.field x : ℝ × F).1) :
    Causal.Causality.CurveNestedOn σ.ambientCausality (minkowskiTime F).causality U :=
  TimeOrientation.ambientCausality_curveNestedOn_of_cones (isFutureCausal_minkowski hs hσ) U

/-- The relations are nested too, `≤` and `≪`, on every open set. -/
theorem nested_minkowski {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    {σ : TimeOrientation (metric h)} (hσ : ∀ x : U, 0 < (σ.field x : ℝ × F).1) :
    Causal.Causality.LeNested σ.ambientCausality (minkowskiTime F).causality ∧
      Causal.Causality.LtNested σ.ambientCausality (minkowskiTime F).causality :=
  TimeOrientation.ambientCausality_nested_of_cones (isFutureCausal_minkowski hs hσ)

/-- On a preconnected `U` every time orientation of a subluminal `g(u, du)` points to increasing
`x⁰` everywhere, or to decreasing `x⁰` everywhere. -/
theorem forall_field_fst_pos_or_neg {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    (hU : IsPreconnected (U : Set (ℝ × F))) (σ : TimeOrientation (metric h)) :
    (∀ x : U, 0 < (σ.field x : ℝ × F).1) ∨ ∀ x : U, 0 < (σ.reverse.field x : ℝ × F).1 := by
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have hc : Continuous fun x : U ↦ (σ.field x : ℝ × F).1 :=
    continuous_fst.comp σ.continuous_field_opens_model
  have hne : ∀ x : U, (σ.field x : ℝ × F).1 ≠ 0 := fun x ↦ by
    have hT := (σ.timelike x).isCausalVector
    exact fst_ne_zero_of_minkowskiForm_nonpos hT.1 (hs x x.2 _ hT.1 hT.2)
  by_cases hp : ∀ x : U, 0 < (σ.field x : ℝ × F).1
  · exact Or.inl hp
  · push Not at hp
    obtain ⟨a, ha⟩ := hp
    refine Or.inr fun x ↦ ?_
    change 0 < -(σ.field x : ℝ × F).1
    rw [neg_pos]
    by_contra hx
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha⟩ ⟨x, not_lt.1 hx⟩
    exact hne c hc

/-- **Subluminal, any time orientation of `g(u, du)` on a preconnected `U`**: curve-nested in `C_m`
or in its dual, according to the direction of `x⁰` it takes as future. -/
theorem curveNestedOn_minkowski_or_dual {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    (hU : IsPreconnected (U : Set (ℝ × F))) (σ : TimeOrientation (metric h)) :
    Causal.Causality.CurveNestedOn σ.ambientCausality (minkowskiTime F).causality U ∨
      Causal.Causality.CurveNestedOn σ.ambientCausality (minkowskiTime F).causality.dual U := by
  rcases forall_field_fst_pos_or_neg hs hU σ with hσ | hσ
  · exact Or.inl (curveNestedOn_minkowski hs hσ)
  · have := curveNestedOn_minkowski hs hσ
    rw [TimeOrientation.reverse_ambientCausality] at this
    exact Or.inr this.dual

variable (F) in
/-- Minkowski space is causal, `x⁰` being a time function. -/
theorem minkowskiTime_isCausal : (minkowskiTime F).causality.IsCausal := fun x y h h' ↦ by
  rcases minkowskiTime_eq_or_fst_lt h with h | h
  · exact h
  · rcases minkowskiTime_eq_or_fst_lt h' with h' | h'
    · exact h'.symm
    · exact absurd h (lt_asymm h')

/-- **A subluminal `g(u, du)` is causal**: `C_g` read in `ℝ × F`. -/
theorem ambientCausality_isCausal {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    {σ : TimeOrientation (metric h)} (hσ : ∀ x : U, 0 < (σ.field x : ℝ × F).1) :
    σ.ambientCausality.IsCausal := fun _ _ hxy hyx ↦
  minkowskiTime_isCausal F ((nested_minkowski hs hσ).1 hxy) ((nested_minkowski hs hσ).1 hyx)

/-- **A subluminal `g(u, du)` is causal, any time orientation, `U` preconnected**: in `ℝ × F` and as
the spacetime `(U, g(u, du))`. -/
theorem isCausal_of_isPreconnected {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    (hU : IsPreconnected (U : Set (ℝ × F))) (σ : TimeOrientation (metric h)) :
    σ.ambientCausality.IsCausal ∧ σ.causality.IsCausal := by
  have key : σ.ambientCausality.IsCausal := by
    rcases forall_field_fst_pos_or_neg hs hU σ with hσ | hσ
    · exact ambientCausality_isCausal hs hσ
    · have := ambientCausality_isCausal hs hσ
      rw [TimeOrientation.reverse_ambientCausality] at this
      exact fun x y hxy hyx ↦ this hyx hxy
  exact ⟨key, TimeOrientation.causality_isCausal_of_ambient key⟩

/-- **ERS Lemma 4.72 for the metric `g(u₂, du₂)`** (`ghd_02_19.tex:976`): `S` preconnected and
acausal for Minkowski (the reading of OQ-41 (c)), a Cauchy surface of `U₁` for Minkowski and of `U₂`
for a subluminal `g(u₂, du₂)`, `F` separable: `U₁ ∩ U₂` is preconnected. -/
theorem ers_lemma_4_72 [SecondCountableTopology F] {h : IsHyperbolicOn g u U}
    (hs : IsSubluminalOn g u U) (σ : TimeOrientation (metric h)) {S : Set (ℝ × F)}
    {U₁ : Opens (ℝ × F)} (hS : IsPreconnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U)
    (hacausal : (minkowskiTime F).causality.IsAcausal S)
    (hmU₁ : (minkowskiTime F).causality.IsCauchySurfaceOn U₁ S)
    (hC₂ : σ.ambientCausality.IsCauchySurfaceOn U S) :
    IsPreconnected ((U₁ ⊓ U : Opens (ℝ × F)) : Set (ℝ × F)) := by
  have hU := Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable hS hS₂ hC₂
  rcases forall_field_fst_pos_or_neg hs hU σ with hσ | hσ
  · exact Causal.Causality.ers_lemma_4_72_secondCountable hS hS₁ hS₂ (minkowskiTime_isCausal F)
      hacausal hmU₁ hC₂ (curveNestedOn_minkowski hs hσ)
  · refine Causal.Causality.ers_lemma_4_72_secondCountable hS hS₁ hS₂ (minkowskiTime_isCausal F)
      hacausal hmU₁ (C₂ := σ.reverse.ambientCausality) ?_ (curveNestedOn_minkowski hs hσ)
    rw [TimeOrientation.reverse_ambientCausality]
    exact Causal.Causality.dual_isCauchySurfaceOn.2 hC₂

/-! ### The time orientation `-g^{0μ}` -/

theorem _root_.Lorentz.IsLorentzForm.injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) : Function.Injective B := by
  refine (injective_iff_map_eq_zero B).2 fun v hv ↦ ?_
  by_contra h0
  obtain ⟨t, -, ht⟩ := hB.signature
  have := ht v (by rw [hB.symm, hv]; rfl) h0
  rw [hv] at this
  exact lt_irrefl _ this

theorem _root_.Lorentz.IsLorentzForm.isInvertible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) :
    B.IsInvertible := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (B : E →ₗ[ℝ] E →L[ℝ] ℝ) hB.injective
    hd).toContinuousLinearEquiv, by ext v w; rfl⟩

/-- **A subluminal `g(u, du)` is time-orientable, by `T^μ = -g^{0μ}`** (`ghd_02_19.tex:108`):
`g(T, w) = -w⁰`. It points to increasing `x⁰`, so the hypothesis of `curveNestedOn_minkowski` can be
met on every `U`. -/
theorem exists_timeOrientation [FiniteDimensional ℝ F] (h : IsHyperbolicOn g u U)
    (hs : IsSubluminalOn g u U) : ∃ σ : TimeOrientation (metric h),
      (∀ x : U, 0 < (σ.field x : ℝ × F).1) ∧
        ∀ (x : U) (w : ℝ × F), field g u x (σ.field x : ℝ × F) w = -w.1 := by
  set T : ℝ × F → ℝ × F := fun x ↦
    (field g u x).inverse (-ContinuousLinearMap.fst ℝ ℝ F) with hT
  have hTw : ∀ x ∈ U, ∀ w : ℝ × F, field g u x (T x) w = -w.1 := fun x hx w ↦ by
    have := (h.lorentz x hx).isInvertible.self_apply_inverse (-ContinuousLinearMap.fst ℝ ℝ F)
    exact congrArg (fun L : (ℝ × F) →L[ℝ] ℝ ↦ L w) this
  have hcont : ContinuousOn T U := by
    intro x hx
    have h1 : ContinuousAt ContinuousLinearMap.inverse (field g u x) :=
      ((h.lorentz x hx).isInvertible.contDiffAt_map_inverse (n := 0)).continuousAt
    exact (h1.comp_continuousWithinAt (h.continuousOn x hx)).clm_apply continuousWithinAt_const
  have hpos : ∀ x ∈ U, 0 < (T x).1 := by
    intro x hx
    have hker : ∀ w : ℝ × F, w.1 = 0 → w ≠ 0 → 0 < field g u x w w := fun w hw h0 ↦ by
      by_contra hn
      exact fst_ne_zero_of_minkowskiForm_nonpos h0 (hs x hx w h0 (not_lt.1 hn)) hw
    have hT0 : T x ≠ 0 := fun h0 ↦ by
      have := hTw x hx (1, 0)
      rw [h0, map_zero] at this
      simp at this
    have hT1 : (T x).1 ≠ 0 := fun h0 ↦ by
      have := hker _ h0 hT0
      rw [hTw x hx, h0] at this
      simp at this
    obtain ⟨t, ht, -⟩ := (h.lorentz x hx).signature
    set c := t.1 / (T x).1 with hc
    set w := t - c • T x with hw
    have hw1 : w.1 = 0 := by
      simp [hw, hc, div_mul_cancel₀ _ hT1]
    have ht' : t = w + c • T x := by simp [hw]
    have hww : 0 ≤ field g u x w w := by
      by_cases h0 : w = 0
      · simp [h0]
      · exact (hker w hw1 h0).le
    have e1 : field g u x (T x) w = 0 := by rw [hTw x hx, hw1, neg_zero]
    have e2 : field g u x w (T x) = 0 := by rw [(h.lorentz x hx).symm, e1]
    have e3 : field g u x t t = field g u x w w - c ^ 2 * (T x).1 := by
      rw [ht']
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, e1, e2, hTw x hx (T x)]
      ring
    rw [e3] at ht
    by_contra hn
    nlinarith [mul_nonneg (sq_nonneg c) (neg_nonneg.2 (not_lt.1 hn))]
  refine ⟨TimeOrientation.ofFieldOn T hcont fun x ↦ ?_, fun x ↦ hpos x x.2,
    fun x w ↦ hTw x x.2 w⟩
  change field g u x (T x) (T x) < 0
  rw [hTw x x.2]
  exact neg_lt_zero.2 (hpos x x.2)

end Subluminal

/-! ## 5. (4.87) as printed -/

section Slope

open EuclideanSpace

variable {d : ℕ}
  {g : ℝ → ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {U : Opens (ℝ × EuclideanSpace ℝ (Fin d))}

variable (g u U) in
/-- **The cone condition of (4.87) with its `δ`** (`ghd_02_19.tex:1148`): `∂₀ + ∑ δᵢ ∂ᵢ` is timelike
for `g(u, du)`, at the points of `U`, for all `δᵢ ∈ ℝ` with `∑ |δᵢ| < δ`. -/
def PropertyTimelikeWith (δ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ δ' : Fin d → ℝ, ∑ i, |δ' i| < δ →
    g (u x) (fderiv ℝ u x) (1, WithLp.toLp 2 δ') (1, WithLp.toLp 2 δ') < 0

variable (g u U) in
/-- **(4.87) as printed**: there exists such a `δ > 0`. -/
def PropertyTimelike : Prop := ∃ δ > 0, PropertyTimelikeWith g u U δ

/-- `∑ |vᵢ| ≤ √d ‖v‖`. -/
theorem sum_abs_le_sqrt_mul_norm (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, |v i| ≤ √d * ‖v‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) fun i ↦ |v i|
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at h
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.le_sqrt_of_sq_le (h.trans_eq ?_)
  simp

/-- The `ℓ¹` cone of slope `δ` contains the Euclidean one of slope `δ₂` when `√d δ₂ ≤ δ`. -/
theorem PropertyTimelikeWith.slopeTimelike {h : IsHyperbolicOn g u U} {δ δ₂ : ℝ}
    (hp : PropertyTimelikeWith g u U δ) (hδ : 0 < δ) (h₂ : √d * δ₂ ≤ δ) :
    SlopeTimelike (metric h) δ₂ := by
  intro x v hv
  refine hp x x.2 v.ofLp ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hδ
  · exact (sum_abs_le_sqrt_mul_norm v).trans_lt
      ((mul_lt_mul_of_pos_left hv (Real.sqrt_pos.2 (Nat.cast_pos.2 hd))).trans_le h₂)

/-- With the `ℓ¹` norm on `ℝ^d` nothing is lost: `SlopeTimelike k δ` is then (4.87), with its `δ`,
and `SlopeTimelike.curveNestedOn` gives the slope-`δ` cone itself. -/
theorem slopeTimelike_l1_iff {U : Opens (ℝ × PiLp 1 fun _ : Fin d ↦ ℝ)}
    {k : Metric (ℝ × PiLp 1 fun _ : Fin d ↦ ℝ) U} {δ : ℝ} :
    SlopeTimelike k δ ↔ ∀ (x : U) (δ' : Fin d → ℝ), ∑ i, |δ' i| < δ →
      k.form x (1, WithLp.toLp 1 δ') (1, WithLp.toLp 1 δ') < 0 := by
  refine forall_congr' fun x ↦ ⟨fun h δ' hd ↦ h _ ?_, fun h v hv ↦ h v.ofLp ?_⟩
  · simpa [PiLp.norm_eq_of_L1] using hd
  · simpa [PiLp.norm_eq_of_L1] using hv

/-- **(4.87) gives the nesting of `Causal.slopeCone`**, `∂₀` future-directed: for every Euclidean
slope `δ₂` with `√d δ₂ ≤ δ`. -/
theorem PropertyTimelikeWith.curveNestedOn {h : IsHyperbolicOn g u U} {δ δ₂ : ℝ}
    (hp : PropertyTimelikeWith g u U δ) (hδ₂ : 0 < δ₂) (h₂ : √d * δ₂ ≤ δ) (hδ : 0 < δ)
    {σ : TimeOrientation (metric h)}
    (hσ : ∀ x : U, σ.IsFutureCausal (x := x) ((1, 0) : ℝ × EuclideanSpace ℝ (Fin d))) :
    Causal.Causality.CurveNestedOn (Causal.slopeCone (EuclideanSpace ℝ (Fin d)) δ₂ hδ₂)
      σ.ambientCausality U :=
  (hp.slopeTimelike hδ h₂).curveNestedOn hδ₂ hσ

/-- **(4.87) as printed gives the hypothesis `hnest` of `Causal.ers_lemma_4_86_oneSidedBoundary`**,
for some slope, `U` preconnected, any time orientation. -/
theorem PropertyTimelike.exists_curveNestedOn {h : IsHyperbolicOn g u U}
    (hp : PropertyTimelike g u U) (hU : IsPreconnected (U : Set (ℝ × EuclideanSpace ℝ (Fin d))))
    (σ : TimeOrientation (metric h)) : ∃ (δ₂ : ℝ) (hδ₂ : 0 < δ₂),
      Causal.Causality.CurveNestedOn (Causal.slopeCone (EuclideanSpace ℝ (Fin d)) δ₂ hδ₂)
          σ.ambientCausality U ∨
        Causal.Causality.CurveNestedOn (Causal.slopeCone (EuclideanSpace ℝ (Fin d)) δ₂ hδ₂)
          σ.ambientCausality.dual U := by
  obtain ⟨δ, hδ, hp⟩ := hp
  have hs : 0 < √(d : ℝ) + 1 := by positivity
  refine ⟨δ / (√d + 1), div_pos hδ hs, (hp.slopeTimelike hδ ?_).curveNestedOn_or_dual _ hU σ⟩
  rw [mul_div_assoc', div_le_iff₀ hs]
  nlinarith

/-- **ERS Lemma 4.86 for the metric `g(u₁, du₁)`** (`ghd_02_19.tex:1143`): (4.87), and `S ⊆ {x⁰ = 0}`
preconnected and a Cauchy surface of `U₁` for `g(u₁, du₁)`, give (4.83) at `∂U₁ ∖ closure S`, and
`Causal.Causality.OneSidedBoundary`. `U₁` is then preconnected, because `S` is. -/
theorem ers_lemma_4_86 {h : IsHyperbolicOn g u U} (hp : PropertyTimelike g u U)
    (σ : TimeOrientation (metric h)) {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hS : IsPreconnected S) (hSU : S ⊆ U) (hS0 : ∀ q ∈ S, q.1 = 0)
    (hC : σ.ambientCausality.IsCauchySurfaceOn U S) :
    Causal.BoundaryGraph (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) (closure S) ∧
      Causal.Causality.OneSidedBoundary U (closure S) := by
  obtain ⟨δ₂, hδ₂, hn⟩ := hp.exists_curveNestedOn
    (Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable hS hSU hC) σ
  exact ⟨Causal.ers_lemma_4_86 hδ₂ hn hC hS0, Causal.ers_lemma_4_86_oneSidedBoundary hδ₂ hn hC hS0⟩

end Slope

/-! ## 6. An instance whose metric depends on `u` and `du` -/

section Instance

open ContinuousLinearMap

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The form `-dt² + (1 + c) |dx|²` on `ℝ × F`. -/
def stretchForm (c : ℝ) : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ :=
  minkowskiForm F + c • (innerForm F).bilinearComp (snd ℝ ℝ F) (snd ℝ ℝ F)

@[simp] theorem stretchForm_apply (c : ℝ) (v w : ℝ × F) :
    stretchForm F c v w = -(v.1 * w.1) + (1 + c) * inner ℝ v.2 w.2 := by
  simp [stretchForm]; ring

theorem isLorentzForm_stretchForm {c : ℝ} (hc : 0 ≤ c) : IsLorentzForm (stretchForm F c) := by
  refine ⟨fun v w ↦ by simp [mul_comm, real_inner_comm], (1, 0), by simp, ?_⟩
  rintro ⟨t, x⟩ h h0
  have ht : t = 0 := by simpa using h
  subst ht
  have hx : x ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
  have := mul_pos (by linarith : 0 < 1 + c) (pow_pos (norm_pos_iff.2 hx) 2)
  simpa using this

/-- **`g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`.** -/
def exG (a : ℝ) (p : (ℝ × F) →L[ℝ] ℝ) : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ :=
  stretchForm F (a ^ 2 + p (1, 0) ^ 2)

theorem exG_isLorentzForm (a : ℝ) (p : (ℝ × F) →L[ℝ] ℝ) : IsLorentzForm (exG F a p) :=
  isLorentzForm_stretchForm F (by positivity)

set_option maxSynthPendingDepth 3 in
/-- `g` is analytic in `(u, du)`. -/
theorem contDiff_exG (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ exG F p.1 p.2) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ p.1 ^ 2 + p.2 (1, 0) ^ 2) :=
    (contDiff_fst.pow 2).add ((contDiff_snd.clm_apply contDiff_const).pow 2)
  exact contDiff_const.add (h1.smul contDiff_const)

/-- It is subluminal. -/
theorem exG_isSubluminal : IsSubluminal (exG F) := by
  intro a p _ v _ h
  simp only [exG, stretchForm_apply, minkowskiForm_apply, real_inner_self_eq_norm_sq] at h ⊢
  nlinarith [mul_nonneg (by positivity : 0 ≤ a ^ 2 + p (1, 0) ^ 2) (sq_nonneg ‖v.2‖)]

/-- The function `u(t, x) = t`. -/
def exU (x : ℝ × F) : ℝ := x.1

theorem fderiv_exU (x : ℝ × F) : fderiv ℝ (exU F) x = fst ℝ ℝ F := (fst ℝ ℝ F).fderiv

/-- `D²u = 0`, so `u` solves `g^{μν}(u, du) ∂_μ ∂_ν u = 0` for every `g`. -/
theorem fderiv_fderiv_exU (x : ℝ × F) : fderiv ℝ (fderiv ℝ (exU F)) x = 0 := by
  rw [show fderiv ℝ (exU F) = fun _ ↦ fst ℝ ℝ F from funext (fderiv_exU F)]
  exact fderiv_const_apply _

theorem field_exU (x : ℝ × F) : field (exG F) (exU F) x = stretchForm F (x.1 ^ 2 + 1) := by
  simp [field, exG, exU, fderiv_exU]

set_option maxSynthPendingDepth 3 in
theorem exU_isHyperbolicOn (U : Opens (ℝ × F)) : IsHyperbolicOn (exG F) (exU F) U :=
  .of_contDiffOn (exG_isLorentzForm F) (contDiff_exG F 0).continuous (contDiff_fst.contDiffOn)

/-- The slab `{|t| < 1}`. -/
def slab : Opens (ℝ × F) :=
  ⟨{x | |x.1| < 1}, isOpen_lt (continuous_abs.comp continuous_fst) continuous_const⟩

/-- `∂₀ + v` is timelike on the slab for `‖v‖ < 1/2`. -/
theorem exU_slopeTimelike : SlopeTimelike (metric (exU_isHyperbolicOn F (slab F))) (1 / 2) := by
  intro x v hv
  change field (exG F) (exU F) x _ _ < 0
  have hx : |x.1.1| < 1 := x.2
  have hx2 : x.1.1 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hx
  have hv2 : ‖v‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg v]
  rw [field_exU, stretchForm_apply, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sub_nonneg.2 hx2.le) (sq_nonneg ‖v‖)]

/-- The time orientation of the slab by `∂₀`. -/
def exTime : TimeOrientation (metric (exU_isHyperbolicOn F (slab F))) :=
  (exU_slopeTimelike F).orientation (by norm_num)

/-- **The instance**: `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²` and the solution `u = t` of
`g^{μν}(u, du) ∂_μ ∂_ν u = 0`, on the slab `{|t| < 1}`, `F` nontrivial. The equation is subluminal;
the metric `-dt² + (2 + t²) |dx|²` is not constant and is analytic; the slope-`1/2` cone is
curve-nested in `C_g`, `C_g` in `C_m`, and `C_g` is causal. -/
theorem instance_slab [Nontrivial F] :
    IsSubluminal (exG F) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (exU F)) x = 0) ∧
    (∀ n, (metric (exU_isHyperbolicOn F (slab F))).IsCkMetric n) ∧
    (∃ x y : slab F, (metric (exU_isHyperbolicOn F (slab F))).form x ≠
      (metric (exU_isHyperbolicOn F (slab F))).form y) ∧
    Causal.Causality.CurveNestedOn (Causal.slopeCone F (1 / 2) (by norm_num))
      (exTime F).ambientCausality (slab F) ∧
    Causal.Causality.CurveNestedOn (exTime F).ambientCausality (minkowskiTime F).causality
      (slab F) ∧
    (exTime F).ambientCausality.IsCausal := by
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (slab F))
  have hσ : ∀ x : slab F, 0 < ((exTime F).field x : ℝ × F).1 := fun _ ↦ one_pos
  refine ⟨exG_isSubluminal F, fderiv_fderiv_exU F,
    fun n ↦ metric_isCkMetric _ (contDiff_exG F n) contDiff_fst.contDiffOn, ?_,
    (exU_slopeTimelike F).curveNestedOn _ fun x ↦
      ((exTime F).isFutureTimelike_field x).isFutureCausal,
    curveNestedOn_minkowski hs hσ, ambientCausality_isCausal hs hσ⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  refine ⟨⟨(0, 0), by simp [slab]⟩, ⟨(1 / 2, 0), ?_⟩, fun he ↦ ?_⟩
  · change |(1 / 2 : ℝ)| < 1
    rw [abs_of_pos] <;> norm_num
  · change field (exG F) (exU F) (0, 0) = field (exG F) (exU F) (1 / 2, 0) at he
    rw [field_exU, field_exU] at he
    have := congrArg (fun L ↦ L ((0, w) : ℝ × F) (0, w)) he
    simp only [stretchForm_apply, real_inner_self_eq_norm_sq] at this
    nlinarith [pow_pos (norm_pos_iff.2 hw) 2]

/-- (4.87) as printed holds on the slab of `ℝ^{d+1}`, with `δ = 1/2`. -/
theorem exU_propertyTimelike_slab (d : ℕ) : PropertyTimelike (exG (EuclideanSpace ℝ (Fin d)))
    (exU (EuclideanSpace ℝ (Fin d))) (slab (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨1 / 2, by norm_num, fun x hx δ' hd ↦
    exU_slopeTimelike _ ⟨x, hx⟩ (WithLp.toLp 2 δ') (lt_of_le_of_lt ?_ hd)⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |δ' i|)
    fun _ _ ↦ abs_nonneg _

/-- **(4.87) is a condition on `U₁`**: for the same equation and the same `u` it fails on
`ℝ^{d+1}`, `d ≥ 1`. -/
theorem exU_not_propertyTimelike_top (d : ℕ) :
    ¬ PropertyTimelike (exG (EuclideanSpace ℝ (Fin (d + 1))))
      (exU (EuclideanSpace ℝ (Fin (d + 1)))) ⊤ := by
  rintro ⟨δ, hδ, h⟩
  set e : Fin (d + 1) → ℝ := Pi.single 0 (δ / 2) with he
  have he0 : ∀ i, i ≠ 0 → e i = 0 := fun i hi ↦ by rw [he, Pi.single_eq_of_ne hi]
  have he1 : e 0 = δ / 2 := by rw [he, Pi.single_eq_same]
  have hsum : ∑ i, |e i| = δ / 2 := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by rw [he0 i hi, abs_zero]) (by simp), he1,
      abs_of_pos (half_pos hδ)]
  have h1 : field (exG (EuclideanSpace ℝ (Fin (d + 1)))) (exU _) (2 / δ, 0)
      (1, WithLp.toLp 2 e) (1, WithLp.toLp 2 e) < 0 :=
    h (2 / δ, 0) trivial e (by rw [hsum]; linarith)
  have hn : ‖WithLp.toLp 2 e‖ ^ 2 = (δ / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [he0 i hi])
      (by simp), Real.norm_eq_abs, sq_abs]
    exact congrArg (· ^ 2) he1
  rw [field_exU, stretchForm_apply, real_inner_self_eq_norm_sq, hn] at h1
  have : (2 / δ) ^ 2 * (δ / 2) ^ 2 = 1 := by field_simp
  nlinarith [pow_pos hδ 2]

end Instance

end Quasilinear

/-! ## 7. Lemma 4.86 as printed

`S` is a Cauchy hypersurface for the inextendible timelike curves, and the conclusion is (4.83) with its
chart onto a cube. -/

section TimelikeCauchy

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens (ℝ × X)}
  {k : Metric (ℝ × X) U}

/-- `S` meets every inextendible timelike curve of `U` that is of class C^n on its whole interval, corners
excluded. A Cauchy hypersurface does, in every reading of the term: this is all that Lemma 4.86 uses. -/
def TimeOrientation.MeetsTimelikeCurves (σ : TimeOrientation k) (n : ℕ∞ω) (S : Set (ℝ × X)) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → U), σ.IsInextendibleTimelike n ⊤ I c →
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × X) n c I → ∃ t ∈ I, (c t).1 ∈ S

theorem TimeOrientation.IsTimelikeCauchyOn.meetsTimelikeCurves {σ : TimeOrientation k} {n : ℕ∞ω}
    {S : Set (ℝ × X)} (h : σ.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S)) : σ.MeetsTimelikeCurves n S :=
  fun I c hc _ ↦ by
    obtain ⟨_, ⟨⟨t, ht, rfl⟩, hx⟩, -⟩ := h I c hc
    exact ⟨t, ht, hx⟩

theorem neg_mem_uIcc_of {s r q : ℝ} (h : q ∈ uIcc (-s) (-r)) : -q ∈ uIcc s r := by
  rcases mem_uIcc.1 h with h | h
  · exact mem_uIcc.2 (.inr ⟨by linarith [h.2], by linarith [h.1]⟩)
  · exact mem_uIcc.2 (.inl ⟨by linarith [h.2], by linarith [h.1]⟩)

/-- An affine curve does not end at a point of `U` over a maximal interval in `U`. -/
theorem not_isFutureEnd_affine {J : Set ℝ} {z w : ℝ × X} (hw : w.1 ≠ 0)
    (hmax : ∀ s ∈ J, ∀ r, (∀ q ∈ uIcc s r, z + q • w ∈ U) → r ∈ J) {y : ℝ × X} (hy : y ∈ U) :
    ¬ IsFutureEnd J (fun s : ℝ ↦ z + s • w) y := by
  intro h
  set c : ℝ → ℝ × X := fun s ↦ z + s • w with hc
  have hcc : Continuous c := by fun_prop
  set b := (y.1 - z.1) / w.1 with hb
  have hclose : ∀ η > 0, ∃ t ∈ J, ∀ s ∈ J, t ≤ s → |s - b| < η := by
    intro η hη
    have ho : IsOpen {p : ℝ × X | |(p.1 - z.1) / w.1 - b| < η} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨t, ht, h1⟩ := h _ (ho.mem_nhds (by simp [hb, hη]))
    refine ⟨t, ht, fun s hs hts ↦ ?_⟩
    have := h1 s hs hts
    simpa [hc, hw] using this
  have hcb : c b = y := by
    by_contra hne
    obtain ⟨A, B, hA, hB, hbA, hyB, hAB⟩ := t2_separation hne
    obtain ⟨η, hη, h2⟩ := Metric.isOpen_iff.1 (hA.preimage hcc) b hbA
    obtain ⟨t, ht, h1⟩ := hclose η hη
    obtain ⟨t', ht', h1'⟩ := h B (hB.mem_nhds hyB)
    have hm : max t t' ∈ J := by rcases max_choice t t' with h | h <;> rw [h] <;> assumption
    refine Set.disjoint_left.1 hAB (h2 ?_) (h1' _ hm (le_max_right _ _))
    rw [Metric.mem_ball, Real.dist_eq]; exact h1 _ hm (le_max_left _ _)
  obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 (U.isOpen.preimage hcc) b
    (show c b ∈ (U : Set (ℝ × X)) from hcb ▸ hy)
  obtain ⟨t, ht, h1⟩ := hclose (r / 4) (by linarith)
  have h3 := abs_lt.1 (h1 t ht le_rfl)
  have h4 : b + r / 2 ∈ J := by
    refine hmax t ht _ fun q hq ↦ h2 ?_
    rw [uIcc_of_le (by linarith)] at hq
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  have := abs_lt.1 (h1 _ h4 (by linarith))
  linarith

theorem not_isPastEnd_affine {J : Set ℝ} {z w : ℝ × X} (hw : w.1 ≠ 0)
    (hmax : ∀ s ∈ J, ∀ r, (∀ q ∈ uIcc s r, z + q • w ∈ U) → r ∈ J) {y : ℝ × X} (hy : y ∈ U) :
    ¬ IsPastEnd J (fun s : ℝ ↦ z + s • w) y := by
  rw [← isFutureEnd_neg]
  have := not_isFutureEnd_affine (U := U) (J := -J) (z := z) (w := -w)
    (by simpa using hw) (fun s hs r h ↦ ?_) hy
  · simpa using this
  · refine hmax (-s) hs (-r) fun q hq ↦ ?_
    have := neg_mem_uIcc_of hq
    simpa using h _ this

/-- An affine curve of `U` with a future timelike velocity is a timelike segment of the manifold `U`. -/
theorem isTimelikeSegment_affine {σ : TimeOrientation k} {n : ℕ∞ω} {γ : ℝ → U} {a b : ℝ} (hab : a < b)
    {z w : ℝ × X} (hγ : ∀ t ∈ Icc a b, (γ t).1 = z + t • w)
    (hw : ∀ t ∈ Icc a b, σ.IsFutureTimelike (x := γ t) w) : σ.IsTimelikeSegment n γ a b := by
  have h0 : ∀ m : ℕ∞ω, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × X) m (fun t ↦ (γ t).1) (Icc a b) := fun m ↦
    (contMDiffOn_iff_contDiffOn.2 (by fun_prop :
      ContDiffOn ℝ m (fun t : ℝ ↦ z + t • w) (Icc a b))).congr hγ
  have h1 : ∀ m : ℕ∞ω, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × X) m γ (Icc a b) := fun m ↦
    (forall₂_congr fun _ _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm).2 (h0 m)
  refine ⟨h1 n, fun t ht ↦ ?_⟩
  have h2 := (h1 1 t ht).mdifferentiableWithinAt one_ne_zero
  have h3 := (h0 1 t ht).mdifferentiableWithinAt one_ne_zero
  have h4 : (Metric.velocityOn (E := ℝ × X) (fun t ↦ (γ t).1) (Icc a b) t : ℝ × X) =
      Metric.velocityOn (E := ℝ × X) γ (Icc a b) t := by
    unfold Metric.velocityOn mfderivWithin
    rw [if_pos h2, if_pos h3]; rfl
  have h5 : (Metric.velocityOn (E := ℝ × X) (fun t ↦ (γ t).1) (Icc a b) t : ℝ × X) = w := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc hab t ht) ?_
    have h6 : HasDerivWithinAt (fun t ↦ (γ t).1) w (Icc a b) t := by
      refine HasDerivWithinAt.congr ?_ hγ (hγ t ht)
      simpa using (((hasDerivAt_id t).smul_const w).const_add z).hasDerivWithinAt
    exact h6.hasFDerivWithinAt.hasMFDerivWithinAt
  exact (congrArg (fun v : ℝ × X ↦ σ.IsFutureTimelike (x := γ t) v) (h4.symm.trans h5)).mpr (hw t ht)

/-- A maximal affine curve of `U` with future timelike velocity meets every `S` that `MeetsTimelikeCurves`. -/
theorem exists_mem_of_affine {σ : TimeOrientation k} {n : ℕ∞ω} {S : Set (ℝ × X)}
    (hS : σ.MeetsTimelikeCurves n S) {J : Set ℝ} (hJne : J.Nonempty)
    (hJo : J.OrdConnected) {z w : ℝ × X} (hw : w.1 ≠ 0)
    (hmax : ∀ s ∈ J, ∀ r, (∀ q ∈ uIcc s r, z + q • w ∈ U) → r ∈ J)
    (hJ : ∀ s ∈ J, z + s • w ∈ U)
    (ht : ∀ s (hs : s ∈ J), σ.IsFutureTimelike (x := ⟨z + s • w, hJ s hs⟩) w) :
    ∃ s ∈ J, z + s • w ∈ S := by
  classical
  obtain ⟨s₀, hs₀⟩ := hJne
  set γ : ℝ → U := fun s ↦ if hs : s ∈ J then ⟨z + s • w, hJ s hs⟩ else ⟨_, hJ s₀ hs₀⟩ with hγdef
  have hγ : ∀ s (hs : s ∈ J), γ s = ⟨z + s • w, hJ s hs⟩ := fun s hs ↦ by simp [hγdef, hs]
  have hseg : ∀ a ∈ J, ∀ b ∈ J, a < b → σ.IsTimelikeSegment n γ a b := fun a ha b hb hab ↦
    isTimelikeSegment_affine hab (fun t h ↦ congrArg Subtype.val (hγ t (hJo.out ha hb h)))
      fun t h ↦ by rw [hγ t (hJo.out ha hb h)]; exact ht t (hJo.out ha hb h)
  have hend : ∀ y : U, IsFutureEnd J γ y → IsFutureEnd J (fun s : ℝ ↦ z + s • w) y.1 := by
    intro y h O hO
    obtain ⟨t, htJ, h1⟩ := h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
    exact ⟨t, htJ, fun s hs hts ↦ by have := h1 s hs hts; rwa [hγ s hs] at this⟩
  have hend' : ∀ y : U, IsPastEnd J γ y → IsPastEnd J (fun s : ℝ ↦ z + s • w) y.1 := by
    intro y h O hO
    obtain ⟨t, htJ, h1⟩ := h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
    exact ⟨t, htJ, fun s hs hts ↦ by have := h1 s hs hts; rwa [hγ s hs] at this⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × X) n γ J :=
    (forall₂_congr fun _ _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm).2
      ((contMDiffOn_iff_contDiffOn.2 (by fun_prop :
        ContDiffOn ℝ n (fun t : ℝ ↦ z + t • w) J)).congr fun s hs ↦ congrArg Subtype.val (hγ s hs))
  obtain ⟨s, hs, hxS⟩ := hS J γ
    { ordConnected := hJo
      left := fun t htJ r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t htJ hrt⟩
      right := fun t htJ r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t htJ r hr hrt⟩
      nonempty := ⟨s₀, hs₀⟩
      mapsTo := fun _ _ ↦ trivial
      not_isFutureEnd := fun y _ h ↦
        not_isFutureEnd_affine hw hmax y.2 (hend y h)
      not_isPastEnd := fun y _ h ↦
        not_isPastEnd_affine hw hmax y.2 (hend' y h) } hsm
  refine ⟨s, hs, ?_⟩
  rw [hγ s hs] at hxS; exact hxS

/-- **The causal step of ERS Lemma 4.86, with timelike lines only**: a line of slope `< δ` through a point
of `U` stays in `U` down to `{t = 0}` and meets `S` there. -/
theorem SlopeTimelike.line_mem {σ : TimeOrientation k} {n : ℕ∞ω} {δ : ℝ} (h : SlopeTimelike k δ)
    {S : Set (ℝ × X)} (hS : σ.MeetsTimelikeCurves n S) (hS0 : ∀ q ∈ S, q.1 = 0)
    {z : ℝ × X} (hz : z ∈ U) {v : X} (hv : ‖v‖ < δ) :
    (∀ τ ∈ uIcc 0 z.1, ((τ, z.2 + (τ - z.1) • v) : ℝ × X) ∈ U) ∧
      ((0, z.2 + (0 - z.1) • v) : ℝ × X) ∈ S := by
  set z₀ : ℝ × X := (0, z.2 - z.1 • v) with hz₀
  set w : ℝ × X := (1, v) with hwdef
  have hℓ : ∀ τ : ℝ, z₀ + τ • w = (τ, z.2 + (τ - z.1) • v) := fun τ ↦ by
    refine Prod.ext (by simp [hz₀, hwdef]) ?_
    simp only [hz₀, hwdef, Prod.snd_add, Prod.smul_snd, sub_smul]; abel
  have hcc : Continuous fun τ : ℝ ↦ z₀ + τ • w := by fun_prop
  set O : Set ℝ := (fun τ : ℝ ↦ z₀ + τ • w) ⁻¹' (U : Set (ℝ × X)) with hO
  have hzO : z.1 ∈ O := by
    change z₀ + z.1 • w ∈ U
    rw [hℓ]; simpa using hz
  set J := connectedComponentIn O z.1 with hJdef
  have hzJ : z.1 ∈ J := mem_connectedComponentIn hzO
  have hJO : J ⊆ O := connectedComponentIn_subset _ _
  have hJp : IsPreconnected J := isPreconnected_connectedComponentIn
  have hJo : J.OrdConnected := hJp.ordConnected
  have hmax : ∀ s ∈ J, ∀ r, (∀ q ∈ uIcc s r, z₀ + q • w ∈ U) → r ∈ J := fun s hs r hr ↦ by
    rw [hJdef, connectedComponentIn_eq hs]
    exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hr right_mem_uIcc
  have hJU : ∀ s ∈ J, z₀ + s • w ∈ U := fun s hs ↦ hJO hs
  -- the sign of `g(T, w)` along the piece
  let G : J → ℝ := fun s ↦ k.form ⟨_, hJU s.1 s.2⟩ (σ.field ⟨_, hJU s.1 s.2⟩ : ℝ × X) w
  have hGc : Continuous G := by
    have h1 : Continuous fun s : J ↦ (⟨z₀ + s.1 • w, hJU s.1 s.2⟩ : U) :=
      (hcc.comp continuous_subtype_val).subtype_mk _
    exact ((k.continuous_form.comp h1).clm_apply (σ.continuous_field_opens_model.comp h1)).clm_apply
      continuous_const
  have htl : ∀ x : U, k.IsTimelike (x := x) w := fun x ↦ h x v hv
  have hG0 : ∀ s, G s ≠ 0 := fun s ↦ σ.val_field_ne_zero (htl _).isCausalVector
  haveI : PreconnectedSpace J := Subtype.preconnectedSpace hJp
  have hw1 : w.1 ≠ 0 := one_ne_zero
  have hmeet : ∃ s ∈ J, z₀ + s • w ∈ S := by
    by_cases hsgn : ∀ s, G s < 0
    · exact exists_mem_of_affine hS ⟨_, hzJ⟩ hJo hw1 hmax hJU fun s hs ↦ ⟨htl _, hsgn ⟨s, hs⟩⟩
    · push Not at hsgn
      obtain ⟨a, ha⟩ := hsgn
      have hpos : ∀ s, 0 < G s := fun s ↦ by
        by_contra hs
        obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hGc ⟨s, not_lt.1 hs⟩ ⟨a, ha⟩
        exact hG0 c hc
      have hJ' : ∀ s ∈ -J, z₀ + s • (-w) ∈ U := fun s hs ↦ by
        have := hJU _ hs; simpa using this
      have hloc : ∀ s ∈ -J, z₀ + s • (-w) = z₀ + (-s) • w := fun s _ ↦ by simp
      obtain ⟨s, hs, hsS⟩ := exists_mem_of_affine (J := -J) (w := -w) (z := z₀) hS
        ⟨-z.1, by simpa using hzJ⟩
        ⟨fun x hx y hy z hz ↦ hJo.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
        (by simp [hwdef]) (fun s hs r hr ↦ hmax (-s) hs (-r) fun q hq ↦ by
          have := neg_mem_uIcc_of hq
          simpa using hr _ this) hJ' (fun s hs ↦ by
          have key : ∀ x : U, x.1 = z₀ + (-s) • w → σ.IsFutureTimelike (x := x) (-w : ℝ × X) := by
            rintro ⟨x, hx⟩ rfl
            constructor
            · change k.form _ (-w) (-w) < 0
              have h1 := htl ⟨_, hx⟩
              change k.form _ w w < 0 at h1
              have h2 : ∀ B : (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ, B (-w) (-w) = B w w := fun B ↦ by simp
              rw [h2]; exact h1
            · change k.form _ (σ.field _ : ℝ × X) (-w) < 0
              rw [map_neg]; exact neg_lt_zero.2 (hpos ⟨-s, hs⟩)
          exact key _ (hloc s hs))
      exact ⟨-s, hs, by simpa using hsS⟩
  obtain ⟨s, hs, hsS⟩ := hmeet
  have hs0 : s = 0 := by have := hS0 _ hsS; rw [hℓ] at this; exact this
  subst hs0
  refine ⟨fun τ hτ ↦ ?_, by rw [← hℓ]; exact hsS⟩
  rw [← hℓ]; exact hJU τ (hJo.uIcc_subset hs hzJ hτ)

/-- **ERS Lemma 4.86 for an `S ⊆ {t = 0}` that meets the inextendible timelike curves**, any norm on the
space. -/
theorem SlopeTimelike.boundaryGraph {σ : TimeOrientation k} {n : ℕ∞ω} {δ : ℝ} (hδ : 0 < δ)
    (h : SlopeTimelike k δ) {S : Set (ℝ × X)}
    (hS : σ.MeetsTimelikeCurves n S) (hS0 : ∀ q ∈ S, q.1 = 0) :
    Causal.BoundaryGraph (U : Set (ℝ × X)) (closure S) := by
  have hδ' : 0 < δ / 2 := by linarith
  have hcone : ∀ z ∈ U, ∀ z' : ℝ × X, z'.1 ∈ uIcc 0 z.1 → ‖z'.2 - z.2‖ ≤ δ / 2 * |z.1 - z'.1| →
      z' ∈ U := by
    intro z hz z' hz' hd
    by_cases he : z'.1 = z.1
    · have h2 : z'.2 = z.2 := by
        have : ‖z'.2 - z.2‖ ≤ 0 := by simpa [he] using hd
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact (Prod.ext he h2 : z' = z) ▸ hz
    · have hne : z'.1 - z.1 ≠ 0 := sub_ne_zero.2 he
      have hv : ‖(z'.1 - z.1)⁻¹ • (z'.2 - z.2)‖ ≤ δ / 2 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hne), abs_sub_comm,
          mul_comm]
        exact hd
      have := (h.line_mem hS hS0 hz (hv.trans_lt (by linarith))).1 z'.1 hz'
      rwa [smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel] at this
  have hproj : ∀ z ∈ U, ((0 : ℝ), z.2) ∈ S := fun z hz ↦ by
    have := (h.line_mem hS hS0 hz (v := 0) (by simpa using hδ)).2
    simpa using this
  rintro p ⟨hp, hpS⟩
  have hU : IsOpen (U : Set (ℝ × X)) := U.isOpen
  rcases lt_trichotomy p.1 0 with hneg | hzero | hpos
  · right
    refine Causal.liesBelowGraphAt_of_cone hδ' (hU.preimage Causal.continuous_flipT) ?_
      (Causal.flipT_mem_frontier_preimage hp) (by rw [Causal.flipT_fst]; linarith)
    intro w hw w' h0 hle hd
    refine hcone _ hw (Causal.flipT w') ?_ ?_
    · rw [Causal.flipT_fst, Causal.flipT_fst, uIcc_of_ge (by linarith : -w.1 ≤ 0)]
      exact ⟨by linarith, by linarith⟩
    · rw [Causal.flipT_fst, Causal.flipT_fst, Causal.flipT_snd, Causal.flipT_snd,
        show -w.1 - -w'.1 = -(w.1 - w'.1) by ring, abs_neg, abs_of_nonneg (by linarith)]
      exact hd
  · exfalso
    apply hpS
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hp) ε hε
    refine ⟨((0 : ℝ), b.2), hproj b hb, ?_⟩
    calc dist p ((0 : ℝ), b.2) = max (dist p.1 0) (dist p.2 b.2) := Prod.dist_eq
      _ = dist p.2 b.2 := by rw [hzero, dist_self, max_eq_right dist_nonneg]
      _ ≤ dist p b := by rw [Prod.dist_eq]; exact le_max_right _ _
      _ < ε := hdist
  · left
    refine Causal.liesBelowGraphAt_of_cone hδ' hU (fun z hz z' h0 hle hd ↦ ?_) hp hpos
    refine hcone z hz z' ?_ ?_
    · rw [uIcc_of_le (h0.trans hle)]; exact ⟨h0, hle⟩
    · rw [abs_of_nonneg (by linarith)]; exact hd

end TimelikeCauchy

section Bridge

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {W : Opens M} {k : Metric E W}

/-- **A Cauchy surface of `W` in ETT's sense is one for the timelike curves** of the manifold `W`. -/
theorem TimeOrientation.isTimelikeCauchyOn_of_ambient {σ : TimeOrientation k} {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set M} (h : σ.ambientCausality.IsCauchySurfaceOn W S) :
    σ.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S) := by
  classical
  intro I c hc
  obtain ⟨hcu, hne⟩ := hc.inextensible hn
  have key : σ.ambientCausality.Inextensible W I (fun t ↦ (c t).1) := by
    refine ⟨⟨hcu.nonempty, hcu.ordConnected, fun a ha b hb ↦ ⟨fun t _ ↦ (c t).2,
      fun t ht N hN htN ↦ ?_⟩⟩, ?_⟩
    · obtain ⟨l, w, hl, hw, H⟩ := (hcu.curve a ha b hb).rel t ht
        (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) N) le_top htN
      exact ⟨l, w, hl, hw, fun s hs s' hs' h1 h2 h3 ↦
        (σ.ambientCausality_le_iff hN _ _).2 (H s hs s' hs' h1 h2 h3)⟩
    · rintro ⟨I', c', hc', ⟨φ, hφ, hφI, hφo, hφc⟩, t', ht', hnew⟩
      have hU : ∀ t ∈ I', c' t ∈ W := fun t ht ↦ hc'.mem ht
      obtain ⟨t₀, ht₀⟩ := hcu.nonempty
      let d : ℝ → W := fun t ↦ if ht : c' t ∈ W then ⟨c' t, ht⟩ else c t₀
      have hd : ∀ t ∈ I', (d t).1 = c' t := fun t ht ↦ by simp [d, hU t ht]
      refine hne ⟨I', d, ⟨hc'.nonempty, hc'.ordConnected, fun a ha b hb ↦ ⟨fun _ _ ↦ trivial,
        fun t ht V _ htV ↦ ?_⟩⟩, ⟨φ, hφ, hφI, hφo, fun t ht ↦ Subtype.ext ?_⟩, t', ht', fun t ht he ↦ ?_⟩
      · have hsub := hc'.ordConnected.out ha hb
        have hVW : Causal.imageOpens V ≤ W := by rintro _ ⟨x, _, rfl⟩; exact x.2
        obtain ⟨l, w, hl, hw, H⟩ := (hc'.curve a ha b hb).rel t ht (Causal.imageOpens V) hVW
          ⟨d t, htV, hd t (hsub ht)⟩
        refine ⟨l, w, hl, hw, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
        have h4 := H s hs s' hs' h1 h2 h3
        rw [← hd s (hsub hs), ← hd s' (hsub hs')] at h4
        have h5 := (σ.ambientCausality_le_iff hVW _ _).1 h4
        refine σ.causality.le_mono ?_ h5
        rintro x ⟨y, hy, hxy⟩
        exact Subtype.ext hxy ▸ hy
      · rw [hd _ (hφI ht)]; exact hφc t ht
      · exact hnew t ht ((hd t' ht').symm.trans (congrArg Subtype.val he))
  obtain ⟨x, ⟨⟨t, ht, rfl⟩, hx⟩, hu⟩ := h I _ key
  exact ⟨c t, ⟨mem_image_of_mem c ht, hx⟩, fun y ⟨⟨s, hs, hy⟩, hyS⟩ ↦
    Subtype.ext (hu y.1 ⟨⟨s, hs, congrArg Subtype.val hy⟩, hyS⟩)⟩

end Bridge

namespace Quasilinear

/-- **(4.83) at `p` as printed** (`ghd_02_19.tex:1104`): a chart `ψ` of a neighbourhood of `p` onto the cube
`(-ε, ε)^{d+1}`, C^∞ with its inverse, and a continuous `f : (-ε, ε)^d → (-ε, ε)` whose graph is `∂U`, with
`U` below and the complement above. -/
def PrintedBoundaryAt {d : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ε > 0, ∃ ψ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin d)) (ℝ × (Fin d → ℝ)),
    p ∈ ψ.source ∧ ψ.target = {w | |w.1| < ε ∧ ∀ i, |w.2 i| < ε} ∧
    ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
    ∃ f : (Fin d → ℝ) → ℝ, ContinuousOn f {y | ∀ i, |y i| < ε} ∧ (∀ y, (∀ i, |y i| < ε) → |f y| < ε) ∧
      ∀ w ∈ ψ.target, (ψ.symm w ∈ frontier U ↔ w.1 = f w.2) ∧ (w.1 < f w.2 → ψ.symm w ∈ U) ∧
        (f w.2 < w.1 → ψ.symm w ∉ U)

theorem printedBoundaryAt_of_liesBelow {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (h : Causal.LiesBelowGraphAt U p) : PrintedBoundaryAt U p := by
  obtain ⟨ε, hε, ρ, hρ, f, hf, -, hfε, hU⟩ := h
  have hs : 0 < √(d : ℝ) + 1 := by positivity
  set κ : ℝ := ρ / (√d + 1) / ε with hκ
  have hκ0 : 0 < κ := by positivity
  let e : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₜ (ℝ × (Fin d → ℝ)) :=
    { toFun := fun z ↦ (z.1 - p.1, κ⁻¹ • (z.2 - p.2).ofLp)
      invFun := fun w ↦ (w.1 + p.1, κ • WithLp.toLp 2 w.2 + p.2)
      left_inv := fun z ↦ by
        refine Prod.ext (by simp) ?_
        ext i; simp [hκ0.ne']
      right_inv := fun w ↦ by
        refine Prod.ext (by simp) ?_
        ext i; simp [hκ0.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set Q : Set (ℝ × (Fin d → ℝ)) := {w | |w.1| < ε ∧ ∀ i, |w.2 i| < ε} with hQ
  have hQo : IsOpen Q := by
    have : Q = {w | |w.1| < ε} ∩ ⋂ i, {w | |w.2 i| < ε} := by ext; simp [hQ]
    rw [this]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const)
  let q : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun y ↦ κ • WithLp.toLp 2 y + p.2
  have hqc : Continuous q := by fun_prop
  have hball : ∀ y : Fin d → ℝ, (∀ i, |y i| < ε) → q y ∈ Metric.ball p.2 ρ := fun y hy ↦ by
    have h1 : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ≤ √d * ε := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (by simpa using (hy i).le) 2
        _ = (√d * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; simp
    rw [mem_ball_iff_norm]
    change ‖κ • WithLp.toLp 2 y + p.2 - p.2‖ < ρ
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    calc κ * _ ≤ κ * (√d * ε) := mul_le_mul_of_nonneg_left h1 hκ0.le
      _ < κ * ((√d + 1) * ε) := by gcongr; linarith
      _ = ρ := by rw [hκ]; field_simp
  refine ⟨ε, hε, e.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet Q hQo), ?_, ?_, ?_, ?_,
    fun y ↦ f (q y) - p.1, ?_, fun y hy ↦ hfε _ (hball y hy), fun w hw ↦ ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, univ_inter]
    change e p ∈ Q
    simp [e, hQ, hε]
  · simp [hQ]
  · have : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((z.1 - p.1, κ⁻¹ • (z.2 - p.2).ofLp) :
        ℝ × (Fin d → ℝ)) := by fun_prop
    exact this.contDiffOn
  · have : ContDiff ℝ ∞ fun w : ℝ × (Fin d → ℝ) ↦ ((w.1 + p.1, κ • WithLp.toLp 2 w.2 + p.2) :
        ℝ × EuclideanSpace ℝ (Fin d)) := by fun_prop
    exact this.contDiffOn
  · exact (hf.comp hqc.continuousOn hball).sub continuousOn_const
  · have hw' : w ∈ Q := by simpa using hw
    obtain ⟨h1, h2⟩ := hU (w.1 + p.1, q w.2) (hball _ hw'.2) (by simpa using hw'.1)
    change ((w.1 + p.1, q w.2) ∈ frontier U ↔ _) ∧ (_ → (w.1 + p.1, q w.2) ∈ U) ∧
      (_ → (w.1 + p.1, q w.2) ∉ U)
    refine ⟨h2.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ h1.2 ?_, fun h h' ↦ ?_⟩
    · simp only at h ⊢; linarith
    · simp only at h ⊢; linarith
    · simp only at h ⊢; linarith
    · have := h1.1 h'; simp only at h this; linarith

theorem printedBoundaryAt_of_flipT {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (h : PrintedBoundaryAt (Causal.flipT ⁻¹' U) (Causal.flipT p)) :
    PrintedBoundaryAt U p := by
  obtain ⟨ε, hε, ψ, hp, ht, h1, h2, f, hf, hfε, h3⟩ := h
  have hfl : ContDiff ℝ ∞ (Causal.flipT : ℝ × EuclideanSpace ℝ (Fin d) → _) := by
    change ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (-z.1, z.2)
    fun_prop
  refine ⟨ε, hε, (Causal.flipTHomeomorph (EuclideanSpace ℝ (Fin d))).toOpenPartialHomeomorph.trans ψ,
    ⟨trivial, hp⟩, by simpa using ht, ?_, ?_, f, hf, hfε, fun w hw ↦ ?_⟩
  · exact h1.comp hfl.contDiffOn fun z hz ↦ by simpa using hz
  · exact hfl.comp_contDiffOn (h2.mono fun z hz ↦ by simpa using hz)
  · have := h3 w (by simpa using hw)
    have hfr : Causal.flipT ⁻¹' frontier U = frontier (Causal.flipT ⁻¹' U) :=
      (Causal.flipTHomeomorph (EuclideanSpace ℝ (Fin d))).preimage_frontier U
    rw [← hfr] at this
    exact this

/-- `Causal.BoundaryGraph` gives (4.83) as printed. -/
theorem _root_.Causal.BoundaryGraph.printed {d : ℕ} {U B : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (h : Causal.BoundaryGraph U B) : ∀ p ∈ frontier U \ B, PrintedBoundaryAt U p := fun p hp ↦
  (h p hp).elim printedBoundaryAt_of_liesBelow fun h ↦
    printedBoundaryAt_of_flipT (printedBoundaryAt_of_liesBelow h)

variable {d : ℕ}
  {g : ℝ → ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {U : Opens (ℝ × EuclideanSpace ℝ (Fin d))}

/-- **ERS Lemma 4.86, `S ⊆ {x⁰ = 0}` meeting every inextendible timelike curve of `(U₁, g(u₁, du₁))`** that
is C^n on its whole interval, for any `n` (what the paper's proof uses, `ghd_02_19.tex:1162`). Neither the
connectedness of `S` nor global hyperbolicity is used. -/
theorem ers_lemma_4_86_timelike {h : IsHyperbolicOn g u U} (hp : PropertyTimelike g u U)
    (σ : TimeOrientation (metric h)) {n : ℕ∞ω} {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hS0 : ∀ q ∈ S, q.1 = 0) (hC : σ.MeetsTimelikeCurves n S) :
    Causal.BoundaryGraph (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) (closure S) ∧
      Causal.Causality.OneSidedBoundary U (closure S) := by
  obtain ⟨δ, hδ, hp⟩ := hp
  have hs : 0 < √(d : ℝ) + 1 := by positivity
  have key := (hp.slopeTimelike (h := h) (δ₂ := δ / (√d + 1)) hδ (by
    rw [mul_div_assoc', div_le_iff₀ hs]; nlinarith)).boundaryGraph (div_pos hδ hs) hC hS0
  exact ⟨key, key.oneSidedBoundary⟩

/-- **ERS Lemma 4.86 as printed** (`ghd_02_19.tex:1143`): (4.87), and `S ⊆ U₁ ∩ {x⁰ = 0}` met exactly once by
every inextendible timelike curve of `(U₁, g(u₁, du₁))`, give (4.83) at every point of `∂U₁ ∖ ∂S`,
`∂S = closure S ∖ S`. -/
theorem ers_lemma_4_86_printed {h : IsHyperbolicOn g u U} (hp : PropertyTimelike g u U)
    (σ : TimeOrientation (metric h)) {n : ℕ∞ω} {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hSU : S ⊆ U) (hS0 : ∀ q ∈ S, q.1 = 0) (hC : σ.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S)) :
    ∀ p ∈ frontier (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) \ (closure S \ S),
      PrintedBoundaryAt (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) p := by
  rw [← Causal.frontier_diff_closure_eq_frontier_diff_edge hSU]
  exact (ers_lemma_4_86_timelike hp σ hS0 hC.meetsTimelikeCurves).1.printed

/-! ### The instance: the slab -/

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A causal curve whose time is bounded below has a past end point. -/
theorem exists_isPastEnd_of_bddBelow [FiniteDimensional ℝ F] {I : Set ℝ} {c : ℝ → ℝ × F} (hI : I.Nonempty)
    (hc : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1) {B : ℝ}
    (hB : ∀ t ∈ I, B ≤ (c t).1) : ∃ y : ℝ × F, B ≤ y.1 ∧ IsPastEnd I c y := by
  obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove (I := -I) (B := -B)
    (c := fun t ↦ (-(c (-t)).1, (c (-t)).2)) (by
      obtain ⟨t, ht⟩ := hI; exact ⟨-t, by simpa using ht⟩)
    (fun s hs t ht hst ↦ by
      have h1 := hc (-t) ht (-s) hs (by linarith)
      rw [norm_sub_rev] at h1
      change ‖(c (-t)).2 - (c (-s)).2‖ ≤ -(c (-t)).1 - -(c (-s)).1
      linarith) (fun t ht ↦ neg_le_neg (hB (-t) ht))
  refine ⟨(-y.1, y.2), by change B ≤ -y.1; linarith, ?_⟩
  rw [← isFutureEnd_neg]
  intro O hO
  have hcont : Continuous fun z : ℝ × F ↦ (-z.1, z.2) := by fun_prop
  obtain ⟨t, ht, h1⟩ := hend _ (hcont.continuousAt.preimage_mem_nhds hO)
  exact ⟨t, ht, fun s hs hts ↦ by simpa using h1 s hs hts⟩

/-- **`{t = 0}` is a Cauchy surface of the slab for `g(u, du)`**, for the timelike curves. -/
theorem exTime_isTimelikeCauchyOn [FiniteDimensional ℝ F] {n : ℕ∞ω} (hn : n ≠ 0) :
    (exTime F).IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}) := by
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (slab F))
  have hσ : ∀ x : slab F, 0 < ((exTime F).field x : ℝ × F).1 := fun _ ↦ one_pos
  intro I c hc
  have hlt : ∀ s ∈ I, ∀ t ∈ I, s < t → ‖(c t).1.2 - (c s).1.2‖ < (c t).1.1 - (c s).1.1 :=
    fun s hs' t ht h ↦ by
      refine minkowskiTime_norm_lt_of_lt (U := slab F) ((nested_minkowski hs hσ).2 ?_)
      refine ((exTime F).ambientCausality_lt_iff le_rfl _ _).2
        ((exTime F).causality.lt_mono ?_ (hc.lt_of_lt hn hc.mapsTo hs' ht h))
      exact fun x _ ↦ x.2
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).1.2 - (c s).1.2‖ ≤ (c t).1.1 - (c s).1.1 :=
    fun s hs t ht h ↦ by
      rcases h.eq_or_lt with rfl | h
      · simp
      · exact (hlt s hs t ht h).le
  have hsl : ∀ t, -1 < (c t).1.1 ∧ (c t).1.1 < 1 := fun t ↦ abs_lt.1 (c t).2
  have hpos : ∃ t ∈ I, 0 ≤ (c t).1.1 := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove (c := fun t ↦ (c t).1) hc.nonempty hle
      fun t ht ↦ (hn t ht).le
    obtain ⟨s, hs⟩ := hc.nonempty
    have h2 : (c s).1.1 ≤ y.1 := by
      by_contra h3
      push Not at h3
      obtain ⟨t, ht, h4⟩ := hend {z | z.1 < (c s).1.1}
        ((isOpen_lt continuous_fst continuous_const).mem_nhds h3)
      have h5 : max t s ∈ I := by rcases max_choice t s with h | h <;> rw [h] <;> assumption
      have h6 : (c (max t s)).1.1 < (c s).1.1 := h4 _ h5 (le_max_left _ _)
      linarith [(norm_nonneg _).trans (hle s hs _ h5 (le_max_right _ _))]
    refine hc.not_isFutureEnd ⟨y, abs_lt.2 ⟨show -1 < y.1 by linarith [hsl s], show y.1 < 1 by linarith⟩⟩ trivial fun O hO ↦ ?_
    obtain ⟨O', hO', h7⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    obtain ⟨t, ht, h8⟩ := hend O' hO'
    exact ⟨t, ht, fun r hr hrt ↦ h7 (h8 r hr hrt)⟩
  have hneg : ∃ t ∈ I, (c t).1.1 ≤ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy, hend⟩ := exists_isPastEnd_of_bddBelow F (c := fun t ↦ (c t).1) hc.nonempty hle
      fun t ht ↦ (hn t ht).le
    obtain ⟨s, hs⟩ := hc.nonempty
    have h2 : y.1 ≤ (c s).1.1 := by
      by_contra h3
      push Not at h3
      obtain ⟨t, ht, h4⟩ := hend {z | (c s).1.1 < z.1}
        ((isOpen_lt continuous_const continuous_fst).mem_nhds h3)
      have h5 : min t s ∈ I := by rcases min_choice t s with h | h <;> rw [h] <;> assumption
      have h6 : (c s).1.1 < (c (min t s)).1.1 := h4 _ h5 (min_le_left _ _)
      linarith [(norm_nonneg _).trans (hle _ h5 s hs (min_le_right _ _))]
    refine hc.not_isPastEnd ⟨y, abs_lt.2 ⟨show -1 < y.1 by linarith, show y.1 < 1 by linarith [hsl s]⟩⟩ trivial fun O hO ↦ ?_
    obtain ⟨O', hO', h7⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    obtain ⟨t, ht, h8⟩ := hend O' hO'
    exact ⟨t, ht, fun r hr hrt ↦ h7 (h8 r hr hrt)⟩
  obtain ⟨t₁, ht₁, h1⟩ := hneg
  obtain ⟨t₂, ht₂, h2⟩ := hpos
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ I, (c t).1.1 = 0 := by
    rcases le_total t₁ t₂ with h | h
    · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc h
        ((continuous_fst.comp continuous_subtype_val).comp_continuousOn
        ((hc.continuousOn hn).mono (hc.ordConnected.out ht₁ ht₂))) (show (0 : ℝ) ∈ _ from ⟨h1, h2⟩)
      exact ⟨t, hc.ordConnected.out ht₁ ht₂ ht, ht0⟩
    · have := (norm_nonneg _).trans (hle t₂ ht₂ t₁ ht₁ h)
      exact ⟨t₁, ht₁, by linarith⟩
  refine ⟨c t, ⟨mem_image_of_mem c ht, ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  have hs0 : (c s).1.1 = 0 := hs0
  rcases lt_trichotomy s t with h | h | h
  · have := (norm_nonneg _).trans_lt (hlt s hs t ht h); linarith
  · rw [h]
  · have := (norm_nonneg _).trans_lt (hlt t ht s hs h); linarith

/-- **`ers_lemma_4_86_printed` applied to the slab**: its hypotheses hold with `S = {t = 0}`, and `∂U₁ ∖ ∂S`
contains the point `(1, 0)`. -/
theorem instance_ers_lemma_4_86_printed (d : ℕ) :
    ((1, 0) : ℝ × EuclideanSpace ℝ (Fin d)) ∈
        frontier (slab (EuclideanSpace ℝ (Fin d)) : Set (ℝ × EuclideanSpace ℝ (Fin d))) \
          (closure {z | z.1 = 0} \ {z | z.1 = 0}) ∧
      PrintedBoundaryAt (slab (EuclideanSpace ℝ (Fin d)) : Set (ℝ × EuclideanSpace ℝ (Fin d))) (1, 0) := by
  have h1 : ((1, 0) : ℝ × EuclideanSpace ℝ (Fin d)) ∈
      frontier (slab (EuclideanSpace ℝ (Fin d)) : Set (ℝ × EuclideanSpace ℝ (Fin d))) \
        (closure {z | z.1 = 0} \ {z | z.1 = 0}) := by
    have h2 : (slab (EuclideanSpace ℝ (Fin d)) : Set (ℝ × EuclideanSpace ℝ (Fin d))) =
        Ioo (-1) 1 ×ˢ univ := by ext z; simp [slab, abs_lt]
    have h3 : IsClosed {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    rw [h3.closure_eq, sdiff_self, sdiff_empty, h2, frontier_prod_univ_eq, frontier_Ioo (by norm_num)]
    simp
  exact ⟨h1, ers_lemma_4_86_printed (exU_propertyTimelike_slab d) (exTime _) (n := 1)
    (fun z hz ↦ by change |z.1| < 1; rw [show z.1 = 0 from hz]; simp) (fun _ h ↦ h)
    (exTime_isTimelikeCauchyOn _ one_ne_zero) _ h1⟩

end Quasilinear

end Lorentz
