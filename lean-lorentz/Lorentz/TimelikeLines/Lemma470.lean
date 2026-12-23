import Lorentz.TimelikeLines.MaximalCurves
import Causal.Ers464SecondCountable

/-!
# Superluminal quasilinear equations: the integral curves of a timelike field, and ERS Lemma 4.70

Target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`; layer 3, model `quasilinear`; provides
`is_causal`, `inextensible_nested`). Paper: Eperon–Reall–Sbierski 1802.03020,
`papers/ers-predictability/legacy/labeled/ghd_02_19.tex`.

**`erslem:LemConnected`** (Lemma 4.70, `:939–941`, proof `:945–955`): `Lorentz.Quasilinear.ers_lemma_4_70_printed`.

> Assume that there exists a vector field $T$ on $\R^{d+1}$ such that $T$ is timelike with respect to
> $g^{\mu \nu}(u, d u)$ for all $u, d u$, where $g$ is as in \eqref{QuasilinearEq}. Let $u_1 : U_1 \to \R$ and
> $u_2 : U_2 \to \R$ be two globally hyperbolic developments of \eqref{QuasilinearEq} arising from the same
> initial data on a connected hypersurface $S$ which has the property that every maximal integral curve of $T$
> intersects $S$ at most once. Then $U_1 \cap U_2$ is connected.

> there exists a vector field $T$ on $\R^{d+1}$ such that $T$ is timelike with respect to
> $g^{\mu \nu}(u, d u)$ for all $u, du$. ((4.62), Property, `:824–827`)

1. `IsTimelikeField g T`: (4.62). `IsTimelikeField.fieldLines_isCausal`: it forbids closed orbits, on the whole
   space, because `g` does not depend on the point.
2. `inextensibleNestedOn_fieldLines_or_dual`: `InextensibleNestedOn Cτ C_g U`, `Cτ = fieldLines T`, for `T` timelike
   along the one function `u` on a preconnected `U`; `C_g` or its dual, for any time orientation.
   `TimeOrientation.inextensibleNestedOn_fieldLines` is the form with `T` future-directed.
   `fieldLines_antisymm_of_isCausal`: `Cτ` is causal on `U` where `C_g` is.
3. `ers_lemma_4_70`: Lemma 4.70 by the nesting, `S` a Cauchy surface in ETT's sense.
4. `ers_lemma_4_70_printed`: Lemma 4.70 as printed, `S` a Cauchy hypersurface for the inextendible timelike
   curves. It is the paper's proof, `isConnected_inter_of_timelike`, and does not use the nesting.
   `ers_lemma_4_70_timelike`: `S` need only meet the timelike curves without corners.

## Which causality Lemma 4.70 consumes

That `T` has no closed orbit in the whole `ℝ^{d+1}`: `Cτ` causal, the `hτ` of
`Causal.Causality.ers_lemma_4_70_secondCountable`. In the paper's proof the segments of `γ` from `x` to `S` in `U₁`
and in `U₂` are the same because `γ` is in `S` at one **time**. If « intersects `S` at most once » is read by times,
that is the hypothesis, and nothing is missing. If it is read by points, as here, the weaker hypothesis, one must add
that `T` has no closed orbit. This is not a consequence of `C_{g(u₁, du₁)}` and `C_{g(u₂, du₂)}` causal on `U₁` and
`U₂`, `T` timelike for both metrics (SCOPE), but it is one of (4.62) as printed, « for all `u, du` ».

## Hypothesis checklist

| paper | here |
|---|---|
| (4.62), for all `u, du` | ✓ `IsTimelikeField g T`: all values `(a, p)`, all points; ⚠ weakened to the values at which `g` is Lorentzian, all of them in the paper (`:812`), some of them in the setting of its footnote. In the nesting (2): only along `u` on `U` |
| `T` a vector field on `ℝ^{d+1}` | ✓ read as smooth, `n = ∞`: the paper does not state its regularity. Also class C^n, `n ≥ 1`, with `S` met by the timelike curves of the same class C^n. C¹ is what the uniqueness of the integral curves uses |
| `ℝ^{d+1}` | ⚠ weakened: a Banach space; second countable in `ers_lemma_4_70` only |
| `g` smooth, `uᵢ` a smooth solution on `Uᵢ` | ⚠ weakened: `g(uᵢ, duᵢ)` Lorentzian and continuous on `Uᵢ` (`IsHyperbolicOn`). The equation is not used |
| GHD with Cauchy hypersurface `S` (`:814`) | ✓ `ers_lemma_4_70_printed`: `S ⊆ Uᵢ` is met in exactly one point by every inextendible timelike curve of `(Uᵢ, g(uᵢ, duᵢ))`, piecewise C^n (`IsTimelikeCauchyOn`). ⚠ weakened: global hyperbolicity not asked. Any time orientation `σᵢ`; one exists, given by `T`. `ers_lemma_4_70`: ETT's notion (DEC-14), all inextensible causal curves, only continuous; ⚠ strengthened, it implies the other (`TimeOrientation.isTimelikeCauchyOn_of_ambient`) |
| the same initial data | ⚠ weakened: not used |
| `S` a connected hypersurface, spacelike | ⚠ weakened: a connected set |
| every maximal integral curve meets `S` at most once | ✓ `(γ '' I ∩ S).Subsingleton` for `IsMaximalIntegralCurve T I γ`: at most one point, which at most one time implies; by (4.62) the two agree |
| `U₁ ∩ U₂` connected | ✓ `IsConnected`, nonempty included |

## SCOPE (disclosed)

* The paper does not define « Cauchy hypersurface ». For causality theory it refers to O'Neill (`:870`, footnote),
  whose definition is by inextendible timelike curves; its proof of 4.70 uses such curves, `γ ∩ U₁` and `γ ∩ U₂`.
* `g` has covariant components `g_{μν}`; the paper writes `g^{μν}`, its inverse.
* `Cτ` has an empty `≪`, and its gluing is proved on its precausality (`fieldLinesPre_glues`).
* The remark that causality of the two developments is not enough is argued, not in Lean. In the plane, for `p ≠ 0`,
  `g(p) = |dx|² - 2 p ⊗ p / |p|²`, and `uᵢ` is a branch of the angle `θ`, a solution of `g^{μν}(du) ∂_μ ∂_ν u = 0`; its
  metric is `dr² - r² dθ²`, and `T = ∂_θ`. Let `log R > 2π`, `S = {θ = 0, 1 < r < R}`,
  `U₁ = {-1 < θ < 2π - 2, |θ| < min (log r) (log (R / r))}` and `U₂` its image by `θ ↦ -θ`. `S` is a Cauchy hypersurface
  of both, each orbit of `T` meets `S` in at most one point, but `U₁ ∩ U₂` is not connected: `|θ| < 1` in one part,
  `2 < θ < 2π - 2` in the other. (4.62) fails: `T` is spacelike for `p = dr`. The orbits that meet `S` do so at
  infinitely many times, so Lemma 4.70 with « at most once » read by times is not contradicted.
* Not here: the variant where `S` separates `ℝ^{d+1}` (`:957`), left to the reader by the paper; Corollary 4.71
  and Theorem 4.77, which add local uniqueness and the restart on a slice (`Lorentz.QuasilinearUniqueness`, `Lorentz.UniqueMaximalGhd`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

namespace Quasilinear

section Main

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : V → V}
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u u₁ u₂ : V → ℝ} {U U₁ U₂ : Opens V} {S : Set V}

/-! ## 1. The hypothesis (4.62) -/

/-- **(4.62)** (`Property`, `ghd_02_19.tex:826`): `T` is timelike for `g(u, du)` for **all** values of `u`
and `du` for which it is Lorentzian; in the paper `g` is Lorentzian for all of them (`:812`). -/
def IsTimelikeField (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (T : V → V) : Prop :=
  ∀ a p, IsLorentzForm (g a p) → ∀ x, g a p (T x) (T x) < 0

theorem IsTimelikeField.neg_of_mem (hT : IsTimelikeField g T) (h : IsHyperbolicOn g u U) (x : U) :
    (metric h).form x (T x) (T x) < 0 := hT _ _ (h.lorentz x x.2) x

/-- **(4.62) forbids closed orbits.** `g` does not depend on the point, so `T` is timelike everywhere for the
constant metric `g(u(x₀), du(x₀))`, and a linear form increases along its integral curves. -/
theorem IsTimelikeField.exists_pos (hT : IsTimelikeField g T) (hTc : Continuous T)
    (h : IsHyperbolicOn g u U) (hU : (U : Set V).Nonempty) : ∃ L : V →L[ℝ] ℝ, ∀ x, 0 < L (T x) := by
  obtain ⟨x, hx⟩ := hU
  exact exists_pos_of_isLorentzForm (h.lorentz x hx) hTc (hT _ _ (h.lorentz x hx))

theorem IsTimelikeField.fieldLines_isCausal (hT : IsTimelikeField g T) (hTc : Continuous T)
    (h : IsHyperbolicOn g u U) (hU : (U : Set V).Nonempty) : (fieldLines T).IsCausal := by
  obtain ⟨L, hL⟩ := hT.exists_pos hTc h hU
  exact Lorentz.fieldLines_isCausal hL

/-! ## 2. The nesting -/

/-- `T` timelike on `U` is future-directed on `U`, or past-directed on `U`, when `U` is preconnected. -/
theorem field_future_or_past {h : IsHyperbolicOn g u U} (hTc : ContinuousOn T U)
    (ht : ∀ x ∈ U, field g u x (T x) (T x) < 0) (hU : IsPreconnected (U : Set V))
    (σ : TimeOrientation (metric h)) :
    (∀ x : U, σ.IsFutureCausal (x := x) (T x : V)) ∨ ∀ x : U, σ.reverse.IsFutureCausal (x := x) (T x : V) := by
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have htl : ∀ x : U, (metric h).IsTimelike (x := x) (T x : V) := fun x ↦ ht x x.2
  let G : U → ℝ := fun x ↦ (metric h).form x (σ.field x : V) (T x)
  have hGc : Continuous G := ((metric h).continuous_form.clm_apply σ.continuous_field_opens_model).clm_apply
    (continuousOn_iff_continuous_restrict.1 hTc)
  have hG0 : ∀ x, G x ≠ 0 := fun x ↦ σ.val_field_ne_zero (htl x).isCausalVector
  by_cases hsgn : ∀ x, G x < 0
  · exact .inl fun x ↦ ⟨(htl x).isCausalVector, hsgn x⟩
  · push Not at hsgn
    obtain ⟨a, ha⟩ := hsgn
    refine .inr fun x ↦ ⟨(htl x).isCausalVector, ?_⟩
    have hpos : 0 < G x := by
      by_contra hs
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hGc ⟨x, not_lt.1 hs⟩ ⟨a, ha⟩
      exact hG0 c hc
    have h2 : ∀ (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V), B (-v) w = -B v w := fun B v w ↦ by simp
    exact (h2 ((metric h).form x) (σ.field x) (T x)).trans_lt (neg_lt_zero.2 hpos)

variable [CompleteSpace V]

/-- **`InextensibleNestedOn Cτ C_g U`** for `T` of class C¹ and timelike for `g(u, du)` on `U`, `U` preconnected,
any time orientation: `C_g` or its dual. `Cτ` is asked causal on `U`: no closed orbit of `T` in `U`. -/
theorem inextensibleNestedOn_fieldLines_or_dual {h : IsHyperbolicOn g u U} (hT : ContDiffOn ℝ 1 T U)
    (ht : ∀ x ∈ U, field g u x (T x) (T x) < 0) (hU : IsPreconnected (U : Set V))
    (hcaus : ∀ ⦃x y : V⦄, (fieldLines T).le U x y → (fieldLines T).le U y x → x = y)
    (σ : TimeOrientation (metric h)) :
    Causal.Causality.InextensibleNestedOn (fieldLines T) σ.ambientCausality U ∨
      Causal.Causality.InextensibleNestedOn (fieldLines T) σ.ambientCausality.dual U := by
  rw [← TimeOrientation.reverse_ambientCausality]
  exact (field_future_or_past hT.continuousOn ht hU σ).imp
    (fun hF ↦ TimeOrientation.inextensibleNestedOn_fieldLines hT hF hcaus)
    fun hF ↦ TimeOrientation.inextensibleNestedOn_fieldLines hT hF hcaus

omit [CompleteSpace V] in
/-- **`Cτ` is causal on `U` where `C_g` is**, `U` preconnected, any time orientation. -/
theorem fieldLines_antisymm_of_isCausal {h : IsHyperbolicOn g u U} (hT : ContinuousOn T U)
    (ht : ∀ x ∈ U, field g u x (T x) (T x) < 0) (hU : IsPreconnected (U : Set V))
    {σ : TimeOrientation (metric h)} (hσ : σ.causality.IsCausal) ⦃x y : V⦄
    (hxy : (fieldLines T).le U x y) (hyx : (fieldLines T).le U y x) : x = y := by
  rcases field_future_or_past hT ht hU σ with hF | hF
  · exact TimeOrientation.fieldLines_antisymm hT hF hσ hxy hyx
  · refine TimeOrientation.fieldLines_antisymm hT hF ?_ hxy hyx
    rw [TimeOrientation.reverse_causality]
    exact fun a b hab hba ↦ hσ hba hab

/-! ## 3. ERS Lemma 4.70 -/

/-- The paper's hypothesis on `S`, for the causality of `T`: every inextensible curve of `Cτ` meets `S` at most
once if every maximal integral curve does. -/
theorem eq_of_mem_inter_of_inextensible (hT : ContDiff ℝ 1 T)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton) {I : Set ℝ} {γ : ℝ → V}
    (hγ : (fieldLines T).Inextensible ⊤ I γ) : ∀ y ∈ γ '' I ∩ S, ∀ z ∈ γ '' I ∩ S, y = z := by
  have key : ∀ y ∈ S, ∀ z ∈ S, (fieldLines T).le ⊤ y z → y = z := by
    intro y hy z hz hyz
    obtain ⟨t, -, ht, rfl⟩ := (flowsTo_iff_flow isOpen_univ hT.contDiffOn).1 hyz
    exact honce _ _ (isMaximalIntegralCurve_flow hT y)
      ⟨⟨0, ODE.zero_mem_flowDomain.2 (mem_univ y), ODE.flow_zero y⟩, hy⟩ ⟨mem_image_of_mem _ ht, hz⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩ _ ⟨⟨t, ht, rfl⟩, htS⟩
  rcases le_total s t with h | h
  · exact key _ hsS _ htS (hγ.1.le_of_le hs ht h)
  · exact (key _ htS _ hsS (hγ.1.le_of_le ht hs h)).symm

/-- **ERS Lemma 4.70 for `g(u, du)`, the nesting supplied** (`ghd_02_19.tex:939`), by
`Causal.Causality.ers_lemma_4_70_isConnected_secondCountable` with `Cτ = fieldLines T`. `S` is a Cauchy surface of
each `Uᵢ` in ETT's sense: met once by every inextensible causal curve of `g(uᵢ, duᵢ)`, only continuous. -/
theorem ers_lemma_4_70 [SecondCountableTopology V] {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}
    (σ₁ : TimeOrientation (metric h₁)) (σ₂ : TimeOrientation (metric h₂)) (hT : ContDiff ℝ 1 T)
    (hgT : IsTimelikeField g T) (hS : IsConnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U₂)
    (hC₁ : σ₁.ambientCausality.IsCauchySurfaceOn U₁ S) (hC₂ : σ₂.ambientCausality.IsCauchySurfaceOn U₂ S)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton) :
    IsConnected ((U₁ ⊓ U₂ : Opens V) : Set V) := by
  obtain ⟨p, hp⟩ := hS.nonempty
  have hτ : (fieldLines T).IsCausal := hgT.fieldLines_isCausal hT.continuous h₁ ⟨p, hS₁ hp⟩
  have key : ∀ {u : V → ℝ} {U : Opens V} {h : IsHyperbolicOn g u U} (σ : TimeOrientation (metric h)),
      S ⊆ U → σ.ambientCausality.IsCauchySurfaceOn U S → ∃ C : Causal.Causality V,
        C.IsCauchySurfaceOn U S ∧ Causal.Causality.InextensibleNestedOn (fieldLines T) C U := by
    intro u U h σ hSU hC
    have hU := Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable
      hS.isPreconnected hSU hC
    rcases inextensibleNestedOn_fieldLines_or_dual hT.contDiffOn (fun x hx ↦ hgT.neg_of_mem h ⟨x, hx⟩) hU
      (fun x y hxy hyx ↦ hτ ((fieldLines T).le_mono le_top hxy) ((fieldLines T).le_mono le_top hyx)) σ
      with hn | hn
    · exact ⟨_, hC, hn⟩
    · exact ⟨_, Causal.Causality.dual_isCauchySurfaceOn.2 hC, hn⟩
  obtain ⟨C₁, hC₁, hn₁⟩ := key σ₁ hS₁ hC₁
  obtain ⟨C₂, hC₂, hn₂⟩ := key σ₂ hS₂ hC₂
  exact Causal.Causality.ers_lemma_4_70_isConnected_secondCountable hS hS₁ hS₂ hC₁ hC₂ hτ
    (fun _ _ hγ ↦ eq_of_mem_inter_of_inextensible hT honce hγ) hn₁ hn₂

/-- **ERS Lemma 4.70, `S` met by the inextendible timelike curves** of `(Uᵢ, g(uᵢ, duᵢ))` that are C^n on their
whole interval, corners excluded; the paper's proof uses no more. `T` is of class C^n, `n ≥ 1`. -/
theorem ers_lemma_4_70_timelike {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}
    (σ₁ : TimeOrientation (metric h₁)) (σ₂ : TimeOrientation (metric h₂)) {n : ℕ∞} (hn : n ≠ 0)
    (hT : ContDiff ℝ n T) (hgT : IsTimelikeField g T) (hS : IsConnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U₂)
    (hC₁ : σ₁.MeetsTimelikeCurvesOn n S) (hC₂ : σ₂.MeetsTimelikeCurvesOn n S)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton) :
    IsConnected ((U₁ : Set V) ∩ U₂) := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨L, hL⟩ := hgT.exists_pos hT.continuous h₁ ⟨p, hS₁ hp⟩
  refine isConnected_inter_of_timelike hn hT (hgT.neg_of_mem h₁) (hgT.neg_of_mem h₂) hS hS₁ hS₂ hC₁ hC₂
    fun I γ hγ s hs t ht hsS htS ↦ ?_
  exact (strictMonoOn_of_isIntegralCurveOn hγ.ordConnected hγ.isIntegralCurveOn fun _ _ ↦ hL _).injOn hs ht
    (congrArg L (honce I γ hγ ⟨mem_image_of_mem γ hs, hsS⟩ ⟨mem_image_of_mem γ ht, htS⟩))

/-- **ERS Lemma 4.70 as printed** (`ghd_02_19.tex:939`): `T` satisfies (4.62); `S` is connected, contained in
`U₁` and in `U₂`, and met in exactly one point by every inextendible timelike curve of `(Uᵢ, g(uᵢ, duᵢ))`; every
maximal integral curve of `T` meets `S` at most once. Then `U₁ ∩ U₂` is connected. -/
theorem ers_lemma_4_70_printed {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}
    (σ₁ : TimeOrientation (metric h₁)) (σ₂ : TimeOrientation (metric h₂)) {n : ℕ∞} (hn : n ≠ 0)
    (hT : ContDiff ℝ n T) (hgT : IsTimelikeField g T) (hS : IsConnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U₂)
    (hC₁ : σ₁.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S)) (hC₂ : σ₂.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S))
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton) :
    IsConnected ((U₁ : Set V) ∩ U₂) :=
  ers_lemma_4_70_timelike σ₁ σ₂ hn hT hgT hS hS₁ hS₂ hC₁.meetsTimelikeCurvesOn hC₂.meetsTimelikeCurvesOn honce

end Main

end Quasilinear

end Lorentz
